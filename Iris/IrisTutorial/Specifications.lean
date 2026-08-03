module

public import Iris.BI
public import Iris.ProofMode
public import Iris.Instances.IProp
public import Iris.HeapLang
public import Iris.HeapLang.ProofMode

@[expose] public section

namespace Iris.Tutorial.Specifications
open BI CMRA Iris.HeapLang

/- ################################################################# -/
/-* * Specifications *-/

/- ================================================================= -/
/-* ** Introduction *-/

/-*
  Now that we have seen basic separation logic in Iris and introduced a
  suitable language, HeapLang, we are finally ready to start reasoning
  about programs. HeapLang ships with a program logic defined using
  Iris. We can access the logic through the [ProofMode] package, which
  also defines tactics to alleviate working with the logic. The logic
  provides constructs that allow us to specify the behaviour of HeapLang
  programs. These specifications can then be proven by using rules
  associated with the constructs. The tactics provided by the
  [ProofMode] package essentially just apply these rules.

  The program logic for HeapLang relies on a basic notion of a resource
  – the resource of heaps. Recall that [GF] specifies the available
  resources. To make the resource of heaps available, we have to specify
  that [GF] should contain it. The typeclass [HeapLangGS] does exactly this.
  Using [HeapLangGS] and the [section] variables, we can assume that [GF]
  contains the resource of heaps throughout the [specifications]
  section.
-/

section specifications
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapLangGS hlc GF]

/- ================================================================= -/
/-* ** Weakest Precondition *-/

/-*
  The first construct for specifying program behaviour that we shall use
  is the `weakest precondition'. To motivate it, let us consider a
  simple example.
-/

def arith : Exp := hl(
  #1 + #2 * #3 + #4 + #5
)

/-*
  This program should evaluate to [16]. We can express this in the logic
  with a weakest precondition. In general, a weakest precondition has
  the form [WP e {{ v, Φ v }}]. This asserts that if the HeapLang program
  [e] terminates at some value [v], then [v] satisfies the predicate
  [Φ]. For the case of [arith], we would express its
  behaviour using the following weakest precondition.
-/
theorem arith_spec : ⊢@{IProp GF} WP hl(&arith) {{ v, ⌜v = hl_val(#16)⌝ }} := by
  unfold arith
  /-*
    To prove this weakest precondition, we can use the tactics provided
    by [ProofMode]. The initial step of the program is to evaluate the addition
    and multiplication. We can use the [wp_pures] tactic, which repeatedly
    symbolically executes pure steps.
  *-/
  wp_pures
  /-*
    When the expression in a weakest precondition turns into a value,
    the goal becomes proving the postcondition with said value
    (essentially applying wp-val). We can remove the fancy update modality
    in the goal with [imodintro].
  *-/
  imodintro
  ipureintro
  rfl

/-*
  Let us look at another example of a pure program. The `lambda' program
  from lang.v consists of only let expressions, lambdas, applications,
  and arithmetic.
-/

def lambda : Exp := hl(
  let add5 := (λ x, x + #5);
  let double := (λ x, x * #2);
  let compose := (λ f g, (λ x, g (f x)));
  (compose add5 double) #5
)

/-*
  The program logic for HeapLang provides specific tactics to
  symbolically execute these kinds of expressions, e.g. [wp_let] for let
  expressions, [wp_lam] for applications, and [wp_op] for arithmetic.

  Exercise: prove the following specification for the lambda program.
-/
theorem lambda_spec : ⊢@{IProp GF} WP hl(&lambda) {{ v, ⌜v = hl_val(#20)⌝ }} := by
  unfold lambda
  wp_pures
  imodintro
  ipureintro
  rfl

/- ================================================================= -/
/-* ** Resources *-/

/-*
  In this section, we introduce our first notion of a resource: the
  resource of heaps. Propositions in Iris describe/assert ownership of resources.
  To describe resources in the resource of heaps, we use the `points-to' predicate,
  written [l ↦ v]. Intuitively, this describes all heap fragments that have value [v]
  stored at location [l]. The proposition [l1 ↦ #1 ∗ l2 ↦ #2] then
  describes all heap fragments that map [l1] to [#1] and [l2] to [#2].

  To see this in action, let us consider a simple program.
-/
def prog : Exp := hl(
  let x := ref(#1);
  x ← !x + #2;
  !x
)

/-*
  This program should evaluate to [3]. We express this with a weakest
  precondition.
-/
theorem prog_spec : ⊢@{IProp GF} WP hl(&prog) {{ v, ⌜v = hl_val(#3)⌝ }} := by
  unfold prog
  wp_pures
  wp_bind ref(_)
  iapply wp_alloc
  iintro !> %l Hl
  wp_pures
  wp_bind !_
  iapply wp_load $$ Hl
  iintro !> Hl
  wp_pures
  wp_bind (_ ← _)
  iapply wp_store $$ Hl
  iintro !> Hl
  wp_pures
  wp_bind !_
  iapply wp_load $$ Hl
  iintro !> Hl
  wp_pures
  imodintro
  ipureintro
  rfl

/-*
  HeapLang also provides the [CmpXchg] instruction to interact with the
  heap.

  Let us demonstrate this with a simple example program which simply
  checks if a given location contains the number 0 and, if it does,
  updates it to 10.
-/

def cmpXchg_0_to_10 (l : Loc) : Exp := hl(
  cmpXchg(v(#&l), #0, #10)
)

theorem cmpXchg_0_to_10_spec (l : Loc) (v : Val) :
  l ↦ some v -∗
  WP hl(&(cmpXchg_0_to_10 l)) {{ u, (⌜v = hl_val(#0)⌝ ∗ l ↦ some hl_val(#10)) ∨
                               (⌜v ≠ hl_val(#0)⌝ ∗ l ↦ some v) }} := by
  iintro Hl
  unfold cmpXchg_0_to_10
  wp_pures
  by_cases h : v = hl_val(#0)
  · subst h
    wp_bind cmpXchg(_, _, _)
    iapply (wp_cmpXchg_true (e1 := #0) (e2 := #10))
    · rfl
    · rfl
    · exact Val.compareSafe_lit
    · rfl
    iintro !> Hl
    wp_pures
    imodintro
    ileft
    isplit
    · ipureintro; rfl
    · iframe
  · wp_bind cmpXchg(_, _, _)
    iapply (wp_cmpXchg_fail (e1 := #0) (e2 := #10))
    · rfl
    · rfl
    · exact Val.compareSafe_lit
    · exact decide_eq_false h
    iintro !> Hl
    wp_pures
    imodintro
    iright
    isplit
    · ipureintro; exact h
    · iframe

/-*
  If it is clear that a [CmpXchg] instruction will succeed, then we can
  apply the [wp_cmpXchg_true] theorem. Similarly, we can use [wp_cmpXchg_fail]
  when a [CmpXchg] instruction will clearly fail.

  Recall the [cas] example from lang.v
-/

def cas : Exp := hl(
  let l := ref(#5);
  if cas(l, #6, #7) then
    #()
  else
    let a := !l;
    if cas(l, #5, #7) then
      let b := !l;
      (a, b)
    else
      #()
)

/-*
  The result of both [CAS] instructions is predetermined.
  Exercise: finish the proof of the specification for [cas].
-/

theorem cas_spec : ⊢@{IProp GF} WP hl(&cas) {{ v, ⌜v = hl_val((#5, #7))⌝ }} := by
  unfold cas
  wp_pures
  wp_bind ref(_)
  iapply wp_alloc
  iintro !> %l Hl
  wp_pures
  wp_bind cas(_, _, _)
  iapply (wp_cmpXchg_fail (e1 := #6) (e2 := #7))
  · rfl
  · rfl
  · exact Val.compareSafe_lit
  · rfl
  iintro !> Hl
  wp_pures
  wp_bind !_
  iapply wp_load $$ Hl
  iintro !> Hl
  wp_pures
  wp_bind cas(_, _, _)
  iapply (wp_cmpXchg_true (e1 := #5) (e2 := #7))
  · rfl
  · rfl
  · exact Val.compareSafe_lit
  · rfl
  iintro !> Hl
  wp_pures
  wp_bind !_
  iapply wp_load $$ Hl
  iintro !> Hl
  wp_pures
  imodintro
  ipureintro
  rfl

end specifications
