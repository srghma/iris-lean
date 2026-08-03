module

public import Iris.BI
public import Iris.ProofMode
public import Iris.Instances.IProp

@[expose] public section

namespace Iris.Tutorial.Basics
open BI CMRA

/- ################################################################# -/
/-* * Basics of Iris *-/

/-*
  This is a translated version of the Iris tutorial in Lean 4.
  In this chapter we will introduce you to the basic separation logic
  connectives and how to work with them inside the interactive proof mode
  of Lean (MoSeL).
*-/

/- ================================================================= -/
/-* ** Proof Mode *-/

/-*
  Proving entailments of Iris propositions can be tedious if done manually.
  To make it easier, we will use the interactive proof mode.

  The Lean Proof Mode works by splitting Lean's context into two parts:
  - The regular Lean context (also called the non-spatial context).
  - The spatial context (which contains separation logic hypotheses).
  Hypotheses from both contexts can be used to prove the goal.

  The regular Lean tactics can still be used when we work within the
  non-spatial context, but, in general, we shall use new tactics that
  work natively with the spatial context. These new tactics start with
  'i', and since many of them simply 'lift' the regular tactics to also
  work with the spatial context, they borrow the regular names but with
  the 'i' prefixed. For instance, instead of [intro H] we use
  [iintro H], and instead of [apply H] we use [iapply H]. Note that
  identifiers for hypotheses in the spatial context are regular Lean
  identifiers.

  To see this in action we will prove the statement [P ⊢ P], for all
  [P].
*-/

section proofs
variable [BI PROP]

theorem asm (P : PROP) : P ⊢ P := by
  /-*
    To enter the Iris Proof Mode, we can use the tactic [istart].
    However, most Iris tactics will automatically start the Iris Proof
    Mode for you, so we can directly introduce [P].
  *-/
  iintro H
  /-*
    This adds [P] to the spatial context with the identifier [H]. To
    finish the proof, one would normally use either [exact] or [apply].
    So in Iris, we use either [iexact] or [iapply].
  *-/
  iapply H

/- ----------------------------------------------------------------- -/
/-* *** Technical Details *-/

/-*
  In Lean, the context and the goal is a sequent (we use [⊢] for
  the Iris entailment):

                    [H₁ : Φ₁, ..., Hₙ : Φₙ ⊢ Ψ]

  The Iris Proof Mode mimics this in the sense that the spatial context
  and the goal is an Iris sequent:

                    [H₁ : Φ₁, ..., Hₙ : Φₙ ⊢ Ψ]

  However, as Iris is a separation logic, this is equivalent to the
  entailment [Φ₁ ∗ ... ∗ Φₙ ⊢ Ψ].
*-/

/- ================================================================= -/
/-* ** Basic Separation Logic *-/

/-*
  The core connective in separation logic is the `separating
  conjunction', written [P ∗ Q], for propositions [P] and [Q].
  Separating conjunction differs from regular conjunction, particularly
  in its introduction rule:

  [[
        P1 ⊢ Q1⠀⠀⠀⠀⠀⠀P2 ⊢ Q2
        ----------------------
          P1 ∗ P2 ⊢ Q1 ∗ Q2
  ]]

  That is, if we want to prove [Q1 ∗ Q2], we must decide which of our
  owned resources we use to prove [Q1] and which we use to prove [Q2].
  To see this in action, let us prove that separating conjunction is
  commutative.
*-/
theorem sep_comm (P Q : PROP) : P ∗ Q ⊢ Q ∗ P := by
  /-*
    To eliminate a separating conjunction we can use the tactic
    [icases] or directly introduce it with [iintro ⟨HP, HQ⟩].
  *-/
  iintro ⟨HP, HQ⟩
  /-*
    Unlike [∧], [∗] is not idempotent. Specifically, there are Iris
    propositions for which [¬(P ⊢ P ∗ P)]. Because of this, it is
    generally not possible to use [isplit] to introduce [∗]. The
    [isplit] tactic would duplicate the spatial context and is therefore
    not available when the context is non-empty.
  *-/
  /-*
    Instead, Iris introduces the tactics [isplitl] and [isplitr]. These
    allow you to specify how you want to separate your resources to
    prove each subgoal. The hypotheses mentioned by [isplitl] are given
    to the left subgoal, and the remaining to the right. Conversely for
    [isplitr].
  *-/
  isplitl [HQ]
  · iapply HQ
  · iapply HP

/-*
  Separating conjunction has an analogue to implication which, instead
  of introducing the antecedent to the assumptions with conjunction,
  introduces it with separating conjunction. This connective is written
  as [P -∗ Q] and pronounced `magic wand' or simply `wand'. Separation
  is so widely used that [P -∗ Q] is treated specially; instead of
  writing [P ⊢ Q], we can write [P -∗ Q], with the [⊢] being implicit.
  That is, [⊢ P -∗ Q] is notationally equivalent to [P -∗ Q].

  Writing a wand instead of entailment makes currying more natural. Here
  is the Iris version of modus ponens. It is provable using only
  [iintro] and [iapply].
*-/
theorem modus_ponens (P Q : PROP) : P -∗ (P -∗ Q) -∗ Q := by
  iintro HP HPQ
  iapply HPQ $$ HP

/-*
  Just as with Lean tactics, Iris allows nesting of introduction
  patterns.

  Exercise: try to use an introduction with a pattern of angle brackets to
  prove associativity for [∗]. Note that [∗] is right-associative, so
  [P ∗ Q ∗ R] is parsed as [P ∗ (Q ∗ R)].
*-/
theorem sep_assoc_1 (P Q R : PROP) : P ∗ Q ∗ R ⊢ (P ∗ Q) ∗ R := by
  iintro ⟨HP, HQ, HR⟩
  isplitl [HP HQ]
  · isplitl [HP]
    · iapply HP
    · iapply HQ
  · iapply HR

/-*
  Manually splitting a separation can become tedious. To alleviate this,
  we can use the [iframe] tactic. This tactic pairs up hypotheses with
  pieces of a separation sequence.
*-/
theorem sep_comm_v2 (P Q : PROP) : P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  iframe

/-*
  Bi-entailment of Iris propositions is denoted [P ⊣⊢ Q]. It is an
  equivalence relation, and most connectives preserve this relation.
  Bi-entailment is defined as [(P -∗ Q) ∧ (Q -∗ P)], so it can be
  decomposed using the [isplit] tactic.

  For hypotheses with multiple curried wands, it is necessary to specify
  how to split the Iris context during application. This can be done as
  [iapply H $$ HP HQ] or [iapply H $$ [] [HQ]]. Let us consider a specific example.
*-/

theorem wand_adj_1 (P Q R : PROP) : (P -∗ Q -∗ R) ∗ P ∗ Q ⊢ R := by
  iintro ⟨H, HP, HQ⟩
  /-*
    When applying [H], we get the subgoals [P] and [Q]. To specify that
    we want to use [HP] to prove the first subgoal, and [HQ] the second,
    we pass them as arguments separated by space.
  *-/
  iapply H $$ HP HQ

/-*
  Hypotheses that fit arguments exactly can be supplied directly without
  any extra step to avoid trivial subgoals, as in the above. Try this
  in the following exercise.
*-/
theorem wand_adj (P Q R : PROP) : (P -∗ Q -∗ R) ⊣⊢ (P ∗ Q -∗ R) := by
  isplit
  · iintro H ⟨HP, HQ⟩
    iapply H $$ HP HQ
  · iintro H HP HQ
    iapply H
    isplitl [HP]
    · iapply HP
    · iapply HQ

/-*
  Disjunctions [∨] are treated just like disjunctions in Lean. The
  introduction pattern [icases] with [|] allows us to eliminate a disjunction,
  while the tactics [ileft] and [iright] let us introduce them.

  Prove that disjunction commutes.
*-/
theorem or_comm (P Q : PROP) : Q ∨ P ⊢ P ∨ Q := by
  iintro H
  icases H with (HQ | HP)
  · iright
    iapply HQ
  · ileft
    iapply HP

/-*
  We can even prove the usual elimination rule for or-elimination
  written with separation. This version is, however, not very useful, as
  it does not allow the two cases to share resources.
*-/
theorem or_elim (P Q R : PROP) [BIAffine PROP] : (P -∗ R) -∗ (Q -∗ R) -∗ P ∨ Q -∗ R := by
  iintro HPR HQR HPQ
  icases HPQ with (HP | HQ)
  · iclear HQR
    iapply HPR $$ HP
  · iclear HPR
    iapply HQR $$ HQ

/-*
  Separating conjunction distributes over disjunction (for the same
  reason as ordinary conjunction).
*-/
theorem sep_or_distr (P Q R : PROP) : P ∗ (Q ∨ R) ⊣⊢ P ∗ Q ∨ P ∗ R := by
  isplit
  · iintro ⟨HP, HQR⟩
    icases HQR with (HQ | HR)
    · ileft
      isplitl [HP]
      · iapply HP
      · iapply HQ
    · iright
      isplitl [HP]
      · iapply HP
      · iapply HR
  · iintro H
    icases H with (HPQ | HPR)
    · icases HPQ with ⟨HP, HQ⟩
      isplitl [HP]
      · iapply HP
      · ileft
        iapply HQ
    · icases HPR with ⟨HP, HR⟩
      isplitl [HP]
      · iapply HP
      · iright
        iapply HR

/-*
  Iris has existential and universal quantifiers over any Lean type.
  Existential quantifiers are proved using the [iexists] tactic.
  Elimination of existentials is done through the pattern [⟨%x, H⟩] inside [iintro].
*-/
theorem sep_ex_distr {A} (P : PROP) (Φ : A → PROP) :
  (P ∗ ∃ x, Φ x) ⊣⊢ ∃ x, P ∗ Φ x := by
  isplit
  · istart
    iintro ⟨HP, Hex⟩
    icases Hex with ⟨%x, HΦ⟩
    iexists x
    isplitl [HP]
    · iapply HP
    · iapply HΦ
  · istart
    iintro ⟨%x, HP, HΦ⟩
    isplitl [HP]
    · iapply HP
    · iexists x
      iapply HΦ

/-*
  Likewise, forall quantification works almost as in Lean. To introduce
  universally quantified variables, you can use [iintro %x]. To
  specify the parameters of hypotheses, we write [iapply H $$ %x].
*-/
theorem sep_all_distr {A} (P Q : A → PROP) :
  (∀ x, P x) ∗ (∀ x, Q x) -∗ (∀ x, P x ∗ Q x) := by
  iintro ⟨HP, HQ⟩ %x
  isplitl [HP]
  · iapply HP $$ %x
  · iapply HQ $$ %x

end proofs
