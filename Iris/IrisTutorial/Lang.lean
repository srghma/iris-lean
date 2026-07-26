module

public import Iris.HeapLang

@[expose] public section

namespace Iris.Tutorial.Lang
open Iris.HeapLang

/- ################################################################# -/
/-* * HeapLang *-/

/- ================================================================= -/
/-* ** Introduction *-/

/-*
  HeapLang is an untyped concurrent programming language with a heap. It
  is an ML-like language, sporting many of the usual constructs such as
  let expressions, lambda abstractions, and recursive functions. It also
  supports higher-order functions. The evaluation order is right to left
  and it is a call-by-value language.

  The syntax for HeapLang is fairly standard, but there are some quirks
  as we are working inside Lean. As the features of HeapLang are fairly
  standard, the focus in this chapter is mainly on showcasing the syntax
  of the language through simple examples.
*-/

/- ================================================================= -/
/-* ** Pure Constructs *-/

section heaplang

/-*
  HeapLang has native support for integers and booleans. With these, we
  can do basic arithmetic and control flow.
  Note that values in HeapLang are prefixed by a [#].
*-/

def arith : Exp := hl(
  #1 + #2 * #3
)

def booleans : Exp := hl(
  (&arith = #7) && #true || (#true = #false)
)

def if_then_else : Exp := hl(
  if &booleans then #() else #false
)

/-*
  Heaplang supports let expressions. Technically, let expressions are
  not native to HeapLang. We get let expressions from the [notation]
  package, which defines them in terms of lambda abstractions.
  Note that variables in HeapLang are strings.
*-/

def lets : Exp := hl(
  let a := #4;
  let b := #2;
  a + b
)

/-*
  HeapLang has native support for pairs, with tuples being notation for
  nested pairs.
*-/

def pairs : Exp := hl(
  let p := (#40, #1 + #1);
  fst(p) + snd(p)
)

def tuples : Exp := hl(
  let t1 := (#1, #2, #3, #4);
  let t2 := (((#1, #2), #3), #4);
  (snd(fst(fst(t1))) = snd(fst(fst(t2))))
)

/-*
  We can also do pattern matching using sums. A common use case of sums
  is the `option' construction. The [notation] package has us covered
  here as well.
*-/

def sums : Exp := hl(
  let r := injr(#1);
  match r with
  | injl(_) => #0
  | injr(n) => n + #1
)

def option : Exp := hl(
  let r := some(#1);
  match r with
  | none() => #0
  | some(n) => n + #1
)

/-*
  Finally, we have lambda abstractions and recursive functions. As with
  let expressions, lambda abstractions are also a derived construct –
  they are recursive functions that do not recurse. In HeapLang,
  functions are first-class citizens, which gives support for
  higher-order functions.
*-/

def lambda : Exp := hl(
  let add5 := (λ x, x + #5);
  let double := (λ x, x * #2);
  let compose := (λ f g, (λ x, g (f x)));
  (compose add5 double) #5
)

def recursion : Exp := hl(
  let fac :=
    (rec f n := if n = #0 then #1 else n * f (n - #1));
  (fac #4, fac #5)
)

/- ================================================================= -/
/-* ** References *-/

/-*
  References are dynamically allocated through the [ref] instruction.
  Given a value, [ref] finds a fresh location on the heap and stores the
  value there. The location is then returned.
*-/

def alloc : Exp := hl(
  let l1 := ref(#0);
  let l2 := ref(#0);
  (l1, l2)
)

/-*
  After allocation, we can read and update the value at the returned
  location [l] with [!l] and [l ← v], respectively.
*-/

def load : Exp := hl(
  let l := ref(#5);
  !l
)

def store : Exp := hl(
  let l := ref(#5);
  l ← #6;
  !l
)

/-*
  To allow for synchronisation between threads, HeapLang provides a
  single primitive called compare-and-exchange, written
  [cmpXchg l v1 v2]. This instruction atomically reads the contents of
  location [l], checks if it is equal to [v1], and, in case of equality,
  updates [l] to contain [v2]. The instruction returns a pair [(v, b)],
  with [v] being the original value stored at [l], and [b] a boolean
  indicating whether the location was updated.
*-/

def cmpxchg_fail : Exp := hl(
  let l := ref(#5);
  cmpXchg(l, #6, #7)
)

def cmpxchg_suc : Exp := hl(
  let l := ref(#5);
  cmpXchg(l, #5, #7)
)

/-*
  The [notation] package defines a variant of [cmpXchg] called
  compare-and-set, written [cas l v1 v2]. The only difference is that
  [cas] only returns the boolean [b].
*-/

def cas_ex : Exp := hl(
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

/- ================================================================= -/
/-* ** Concurrency *-/

/-*
  HeapLang has only one primitive for concurrency: [Fork]. The
  instruction [fork e] creates a new thread which executes [e]. The
  invoking thread continues execution after creation. If the computation
  of [e] terminates, then the resulting value is simply thrown away.
  Hence, [e] is only run for its side effects.
*-/

def fork_ex : Exp := hl(
  let l := ref(#5);
  fork(l ← #7);
  !l
)

end heaplang
