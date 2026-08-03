module

public import Iris.BI
public import Iris.ProofMode
public import Iris.Instances.IProp

@[expose] public section

namespace Iris.Tutorial.Pure
open BI CMRA

/- ################################################################# -/
/-* * Pure Propositions *-/

/-*
  The implementation of Iris in Lean has a unique class of propositions
  called `pure'. This class arises from the fact that Lean propositions
  can be embedded into the logic of Iris. Any Lean proposition [φ : Prop]
  can be turned into an Iris proposition through the pure embedding
  [⌜φ⌝ : PROP]. This allows us to piggyback on much of the
  functionality and theory developed for the logic of Lean. The
  proposition [⌜φ⌝] is thus an Iris proposition, and we can use it as we
  would any other Iris proposition.
*-/

section proofs

theorem asm_pure (PROP : Type _) [BI PROP] (φ : Prop) : (⌜φ⌝ : PROP) ⊢ ⌜φ⌝ := by
  iintro H
  iapply H

/-*
  A pure proposition is then any Iris proposition [P] for which there
  exists a Lean proposition [φ], such that [P ⊣⊢ ⌜φ⌝].

  Pure propositions can be introduced using [ipureintro]. This exits the
  Iris Proof Mode, throwing away the spatial context and turns the
  proposition into a Lean proposition.
*-/
theorem eq_5_5 (PROP : Type _) [BI PROP] : ⊢ (⌜5 = 5⌝ : PROP) := by
  ipureintro
  rfl

/-*
  To eliminate a pure proposition, we can use the specialization pattern
  [%Heq] inside [iintro]. This adds the proposition to the non-spatial context as a Lean
  proposition.
*-/
theorem eq_elm (PROP : Type _) [BI PROP] [BIAffine PROP] {A} (P : A → PROP) (x y : A) : (⌜x = y⌝ : PROP) -∗ P x -∗ P y := by
  iintro %Heq HP
  rw [Heq]
  iapply HP

/-*
  It is quite easy to show that the propositions [⌜5 = 5⌝] and [⌜x = y⌝]
  from above are pure. However, it can become quite burdensome for more
  complicated Iris propositions. Fortunately, Iris has typeclasses
  [IntoPure] and [FromPure] that can identify pure propositions for us.
  These are used by the [ipureintro] tactic to identify pure
  propositions automatically.
*-/

/-* [True] is pure. *-/
theorem true_intro (PROP : Type _) [BI PROP] : ⊢ (True : PROP) := by
  ipureintro
  trivial

/-* Conjunction preserves pureness. *-/
theorem and_pure (PROP : Type _) [BI PROP] : ⊢ (⌜5 = 5⌝ ∧ ⌜8 = 8⌝ : PROP) := by
  ipureintro
  exact ⟨rfl, rfl⟩

/-* Separating conjunction preserves pureness. *-/
theorem sep_pure (PROP : Type _) [BI PROP] : ⊢ (⌜5 = 5⌝ ∗ ⌜8 = 8⌝ : PROP) := by
  ipureintro
  exact ⟨rfl, rfl⟩

/-* Wand preserves pureness. *-/
theorem wand_pure (PROP : Type _) [BI PROP] {A} (x y : A) : ⊢ (⌜x = y⌝ -∗ ⌜y = x⌝ : PROP) := by
  ipureintro
  intro Heq
  exact Heq.symm

/-* Arbitrary Iris propositions are not pure. *-/
theorem abstr_not_pure (PROP : Type _) [BI PROP] (P : PROP) : ⊢ P -∗ (⌜8 = 8⌝ : PROP) := by
  iintro HP
  ipureintro
  rfl

/-*
  The pure embedding allows us to state an important property, namely
  soundness. Soundness is proved in the [pure_soundness]
  lemma stating: [∀ φ, (True ⊢ ⌜φ⌝) → φ]. This means that anything
  proved inside the Iris logic is as true as anything proved in Lean.
*-/

/-*
  [⌜_⌝] turns Lean propositions into Iris propositions, while [⊢ _] turns
  Iris propositions into Lean propositions. These operations are not
  inverses, but they are related.
*-/
theorem pure_adj1 (PROP : Type _) [BI PROP] (φ : Prop) : φ → ⊢ (⌜φ⌝ : PROP) := by
  intro h
  ipureintro
  exact h

theorem pure_adj2 (PROP : Type _) [BI PROP] [BIAffine PROP] (P : PROP) : (⌜⊢ P⌝ : PROP) -∗ P := by
  iintro %h
  exact h

end proofs
