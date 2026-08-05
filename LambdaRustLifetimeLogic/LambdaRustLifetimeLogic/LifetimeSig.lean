/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Iris.Algebra
public import Iris.ProofMode
public import Iris.BI
public import Iris.Std
public import Iris.Instances.Lib.Invariants
public import Iris.Instances.Lib.Boxes
meta import Iris.Std.RocqPorting
@[expose] public section
namespace LambdaRustLifetimeLogic

open Iris OFE BI FUpd ProofMode Std

#rocq_ignore_file lifetime "lifetime_sig.v" "Ported Coq lifetime_sig Module Type as Lean LifetimeSig structure"

@[rocq_alias lftN]
def lftN : Namespace := nroot .@ "lft"

class Meet (α : Type _) where
  meet : α → α → α

infixl:75 " ⊓ " => Meet.meet

class LftGS (GF : BundledGFunctors) (userE : CoPset) : Type
class LftGpreS (GF : BundledGFunctors) : Type

#rocq_ignore lifetime_sig.lftGS' "Superseded by LftGS typeclass on BundledGFunctors"
#rocq_ignore lifetime_sig.lftGS "Superseded by LftGS typeclass on BundledGFunctors"
#rocq_ignore lifetime_sig.lftGpreS' "Superseded by LftGpreS typeclass on BundledGFunctors"
#rocq_ignore lifetime_sig.lftGpreS "Superseded by LftGpreS typeclass on BundledGFunctors"

/-- Signature of CMRAs and lifetime logic laws, porting Coq `Module Type lifetime_sig`. -/
structure LifetimeSig where
  /-- Types -/
  lft : Type
  bor_idx : Type
  atomic_lft : Type

  /-- Typeclass instances for types -/
  lft_inhabited : Inhabited lft
  lft_eq_dec : DecidableEq lft
  lft_countable : Pos.Countable lft
  atomic_lft_inhabited : Inhabited atomic_lft
  atomic_lft_eq_dec : DecidableEq atomic_lft
  atomic_lft_countable : Pos.Countable atomic_lft
  bor_idx_inhabited : Inhabited bor_idx
  bor_idx_eq_dec : DecidableEq bor_idx
  bor_idx_countable : Pos.Countable bor_idx

  /-- Operations -/
  static : lft
  lft_intersect : Meet lft
  atomic_lft_to_lft : atomic_lft → lft
  positive_to_atomic_lft : Pos → atomic_lft

  /-- Predicates -/
  lft_ctx : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE], IProp GF
  lft_tok : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE], Qp → lft → IProp GF
  lft_dead : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE], lft → IProp GF
  lft_incl : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE], lft → lft → IProp GF
  bor : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE], lft → IProp GF → IProp GF
  idx_bor_own : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE], Qp → bor_idx → IProp GF
  idx_bor : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE], lft → bor_idx → IProp GF → IProp GF

  /-- Algebraic properties of meet -/
  lft_intersect_comm : ∀ (κ1 κ2 : lft),
    @Meet.meet lft lft_intersect κ1 κ2 = @Meet.meet lft lft_intersect κ2 κ1
  lft_intersect_assoc : ∀ (κ1 κ2 κ3 : lft),
    @Meet.meet lft lft_intersect (@Meet.meet lft lft_intersect κ1 κ2) κ3
      = @Meet.meet lft lft_intersect κ1 (@Meet.meet lft lft_intersect κ2 κ3)
  lft_intersect_inj_1 : ∀ (κ : lft), Function.Injective (@Meet.meet lft lft_intersect κ ·)
  lft_intersect_inj_2 : ∀ (κ : lft), Function.Injective (@Meet.meet lft lft_intersect · κ)
  lft_intersect_left_id : ∀ (κ : lft), @Meet.meet lft lft_intersect static κ = κ
  lft_intersect_right_id : ∀ (κ : lft), @Meet.meet lft lft_intersect κ static = κ

  /-- Injective properties -/
  atomic_lft_to_lft_inj : Function.Injective atomic_lft_to_lft
  positive_to_atomic_lft_inj : Function.Injective positive_to_atomic_lft

  /-- Persistence and timelessness -/
  lft_ctx_persistent : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE],
    Persistent (lft_ctx (GF := GF) (userE := userE))
  lft_dead_persistent : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (κ : lft),
    Persistent (lft_dead (GF := GF) (userE := userE) κ)
  lft_incl_persistent : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' : lft),
    Persistent (lft_incl (GF := GF) (userE := userE) κ κ')
  idx_bor_persistent : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft) (i : bor_idx) (P : IProp GF),
    Persistent (idx_bor (GF := GF) (userE := userE) κ i P)
  lft_tok_timeless : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (q : Qp) (κ : lft),
    Timeless (lft_tok (GF := GF) (userE := userE) q κ)
  lft_dead_timeless : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (κ : lft),
    Timeless (lft_dead (GF := GF) (userE := userE) κ)
  idx_bor_own_timeless : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (q : Qp) (i : bor_idx),
    Timeless (idx_bor_own (GF := GF) (userE := userE) q i)

  /-- NonExpansive and Contractive properties -/
  bor_ne : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft),
    NonExpansive (bor (GF := GF) (userE := userE) κ)
  bor_contractive : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft),
    Contractive (bor (GF := GF) (userE := userE) κ)
  bor_proper : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft),
    NonExpansive (bor (GF := GF) (userE := userE) κ)
  idx_bor_ne : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft) (i : bor_idx),
    NonExpansive (idx_bor (GF := GF) (userE := userE) κ i)
  idx_bor_contractive : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft) (i : bor_idx),
    Contractive (idx_bor (GF := GF) (userE := userE) κ i)
  idx_bor_proper : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft) (i : bor_idx),
    NonExpansive (idx_bor (GF := GF) (userE := userE) κ i)

  /-- Lifetime logic laws -/
  lft_tok_sep : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (q : Qp) (κ1 κ2 : lft),
    (lft_tok (GF := GF) (userE := userE) q κ1 ∗ lft_tok (GF := GF) (userE := userE) q κ2)
      ⊣⊢ lft_tok (GF := GF) (userE := userE) q (@Meet.meet lft lft_intersect κ1 κ2)
  lft_dead_or : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (κ1 κ2 : lft),
    (lft_dead (GF := GF) (userE := userE) κ1 ∨ lft_dead (GF := GF) (userE := userE) κ2)
      ⊣⊢ lft_dead (GF := GF) (userE := userE) (@Meet.meet lft lft_intersect κ1 κ2)
  lft_tok_dead : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (q : Qp) (κ : lft),
    ⊢ lft_tok (GF := GF) (userE := userE) q κ -∗ lft_dead (GF := GF) (userE := userE) κ -∗ (iprop(False) : IProp GF)
  lft_tok_static : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (q : Qp),
    ⊢ lft_tok (GF := GF) (userE := userE) q static
  lft_tok_valid : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE] (q : Qp) (κ : lft),
    ⊢ lft_tok (GF := GF) (userE := userE) q κ -∗ (⌜q.val ≤ 1⌝ ∨ ⌜κ = static⌝ : IProp GF)
  lft_dead_static : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE],
    ⊢ lft_dead (GF := GF) (userE := userE) static -∗ (iprop(False) : IProp GF)
  lft_intersect_static_cancel_l : ∀ (κ κ' : lft),
    @Meet.meet lft lft_intersect κ κ' = static → κ = static

  lft_create_strong : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (P : Pos → Prop) (E : CoPset),
    PredInfinite P → ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) ={E}=∗ ∃ p : Pos,
        let Λ := positive_to_atomic_lft p
        iprop(⌜P p⌝ ∗ lft_tok (GF := GF) (userE := userE) (1 : Qp) (atomic_lft_to_lft Λ))

  lft_fresh : ∀ (κ κ' : lft),
    ∃ i : Pos, ∀ m : Pos, i.toNat < m.toNat →  -- TODO(verify): confirm `Pos.toNat` name
      @Meet.meet lft lft_intersect (atomic_lft_to_lft (positive_to_atomic_lft m)) κ' ≠ κ

  -- TODO(verify): Coq quantifies over a *concrete* `gset atomic_lft`, not an
  -- abstract set representation. Placeholder below assumes an `Std.ExtTreeSet`
  lft_kill_atomics : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      {S : Type} [LawfulFiniteSet S atomic_lft] (Λs : S),
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗
      □ (([∗set] Λ ∈ Λs, lft_tok (GF := GF) (userE := userE) (1 : Qp) (atomic_lft_to_lft Λ))
          ={↑lftN ∪ userE}[userE]▷=∗
         [∗set] Λ ∈ Λs, lft_dead (GF := GF) (userE := userE) (atomic_lft_to_lft Λ))

  bor_create : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ : lft) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ ▷ P ={E}=∗
      iprop(bor (GF := GF) (userE := userE) κ P ∗
            (lft_dead (GF := GF) (userE := userE) κ ={E}=∗ ▷ P))

  bor_fake : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ : lft) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ lft_dead (GF := GF) (userE := userE) κ ={E}=∗
      bor (GF := GF) (userE := userE) κ P

  bor_shorten : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' : lft) (P : IProp GF),
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ' -∗
      bor (GF := GF) (userE := userE) κ' P -∗ bor (GF := GF) (userE := userE) κ P

  bor_sep : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ : lft) (P Q : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ bor (GF := GF) (userE := userE) κ iprop(P ∗ Q) ={E}=∗
      iprop(bor (GF := GF) (userE := userE) κ P ∗ bor (GF := GF) (userE := userE) κ Q)

  bor_combine : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ : lft) (P Q : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ bor (GF := GF) (userE := userE) κ P -∗
      bor (GF := GF) (userE := userE) κ Q ={E}=∗ bor (GF := GF) (userE := userE) κ iprop(P ∗ Q)

  bor_unfold_idx : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft) (P : IProp GF),
    bor (GF := GF) (userE := userE) κ P ⊣⊢
      ∃ i, iprop(idx_bor (GF := GF) (userE := userE) κ i P ∗ idx_bor_own (GF := GF) (userE := userE) 1 i)

  idx_bor_shorten : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (κ κ' : lft) (i : bor_idx) (P : IProp GF),
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ' -∗
      idx_bor (GF := GF) (userE := userE) κ' i P -∗ idx_bor (GF := GF) (userE := userE) κ i P

  idx_bor_iff : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (κ : lft) (i : bor_idx) (P P' : IProp GF),
    ⊢ ▷ □ (P ↔ P') -∗ idx_bor (GF := GF) (userE := userE) κ i P -∗ idx_bor (GF := GF) (userE := userE) κ i P'

  idx_bor_unnest : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ κ' : lft) (i : bor_idx) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ idx_bor (GF := GF) (userE := userE) κ i P -∗
      bor (GF := GF) (userE := userE) κ' (idx_bor_own (GF := GF) (userE := userE) 1 i) ={E}=∗
      bor (GF := GF) (userE := userE) (@Meet.meet lft lft_intersect κ κ') P

  idx_bor_acc : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (q : Qp) (κ : lft) (i : bor_idx) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ idx_bor (GF := GF) (userE := userE) κ i P -∗
      idx_bor_own (GF := GF) (userE := userE) 1 i -∗ lft_tok (GF := GF) (userE := userE) q κ ={E}=∗
      iprop(▷ P ∗ (▷ P ={E}=∗
        iprop(idx_bor_own (GF := GF) (userE := userE) 1 i ∗ lft_tok (GF := GF) (userE := userE) q κ)))

  idx_bor_atomic_acc : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (q : Qp) (κ : lft) (i : bor_idx) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ idx_bor (GF := GF) (userE := userE) κ i P -∗
      idx_bor_own (GF := GF) (userE := userE) q i ={E, E \ ↑lftN}=∗
      iprop((▷ P ∗ (▷ P ={E \ ↑lftN, E}=∗ idx_bor_own (GF := GF) (userE := userE) q i)) ∨
      (lft_dead (GF := GF) (userE := userE) κ ∗ |={E \ ↑lftN, E}=> idx_bor_own (GF := GF) (userE := userE) q i))

  bor_acc_strong : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (q : Qp) (κ : lft) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ bor (GF := GF) (userE := userE) κ P -∗
      lft_tok (GF := GF) (userE := userE) q κ ={E}=∗
      ∃ κ', iprop(lft_incl (GF := GF) (userE := userE) κ κ' ∗ ▷ P ∗
        ∀ Q : IProp GF, ▷ (▷ Q -∗ lft_dead (GF := GF) (userE := userE) κ' ={userE}=∗ ▷ P) -∗ ▷ Q ={E}=∗
          iprop(bor (GF := GF) (userE := userE) κ' Q ∗ lft_tok (GF := GF) (userE := userE) q κ))

  bor_acc_atomic_strong : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ : lft) (P : IProp GF),
    ↑lftN ⊆ E →
    ⊢ lft_ctx (GF := GF) (userE := userE) -∗ bor (GF := GF) (userE := userE) κ P ={E, E \ ↑lftN}=∗
      iprop((∃ κ', lft_incl (GF := GF) (userE := userE) κ κ' ∗ ▷ P ∗
         ∀ Q : IProp GF, ▷ (▷ Q -∗ lft_dead (GF := GF) (userE := userE) κ' ={userE}=∗ ▷ P) -∗ ▷ Q
           ={E \ ↑lftN, E}=∗ bor (GF := GF) (userE := userE) κ' Q) ∨
      (lft_dead (GF := GF) (userE := userE) κ ∗ |={E \ ↑lftN, E}=> True))

  lft_intersect_acc : ∀ {GF : BundledGFunctors} {userE : CoPset} [LftGS GF userE]
      (κ κ' : lft) (q q' : Qp),
    ⊢ lft_tok (GF := GF) (userE := userE) q κ -∗ lft_tok (GF := GF) (userE := userE) q' κ' -∗
      ∃ q'', iprop(lft_tok (GF := GF) (userE := userE) q'' (@Meet.meet lft lft_intersect κ κ') ∗
        (lft_tok (GF := GF) (userE := userE) q'' (@Meet.meet lft lft_intersect κ κ') -∗
          iprop(lft_tok (GF := GF) (userE := userE) q κ ∗ lft_tok (GF := GF) (userE := userE) q' κ')))

  lft_intersect_incl_l : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' : lft),
    ⊢ lft_incl (GF := GF) (userE := userE) (@Meet.meet lft lft_intersect κ κ') κ

  lft_intersect_incl_r : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' : lft),
    ⊢ lft_incl (GF := GF) (userE := userE) (@Meet.meet lft lft_intersect κ κ') κ'

  lft_incl_refl : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ : lft),
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ

  lft_incl_trans : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' κ'' : lft),
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ' -∗ lft_incl (GF := GF) (userE := userE) κ' κ'' -∗
      lft_incl (GF := GF) (userE := userE) κ κ''

  lft_incl_glb : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' κ'' : lft),
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ' -∗ lft_incl (GF := GF) (userE := userE) κ κ'' -∗
      lft_incl (GF := GF) (userE := userE) κ (@Meet.meet lft lft_intersect κ' κ'')

  lft_intersect_mono : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (κ1 κ1' κ2 κ2' : lft),
    ⊢ lft_incl (GF := GF) (userE := userE) κ1 κ1' -∗ lft_incl (GF := GF) (userE := userE) κ2 κ2' -∗
      lft_incl (GF := GF) (userE := userE) (@Meet.meet lft lft_intersect κ1 κ2)
        (@Meet.meet lft lft_intersect κ1' κ2')

  lft_incl_acc : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ κ' : lft) (q : Qp),
    ↑lftN ⊆ E →
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ' -∗ lft_tok (GF := GF) (userE := userE) q κ ={E}=∗
      ∃ q', iprop(lft_tok (GF := GF) (userE := userE) q' κ' ∗
        (lft_tok (GF := GF) (userE := userE) q' κ' ={E}=∗ lft_tok (GF := GF) (userE := userE) q κ))

  lft_incl_dead : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE]
      (E : CoPset) (κ κ' : lft),
    ↑lftN ⊆ E →
    ⊢ lft_incl (GF := GF) (userE := userE) κ κ' -∗ lft_dead (GF := GF) (userE := userE) κ' ={E}=∗
      lft_dead (GF := GF) (userE := userE) κ

  lft_incl_intro : ∀ {GF : BundledGFunctors} {userE : CoPset} [InvGS GF] [LftGS GF userE] (κ κ' : lft),
    ⊢ □ iprop((∀ q, lft_tok (GF := GF) (userE := userE) q κ ={↑lftN}=∗
          ∃ q', iprop(lft_tok (GF := GF) (userE := userE) q' κ' ∗
            (lft_tok (GF := GF) (userE := userE) q' κ' ={↑lftN}=∗ lft_tok (GF := GF) (userE := userE) q κ))) ∗
        (lft_dead (GF := GF) (userE := userE) κ' ={↑lftN}=∗ lft_dead (GF := GF) (userE := userE) κ))
      -∗ lft_incl (GF := GF) (userE := userE) κ κ'

  lft_init : ∀ {GF : BundledGFunctors} [InvGS GF] [LftGpreS GF] (E userE : CoPset),
    ↑lftN ⊆ E → ↑lftN ## userE →  -- TODO(verify): `##` (Disjoint) exists for CoPset
    ⊢ |={E}=> ∃ _ : LftGS GF userE, lft_ctx (GF := GF) (userE := userE)

attribute [rocq_alias lifetime_sig.lft] LifetimeSig.lft
attribute [rocq_alias lifetime_sig.bor_idx] LifetimeSig.bor_idx
attribute [rocq_alias lifetime_sig.atomic_lft] LifetimeSig.atomic_lft
attribute [rocq_alias lifetime_sig.lft_inhabited] LifetimeSig.lft_inhabited
attribute [rocq_alias lifetime_sig.lft_eq_dec] LifetimeSig.lft_eq_dec
attribute [rocq_alias lifetime_sig.lft_countable] LifetimeSig.lft_countable
attribute [rocq_alias lifetime_sig.atomic_lft_inhabited] LifetimeSig.atomic_lft_inhabited
attribute [rocq_alias lifetime_sig.atomic_lft_eq_dec] LifetimeSig.atomic_lft_eq_dec
attribute [rocq_alias lifetime_sig.atomic_lft_countable] LifetimeSig.atomic_lft_countable
attribute [rocq_alias lifetime_sig.bor_idx_inhabited] LifetimeSig.bor_idx_inhabited
attribute [rocq_alias lifetime_sig.bor_idx_eq_dec] LifetimeSig.bor_idx_eq_dec
attribute [rocq_alias lifetime_sig.bor_idx_countable] LifetimeSig.bor_idx_countable
attribute [rocq_alias lifetime_sig.static] LifetimeSig.static
attribute [rocq_alias lifetime_sig.lft_intersect] LifetimeSig.lft_intersect
attribute [rocq_alias lifetime_sig.atomic_lft_to_lft] LifetimeSig.atomic_lft_to_lft
attribute [rocq_alias lifetime_sig.positive_to_atomic_lft] LifetimeSig.positive_to_atomic_lft
attribute [rocq_alias lifetime_sig.lft_ctx] LifetimeSig.lft_ctx
attribute [rocq_alias lifetime_sig.lft_tok] LifetimeSig.lft_tok
attribute [rocq_alias lifetime_sig.lft_dead] LifetimeSig.lft_dead
attribute [rocq_alias lifetime_sig.lft_incl] LifetimeSig.lft_incl
attribute [rocq_alias lifetime_sig.bor] LifetimeSig.bor
attribute [rocq_alias lifetime_sig.idx_bor_own] LifetimeSig.idx_bor_own
attribute [rocq_alias lifetime_sig.idx_bor] LifetimeSig.idx_bor
attribute [rocq_alias lifetime_sig.lft_intersect_comm] LifetimeSig.lft_intersect_comm
attribute [rocq_alias lifetime_sig.lft_intersect_assoc] LifetimeSig.lft_intersect_assoc
attribute [rocq_alias lifetime_sig.lft_intersect_inj_1] LifetimeSig.lft_intersect_inj_1
attribute [rocq_alias lifetime_sig.lft_intersect_inj_2] LifetimeSig.lft_intersect_inj_2
attribute [rocq_alias lifetime_sig.lft_intersect_left_id] LifetimeSig.lft_intersect_left_id
attribute [rocq_alias lifetime_sig.lft_intersect_right_id] LifetimeSig.lft_intersect_right_id
attribute [rocq_alias lifetime_sig.atomic_lft_to_lft_inj] LifetimeSig.atomic_lft_to_lft_inj
attribute [rocq_alias lifetime_sig.positive_to_atomic_lft_inj] LifetimeSig.positive_to_atomic_lft_inj
attribute [rocq_alias lifetime_sig.lft_ctx_persistent] LifetimeSig.lft_ctx_persistent
attribute [rocq_alias lifetime_sig.lft_dead_persistent] LifetimeSig.lft_dead_persistent
attribute [rocq_alias lifetime_sig.lft_incl_persistent] LifetimeSig.lft_incl_persistent
attribute [rocq_alias lifetime_sig.idx_bor_persistent] LifetimeSig.idx_bor_persistent
attribute [rocq_alias lifetime_sig.lft_tok_timeless] LifetimeSig.lft_tok_timeless
attribute [rocq_alias lifetime_sig.lft_dead_timeless] LifetimeSig.lft_dead_timeless
attribute [rocq_alias lifetime_sig.idx_bor_own_timeless] LifetimeSig.idx_bor_own_timeless
attribute [rocq_alias lifetime_sig.bor_ne] LifetimeSig.bor_ne
attribute [rocq_alias lifetime_sig.bor_contractive] LifetimeSig.bor_contractive
attribute [rocq_alias lifetime_sig.bor_proper] LifetimeSig.bor_proper
attribute [rocq_alias lifetime_sig.idx_bor_ne] LifetimeSig.idx_bor_ne
attribute [rocq_alias lifetime_sig.idx_bor_contractive] LifetimeSig.idx_bor_contractive
attribute [rocq_alias lifetime_sig.idx_bor_proper] LifetimeSig.idx_bor_proper
attribute [rocq_alias lifetime_sig.lft_tok_sep] LifetimeSig.lft_tok_sep
attribute [rocq_alias lifetime_sig.lft_dead_or] LifetimeSig.lft_dead_or
attribute [rocq_alias lifetime_sig.lft_tok_dead] LifetimeSig.lft_tok_dead
attribute [rocq_alias lifetime_sig.lft_tok_static] LifetimeSig.lft_tok_static
attribute [rocq_alias lifetime_sig.lft_tok_valid] LifetimeSig.lft_tok_valid
attribute [rocq_alias lifetime_sig.lft_dead_static] LifetimeSig.lft_dead_static
attribute [rocq_alias lifetime_sig.lft_intersect_static_cancel_l] LifetimeSig.lft_intersect_static_cancel_l
attribute [rocq_alias lifetime_sig.lft_create_strong] LifetimeSig.lft_create_strong
attribute [rocq_alias lifetime_sig.lft_fresh] LifetimeSig.lft_fresh
attribute [rocq_alias lifetime_sig.lft_kill_atomics] LifetimeSig.lft_kill_atomics
attribute [rocq_alias lifetime_sig.bor_create] LifetimeSig.bor_create
attribute [rocq_alias lifetime_sig.bor_fake] LifetimeSig.bor_fake
attribute [rocq_alias lifetime_sig.bor_shorten] LifetimeSig.bor_shorten
attribute [rocq_alias lifetime_sig.bor_sep] LifetimeSig.bor_sep
attribute [rocq_alias lifetime_sig.bor_combine] LifetimeSig.bor_combine
attribute [rocq_alias lifetime_sig.bor_unfold_idx] LifetimeSig.bor_unfold_idx
attribute [rocq_alias lifetime_sig.idx_bor_shorten] LifetimeSig.idx_bor_shorten
attribute [rocq_alias lifetime_sig.idx_bor_iff] LifetimeSig.idx_bor_iff
attribute [rocq_alias lifetime_sig.idx_bor_unnest] LifetimeSig.idx_bor_unnest
attribute [rocq_alias lifetime_sig.idx_bor_acc] LifetimeSig.idx_bor_acc
attribute [rocq_alias lifetime_sig.idx_bor_atomic_acc] LifetimeSig.idx_bor_atomic_acc
attribute [rocq_alias lifetime_sig.bor_acc_strong] LifetimeSig.bor_acc_strong
attribute [rocq_alias lifetime_sig.bor_acc_atomic_strong] LifetimeSig.bor_acc_atomic_strong
attribute [rocq_alias lifetime_sig.lft_intersect_acc] LifetimeSig.lft_intersect_acc
attribute [rocq_alias lifetime_sig.lft_intersect_incl_l] LifetimeSig.lft_intersect_incl_l
attribute [rocq_alias lifetime_sig.lft_intersect_incl_r] LifetimeSig.lft_intersect_incl_r
attribute [rocq_alias lifetime_sig.lft_incl_refl] LifetimeSig.lft_incl_refl
attribute [rocq_alias lifetime_sig.lft_incl_trans] LifetimeSig.lft_incl_trans
attribute [rocq_alias lifetime_sig.lft_incl_glb] LifetimeSig.lft_incl_glb
attribute [rocq_alias lifetime_sig.lft_intersect_mono] LifetimeSig.lft_intersect_mono
attribute [rocq_alias lifetime_sig.lft_incl_acc] LifetimeSig.lft_incl_acc
attribute [rocq_alias lifetime_sig.lft_incl_dead] LifetimeSig.lft_incl_dead
attribute [rocq_alias lifetime_sig.lft_incl_intro] LifetimeSig.lft_incl_intro
attribute [rocq_alias lifetime_sig.lft_init] LifetimeSig.lft_init

#rocq_ignore lifetime_sig.idx_bor_params "Params typeclass is Coq-specific"
#rocq_ignore lifetime_sig.bor_params "Params typeclass is Coq-specific"
#rocq_ignore lifetime_sig.lft_tok_fractional "Coq IPM fractional instance"
#rocq_ignore lifetime_sig.lft_tok_as_fractional "Coq IPM fractional instance"
#rocq_ignore lifetime_sig.frame_lft_tok "Coq IPM frame instance"
#rocq_ignore lifetime_sig.idx_bor_own_fractional "Coq IPM fractional instance"
#rocq_ignore lifetime_sig.idx_bor_own_as_fractional "Coq IPM fractional instance"
#rocq_ignore lifetime_sig.frame_idx_bor_own "Coq IPM frame instance"

@[rocq_alias lifetime_sig.positive_to_lft]
def positive_to_lft (sig : LifetimeSig) (p : Pos) : sig.lft :=
  sig.atomic_lft_to_lft (sig.positive_to_atomic_lft p)

#rocq_ignore «lifetime_sig.lftΣ» "Superseded by LftGpreS typeclass"
#rocq_ignore «lifetime_sig.subG_lftGpreS» "Superseded by LftGpreS typeclass"

end LambdaRustLifetimeLogic
end
