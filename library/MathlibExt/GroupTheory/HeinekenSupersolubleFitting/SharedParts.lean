/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.OwnMoved

/-!
# Partition the genuine copies by the action of the opposite Sylow slice
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Orbit
open Subgroup hiding commutator
open scoped Pointwise
variable {G : Type*} [Group G] {S Q : Subgroup G}

/-- The join of the copies on which `K` has nontrivial action commutators. -/
abbrev pos (d : Family S Q) (K : Subgroup G) := ⨆ i : {i // ⁅d.W i, K⁆ ≠ ⊥}, d.W i.val
/-- The join of the copies centralized by `K`. -/
abbrev neg (d : Family S Q) (K : Subgroup G) := ⨆ i : {i // ⁅d.W i, K⁆ = ⊥}, d.W i.val

/-- A uniform commutator bound by a normal subgroup extends from a family to its join. -/
theorem sup_bound {ι : Type*} (W : ι → Subgroup G) {K Z : Subgroup G} [Z.Normal] (hw :
    ∀ i, ⁅W i, K⁆ ≤ Z) :
    ⁅⨆ i, W i, K⁆ ≤ Z := by
  let f := QuotientGroup.mk' Z
  have iff (L : Subgroup G) : ⁅L, K⁆ ≤ Z ↔ L.map f ≤ centralizer (K.map f : Set (G ⧸ Z)) := by
    rw [← commutator_eq_bot_iff_le_centralizer, ← Subgroup.map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  apply (iff _).mpr; rw [Subgroup.map_iSup]; exact iSup_le (fun i => (iff _).mp (hw i))

/-- An operator subgroup normalizing each member of a family normalizes their join. -/
theorem sup_normalizes {ι : Type*} (W : ι → Subgroup G) {K : Subgroup G} (hn :
    ∀ i, K ≤ normalizer (W i)) :
    K ≤ normalizer (⨆ i, W i : Subgroup G) := by
  intro g hg; apply conjAct_pointwise_smul_iff.mp
  change (⨆ i, W i).map (MulAut.conj g).toMonoidHom = _
  rw [Subgroup.map_iSup]; exact iSup_congr (fun i => conjAct_pointwise_smul_eq_self (hn i hg))

private theorem pos_le (d : Family S Q) (K : Subgroup G) : pos d K ≤ S :=
    iSup_le fun i => copy_le d i.val
private theorem neg_le (d : Family S Q) (K : Subgroup G) : neg d K ≤ S :=
    iSup_le fun i => copy_le d i.val

private theorem pos_perfect (d : Family S Q) (K H : Subgroup G) (hH : H ≤ Q)
    (h : ∀ i, ⁅d.W i, K⁆ ≠ ⊥ → ⁅d.W i, H⁆ = d.W i) : ⁅pos d K, H⁆ = pos d K := by
  let w (i : {i // ⁅d.W i, K⁆ ≠ ⊥}) := d.W i.val
  have hn : H ≤ normalizer (pos d K : Set G) := sup_normalizes w (fun i => hH.trans (d.norm i.val))
  refine (le_normalizer_iff_commutator_le_left.mp hn).antisymm ?_
  exact iSup_le (fun i => (h i.val i.property).ge.trans (commutator_mono (le_iSup w i) le_rfl))

private theorem partition (d : Family S Q) (K : Subgroup G) :
    (innerCenter S ⊔ neg d K) ⊔ pos d K = S := by
  refine (sup_le (sup_le inf_le_left (neg_le d K))
    (pos_le d K)).antisymm (d.span.ge.trans (sup_le (le_sup_left.trans le_sup_left) ?_))
  apply iSup_le; intro i; by_cases h : ⁅d.W i, K⁆=⊥
  · exact (le_iSup (fun j : {j // ⁅d.W j, K⁆=⊥} => d.W j.val) ⟨i,
      h⟩).trans (le_sup_right.trans le_sup_left)
  · exact (le_iSup (fun j : {j // ⁅d.W j, K⁆≠⊥} => d.W j.val) ⟨i, h⟩).trans le_sup_right

/-- The generating, centralization, and action-commutator properties of the fixed and moved parts
of a factor in a normal product. -/
structure Side (A B K L : Subgroup G) (T M : Subgroup G) : Prop where
  /-- The two parts generate the derived group of `A`. -/
  cover : der A = T ⊔ M
  /-- The fixed part commutes with the opposite derived group modulo the center of its own side.
  -/
  plus : ⁅T, der B⁆ ≤ innerCenter (der A)
  /-- The opposite Sylow slice centralizes the fixed part modulo the derived center. -/
  fixed : ⁅T, L⁆ ≤ innerCenter (der A)
  /-- The moved part lies inside the other derived group. -/
  shared : M ≤ der B
  /-- The first operator subgroup generates the moved part by commutators. -/
  own : ⁅M, K⁆ = M
  /-- The second operator subgroup also generates the moved part by commutators. -/
  other : ⁅M, L⁆ = M

/-- Partitioning a Sylow-stable family by the opposite slice gives the fixed and moved parts,
provided the inactive copies satisfy the mixed commutator bound. -/
theorem split_side [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (Q : Sylow 5 G) (d : Family (der A) Q.toSubgroup)
    (hmix : ∀ i, ⁅d.W i, Q.toSubgroup ⊓ B⁆ = ⊥ → ⁅d.W i, der B⁆ ≤ innerCenter (der A)) :
    let K := Q.toSubgroup ⊓ A; let L := Q.toSubgroup ⊓ B
    Side A B K L (innerCenter (der A) ⊔ neg d L) (pos d L) := by
  let K := Q.toSubgroup ⊓ A; let L := Q.toSubgroup ⊓ B; let Z := innerCenter (der A)
  have zn : Z.Normal := by unfold Z innerCenter; infer_instance
  have hK : IsPGroup 5 K := Q.isPGroup.to_inf_left
  have hL : IsPGroup 5 L := Q.isPGroup.to_inf_left
  have act (i) (h : ⁅d.W i, L⁆ ≠ ⊥) :=
    (copy_dichotomy _ _ (d.iso i) hL (inf_le_left.trans (d.norm i))).resolve_left h
  have negB : ⁅neg d L, der B⁆ ≤ Z := sup_bound _ fun i => hmix i.val i.property
  have negL : ⁅neg d L, L⁆ ≤ Z := sup_bound _ fun i => i.property.trans_le bot_le
  have extend (X : Subgroup G) (hc : ⁅neg d L, X⁆ ≤ Z) : ⁅Z ⊔ neg d L, X⁆ ≤ Z := by
    rw [commutator_comm]; exact join_mod_normal (commutator_le_right _ _)
      ((commutator_comm _ _).trans_le hc)
  refine ⟨(partition d L).symm, extend _ negB, extend _ negL, iSup_le (fun i => LE.le.trans (b :=
    der A ⊓ B) ?_ (der_inter_other ha hb)),
    pos_perfect d L K inf_le_left (fun i _ => own_moved d K hK inf_le_left
      (slice_moved A ha Q).1 i), pos_perfect d L L inf_le_left act⟩
  intro x hx; exact ⟨copy_le d i.val hx, ((act i.val i.property).ge.trans
    ((commutator_mono le_rfl inf_le_right).trans (commutator_le_right _ B))) hx⟩

end HeinekenWitness.Copies
