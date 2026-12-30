/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.Residual
public import MathlibExt.GroupTheory.SimplyReducible.Evaluation
public import MathlibExt.GroupTheory.SimplyReducible.WeightedCount

/-!
# Tensor multiplicities after restriction

For a finite group with multiplicity-free products of simples, choose ambient
simples above two prescribed subgroup simples. Restrict the product of the
second ambient simple with the dual of the first.
The regular character identity then gives a degree bound, provided all
ambient simples above the target have sufficiently large degree.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

variable [Finite G]

private theorem simple_contr (V : FDRep ℂ G) [Simple V] : Simple (contr V) := by
  apply (FDRep.simple_iff_end_is_rank_one _).mpr
  refine Eq.trans (pair_congr ?_) (pair_self V)
  intro g
  simp only [contr, FDRep.char_dual, inv_inv, mul_comm]

private theorem tensor_mono {A Y : FDRep ℂ G} [Simple Y] (hy : 0 < pair A Y)
    (W Z : FDRep ℂ G) : pair (Y ⊗ W) Z ≤ pair (A ⊗ W) Z := by
  let _ := Fintype.ofFinite G
  let i : Irr G := Quotient.mk (BurnsidePaqb.Simple.isoSetoid G) ⟨Y, inferInstance⟩
  have hi : (rep i).character = Y.character := Irr.charFun_repBundle G i
  have hp : 0 < pair A (rep i) := hy.trans_eq (pair_congr (by intro g; rw [hi]))
  rw [← sum_pair_tensor A]
  refine le_trans ?_ (single_le_sum (f := fun j => pair A (rep j) * pair (rep j ⊗ W) Z)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  refine le_trans (le_of_eq (pair_congr ?_)) (Nat.le_mul_of_pos_left _ hp)
  intro g
  rw [FDRep.char_tensor, FDRep.char_tensor, hi]

private theorem tensor_bound {A B Y Z : FDRep ℂ G} [Simple Y] [Simple Z]
    (hy : 0 < pair A Y) (hz : 0 < pair B Z) (X : FDRep ℂ G) :
    pair (X ⊗ Y) Z ≤ pair (B ⊗ contr A) X := by
  calc
    _ = pair (Y ⊗ X) Z := pair_congr fun g => by
      simp only [FDRep.char_tensor, Pi.mul_apply, mul_comm]
    _ ≤ pair (A ⊗ X) Z := tensor_mono hy X Z
    _ = pair (Z ⊗ contr A) X := by
      rw [pair_comm]
      apply pair_congr
      intro g
      simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual, mul_assoc]
    _ ≤ _ := tensor_mono hz _ _

/-- Suppose the tensor products of two simple complex representations of a
finite group `G` have multiplicity at most one at every simple. For a subgroup
`H` let `X` be an `H`-representation such that every simple of `G` admitting
nonzero maps from `X` on restriction has degree at least `[G : H] k`. For any
simple `H`-representations `Y` and `Z`, the multiplicity of `Z` in `X ⊗ Y`
times `k` is at most the degree of `X`. -/
theorem restriction_bound
    (mf : ∀ V W U : FDRep ℂ G, Simple V → Simple W → Simple U → pair (V ⊗ W) U ≤ 1)
    {H : Subgroup G} (X Y Z : FDRep ℂ H) [Simple Y] [Simple Z] {k : ℕ}
    (hmin : ∀ i : Irr G, 0 < pair (pull H.subtype (rep i)) X → H.index * k ≤ deg (rep i)) :
    k * pair (X ⊗ Y) Z ≤ deg X := by
  let _ := Fintype.ofFinite G
  obtain ⟨i, hi⟩ := exists_above H Y
  obtain ⟨j, hj⟩ := exists_above H Z
  let P := rep j ⊗ contr (rep i)
  have ht : pair (X ⊗ Y) Z ≤ pair (pull H.subtype P) X := by
    refine (tensor_bound hi hj X).trans (le_of_eq (pair_congr ?_))
    intro g
    simp only [P, char_pull, FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual,
      FDRep.char_dual (pull H.subtype (rep i)), map_inv]
  apply Nat.le_of_mul_le_mul_left _ (Subgroup.index_pos (H := H))
  rw [← mul_assoc, ← regular_sum]
  refine (Nat.mul_le_mul_left _ ht).trans ?_
  rw [← sum_pull, mul_sum]
  apply sum_le_sum
  intro l _
  by_cases hl : 0 < pair (pull H.subtype (rep l)) X
  · rw [← mul_assoc]
    have hone : pair P (rep l) ≤ 1 :=
      mf _ _ _ (simpleRep _) (simple_contr _) (simpleRep _)
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left _ hone).trans (by rw [mul_one]; exact hmin l hl)
  · rw [Nat.eq_zero_of_not_pos hl, mul_zero, mul_zero, mul_zero]

section Transfer

variable {L D : Type} [Group L] [Group D] [Fintype D] [Fintype L]

private theorem active_end (s : D →* L) (V : FDRep ℂ L) [Simple V] [Simple (pull s V)]
    (t : Irr L) (ht : t ≠ Irr.triv L) (h : pair (contr V ⊗ V) (rep t) ≠ 0) :
    Active s (rep t) := by
  classical
  let E := contr V ⊗ V
  let a (i : Irr L) := pair E (rep i) * pair (pull s (rep i)) (rep (Irr.triv D))
  have htotal : ∑ i, a i = 1 := by
    unfold a
    rw [sum_pull]
    exact Eq.trans (pair_congr (fun g => by
      simp only [E, char_pull, FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual,
        FDRep.char_dual (pull s V), map_inv]))
      (end_triv (pull s V))
  have hone : a (Irr.triv L) = 1 := by
    have e : pair (pull s (rep (Irr.triv L))) (rep (Irr.triv D)) = 1 := by
      refine Eq.trans (pair_congr ?_) (pair_self (rep (Irr.triv D)))
      intro g
      simp only [char_pull, char_triv]
    unfold a E
    rw [end_triv, e, one_mul]
  rw [← sum_erase_add _ _ (mem_univ (Irr.triv L)), hone] at htotal
  by_contra hn
  have hp : 0 < a t := by
    unfold a
    rw [trivial_count s (rep t) hn]
    exact Nat.mul_pos (Nat.pos_of_ne_zero h) (deg_pos _)
  have hle : a t ≤ ∑ i ∈ univ.erase (Irr.triv L), a i :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ht, mem_univ _⟩)
  omega

omit [Fintype L] in
private theorem tensor_pull [Finite L] {f : L →* H} (hf : Function.Surjective f)
    {T : FDRep ℂ L} {X : FDRep ℂ H} (ht : T.character = (pull f X).character)
    (Y Z : FDRep ℂ H) :
    pair (T ⊗ pull f Y) (pull f Z) = pair (X ⊗ Y) Z := by
  rw [← pair_pull hf (X ⊗ Y) Z]
  apply pair_congr
  intro g
  simp only [FDRep.char_tensor, ht, char_pull, Pi.mul_apply]

omit [Fintype L] in
private theorem cover_bound [Finite L] [Finite H] {f : L →* H} (hf : Function.Surjective f)
    (s : D →* L) {V W : FDRep ℂ L} [Simple V] [Simple (pull s V)]
    {z : f.ker → ℂ} (hv : ScalarOn f.ker z V) (hw : ScalarOn f.ker z (contr W))
    (hz : ∀ x, z x⁻¹ * z x = 1) (hd : 1 < deg V) (he : 0 < deg W)
    (X : FDRep ℂ H) (hx : (V ⊗ W).character = (pull f X).character)
    (xy : ∀ Y Z : FDRep ℂ H, Simple Y → Simple Z → pair (X ⊗ Y) Z ≤ 1)
    (hc : ∀ T Y Z : FDRep ℂ H, Simple T → Simple Y → Simple Z →
      Active (f.comp s) T → deg W * deg V * pair (T ⊗ Y) Z ≤ deg T) : False := by
  let _ := Fintype.ofFinite L
  apply weightedCount hv hw hz hd he
  · intro i j
    obtain ⟨Y, hy, ey⟩ := descend hf i.property
    obtain ⟨Z, hz', ez⟩ := descend hf j.property
    rw [← ey, ← ez, tensor_pull hf hx]
    exact xy Y Z hy hz'
  intro i j t ht hn
  have hact := active_end s V t ht hn
  have hs : ScalarOn f.ker 1 (contr V ⊗ V) := by
    have h : (fun x : f.ker => z x⁻¹) * z = 1 := funext hz
    rw [← h]
    exact hv.dual.tensor hv
  obtain ⟨T, hT, et⟩ := descend hf (hs.of_pair hn)
  obtain ⟨Y, hy, ey⟩ := descend hf i.property
  obtain ⟨Z, hz', ez⟩ := descend hf j.property
  rw [← et] at hact
  rw [← et, ← ey, ← ez, tensor_pull hf (X := T) rfl]
  exact hc T Y Z hT hy hz' hact

end Transfer

variable {N : Subgroup G} [N.Normal] [Group.IsPerfect N] [Fintype N]

private theorem no_piece (U : FDRep ℂ N) [Simple U] (hd : 1 < deg U)
    (X : FDRep ℂ (inertia U)) [Simple X] (hu : 0 < pair (pull (inside U) X) U)
    (ha : Active (inside U) X)
    (hc : ∀ T Y Z : FDRep ℂ (inertia U), Simple T → Simple Y → Simple Z →
      Active (inside U) T → deg X * pair (T ⊗ Y) Z ≤ deg T) : False := by
  have hxy (Y Z : FDRep ℂ (inertia U)) (hy : Simple Y) (hz : Simple Z) :
      pair (X ⊗ Y) Z ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (deg_pos X)
    rw [mul_one]
    exact hc X Y Z inferInstance hy hz ha
  let V := FDRep.of (action U)
  let W := multiplicitySpace U X
  have : Simple V := simple_action U
  have : Simple (pull (embed U) V) := ‹Simple U›
  have he : 0 < deg W := by rw [show deg W = _ from deg_multiplicitySpace U X]; exact hu
  have hdeg : deg W * deg V = deg X := by
    rw [show deg W = _ from deg_multiplicitySpace U X, inertia_deg U X hu]
  apply cover_bound (V := V) (W := W) (proj_surjective U) (embed U) (action_on_kernel U)
    (dual_scalar U X) (scalar_inv U) hd he X (evaluation_char U X hu) hxy
  intro T Y Z hT hY hZ hact
  rw [hdeg]
  exact hc T Y Z hT hY hZ hact

omit [Fintype N] in
/-- Let `N` be a perfect normal subgroup of a finite group. If every tensor product of
two simple complex representations of the group has multiplicity at most one at every
simple, then `N` is trivial. -/
theorem no_perfect_normal
    (mf : ∀ V W U : FDRep ℂ G, Simple V → Simple W → Simple U → pair (V ⊗ W) U ≤ 1) :
    N = ⊥ := by
  classical
  let _ := Fintype.ofFinite N
  by_contra hn
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨i, ⟨a, ha, hi⟩, hmin⟩ := exists_min_active (N := N)
  obtain ⟨X, hs, hu, hx⟩ := exists_piece (rep a) i hi
  apply no_piece (rep a) (type_deg a ha) X hu ⟨a, ha, hu⟩
  intro T Y Z hT hY hZ ht
  apply restriction_bound mf T Y Z
  intro j hj
  rw [← hx]
  exact hmin j (active_of_restriction (le_inertia (rep a)) ht hj)

end SimplyReducible
