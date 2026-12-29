/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Connectors
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# Rank preservation gives uniform norm estimates

If multiplying on the left preserves the rank of a matrix, a linear
map recovers the original matrix from the product. The operator norm
of that map bounds the loss of norm on the image of the right factor.
Finitely many such bounds and convergence of the four rescaled matrices
give one index at which the cone criterion applies.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {G K : Type*} [Group G] [NormedField K] {n : ℕ}

/-- Over a normed field, if the product of two square matrices has the
rank of the right factor, then on the image of that factor the input
norm is bounded by a constant times the norm after applying the left factor. -/
public theorem norm_of_rank (A B : Mat n K) (h : (A * B).rank = B.rank) :
    ∃ C : ℝ, ∀ x, ‖B *ᵥ x‖ ≤ C * ‖A *ᵥ B *ᵥ x‖ := by
  have hk : B.toLin'.ker = (A * B).toLin'.ker := by
    rw [toLin'_mul]
    apply Submodule.eq_of_le_of_finrank_eq (LinearMap.ker_le_ker_comp _ _)
    have h₁ := B.toLin'.finrank_range_add_finrank_ker
    have h₂ := (A.toLin'.comp B.toLin').finrank_range_add_finrank_ker
    change Module.finrank K (A * B).toLin'.range = Module.finrank K B.toLin'.range at h
    rw [toLin'_mul] at h
    omega
  have hi : (A.toLin'.domRestrict B.toLin'.range).ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨_, x, rfl⟩ hx
    have he : x ∈ B.toLin'.ker := by
      rw [hk, toLin'_mul]
      exact hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (LinearMap.mem_ker.mp he)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _ hi
  let C := LinearMap.toMatrix' (B.toLin'.range.subtype.comp f)
  refine ⟨‖C‖, fun x ↦ ?_⟩
  have he : C *ᵥ A *ᵥ B *ᵥ x = B *ᵥ x := by
    unfold C
    rw [← toLin'_apply, toLin'_toMatrix']
    exact congrArg Subtype.val (DFunLike.congr_fun hf (B.toLin'.rangeRestrict x))
  simpa only [he] using linfty_opNorm_mulVec C (A *ᵥ B *ᵥ x)

private theorem uniform_lower (L : Letter → Mat n K)
    (hr : ∀ i j, j ≠ opposite i → (L j * L i).rank = (L i).rank) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ i j, j ≠ opposite i → ∀ x, 2 * c * ‖L i *ᵥ x‖ ≤ ‖L j *ᵥ L i *ᵥ x‖ := by
  let I := {p : Letter × Letter // p.2 ≠ opposite p.1}
  choose C hC using fun p : I ↦ norm_of_rank _ _ (hr _ _ p.property)
  obtain ⟨M, hM⟩ := Finite.exists_le C
  let m := max M 1
  have hm : 1 ≤ m := le_max_right _ _
  have hm' : 0 < m := zero_lt_one.trans_le hm
  refine ⟨1 / (2 * m), by positivity, by rw [div_le_iff₀ (by positivity)]; linarith, ?_⟩
  intro i j hij x
  let p : I := ⟨(i, j), hij⟩
  have h₁ : ‖L i *ᵥ x‖ ≤ m * ‖L j *ᵥ L i *ᵥ x‖ := (hC p x).trans
    (mul_le_mul_of_nonneg_right ((hM p).trans (le_max_left _ _)) (norm_nonneg _))
  rw [show 2 * (1 / (2 * m)) = m⁻¹ by field_simp, inv_mul_le_iff₀ hm']
  exact h₁

variable {ρ : G →* Mat n K}

/-- Four nonzero signed limits with zero opposite products and rank
preservation on all other products yield a free pair in the group. -/
public theorem SignedLimits.free_pair {L : Letter → Mat n K} (h : SignedLimits ρ L)
    (hn : ∀ i, L i ≠ 0) (hz : ∀ i, L (opposite i) * L i = 0)
    (hr : ∀ i j, j ≠ opposite i → (L j * L i).rank = (L i).rank) :
    ∃ g : Fin 2 → G, Function.Injective (FreeGroup.lift g) := by
  obtain ⟨c, hc, hc', ht⟩ := uniform_lower L hr
  obtain ⟨m, hm⟩ := Finite.exists_le fun i ↦ ‖L i‖
  let M := max m 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM' : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨g, hg⟩ := h
  choose a ha hlim using hg
  have he : ∀ᶠ k in atTop, ∀ i, 4 * M * ‖a i k • ρ (signed (g k) i) - L i‖ < c ^ 2 := by
    rw [eventually_all]
    intro i
    have e := (tendsto_iff_norm_sub_tendsto_zero.mp (hlim i)).const_mul (4 * M)
    exact e.eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  obtain ⟨k, hk⟩ := he.exists
  let τ : G →* Module.End K (Fin n → K) :=
    { toFun := fun x ↦ (ρ x).toLin'
      map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
      map_mul' := fun x y ↦ by rw [map_mul, Matrix.toLin'_mul]; rfl }
  refine ⟨g k, free_of_cones (g k) τ (fun i ↦ (L i).toLin') hc hc' hM ?_ ?_ ?_ ht ?_⟩
  · exact fun i ↦ mt (map_eq_zero_iff _ Matrix.toLin'.injective).mp (hn i)
  · exact fun i x ↦ (linfty_opNorm_mulVec (L i) x).trans
      (mul_le_mul_of_nonneg_right ((hm i).trans (le_max_left _ _)) (norm_nonneg _))
  · intro i x
    rw [← toLin'_mul_apply, hz, map_zero]; rfl
  · intro i
    refine ⟨a i k, ha i k, fun x ↦ ?_⟩
    change 4 * M * ‖a i k • (ρ (signed (g k) i) *ᵥ x) - L i *ᵥ x‖ ≤ _
    rw [← smul_mulVec, ← sub_mulVec]
    exact (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec _ _) (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hk i).le (norm_nonneg _))

/-- A matrix representation over a normed field with simultaneous
avoidance and mutually annihilating nonzero joint limits gives a free
pair, by `Separates.signed_limits` and `SignedLimits.free_pair`. -/
public theorem Separates.free_pair (h : Separates ρ) (hp : ∃ A B, AnnihilatingPair ρ A B) :
    ∃ g : Fin 2 → G, Function.Injective (FreeGroup.lift g) := by
  obtain ⟨_, hs, hn, hz, hr⟩ := h.signed_limits hp
  exact hs.free_pair hn hz hr

end MathlibExt.GroupTheory.LinearGroupFreePair
