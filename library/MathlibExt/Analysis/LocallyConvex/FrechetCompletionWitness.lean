/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LocallyConvex.FrechetBanachProduct
public import MathlibExt.Analysis.Normed.Lp.Compactness
import Mathlib.Analysis.PSeries

/-!
# Why the local factors in the Fréchet representation need completion

On real `ℓ¹`, the supremum norm separates points but does not make the space complete.
Including the usual norm among the remaining seminorms recovers the Banach topology.
We index both the seminorms and the harmonic sequence starting at zero.
-/

@[expose] public section

noncomputable section

open Filter Topology MathlibExt.Analysis.Normed.Lp.Compactness

namespace FrechetBanachProduct

/-- The space of absolutely summable real sequences, with its usual `ℓ¹` norm. -/
abbrev L := lp (fun _ : ℕ => ℝ) 1

/-- The harmonic sequence with zero-based indexing: `a n = 1 / (n + 1)` for every `n : ℕ`. -/
def a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The first `m` harmonic terms followed by zeros, using `lpLift` to give an element of `ℓ¹`. -/
def cut (m : ℕ) : L := lpLift 1 m a

/-- The absolute value of coordinate `i` on real `ℓ¹`, as a seminorm. -/
def q (i : ℕ) : Seminorm ℝ L :=
  (normSeminorm ℝ ℝ).comp (lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ => ℝ) 1 i)

/-- On real `ℓ¹`, use the supremum of the coordinate seminorms at index `0` and the usual
`ℓ¹` norm at every positive index. -/
def family (n : ℕ) : Seminorm ℝ L := if n = 0 then ⨆ i, q i else normSeminorm ℝ L

/-- The coordinate bound `lp.norm_apply_le_norm` expressed as an inequality of seminorms. -/
private lemma q_le_norm (i : ℕ) : q i ≤ normSeminorm ℝ L :=
  Seminorm.le_def.mpr fun x => lp.norm_apply_le_norm one_ne_zero x i

private lemma family_zero_le_iff (x : L) (r : ℝ) : family 0 x ≤ r ↔ ∀ i, |x i| ≤ r := by
  have hb : BddAbove (Set.range q) := by
    refine ⟨normSeminorm ℝ L, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact q_le_norm i
  change (⨆ i, q i) x ≤ r ↔ _
  rw [Seminorm.iSup_apply hb, ciSup_le_iff (Seminorm.bddAbove_range_iff.mp hb x)]
  exact forall_congr' fun i => by
    change ‖x i‖ ≤ r ↔ _
    rw [Real.norm_eq_abs]

private lemma withSeminorms_family : WithSeminorms family := by
  refine (norm_withSeminorms ℝ L).congr ?_ ?_
  · intro i
    refine ⟨{default}, 1, ?_⟩
    rw [Seminorm.comp_id, Finset.sup_singleton, one_smul]
    by_cases hi : i = 0
    · subst i
      exact ciSup_le q_le_norm
    · simp [family, hi]
  · intro i
    refine ⟨{1}, 1, ?_⟩
    rw [Seminorm.comp_id, Finset.sup_singleton, one_smul]
    exact le_rfl

private lemma cut_cauchy (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, family 0 (cut m - cut k) ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (gt_mem_nhds hε))
  refine ⟨N, fun m hm k hk => (family_zero_le_iff _ _).mpr fun i => ?_⟩
  change |cut m i - cut k i| ≤ ε
  rw [cut, cut, lpLift_apply, lpLift_apply]
  by_cases hi : i < N
  · simp [hi.trans_le hm, hi.trans_le hk, hε.le]
  have ha : |a i| ≤ ε := by
    rw [abs_of_nonneg (show 0 ≤ a i by unfold a; positivity)]
    exact (hN i (not_lt.mp hi)).le
  split_ifs <;> simp [ha, hε.le]

private lemma cut_no_limit :
    ¬∃ x : L, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, family 0 (cut m - x) ≤ ε := by
  rintro ⟨x, hx⟩
  -- Every fixed coordinate is eventually constant along the truncations.
  have h (i : ℕ) : x i = a i := by
    by_contra hne
    have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨N, hN⟩ := hx _ (half_pos hp)
    have hi := (family_zero_le_iff _ _).mp (hN (N + i + 1) (by omega)) i
    change |cut (N + i + 1) i - x i| ≤ _ at hi
    rw [cut, lpLift_apply, ite_eq_left (by omega : i < N + i + 1)] at hi
    exact (half_lt_self hp).not_ge hi
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  exact (lp.memℓp x).summable_of_one.congr fun i => by simp [h, a]

private lemma coordinate_not_surjective : ¬Function.Surjective (coordinate (family 0)) := by
  intro h
  have hc : CauchySeq fun m => coordinate (family 0) (cut m) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := cut_cauchy _ (half_pos hε)
    refine ⟨N, fun m hm k hk => ?_⟩
    exact (dist_coordinate _ _ _).trans_lt ((hN m hm k hk).trans_lt (half_lt_self hε))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨x, rfl⟩ := h z
  apply cut_no_limit
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hz ε hε)
  exact ⟨N, fun m hm => (dist_coordinate _ _ _).symm.trans_le (hN m hm).le⟩

/-- **A separating seminorm with an incomplete normed quotient.** In the construction of
`frechet_iff_closed_subspace_banach_product`, a single seminorm can require completion even
when the full family induces a Banach space topology.

On real `ℓ¹`, the family consisting of the supremum norm at index zero and the usual norm at
every later index induces the usual topology. The first seminorm has zero kernel and makes
its carrier a normed space: its value is at most `r` exactly when every coordinate has absolute
value at most `r`. The finite harmonic truncations are Cauchy in this norm but have no limit
in `ℓ¹` for it. The corresponding map to the completed factor has dense but not full range. -/
theorem completionWitness :
    WithSeminorms family ∧ (∀ x : L, family 0 x = 0 → x = 0) ∧
    NormedSpace.Core ℝ (SeminormCarrier (family 0)) ∧
    (∀ x : L, ∀ r : ℝ, family 0 x ≤ r ↔ ∀ i, |x i| ≤ r) ∧
    (∀ i : ℕ, i ≠ 0 → family i = normSeminorm ℝ L) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, family 0 (cut m - cut k) ≤ ε) ∧
    (¬∃ x : L, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, family 0 (cut m - x) ≤ ε) ∧
    DenseRange (coordinate (family 0)) ∧ ¬Function.Surjective (coordinate (family 0)) := by
  have hker (x : L) (hx : family 0 x = 0) : x = 0 := by
    apply Subtype.ext
    funext i
    exact abs_nonpos_iff.mp ((family_zero_le_iff x 0).mp hx.le i)
  exact ⟨withSeminorms_family, hker,
    ⟨⟨norm_nonneg, norm_smul, norm_add_le⟩, fun x => ⟨hker x, fun h => h ▸ norm_zero⟩⟩,
    family_zero_le_iff, fun i hi => ite_eq_right hi, cut_cauchy, cut_no_limit,
    denseRange_coordinate _, coordinate_not_surjective⟩

end FrechetBanachProduct
