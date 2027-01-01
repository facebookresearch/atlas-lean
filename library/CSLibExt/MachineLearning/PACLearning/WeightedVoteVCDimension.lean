/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.GrowthFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.MachineLearning.PACLearning.NetworkGrowth
import CSLibExt.MachineLearning.PACLearning.VectorGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # VC dimension of weighted votes

The class of weighted votes over a binary base class, its trace-growth
comparison against homogeneous linear thresholds, and the explicit finite
VC dimension bound.

A vote classifier is determined by exactly `T` base hypotheses (possibly
repeated) together with arbitrary real weights, fixed for the entire
classifier. Labels are encoded as `true = +1` and `false = -1` before
summing; the classifier predicts `true` exactly when the weighted sum is
strictly positive, and `false` otherwise. In particular score zero predicts
`false`. This tie convention is a representation choice made here.

There is no intercept term, no majority-only restriction, and no
independence or measure assumption. The domain is arbitrary and the base
class is a native binary `ConceptClass`, not necessarily finite.

The growth comparison bounds the number of vote patterns on `m` sample
points by the base growth at `m` to the power `T` times the growth of
homogeneous linear thresholds in `T` real coordinates at `m`. Repeated
feature vectors on a sample are allowed; the comparison does not assume
the map to `T`-dimensional feature space is injective. The homogeneous
threshold class below has no bias term and is distinct from affine
halfspaces (whose VC dimension is `T + 1`).

With `d` the finite VC dimension of the base class and `3 ≤ d`, `3 ≤ T`,
the vote class has finite VC dimension and its VC dimension (cast to `ℝ`)
is at most `T * (d + 1) * (3 * log (T * (d + 1)) + 2)` with the natural
logarithm. Finiteness is part of the conclusion: the `Nat.sSup`-based
`vcDim` numeral alone is vacuous for unbounded classes.

## Main definitions

- `weightedVoteClass`: votes over a base class with `T` voters.
- `homogeneousHalfspaceClass`: homogeneous linear thresholds in `T`
  coordinates, used only for the growth comparison.

## Main statements

- `growthFunction_weightedVote_le`: trace-growth comparison.
- `vcDim_weightedVote_le`: finite VC dimension and explicit bound.

## References

* Shai Shalev-Shwartz and Shai Ben-David, *Understanding Machine Learning:
  From Theory to Algorithms*, Cambridge University Press, 2014, equation
  (10.4) (printed p. 137) and Lemma 10.3 (printed p. 139). The vote
  definition and the VC dimension bound are attributed to this source; the
  growth inequality formalizes its counting step.

Padding a feature set to `m` points needs only `0 < T` (the constant maps
`ℕ → (Fin T → ℝ)` supply arbitrarily many distinct feature vectors); the
theorems state `3 ≤ T`, the source regime for these statements.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The class of weighted votes over base class `B` with exactly `T` voters.

A classifier is given by weights `w : Fin T → ℝ` (arbitrary reals, including
negative and zero) and hypotheses `h : Fin T → α → Bool` with each `h t ∈ B`
(possibly repeated), both fixed for the entire classifier. On input `x` the
score is `∑ t, w t * v t` where `v t = +1` if `h t x = true` and `-1`
otherwise; the classifier outputs `true` iff `0 < score`, hence `false` on
ties. No intercept term. -/
noncomputable def weightedVoteClass {α : Type*} (B : ConceptClass α Bool) (T : ℕ) :
    ConceptClass α Bool :=
  {c | ∃ (w : Fin T → ℝ) (h : Fin T → α → Bool), (∀ t, h t ∈ B) ∧
    c = fun x => decide (0 < ∑ t, w t * (if h t x then (1 : ℝ) else (-1)))}

/-- Homogeneous linear thresholds in `T` real coordinates, without bias.

Each concept is `z ↦ decide (0 < ∑ t, w t * z t)` for some fixed weight vector
`w`. This is the threshold family used by the growth comparison; it is not
the affine halfspace class. -/
noncomputable def homogeneousHalfspaceClass (T : ℕ) :
    ConceptClass (Fin T → ℝ) Bool :=
  {c | ∃ w : Fin T → ℝ, c = fun z => decide (0 < ∑ t, w t * z t)}

/-- Vector-valued form of the growth comparison: for `3 ≤ T`, the growth of the votes at `m` is at
most the `T`-th power of the base growth at `m` times the growth of homogeneous thresholds at `m`.
A vote is the `T`-tuple of its base hypotheses followed by a homogeneous threshold on the `±1`
embedding of the Boolean cube, so the growth bounds for compositions, products and injective
precompositions apply. The base class may be infinite. -/
private theorem growthFunctionVec_weightedVote_le {α : Type*} (B : ConceptClass α Bool)
    (T m : ℕ) (hT : 3 ≤ T) :
    growthFunctionVec (weightedVoteClass B T) m ≤
      (growthFunctionVec B m) ^ T * growthFunctionVec (homogeneousHalfspaceClass T) m := by
  let f : (Fin T → Bool) → (Fin T → ℝ) := fun y t => if y t then 1 else -1
  have hf : Function.Injective f := fun y y' h => funext fun t => by
    have ht := congrFun h t
    cases hy : y t <;> cases hy' : y' t <;> norm_num [f, hy, hy'] at ht <;> rfl
  have hcomp : weightedVoteClass B T =
      compClass (piClass fun _ : Fin T => B) (precompClass f (homogeneousHalfspaceClass T)) := by
    ext c
    constructor
    · rintro ⟨w, h, hB, rfl⟩
      exact ⟨fun x t => h t x, hB, _, ⟨_, ⟨w, rfl⟩, rfl⟩, fun _ => rfl⟩
    · rintro ⟨h, hB, _, ⟨_, ⟨w, rfl⟩, rfl⟩, hc⟩
      exact ⟨w, fun t x => h x t, hB, funext hc⟩
  have hT0 : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have h1 := growthFunctionVec_comp_le_card (piClass fun _ : Fin T => B)
    (precompClass f (homogeneousHalfspaceClass T)) m
  have h2 := growthFunctionVec_pi_le (fun _ : Fin T => B) m
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  rw [hcomp, mul_comm]
  exact h1.trans (Nat.mul_le_mul ((growthFunctionVec_precomp_le hf _ _).trans
    (growthFunctionVec_mono (min_le_left _ _) (Infinite.exists_subset_card_eq _ m))) h2)

/-- No `(T + 1)`-set is shattered by homogeneous thresholds: `T + 1`
vectors in `T` coordinates are linearly dependent, and labeling by the
sign of a dependence (normalized to have a positive coefficient)
contradicts any realizing normal. -/
private theorem homogeneousHalfspace_not_shatter_succ (T : ℕ) (s : Finset (Fin T → ℝ))
    (hs : s.card = T + 1) : ¬ SetShatters (homogeneousHalfspaceClass T) ↑s := by
  intro hshat
  have hdep : ¬ LinearIndependent ℝ (fun x : s => (x.val : Fin T → ℝ)) := fun hind => by
    have hle := hind.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe, hs, Fintype.card_fin] at hle
    omega
  obtain ⟨c, hsum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨d, hd, x₁, hx₁⟩ : ∃ d : s → ℝ, ∑ i, d i • (i.val : Fin T → ℝ) = 0 ∧ ∃ x₁, 0 < d x₁ := by
    rcases hx₀.lt_or_gt with h | h
    · exact ⟨-c, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hsum, neg_zero],
        x₀, by simpa using h⟩
    · exact ⟨c, hsum, x₀, h⟩
  obtain ⟨_, ⟨w, rfl⟩, hW⟩ := hshat (Subtype.val '' {x : s | 0 < d x}) (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2)
  have key (x : s) : 0 < ∑ t, w t * x.val t ↔ 0 < d x := by
    simpa using Set.ext_iff.1 hW x.val
  refine (Finset.sum_pos' (fun x _ => ?_)
    ⟨x₁, Finset.mem_univ _, mul_pos hx₁ ((key x₁).2 hx₁)⟩ :
      0 < ∑ x : s, d x * ∑ t, w t * x.val t).ne' ?_
  · by_cases hx : 0 < d x
    · exact (mul_pos hx ((key x).2 hx)).le
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hx) (not_lt.1 fun h => hx ((key x).1 h))
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have ht := congrFun hd t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    rw [← mul_zero (w t), ← ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- Every set shattered by homogeneous thresholds has at most `T` points. -/
private theorem card_le_of_shatters_homogeneous (T : ℕ) (W : Finset (Fin T → ℝ))
    (hW : SetShatters (homogeneousHalfspaceClass T) ↑W) : W.card ≤ T := by
  by_contra hcon
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (show T + 1 ≤ W.card by omega)
  exact homogeneousHalfspace_not_shatter_succ T t htcard
    (hW.subset (Finset.coe_subset.mpr htsub))

/-- Homogeneous thresholds have VC dimension at most `T`. -/
private theorem vcDim_homogeneousHalfspace_le (T : ℕ) :
    vcDim (homogeneousHalfspaceClass T) ≤ T := by
  unfold vcDim
  apply csSup_le'
  rintro n ⟨W, hWcard, hWshat⟩
  rw [← hWcard]
  exact card_le_of_shatters_homogeneous T W hWshat

/-- Homogeneous thresholds have finite VC dimension. -/
private theorem hasFiniteVCDim_homogeneousHalfspace (T : ℕ) :
    HasFiniteVCDim (homogeneousHalfspaceClass T) :=
  hasFiniteVCDim_iff.mpr ⟨T, card_le_of_shatters_homogeneous T⟩

/-- Sauer closed form for homogeneous thresholds, widened to radius `T`. -/
private theorem growthFunction_homogeneous_le_exp (T m : ℕ) (hT1 : 1 ≤ T) (hTm : T ≤ m) :
    (growthFunction (homogeneousHalfspaceClass T) m : ℝ) ≤
      (Real.exp 1 * (m : ℝ) / (T : ℝ)) ^ T := by
  refine le_trans ?_ (Real.sum_choose_le_exp_mul_div_pow hT1 hTm)
  rw [Nat.range_succ_eq_Iic]
  exact_mod_cast (growthFunction_le_sum _ m (hasFiniteVCDim_homogeneousHalfspace T)).trans
    (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 (vcDim_homogeneousHalfspace_le T)))

/-- For `d, T ≥ 3`, the Sauer product is at most `m ^ (T * (d + 1))`: each base is at
most `m`, since `e < 3`. -/
private theorem exp_cancel (m d T : ℕ) (hd3 : 3 ≤ d) (hT3 : 3 ≤ T) :
    ((Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d) ^ T * (Real.exp 1 * (m : ℝ) / (T : ℝ)) ^ T ≤
      (m : ℝ) ^ (T * (d + 1)) := by
  have h (k : ℕ) (hk : 3 ≤ k) : Real.exp 1 * (m : ℝ) / k ≤ m := by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_one_lt_three.le.trans hk') m.cast_nonneg
  calc _ ≤ ((m : ℝ) ^ d) ^ T * (m : ℝ) ^ T := by
        gcongr
        exacts [h d hd3, h T hT3]
    _ = (m : ℝ) ^ (T * (d + 1)) := by ring

/-- Real inversion: `2 ^ m ≤ m ^ L` forces `m ≤ L * (3 * log L + 2)`,
via the tangent estimate for `log` at `3 * L`. -/
private theorem invert_two_pow_le (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (h : (2 : ℝ) ^ m ≤ (m : ℝ) ^ L) :
    (m : ℝ) ≤ (L : ℝ) * (3 * Real.log (L : ℝ) + 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : (m : ℝ) * Real.log 2 ≤ L * Real.log m := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) h
  have htan := Real.log_le_sub_one_of_pos (by positivity : 0 < (m : ℝ) / (3 * L))
  rw [Real.log_div hmR.ne' (by positivity), Real.log_mul (by norm_num) hLR.ne'] at htan
  have hlog3 : Real.log 3 ≤ 5 / 3 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_lt_d9]
  have hfrac : (L : ℝ) * (m / (3 * L)) = m / 3 := by field_simp
  linarith [mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : 2 / 3 ≤ Real.log 2)
      hmR.le, mul_le_mul_of_nonneg_left htan hLR.le, mul_le_mul_of_nonneg_left hlog3 hLR.le]

/-- Trace-growth comparison for weighted votes.

For `m` sample points, the number of vote patterns is bounded by the base growth at `m` to the power
`T` times the growth of homogeneous linear thresholds in `T` coordinates at `m`. The statement
assumes `3 ≤ T` (the source's regime). Repeated feature vectors on the sample are allowed. -/
theorem growthFunction_weightedVote_le {α : Type*} (B : ConceptClass α Bool)
    (T m : ℕ) (hT : 3 ≤ T) :
    growthFunction (weightedVoteClass B T) m ≤
      (growthFunction B m) ^ T * growthFunction (homogeneousHalfspaceClass T) m := by
  simpa only [growthFunctionVec_bool_eq] using growthFunctionVec_weightedVote_le B T m hT

/-- Weighted votes over a finite-VC base class have finite VC dimension with
an explicit bound.

With `d = vcDim B`, `3 ≤ d` and `3 ≤ T`, the vote class has finite VC
dimension and `(vcDim (weightedVoteClass B T) : ℝ) ≤ T * (d + 1) * (3 * log
(T * (d + 1)) + 2)` with the natural logarithm. -/
theorem vcDim_weightedVote_le {α : Type*} (B : ConceptClass α Bool) (T d : ℕ)
    (hB : HasFiniteVCDim B) (hd : vcDim B = d) (hd3 : 3 ≤ d) (hT : 3 ≤ T) :
    HasFiniteVCDim (weightedVoteClass B T) ∧
      (vcDim (weightedVoteClass B T) : ℝ) ≤
        ((T * (d + 1) : ℕ) : ℝ) *
          (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) := by
  have hL1 : 1 ≤ T * (d + 1) := Nat.mul_pos (by omega) (by omega)
  have hlog := Real.log_natCast_nonneg (T * (d + 1))
  have hper (W : Finset α) (hW : SetShatters (weightedVoteClass B T) ↑W) :
      (W.card : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) * (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) := by
    rcases lt_or_ge W.card (max d T) with hsmall | hlarge
    · have h1 : W.card ≤ T * (d + 1) := by
        rcases lt_max_iff.1 hsmall with h | h <;> nlinarith
      exact (Nat.cast_le.2 h1).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
    · obtain ⟨hdW, hTW⟩ := max_le_iff.1 hlarge
      have h2m : (2 : ℝ) ^ W.card ≤ (growthFunction B W.card : ℝ) ^ T *
          growthFunction (homogeneousHalfspaceClass T) W.card := by
        have h := (traceFamily_card_le_growthFunction (weightedVoteClass B T) W).trans
          (growthFunction_weightedVote_le B T W.card hT)
        rw [setShatters_iff_card_traceFamily.1 hW] at h
        exact_mod_cast h
      have hGB := growthFunction_le_exp_pow B W.card hB (by omega) (by omega)
      rw [hd] at hGB
      have hGH := growthFunction_homogeneous_le_exp T W.card (by omega) hTW
      exact invert_two_pow_le W.card _ (by omega) hL1 (h2m.trans
        ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hGB T) hGH (Nat.cast_nonneg _)
          (by positivity)).trans (exp_cancel W.card d T hd3 hT)))
  have hfloor (W : Finset α) (hW : SetShatters (weightedVoteClass B T) ↑W) :=
    Nat.le_floor (hper W hW)
  refine ⟨hasFiniteVCDim_iff.2 ⟨_, hfloor⟩, (Nat.cast_le.2 (csSup_le' ?_)).trans
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith)))⟩
  rintro _ ⟨W, rfl, hW⟩
  exact hfloor W hW

end Cslib.MachineLearning.PACLearning
