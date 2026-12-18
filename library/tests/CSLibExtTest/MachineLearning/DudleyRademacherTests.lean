/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DudleyRademacher

/-!
# Dudley chaining bound tests

Boundary checks (degenerate singleton, truncation `N = 1`, cutoff `a = 1 / 2`
and above-endpoint convention), a nonzero-entropy `N = 2` check on the
one-coordinate set `{-1, 0, 1}` with covering number three at scale `1 / 2`,
a four-point contrast pinning the normalized value `3 / 8` against the
unnormalized `3 / 2`, linear-class clients in both cutoff regimes with
pinned weights and samples, and the chaining bound with explicit nets on the zero
vector, on an empty family, and on the pair `{-e₁, e₁}` in `ℝ²` at `K = 2`, which pins the
unnormalized sign average `1`, the adjacent net-size products `6` and `12` and the level-2
distance `1 / 4`.
-/

namespace Cslib.MachineLearning.Rademacher

open scoped NNReal RealInnerProductSpace

open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
  (rademacherSign rademacherSign_eq_one_of rademacherSign_eq_neg_one_of
    norm_rademacherSign card_sign_vectors)

/-! Boundary checks -/

/-- Degenerate singleton: complexity zero. -/
example {n : ℕ} (v : Fin n → ℝ) :
    rademacherComplexity ({v} : Set (Fin n → ℝ)) = 0 :=
  rademacherComplexity_singleton v

/-- At truncation `N = 1` the chaining sum is empty and the tail equals one. -/
example {n : ℕ} (U : Set (Fin n → ℝ)) : dudleyDiscreteRHS 1 n U = 1 := by
  simp only [dudleyDiscreteRHS, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
    mul_zero, add_zero, pow_one]
  norm_num

/-- At cutoff `a = 1 / 2` the integral is empty and the bound equals two. -/
example {n : ℕ} (U : Set (Fin n → ℝ)) : dudleyIntegralRHS (1 / 2) n U = 2 := by
  simp only [dudleyIntegralRHS, Set.Ioc_self, MeasureTheory.setIntegral_empty,
    mul_zero, add_zero]
  norm_num

/-- Above the endpoint the integral stays empty: the all-positive-cutoff
convention. -/
example {n : ℕ} (U : Set (Fin n → ℝ)) {a : ℝ} (ha : 1 / 2 ≤ a) :
    dudleyIntegralRHS a n U = 4 * a := by
  simp only [dudleyIntegralRHS, Set.Ioc_eq_empty_of_le ha,
    MeasureTheory.setIntegral_empty, mul_zero, add_zero]

/-! One-coordinate three-point set -/

/-- The one-coordinate set `{-1, 0, 1}`. -/
private def threePt : Set (Fin 1 → ℝ) := {-1, 0, 1}

private lemma threePt_mem_cube : ∀ a ∈ threePt, ∀ i, |a i| ≤ 1 := by
  intro a ha i
  simp only [threePt, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · simp only [Pi.neg_apply, Pi.one_apply]
    norm_num
  · simp only [Pi.zero_apply]
    norm_num
  · simp only [Pi.one_apply]
    norm_num

private lemma threePt_finite : threePt.Finite := by
  simp only [threePt]
  exact ((Set.finite_singleton _).insert _).insert _

private lemma threePt_ncard : threePt.ncard = 3 := by
  have e1 : (-1 : Fin 1 → ℝ) ∉ ({0, 1} : Set (Fin 1 → ℝ)) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · have h0 := congrFun h (0 : Fin 1)
      simp only [Pi.neg_apply, Pi.one_apply, Pi.zero_apply] at h0
      norm_num at h0
    · have h0 := congrFun h (0 : Fin 1)
      simp only [Pi.neg_apply, Pi.one_apply] at h0
      norm_num at h0
  have e2 : (0 : Fin 1 → ℝ) ∉ ({1} : Set (Fin 1 → ℝ)) := by
    intro h
    simp only [Set.mem_singleton_iff] at h
    have h0 := congrFun h (0 : Fin 1)
    simp only [Pi.one_apply, Pi.zero_apply] at h0
    norm_num at h0
  simp only [threePt, Set.ncard_insert_of_notMem e1,
    Set.ncard_insert_of_notMem e2, Set.ncard_singleton]

/-- Source normalization: on `{-1, 0, 1}` in dimension one the complexity is
one. -/
private lemma threePt_complexity :
    rademacherComplexity threePt = 1 := by
  change rademacherComplexity ({-1, 0, 1} : Set (Fin 1 → ℝ)) = 1
  have hUfin : ({-1, 0, 1} : Set (Fin 1 → ℝ)).Finite :=
    ((Set.finite_singleton _).insert _).insert _
  have hsup : ∀ ε : Fin 1 → Bool,
      supCorr ({-1, 0, 1} : Set (Fin 1 → ℝ)) ε = 1 := by
    intro ε
    simp only [supCorr]
    have hbdd : BddAbove (signCorr ε '' ({-1, 0, 1} : Set (Fin 1 → ℝ))) :=
      (hUfin.image _).bddAbove
    have h1mem : (1 : ℝ) ∈ signCorr ε '' ({-1, 0, 1} : Set (Fin 1 → ℝ)) := by
      cases hε : ε 0
      · refine ⟨-1, by simp, ?_⟩
        simp only [signCorr, Fin.sum_univ_one, rademacherSign_eq_neg_one_of hε,
          Pi.neg_apply, Pi.one_apply]
        norm_num
      · refine ⟨1, by simp, ?_⟩
        simp only [signCorr, Fin.sum_univ_one, rademacherSign_eq_one_of hε,
          Pi.one_apply]
        norm_num
    have hle : ∀ x ∈ signCorr ε '' ({-1, 0, 1} : Set (Fin 1 → ℝ)), x ≤ 1 := by
      rintro x ⟨a, ha, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · simp only [signCorr, Fin.sum_univ_one]
        cases hε : ε 0
        · rw [rademacherSign_eq_neg_one_of hε]
          simp only [Pi.neg_apply, Pi.one_apply]
          norm_num
        · rw [rademacherSign_eq_one_of hε]
          simp only [Pi.neg_apply, Pi.one_apply]
          norm_num
      · simp [signCorr]
      · simp only [signCorr, Fin.sum_univ_one]
        cases hε : ε 0
        · rw [rademacherSign_eq_neg_one_of hε]
          simp only [Pi.one_apply]
          norm_num
        · rw [rademacherSign_eq_one_of hε]
          simp only [Pi.one_apply]
          norm_num
    exact le_antisymm (csSup_le ⟨1, h1mem⟩ hle) (le_csSup hbdd h1mem)
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by decide
  have hsum : ∑ ε : Fin 1 → Bool, supCorr ({-1, 0, 1} : Set (Fin 1 → ℝ)) ε = 2 := by
    simp only [hsup, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat]
  simp only [rademacherComplexity, hsum, Nat.cast_one, pow_one, inv_one, one_mul]
  norm_num

/-- At empirical scale `1 / 2` the three-point set has proper covering number
three: each internal ball of radius `1 / 2` covers exactly its own centre. -/
private lemma threePt_cover3 :
    empiricalCoveringNumber (1 / 2 : ℝ≥0) threePt = ((3 : ℕ) : ℕ∞) := by
  have hfinN : empiricalCoveringNumber (1 / 2 : ℝ≥0) threePt ≠ ⊤ :=
    empiricalCoveringNumber_ne_top_of_mem_cube (by norm_num) threePt_mem_cube
      (by norm_num)
  have hfinN' : Metric.coveringNumber ((1 / 2 : ℝ≥0) * NNReal.sqrt (1 : ℕ))
      (WithLp.toLp 2 '' threePt) ≠ ⊤ := hfinN
  have hrad : (((1 / 2 : ℝ≥0) * NNReal.sqrt (1 : ℕ) : ℝ≥0) : ℝ) = 1 / 2 := by
    simp only [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast]
    norm_num
  obtain ⟨C, hCsub, hCfin, hCcov, hCenc⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hfinN'
  have hself : ∀ u ∈ threePt, WithLp.toLp 2 u ∈ C := by
    intro u hu
    have hmem : WithLp.toLp 2 u ∈ WithLp.toLp 2 '' threePt := ⟨u, hu, rfl⟩
    obtain ⟨c, hcC, hce⟩ := hCcov hmem
    obtain ⟨v, hv, rfl⟩ := hCsub hcC
    have hdist : dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) ≤ 1 / 2 := by
      have h : edist (WithLp.toLp 2 u) (WithLp.toLp 2 v)
          ≤ ↑((1 / 2 : ℝ≥0) * NNReal.sqrt (1 : ℕ)) := hce
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
      have hnn : (0 : ℝ) ≤ ↑((1 / 2 : ℝ≥0) * NNReal.sqrt (1 : ℕ)) := by
        positivity
      have hle := (ENNReal.ofReal_le_ofReal_iff hnn).mp h
      rw [hrad] at hle
      exact hle
    have hdist_eq : dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) = |u 0 - v 0| := by
      rw [EuclideanSpace.dist_eq]
      simp only [Real.dist_eq, sq_abs, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
    have hle : |u 0 - v 0| ≤ 1 / 2 := by
      rw [← hdist_eq]
      exact hdist
    simp only [threePt, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp only [Pi.neg_apply, Pi.one_apply, Pi.zero_apply] at hle ⊢ <;>
      first | exact hcC | (norm_num at hle)
  have hEC : WithLp.toLp 2 '' threePt ⊆ C := by
    rintro _ ⟨u, hu, rfl⟩
    exact hself u hu
  have hCeq : C = WithLp.toLp 2 '' threePt := Set.Subset.antisymm hCsub hEC
  have hE3 : (WithLp.toLp 2 '' threePt).encard = ((3 : ℕ) : ℕ∞) := by
    have hEfin : (WithLp.toLp 2 '' threePt).Finite := threePt_finite.image _
    rw [← hEfin.cast_ncard_eq]
    have hn3 : (WithLp.toLp 2 '' threePt).ncard = 3 := by
      rw [Set.ncard_image_of_injective _ (WithLp.toLp_injective 2)]
      exact threePt_ncard
    rw [hn3]
  unfold empiricalCoveringNumber
  rw [← hCenc, hCeq]
  exact hE3

/-- The `j = 0` chaining scale is `1 / 2`. -/
private lemma scale0_eq : dudleyScale 0 = (1 / 2 : ℝ≥0) := by
  have hs0 : ((dudleyScale 0 : ℝ≥0) : ℝ) = 1 / 2 := by
    simp only [dudleyScale, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
    norm_num
  apply Subtype.ext
  change ((dudleyScale 0 : ℝ≥0) : ℝ) = ((1 / 2 : ℝ≥0) : ℝ)
  rw [hs0]
  norm_num

/-- At truncation `N = 2` the discrete right-hand side on the three-point set
is `1 / 2 + 3 * √(log 3)`. -/
example : dudleyDiscreteRHS 2 1 threePt = 1 / 2 + 3 * √(Real.log 3) := by
  have htn3 : ((((3 : ℕ) : ℕ∞)).toNat) = 3 := by simp
  unfold dudleyDiscreteRHS
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, scale0_eq,
    threePt_cover3, htn3]
  have hc12 : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  rw [hc12]
  simp only [Nat.cast_one, Real.sqrt_one]
  ring_nf

/-- The discrete bound at `N = 2` on the three-point set. -/
example : rademacherComplexity threePt ≤ dudleyDiscreteRHS 2 1 threePt :=
  dudley_discrete (by norm_num) (by simp [threePt]) threePt_mem_cube 2
    (by norm_num)

/-- The comparison at cutoff `1 / 4` on the three-point set. -/
example : ∃ N : ℕ, 1 ≤ N ∧
    dudleyDiscreteRHS N 1 threePt ≤ dudleyIntegralRHS (1 / 4 : ℝ) 1 threePt :=
  dudley_comparison (by norm_num) threePt_mem_cube (by norm_num) (by norm_num)

/-- The integral corollary at cutoff `1 / 4` on the three-point set. -/
example : rademacherComplexity threePt ≤ dudleyIntegralRHS (1 / 4 : ℝ) 1 threePt :=
  dudley_integral (by norm_num) (by simp [threePt]) threePt_mem_cube (by norm_num)

/-- The unit bound on the three-point set (tight: the value is one). -/
example : rademacherComplexity threePt ≤ 1 :=
  rademacherComplexity_le_one_of_mem_cube threePt_mem_cube

/-- Finiteness at scale `1 / 2` on the three-point set. -/
example : empiricalCoveringNumber (1 / 2 : ℝ≥0) threePt ≠ ⊤ :=
  empiricalCoveringNumber_ne_top_of_mem_cube (by norm_num) threePt_mem_cube
    (by norm_num)

/-- Incorrect alternative: the covering number is not one. -/
example : empiricalCoveringNumber (1 / 2 : ℝ≥0) threePt ≠ 1 := by
  rw [threePt_cover3]
  decide

/-- Incorrect alternative: the complexity is not at most one half. -/
example : ¬ rademacherComplexity threePt ≤ 1 / 2 := by
  rw [threePt_complexity]
  norm_num

/-! Four-point contrast: normalized `3 / 8`, not `3 / 2` -/

/-- The values `{0, ±all-ones}` in dimension four. -/
private def contrastU : Set (Fin 4 → ℝ) := {0, fun _ => (1 : ℝ), fun _ => (-1 : ℝ)}

private lemma signCorr_contrastU_neg (ε : Fin 4 → Bool) :
    signCorr ε (fun _ => (-1 : ℝ)) = -signCorr ε (fun _ => (1 : ℝ)) := by
  simp only [signCorr, mul_neg, mul_one, ← Finset.sum_neg_distrib]

private lemma supCorr_contrastU (ε : Fin 4 → Bool) :
    supCorr contrastU ε = |signCorr ε (fun _ => (1 : ℝ))| := by
  have hz : signCorr ε (0 : Fin 4 → ℝ) = 0 := by simp [signCorr]
  have himg : signCorr ε '' contrastU
      = {0, signCorr ε (fun _ => (1 : ℝ)), -signCorr ε (fun _ => (1 : ℝ))} := by
    simp only [contrastU, Set.image_insert_eq, Set.image_singleton]
    rw [hz, signCorr_contrastU_neg]
  have hsup : sSup ({0, signCorr ε (fun _ => (1 : ℝ)),
      -signCorr ε (fun _ => (1 : ℝ))} : Set ℝ)
      = |signCorr ε (fun _ => (1 : ℝ))| := by
    set s : ℝ := signCorr ε (fun _ => (1 : ℝ)) with hs
    have hmem0 : (0 : ℝ) ∈ ({0, s, -s} : Set ℝ) := by simp
    have hmem1 : s ∈ ({0, s, -s} : Set ℝ) := by simp
    have hmem2 : -s ∈ ({0, s, -s} : Set ℝ) := by simp
    have hbdd : BddAbove ({0, s, -s} : Set ℝ) := by
      refine ⟨|s|, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact abs_nonneg _
      · exact le_abs_self _
      · exact neg_le_abs _
    apply le_antisymm
    · refine csSup_le ⟨0, hmem0⟩ ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact abs_nonneg _
      · exact le_abs_self _
      · exact neg_le_abs _
    · rcases le_total 0 s with h | h
      · rw [abs_of_nonneg h]
        exact le_csSup hbdd hmem1
      · rw [abs_of_nonpos h]
        exact le_csSup hbdd hmem2
  unfold supCorr
  rw [himg]
  exact hsup

/-- The total absolute correlation over the sixteen sign vectors is `24`. -/
private lemma contrastU_sum24 :
    ∑ ε : Fin 4 → Bool, |signCorr ε (fun _ => (1 : ℝ))| = 24 := by
  have h1 : ∀ ε : Fin 4 → Bool, |signCorr ε (fun _ => (1 : ℝ))|
      = ((((∑ i, (if ε i then (1 : ℤ) else (-1 : ℤ)))).natAbs : ℕ) : ℝ) := by
    intro ε
    have hsign : ∀ i, rademacherSign ℝ ε i * (1 : ℝ)
        = ((((if ε i then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) := by
      intro i
      unfold rademacherSign
      by_cases h : ε i = true
      · simp [h]
      · simp [h]
    have hS : signCorr ε (fun _ => (1 : ℝ))
        = (((∑ i, (if ε i then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) := by
      have hsum : (∑ i, rademacherSign ℝ ε i * (1 : ℝ))
          = ∑ i, ((((if ε i then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) :=
        Finset.sum_congr rfl (fun i _ => hsign i)
      calc signCorr ε (fun _ => (1 : ℝ))
          = ∑ i, rademacherSign ℝ ε i * (1 : ℝ) := rfl
        _ = ∑ i, ((((if ε i then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) := hsum
        _ = (((∑ i, (if ε i then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) := by
            rw [Int.cast_sum]
    rw [hS, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  calc ∑ ε : Fin 4 → Bool, |signCorr ε (fun _ => (1 : ℝ))|
      = ∑ ε : Fin 4 → Bool,
          ((((∑ i, (if ε i then (1 : ℤ) else (-1 : ℤ)))).natAbs : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun ε _ => h1 ε)
    _ = (((∑ ε : Fin 4 → Bool,
        (∑ i, (if ε i then (1 : ℤ) else (-1 : ℤ))).natAbs) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
    _ = 24 := by
        have hdec : (∑ ε : Fin 4 → Bool,
            (∑ i, (if ε i then (1 : ℤ) else (-1 : ℤ))).natAbs) = 24 := by
          decide
        rw [hdec]
        norm_num

/-- Normalized complexity `3 / 8`, not the unnormalized `3 / 2`. -/
example : rademacherComplexity contrastU = 3 / 8
    ∧ rademacherComplexity contrastU ≠ 3 / 2 := by
  have hR : rademacherComplexity contrastU = 3 / 8 := by
    have hsum : ∑ ε : Fin 4 → Bool, supCorr contrastU ε = 24 := by
      simp only [supCorr_contrastU]
      exact contrastU_sum24
    unfold rademacherComplexity
    rw [hsum]
    norm_num
  refine ⟨hR, ?_⟩
  rw [hR]
  norm_num

/-! Linear-class clients -/

/-- The pinned unit weight in dimension one. -/
private noncomputable def wLin : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private lemma wLin_norm : ‖wLin‖ ≤ 1 := by
  simp [wLin]

/-- Large-regime sample: two antipodal unit points, `d = 1`, `n = 2`. -/
private noncomputable def sampleLin1 : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i => if i = 0 then EuclideanSpace.single 0 1
    else EuclideanSpace.single 0 (-1)

private lemma sampleLin1_norm : ∀ i, ‖sampleLin1 i‖ ≤ 1 := by
  intro i
  by_cases h : i = 0
  · simp [sampleLin1, h]
  · simp [sampleLin1, h]

/-- Small-regime sample: two antipodal unit points padded with zeros,
`d = 1`, `n = 5`. -/
private noncomputable def sampleLin2 : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
  fun i => if i = 0 then EuclideanSpace.single 0 1
    else if i = 1 then EuclideanSpace.single 0 (-1) else 0

private lemma sampleLin2_norm : ∀ i, ‖sampleLin2 i‖ ≤ 1 := by
  intro i
  by_cases h0 : i = 0
  · simp [sampleLin2, h0]
  · by_cases h1 : i = 1
    · simp [sampleLin2, h1]
    · simp [sampleLin2, h0, h1]

/-- The pinned predictor takes distinct values `1`, `-1` on the large-regime
sample: it is nonconstant on the sample. -/
example : ∃ v ∈ sampleValues (linearPredictors 1) sampleLin1, v 0 ≠ v 1 := by
  have hw : (fun z => ⟪wLin, z⟫) ∈ linearPredictors 1 := ⟨wLin, wLin_norm, rfl⟩
  have s0 : sampleLin1 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    simp [sampleLin1]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have s1 : sampleLin1 1 = EuclideanSpace.single 0 (-1 : ℝ) := by
    simp [sampleLin1, h10]
  have e0 : ⟪wLin, sampleLin1 0⟫ = (1 : ℝ) := by
    rw [s0]
    unfold wLin
    simp
  have e1 : ⟪wLin, sampleLin1 1⟫ = (-1 : ℝ) := by
    rw [s1]
    unfold wLin
    simp [EuclideanSpace.inner_single_left]
  refine ⟨fun i => ⟪wLin, sampleLin1 i⟫, ⟨fun z => ⟪wLin, z⟫, hw, rfl⟩, ?_⟩
  have h01 : ⟪wLin, sampleLin1 0⟫ ≠ ⟪wLin, sampleLin1 1⟫ := by
    rw [e0, e1]
    norm_num
  exact h01

/-- The pinned predictor is nonconstant on the small-regime sample too. -/
example : ∃ v ∈ sampleValues (linearPredictors 1) sampleLin2, v 0 ≠ v 1 := by
  have hw : (fun z => ⟪wLin, z⟫) ∈ linearPredictors 1 := ⟨wLin, wLin_norm, rfl⟩
  have s0 : sampleLin2 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    simp [sampleLin2]
  have h10 : (1 : Fin 5) ≠ 0 := by decide
  have s1 : sampleLin2 1 = EuclideanSpace.single 0 (-1 : ℝ) := by
    simp [sampleLin2, h10]
  have e0 : ⟪wLin, sampleLin2 0⟫ = (1 : ℝ) := by
    rw [s0]
    unfold wLin
    simp
  have e1 : ⟪wLin, sampleLin2 1⟫ = (-1 : ℝ) := by
    rw [s1]
    unfold wLin
    simp [EuclideanSpace.inner_single_left]
  refine ⟨fun i => ⟪wLin, sampleLin2 i⟫, ⟨fun z => ⟪wLin, z⟫, hw, rfl⟩, ?_⟩
  have h01 : ⟪wLin, sampleLin2 0⟫ ≠ ⟪wLin, sampleLin2 1⟫ := by
    rw [e0, e1]
    norm_num
  exact h01

/-- Large-regime cutoff: `√(1 / 2) ≥ 1 / 2`, so the cutoff is `1 / 2`. -/
example : min ((1 : ℝ) / 2) √(((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by
  apply min_eq_left
  have h1 : ((1 : ℝ) / 2) ^ 2 ≤ ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by norm_num)] at h2
  exact h2

/-- Small-regime cutoff: `√(1 / 5) ≤ 1 / 2`, so the cutoff is `√(1 / 5)`. -/
example : min ((1 : ℝ) / 2) √(((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
    = √(((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) := by
  apply min_eq_right
  have h1 : ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2) ^ 2 := by norm_num
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by norm_num)] at h2
  exact h2

/-- Linear-class bound in the large regime: `28 * √(1 / 2)`. -/
example : rademacherComplexity (sampleValues (linearPredictors 1) sampleLin1)
    ≤ 28 * √((1 : ℝ) / 2) := by
  have h := rademacherComplexity_linear_le (d := 1) (n := 2)
    (by norm_num) (by norm_num) sampleLin1_norm
  simpa using h

/-- Linear-class bound in the small regime: `28 * √(1 / 5)`. -/
example : rademacherComplexity (sampleValues (linearPredictors 1) sampleLin2)
    ≤ 28 * √((1 : ℝ) / 5) := by
  have h := rademacherComplexity_linear_le (d := 1) (n := 5)
    (by norm_num) (by norm_num) sampleLin2_norm
  simpa using h

/-- Log-cover bound at scale `1 / 2` on the large-regime sample. -/
example : Real.log ((empiricalCoveringNumber (1 / 2 : ℝ).toNNReal
    (sampleValues (linearPredictors 1) sampleLin1)).toNat)
    ≤ 1 * Real.log (1 + 2 / (1 / 2 : ℝ)) := by
  have h := linearCoveringNumber_log_le (d := 1) (S := sampleLin1)
    sampleLin1_norm (b := (1 / 2 : ℝ)) (by norm_num)
  simpa using h

/-! Chaining with explicit nets -/

/-- The zero vector, with radius zero and the nets `{0}`: the chaining bound is zero at
`K = 0` and at `K = 1`. -/
example {n : ℕ} (K : ℕ) (hK : K ≤ 1) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ⨆ _j : Unit, signCorr ε (0 : Fin n → ℝ) ≤ 0 := by
  have h := chaining_bound_of_nets (fun _ : Unit => (0 : Fin n → ℝ)) le_rfl (by simp)
    (fun _ => {0}) (fun _ _ => ⟨0, by simp, by simp⟩) K
  interval_cases K <;> simpa using h

/-- An empty family: the supremum is `0` by convention, and every right-hand side with
`r ≥ 0` is nonnegative. -/
example {n : ℕ} (T : ℕ → Finset (Fin n → ℝ)) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, ⨆ j : Empty, signCorr ε (Empty.elim j) ≤
      2 * 1 * √(2 * Real.log ((T 0).card : ℝ)) +
        ∑ k ∈ Finset.range 2,
          2 * 1 / 2 ^ k * √(2 * Real.log (((T (k + 1)).card : ℝ) * (T k).card)) +
        1 / 2 ^ 2 * √(n : ℝ) :=
  chaining_bound_of_nets (fun j : Empty => j.elim) zero_le_one (fun j => j.elim) T
    (fun _ j => j.elim) 2

/-! The pair `{-e₁, e₁}` in `ℝ²` at `K = 2` -/

/-- The family `{-e₁, e₁}` in `ℝ²`. -/
private noncomputable def pairFam : Fin 2 → Fin 2 → ℝ := ![![-1, 0], ![1, 0]]

/-- Nets along the first coordinate: `{±2}`, then `{±3/2, 0}`, then `{±3/4, 0, 2}`, then
the family itself at every later level. -/
private noncomputable def pairNet : ℕ → Finset (Fin 2 → ℝ)
  | 0 => {![-2, 0], ![2, 0]}
  | 1 => {![-3 / 2, 0], ![0, 0], ![3 / 2, 0]}
  | 2 => {![-3 / 4, 0], ![0, 0], ![3 / 4, 0], ![2, 0]}
  | _ + 3 => {![-1, 0], ![1, 0]}

/-- Two points of the first axis differ when their first coordinates do. -/
private lemma onAxis_ne {x y : ℝ} (h : x ≠ y) : (![x, 0] : Fin 2 → ℝ) ≠ ![y, 0] :=
  fun e => h (by simpa using congrFun e 0)

/-- The first three nets have sizes `2`, `3` and `4`. -/
private lemma pairNet_card :
    (pairNet 0).card = 2 ∧ (pairNet 1).card = 3 ∧ (pairNet 2).card = 4 := by
  simp only [pairNet]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.card_pair (onAxis_ne (by norm_num))
  · rw [Finset.card_insert_of_notMem, Finset.card_pair (onAxis_ne (by norm_num))]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨onAxis_ne (by norm_num), onAxis_ne (by norm_num)⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (onAxis_ne (by norm_num))]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨onAxis_ne (by norm_num), onAxis_ne (by norm_num)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨onAxis_ne (by norm_num), onAxis_ne (by norm_num), onAxis_ne (by norm_num)⟩

/-- Euclidean distance between two points of the first axis. -/
private lemma dist_onAxis (x y : ℝ) :
    dist (WithLp.toLp 2 (![x, 0] : Fin 2 → ℝ)) (WithLp.toLp 2 ![y, 0]) = |x - y| := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- The two correlations of a sign vector with the family. -/
private lemma pairFam_corr (ε : Fin 2 → Bool) (j : Fin 2) :
    signCorr ε (pairFam j) = (if ε 0 then 1 else -1) * (if j = 0 then -1 else 1) := by
  fin_cases j <;>
    simp [signCorr, pairFam, Fin.sum_univ_two,
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign]
  split_ifs <;> norm_num

/-- Every sign vector gives supremum `1`, so the unnormalized average is `1`. -/
private lemma pairFam_average :
    ((2 : ℝ) ^ 2)⁻¹ * ∑ ε : Fin 2 → Bool, ⨆ j, signCorr ε (pairFam j) = 1 := by
  have hsup : ∀ ε : Fin 2 → Bool, (⨆ j, signCorr ε (pairFam j)) = 1 := by
    intro ε
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · rw [pairFam_corr]
      cases ε 0 <;> fin_cases j <;> norm_num
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove (if ε 0 then 1 else 0) ?_
      rw [pairFam_corr]
      cases ε 0 <;> norm_num
  simp only [hsup, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  norm_num

/-- Both vectors have Euclidean norm at most `1`. -/
private lemma pairFam_norm (j : Fin 2) : ‖WithLp.toLp 2 (pairFam j)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases j <;> simp [pairFam, Fin.sum_univ_two]

/-- Both vectors lie on the first axis. -/
private lemma pairFam_eq (j : Fin 2) : pairFam j = ![if j = 0 then -1 else 1, 0] := by
  fin_cases j <;> simp [pairFam]

/-- Level `k` approximates both vectors within `1 / 2 ^ k`. -/
private lemma pairNet_cover (k : ℕ) (j : Fin 2) :
    ∃ t ∈ pairNet k, dist (WithLp.toLp 2 (pairFam j)) (WithLp.toLp 2 t) ≤ 1 / 2 ^ k := by
  rw [pairFam_eq]
  rcases k with _ | _ | _ | m <;> fin_cases j
  · exact ⟨![-2, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![2, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![-3 / 2, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![3 / 2, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![-3 / 4, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![3 / 4, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![-1, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩
  · exact ⟨![1, 0], by simp [pairNet], by rw [dist_onAxis]; norm_num⟩

/-- The nearest level-2 centre of each vector is at distance `1 / 4`. -/
example (j : Fin 2) :
    dist (WithLp.toLp 2 (pairFam j)) (WithLp.toLp 2 ![if j = 0 then -3 / 4 else 3 / 4, 0]) =
      1 / 4 ∧
    ∀ t ∈ pairNet 2, 1 / 4 ≤ dist (WithLp.toLp 2 (pairFam j)) (WithLp.toLp 2 t) := by
  rw [pairFam_eq]
  refine ⟨?_, ?_⟩
  · rw [dist_onAxis]; fin_cases j <;> norm_num [abs_of_neg, abs_of_pos]
  · intro t ht
    simp only [pairNet, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rw [dist_onAxis] <;> fin_cases j <;>
      norm_num [abs_of_neg, abs_of_pos]

/-- The theorem at `K = 2`, `r = 1`, `n = 2`, with the left side pinned to `1`, the net sizes
`2`, `3` and `4` (adjacent products `6` and `12`) and the radii `1`, `1 / 2`, `1 / 4`: the
instantiated bound in exact form. -/
example :
    (1 : ℝ) ≤ 2 * √(2 * Real.log 2) + (2 * √(2 * Real.log 6) + √(2 * Real.log 12)) +
      1 / 4 * √2 := by
  have h := chaining_bound_of_nets pairFam zero_le_one pairFam_norm pairNet pairNet_cover 2
  rw [pairFam_average] at h
  obtain ⟨h0, h1, h2⟩ := pairNet_card
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2] at h
  norm_num at h ⊢
  exact h

end Cslib.MachineLearning.Rademacher
