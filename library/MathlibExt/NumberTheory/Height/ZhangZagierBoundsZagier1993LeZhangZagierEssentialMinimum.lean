/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagier
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Zagier's lower bound for the Zhang--Zagier essential minimum

An auxiliary logarithmic inequality and the number-field product formula give Zagier's lower
bound outside the finite set consisting of `0`, `1`, and the roots of `X² - X + 1`.
Roots of unity show that the finite thresholds are bounded above, allowing the height bound to
pass to the supremum defining the essential minimum.

Source: Don Zagier, “Algebraic numbers close to both 0 and 1,” Math. Comp. 61 (1993),
no. 203, 485–491; also recorded in teorth/optimizationproblems, `constants/82a.md`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Height

private theorem entropy_bound (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Real.log t + r * Real.log (1 - t) ≤ -(r + 2) * Real.log r := by
  have hr0 : 0 < r := by linarith
  have h1 := Real.log_le_sub_one_of_pos (mul_pos ht (sq_pos_of_pos hr0))
  have h2 := Real.log_le_sub_one_of_pos (mul_pos (sub_pos.mpr ht1) hr0)
  rw [Real.log_mul ht.ne' (pow_ne_zero 2 hr0.ne'), Real.log_pow] at h1
  rw [Real.log_mul (sub_pos.mpr ht1).ne' hr0.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hr0.le
  have hsum := add_le_add h1 h3
  have hzero : t * r ^ 2 - 1 + r * ((1 - t) * r - 1) = 0 := by
    calc
      t * r ^ 2 - 1 + r * ((1 - t) * r - 1) = r ^ 2 - r - 1 := by ring
      _ = 0 := by rw [hrsq]; ring
  rw [hzero] at hsum
  norm_num at hsum
  nlinarith only [hsum]

private theorem log_bound_lens (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (u v q : ℝ) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (heq : q = 1 - u - v + u ^ 2 + v ^ 2 - u * v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    Real.log u + Real.log v + r / 2 * Real.log q + (r + 2) * Real.log r ≤ 0 := by
  have hnonneg : 0 ≤ (1 - u) * (1 - v) * (u + v + u * v) := by positivity
  have hpoly : (1 - u * v) ^ 2 - q =
      (1 - u) * (1 - v) * (u + v + u * v) := by rw [heq]; ring
  have hQ : q ≤ (1 - u * v) ^ 2 := by linarith
  have ht0 : 0 < u * v := mul_pos hu hv
  have ht_le : u * v ≤ 1 := by nlinarith
  have ht1 : u * v < 1 := by nlinarith
  have hlog := Real.log_le_log hq hQ
  rw [Real.log_pow] at hlog
  have hE := entropy_bound r hr hrsq (u * v) ht0 ht1
  rw [Real.log_mul hu.ne' hv.ne'] at hE
  have hlog' := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ r / 2)
  nlinarith

private theorem log_bound_mixed (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (u v q : ℝ) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (heq : q = 1 - u - v + u ^ 2 + v ^ 2 - u * v)
    (hu1 : 1 ≤ u) (hv1 : v ≤ 1) :
    Real.log u + Real.log v + r / 2 * Real.log q + (r + 2) * Real.log r ≤
      (r + 2) * Real.log u := by
  have hnonneg : 0 ≤ (u - 1) * (1 - v) := by positivity
  have hQ : q ≤ (u - v) ^ 2 := by nlinarith
  have huv : 0 < u - v := by nlinarith
  have ht0 : 0 < v / u := div_pos hv hu
  have ht1 : v / u < 1 := (div_lt_one hu).mpr (by linarith)
  have hlog := Real.log_le_log hq hQ
  rw [Real.log_pow] at hlog
  have hfactor : u - v = u * (1 - v / u) := by field_simp
  rw [hfactor, Real.log_mul hu.ne' (sub_pos.mpr ht1).ne'] at hlog
  have hE := entropy_bound r hr hrsq (v / u) ht0 ht1
  rw [Real.log_div hv.ne' hu.ne'] at hE
  have hlog' := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ r / 2)
  nlinarith

private theorem log_bound_outside (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (u v q : ℝ) (hu : 0 < u) (hq : 0 < q)
    (heq : q = 1 - u - v + u ^ 2 + v ^ 2 - u * v)
    (hv1 : 1 ≤ v) (hvu : v ≤ u) :
    Real.log u + Real.log v + r / 2 * Real.log q + (r + 2) * Real.log r ≤
      (r + 2) * (Real.log u + Real.log v) := by
  have hnonneg : 0 ≤ (v - 1) * (u - v) := by positivity
  have hQ : q ≤ (u - 1) ^ 2 := by nlinarith
  have hu1 : 1 < u := by nlinarith
  have ht0 : 0 < u⁻¹ := inv_pos.mpr hu
  have ht1 : u⁻¹ < 1 := (inv_lt_one₀ hu).mpr hu1
  have hlog := Real.log_le_log hq hQ
  rw [Real.log_pow] at hlog
  have hfactor : u - 1 = u * (1 - u⁻¹) := by field_simp
  rw [hfactor, Real.log_mul hu.ne' (sub_pos.mpr ht1).ne'] at hlog
  have hE := entropy_bound r hr hrsq u⁻¹ ht0 ht1
  rw [Real.log_inv] at hE
  have hlog' := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ r / 2)
  have hlogv : 0 ≤ Real.log v := Real.log_nonneg hv1
  have hprod : 0 ≤ (r + 1) * Real.log v := by positivity
  nlinarith

private theorem log_bound_normSq (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (u v q : ℝ) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (heq : q = 1 - u - v + u ^ 2 + v ^ 2 - u * v) :
    Real.log u + Real.log v + r / 2 * Real.log q + (r + 2) * Real.log r ≤
      (r + 2) * (Real.log (max 1 u) + Real.log (max 1 v)) := by
  have heq' : q = 1 - v - u + v ^ 2 + u ^ 2 - v * u := by nlinarith
  by_cases hu1 : u ≤ 1
  · by_cases hv1 : v ≤ 1
    · simpa [max_eq_left hu1, max_eq_left hv1] using
        log_bound_lens r hr hrsq u v q hu hv hq heq hu1 hv1
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      simpa [max_eq_left hu1, max_eq_right hv1', add_comm] using
        log_bound_mixed r hr hrsq v u q hv hu hq heq' hv1' hu1
  · have hu1' : 1 ≤ u := le_of_not_ge hu1
    by_cases hv1 : v ≤ 1
    · simpa [max_eq_right hu1', max_eq_left hv1] using
        log_bound_mixed r hr hrsq u v q hu hv hq heq hu1' hv1
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      rcases le_total v u with h | h
      · simpa [max_eq_right hu1', max_eq_right hv1'] using
          log_bound_outside r hr hrsq u v q hu hq heq hv1' h
      · simpa [max_eq_right hu1', max_eq_right hv1', add_comm] using
          log_bound_outside r hr hrsq v u q hv hq heq' hu1' h

private theorem log_bound_complex (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (z : ℂ) (hz : z ≠ 0) (hz1 : 1 - z ≠ 0) (hzp : z ^ 2 - z + 1 ≠ 0) :
    (r + 2) / 2 * Real.log r + Real.log ‖z‖ + Real.log ‖1 - z‖ +
        r / 2 * Real.log ‖z ^ 2 - z + 1‖ ≤
      (r + 2) * (Real.log (max 1 ‖z‖) + Real.log (max 1 ‖1 - z‖)) := by
  have heq : Complex.normSq (z ^ 2 - z + 1) =
      1 - Complex.normSq z - Complex.normSq (1 - z) +
        Complex.normSq z ^ 2 + Complex.normSq (1 - z) ^ 2 -
          Complex.normSq z * Complex.normSq (1 - z) := by
    simp [Complex.normSq_apply, pow_two]
    ring
  have h := log_bound_normSq r hr hrsq (Complex.normSq z)
    (Complex.normSq (1 - z)) (Complex.normSq (z ^ 2 - z + 1))
    (Complex.normSq_pos.mpr hz) (Complex.normSq_pos.mpr hz1)
    (Complex.normSq_pos.mpr hzp) heq
  have hmax (x : ℝ) (hx : 0 ≤ x) : max 1 (x ^ 2) = (max 1 x) ^ 2 := by
    by_cases h : x ≤ 1
    · have hsq : x ^ 2 ≤ 1 := by nlinarith
      simp [max_eq_left h, max_eq_left hsq]
    · have hx1 : 1 ≤ x := le_of_not_ge h
      have hsq : 1 ≤ x ^ 2 := by nlinarith
      simp [max_eq_right hx1, max_eq_right hsq]
  simp only [Complex.normSq_eq_norm_sq, hmax _ (norm_nonneg _), Real.log_pow] at h
  norm_num at h
  nlinarith only [h]

private theorem log_product_formula (K : Type*) [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) :
    (∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v x)) +
        ∑ᶠ v : NumberField.FinitePlace K, Real.log (v x) = 0 := by
  have h := congrArg Real.log (NumberField.prod_abs_eq_one hx)
  have hne := ne_of_eq_of_ne (NumberField.prod_abs_eq_one hx) one_ne_zero
  have hInf (v : NumberField.InfinitePlace K) : 0 < v x := v.val.pos hx
  have hFin (v : NumberField.FinitePlace K) : 0 < v x := v.val.pos hx
  rw [Real.log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    Real.log_prod (fun v _ => pow_ne_zero _ (hInf v).ne'), Real.log_finprod hFin,
    Real.log_one] at h
  simpa only [Real.log_pow] using h

private theorem log_bound_finitePlace (K : Type*) [Field K] [NumberField K]
    (r : ℝ) (hr : 1 < r) (x : K) (hx : x ≠ 0) (hx1 : 1 - x ≠ 0)
    (hxp : x ^ 2 - x + 1 ≠ 0) (v : NumberField.FinitePlace K) :
    Real.log (v x) + Real.log (v (1 - x)) + r / 2 * Real.log (v (x ^ 2 - x + 1)) ≤
      (r + 2) * (Real.log (max 1 (v x)) + Real.log (max 1 (v (1 - x)))) := by
  have hvx : 0 < v x := v.val.pos hx
  have hvxp : 0 < v (x ^ 2 - x + 1) := v.val.pos hxp
  have hM1 : 1 ≤ max 1 (v x) := le_max_left _ _
  have hvM : v x ≤ max 1 (v x) := le_max_right _ _
  have hpoly : v (x ^ 2 - x + 1) ≤ (max 1 (v x)) ^ 2 := by
    refine (v.add_le (x ^ 2 - x) 1).trans (max_le ?_ ?_)
    · have hsub := v.add_le (x ^ 2) (-x)
      rw [← sub_eq_add_neg, map_pow, map_neg_eq_map] at hsub
      exact hsub.trans (max_le (by nlinarith) (by nlinarith))
    · simp only [map_one]
      nlinarith
  have hlogp := Real.log_le_log hvxp hpoly
  rw [Real.log_pow] at hlogp
  norm_num at hlogp
  have hlogp' := mul_le_mul_of_nonneg_left hlogp (by linarith : 0 ≤ r / 2)
  have hlogx := Real.log_le_log hvx hvM
  have hlog1 : Real.log (v (1 - x)) ≤ Real.log (max 1 (v (1 - x))) :=
    Real.log_le_log (v.val.pos hx1) (le_max_right 1 (v (1 - x)))
  have hM0 := Real.log_nonneg hM1
  have hN0 := Real.log_nonneg (le_max_left 1 (v (1 - x)))
  have hpos : 0 ≤ (r + 1) * Real.log (max 1 (v (1 - x))) := by positivity
  nlinarith

private theorem logHeight_sum_lowerBound (K : Type*) [Field K] [NumberField K]
    (r : ℝ) (hr : 1 < r) (hrsq : r ^ 2 = r + 1)
    (x : K) (hx : x ≠ 0) (hx1 : 1 - x ≠ 0) (hxp : x ^ 2 - x + 1 ≠ 0) :
    (Module.finrank ℚ K : ℝ) * (Real.log r / 2) ≤
      Height.logHeight₁ x + Height.logHeight₁ (1 - x) := by
  classical
  have harch (v : NumberField.InfinitePlace K) :
      (r + 2) / 2 * Real.log r + Real.log (v x) + Real.log (v (1 - x)) +
          r / 2 * Real.log (v (x ^ 2 - x + 1)) ≤
        (r + 2) * (Real.log (max 1 (v x)) + Real.log (max 1 (v (1 - x)))) := by
    have h := log_bound_complex r hr hrsq (v.embedding x)
      ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hx)
      (by simpa using (map_ne_zero_iff v.embedding v.embedding.injective).mpr hx1)
      (by simpa using (map_ne_zero_iff v.embedding v.embedding.injective).mpr hxp)
    simpa only [← map_one v.embedding, ← map_sub v.embedding, ← map_pow v.embedding,
      ← map_add v.embedding, NumberField.InfinitePlace.norm_embedding_eq] using h
  have hA := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (harch v) (by positivity : (0 : ℝ) ≤ v.mult))
  have hslog (y : K) (hy : y ≠ 0) :
      (fun v : NumberField.FinitePlace K => Real.log (v y)).HasFiniteSupport := by
    apply (NumberField.FinitePlace.hasFiniteMulSupport hy).subset
    intro v hv
    change Real.log (v y) ≠ 0 at hv
    change v y ≠ 1
    intro h
    exact hv (by rw [h, Real.log_one])
  have hsmax (y : K) (hy : y ≠ 0) :
      (fun v : NumberField.FinitePlace K => Real.log (max 1 (v y))).HasFiniteSupport := by
    apply (NumberField.FinitePlace.hasFiniteMulSupport hy).subset
    intro v hv
    change Real.log (max 1 (v y)) ≠ 0 at hv
    change v y ≠ 1
    intro h
    exact hv (by simp [h])
  have hsx := hslog x hx
  have hs1 := hslog (1 - x) hx1
  have hsp := hslog (x ^ 2 - x + 1) hxp
  have hsmx := hsmax x hx
  have hsm1 := hsmax (1 - x) hx1
  have hF := finsum_le_finsum
    ((hsx.add hs1).add (Function.HasFiniteSupport.mul_right (fun _ => r / 2) hsp))
    (Function.HasFiniteSupport.mul_right (fun _ => r + 2) (hsmx.add hsm1))
    (log_bound_finitePlace K r hr x hx hx1 hxp)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq] at hA
  simp_rw [mul_left_comm _ (r / 2), mul_left_comm _ (r + 2)] at hA
  simp only [← Finset.mul_sum] at hA
  simp only [Pi.add_apply, Pi.mul_apply] at hF
  rw [finsum_add_distrib
      (f := fun v : NumberField.FinitePlace K => Real.log (v x) + Real.log (v (1 - x)))
      (g := fun v : NumberField.FinitePlace K => r / 2 * Real.log (v (x ^ 2 - x + 1)))
      (hsx.add hs1)
      (Function.HasFiniteSupport.mul_right (fun _ => r / 2) hsp),
    finsum_add_distrib hsx hs1, ← mul_finsum, ← mul_finsum,
    finsum_add_distrib hsmx hsm1] at hF
  have hPx := log_product_formula K x hx
  have hP1 := log_product_formula K (1 - x) hx1
  have hPp := log_product_formula K (x ^ 2 - x + 1) hxp
  have hPp' := congrArg (fun t : ℝ => r / 2 * t) hPp
  simp only [mul_add, mul_zero] at hPp'
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
  simp_rw [Real.posLog_eq_log_max_one (apply_nonneg _ _)]
  have hr0 : 0 < r + 2 := by linarith
  apply (mul_le_mul_iff_right₀ hr0).mp
  nlinarith only [hA, hF, hPx, hP1, hPp']

private theorem zhangZagierHeight_lowerBound (r : ℝ) (hr : 1 < r)
    (hrsq : r ^ 2 = r + 1) (α : AlgebraicClosure ℚ)
    (hα : α ≠ 0) (hα1 : 1 - α ≠ 0) (hαp : α ^ 2 - α + 1 ≠ 0) :
    Real.log r / 2 ≤ zhangZagierHeight α := by
  have hint : IsIntegral ℚ α :=
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
  have hint1 : IsIntegral ℚ (1 - α) :=
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic (1 - α)).isIntegral
  have hfields : IntermediateField.adjoin ℚ {1 - α} =
      IntermediateField.adjoin ℚ {α} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst y
      exact (IntermediateField.adjoin ℚ {α}).sub_mem
        (IntermediateField.adjoin ℚ {α}).one_mem
        (IntermediateField.subset_adjoin ℚ {α} (by simp))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst y
      have hmem : 1 - (1 - α) ∈ IntermediateField.adjoin ℚ {1 - α} :=
        (IntermediateField.adjoin ℚ {1 - α}).sub_mem
        (IntermediateField.adjoin ℚ {1 - α}).one_mem
        (IntermediateField.subset_adjoin ℚ {1 - α} (by simp))
      simpa using hmem
  let F := IntermediateField.adjoin ℚ {α}
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hint
  let : NumberField F := {}
  let x : F := IntermediateField.AdjoinSimple.gen ℚ α
  have hx : x ≠ 0 := by
    intro h
    exact hα (congrArg Subtype.val h)
  have hx1 : 1 - x ≠ 0 := by
    intro h
    exact hα1 (congrArg Subtype.val h)
  have hxp : x ^ 2 - x + 1 ≠ 0 := by
    intro h
    exact hαp (congrArg Subtype.val h)
  have habs : NumberField.absLogHeight₁ α =
      (Module.finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ x := by
    rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁, dite_eq_left hint,
      Real.log_rpow (Height.mulHeight₁_pos _)]
    rfl
  have habs1 : NumberField.absLogHeight₁ (1 - α) =
      (Module.finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ (1 - x) := by
    have htransport (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (he : E = F)
        (hfin : FiniteDimensional ℚ E) (y : E) (hy : (y : AlgebraicClosure ℚ) = 1 - α) :
        (let : FiniteDimensional ℚ E := hfin
         let : NumberField E := {}
         (Module.finrank ℚ E : ℝ)⁻¹ * Height.logHeight₁ y) =
          (Module.finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ (1 - x) := by
      subst E
      have hyx : y = 1 - x := Subtype.ext hy
      subst y
      rfl
    rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁, dite_eq_left hint1]
    let : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {1 - α}) :=
      IntermediateField.adjoin.finiteDimensional hint1
    let : NumberField (IntermediateField.adjoin ℚ {1 - α}) := {}
    rw [Real.log_rpow (Height.mulHeight₁_pos _)]
    exact htransport (IntermediateField.adjoin ℚ {1 - α}) hfields
      (IntermediateField.adjoin.finiteDimensional hint1)
      (IntermediateField.AdjoinSimple.gen ℚ (1 - α)) rfl
  have hd : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos
  have h := mul_le_mul_of_nonneg_left
    (logHeight_sum_lowerBound F r hr hrsq x hx hx1 hxp) (inv_nonneg.mpr hd.le)
  rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at h
  simpa only [zhangZagierHeight, habs, habs1, mul_add] using h


private theorem logHeight_rootOfUnity (K : Type*) [Field K] [NumberField K]
    (x : K) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have h := Height.logHeight₁_pow x n
  rw [hx, Height.logHeight₁_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn)

private theorem zhangZagierHeight_rootOfUnity_le (α : AlgebraicClosure ℚ)
    (n : ℕ) (hn : n ≠ 0) (hα : α ^ n = 1) :
    zhangZagierHeight α ≤ Real.log 2 := by
  have hx : IsIntegral ℚ α :=
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
  have hheight : NumberField.absLogHeight₁ α = 0 := by
    rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁, dite_eq_left hx]
    let : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
      IntermediateField.adjoin.finiteDimensional hx
    let : NumberField (IntermediateField.adjoin ℚ {α}) := {}
    have hgen : IntermediateField.AdjoinSimple.gen ℚ α ^ n = 1 := by
      apply Subtype.ext
      exact hα
    rw [Real.log_rpow (Height.mulHeight₁_pos _),
      ← Height.logHeight₁_eq_log_mulHeight₁, logHeight_rootOfUnity _ _ n hn hgen, mul_zero]
  have hy : IsIntegral ℚ (1 - α) :=
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic (1 - α)).isIntegral
  let F := IntermediateField.adjoin ℚ {1 - α}
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hy
  let : NumberField F := {}
  let y : F := IntermediateField.AdjoinSimple.gen ℚ (1 - α)
  have hyroot : (1 - y) ^ n = 1 := by
    apply Subtype.ext
    simpa [y] using hα
  have hsub := Height.logHeight₁_sub_le (1 : F) (1 - y)
  rw [sub_sub_cancel, Height.logHeight₁_one,
    logHeight_rootOfUnity F (1 - y) n hn hyroot,
    add_zero, add_zero, NumberField.totalWeight_eq_finrank] at hsub
  have hd : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos
  rw [zhangZagierHeight, hheight, zero_add, NumberField.absLogHeight₁,
    NumberField.absMulHeight₁, dite_eq_left hy,
    Real.log_rpow (Height.mulHeight₁_pos _), ← Height.logHeight₁_eq_log_mulHeight₁]
  change (Module.finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ y ≤ Real.log 2
  calc
    (Module.finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ y ≤
        (Module.finrank ℚ F : ℝ)⁻¹ * ((Module.finrank ℚ F : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hd.le)
    _ = Real.log 2 := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]

private theorem finiteThresholds_bddAbove :
    BddAbove {H : ℝ | IsZhangZagierFiniteThreshold H} := by
  have hexists (n : ℕ) : ∃ α : AlgebraicClosure ℚ, IsPrimitiveRoot α (n + 1) :=
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _
  choose α hα using hexists
  have hinj : Function.Injective α := by
    intro m n h
    have hm := (hα m).eq_orderOf
    have hn := (hα n).eq_orderOf
    rw [h] at hm
    omega
  have hinfinite : (Set.range α).Infinite := Set.infinite_range_of_injective hinj
  refine ⟨Real.log 2, ?_⟩
  intro H hH
  by_contra h
  have hle : Real.log 2 ≤ H := le_of_not_ge h
  have hsubset : Set.range α ⊆ zhangZagierSublevelSet H := by
    rintro x ⟨n, rfl⟩
    exact (zhangZagierHeight_rootOfUnity_le (α n) (n + 1)
      (Nat.succ_ne_zero n) (hα n).pow_eq_one).trans hle
  exact hinfinite (hH.subset hsubset)

private theorem le_essentialMinimum_of_finite_exceptionalSet (c : ℝ)
    (S : Set (AlgebraicClosure ℚ)) (hS : S.Finite)
    (hbound : ∀ α ∉ S, c ≤ zhangZagierHeight α) :
    c ≤ zhangZagierEssentialMinimum := by
  apply le_of_forall_lt_imp_le_of_dense
  intro H hH
  apply le_csSup finiteThresholds_bddAbove
  change (zhangZagierSublevelSet H).Finite
  apply hS.subset
  intro α hα
  by_contra h
  exact (not_le_of_gt hH) ((hbound α h).trans hα)


/-- Zagier's 1993 exact symbolic lower bound.

Source: Don Zagier, “Algebraic numbers close to both 0 and 1,” Math. Comp. 61 (1993),
no. 203, 485–491; also recorded in teorth/optimizationproblems, `constants/82a.md`.
-/
public theorem zagier1993_le_zhangZagierEssentialMinimum :
    (1 / 2 : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ zhangZagierEssentialMinimum := by
  let r : ℝ := (1 + Real.sqrt 5) / 2
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hr : 1 < r := by dsimp [r]; linarith
  have hrsq : r ^ 2 = r + 1 := by dsimp [r]; nlinarith
  let p : Polynomial (AlgebraicClosure ℚ) := Polynomial.X ^ 2 - Polynomial.X + 1
  have hp : p ≠ 0 := by
    intro h
    have h0 := congrArg (fun q : Polynomial (AlgebraicClosure ℚ) => q.eval 0) h
    simp [p] at h0
  let S : Set (AlgebraicClosure ℚ) := {0, 1} ∪ {α | p.IsRoot α}
  have hS : S.Finite := ((Set.finite_singleton 1).insert 0).union
    (Polynomial.finite_setOfPred_isRoot hp)
  have hle : Real.log r / 2 ≤ zhangZagierEssentialMinimum := by
    apply le_essentialMinimum_of_finite_exceptionalSet (Real.log r / 2) S hS
    intro α hα
    have hnot : α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 - α + 1 ≠ 0 := by
      simpa [S, p, Polynomial.IsRoot, and_assoc] using hα
    exact zhangZagierHeight_lowerBound r hr hrsq α hnot.1
      (sub_ne_zero.mpr hnot.2.1.symm) hnot.2.2
  simpa only [r, div_eq_mul_inv, one_mul, mul_comm] using hle

end MathlibExt.NumberTheory.Height
