/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagier
public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumPos
public import
  MathlibExt.NumberTheory.Height.ZhangZagierBoundsZagier1993LeZhangZagierEssentialMinimum
public import
  MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumLeDresden2003

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Eval
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Doche's upper bound for the Zhang–Zagier essential minimum

For every sufficiently large power of two `N`, the symmetric polynomial `B ^ N + A ^ N`
has a root of Zhang–Zagier height at most `0.25594`. Seven Graeffe iterations certify the
Mahler measure estimate, and the values of `A / B` distinguish the roots for different `N`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Height

open Polynomial NumberField AbsoluteWanted

private noncomputable def logMeasure (p : ℤ[X]) : ℝ :=
  (p.map (Int.castRingHom ℂ)).logMahlerMeasure

private theorem map_int_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    p.map (Int.castRingHom ℂ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr hp

private theorem logMeasure_mul {p q : ℤ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    logMeasure (p * q) = logMeasure p + logMeasure q := by
  simp only [logMeasure, Polynomial.map_mul]
  apply Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
  exact mul_ne_zero (map_int_ne_zero hp) (map_int_ne_zero hq)

private theorem logMeasure_const_mul (p : ℤ[X]) (hp : p ≠ 0) {a : ℤ} (ha : IsUnit a) :
    logMeasure (C a * p) = logMeasure p := by
  rcases Int.isUnit_iff.mp ha with rfl | rfl
  · simp
  · simp only [logMeasure, Polynomial.map_mul, Polynomial.map_C]
    have hn : (Int.castRingHom ℂ) (-1) ≠ 0 := by norm_num
    rw [Polynomial.logMahlerMeasure_C_mul hn (map_int_ne_zero hp)]
    norm_num

private theorem minpoly_int_natDegree {x : AlgebraicClosure ℚ} (hx : IsIntegral ℤ x) :
    (minpoly ℤ x).natDegree = (minpoly ℚ x).natDegree := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx]
  exact ((minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ)).symm

private theorem natDegree_mul_height {x : AlgebraicClosure ℚ} (hx : IsIntegral ℤ x) :
    ((minpoly ℤ x).natDegree : ℝ) * absLogHeight₁ x = logMeasure (minpoly ℤ x) := by
  let p := primitiveIntMinpoly x
  have hp : p.aeval x = 0 := by
    apply Polynomial.aeval_primPart_eq_zero
    · intro hz
      exact minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
        (IsFractionRing.integerNormalization_eq_zero_iff.mp hz)
    · exact IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _
        (minpoly.aeval ℚ x)
  have hd : p.natDegree = (minpoly ℤ x).natDegree := by
    rw [minpoly_int_natDegree hx, primitiveIntMinpoly_natDegree]
  have he := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hx) (minpoly.isIntegrallyClosed_dvd hx hp) hd.le
  have hu : IsUnit p.leadingCoeff := (Polynomial.isPrimitive_primPart _) _ ⟨_, he⟩
  have hpos : 0 < ((minpoly ℤ x).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos hx
  rw [absLogHeight₁, absMulHeight₁_eq_mapMahlerMeasure_of_isIntegral x
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ← minpoly_int_natDegree hx]
  change _ * Real.log ((p.map (Int.castRingHom ℂ)).mahlerMeasure ^
    ((minpoly ℤ x).natDegree : ℝ)⁻¹) = _
  have hpn : p ≠ 0 := Polynomial.primPart_ne_zero _
  rw [Real.log_rpow (Polynomial.mahlerMeasure_pos_of_ne_zero (map_int_ne_zero hpn)), ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul, ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  change logMeasure p = _
  rw [he, logMeasure_const_mul _ (minpoly.ne_zero hx) hu]

private noncomputable def reflect (p : ℤ[X]) : ℤ[X] :=
  p.comp (1 - X)

private theorem aeval_reflect (p : ℤ[X]) (x : AlgebraicClosure ℚ) :
    (reflect p).aeval x = p.aeval (1 - x) := by
  simp [reflect, Polynomial.aeval_def, Polynomial.eval₂_comp]

private theorem natDegree_reflect (p : ℤ[X]) : (reflect p).natDegree = p.natDegree := by
  rw [reflect, Polynomial.natDegree_comp, Polynomial.natDegree_sub_eq_right_of_natDegree_lt
    (by simp : (1 : ℤ[X]).natDegree < X.natDegree), Polynomial.natDegree_X, mul_one]

private theorem reflect_ne_zero {p : ℤ[X]} (hp : p ≠ 0) : reflect p ≠ 0 := by
  intro h
  have he : reflect (reflect p) = p := by
    simp [reflect, Polynomial.comp_assoc, Polynomial.sub_comp]
  apply hp
  rw [h, reflect, Polynomial.zero_comp] at he
  exact he.symm

private theorem minpoly_reflect_dvd {x : AlgebraicClosure ℚ} (hx : IsIntegral ℤ x) :
    minpoly ℤ (1 - x) ∣ reflect (minpoly ℤ x) := by
  apply minpoly.isIntegrallyClosed_dvd (isIntegral_one.sub hx)
  rw [aeval_reflect, sub_sub_cancel, minpoly.aeval]

private theorem logMeasure_minpoly_reflect {x : AlgebraicClosure ℚ} (hx : IsIntegral ℤ x) :
    logMeasure (reflect (minpoly ℤ x)) = logMeasure (minpoly ℤ (1 - x)) ∧
      (minpoly ℤ (1 - x)).natDegree = (minpoly ℤ x).natDegree := by
  have hdeg : ∀ {y : AlgebraicClosure ℚ}, IsIntegral ℤ y →
      (minpoly ℤ (1 - y)).natDegree ≤ (minpoly ℤ y).natDegree := by
    intro y hy
    rw [← natDegree_reflect (minpoly ℤ y)]
    exact Polynomial.natDegree_le_of_dvd (minpoly_reflect_dvd hy)
      (reflect_ne_zero (minpoly.ne_zero hy))
  have hy : IsIntegral ℤ (1 - x) := isIntegral_one.sub hx
  have hd : (minpoly ℤ (1 - x)).natDegree = (minpoly ℤ x).natDegree :=
    le_antisymm (hdeg hx) (by simpa using hdeg hy)
  have hu : IsUnit (reflect (minpoly ℤ x)).leadingCoeff := by
    have h : (1 - X : ℤ[X]).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff_sub_of_degree_lt' (by simp : (1 : ℤ[X]).degree < X.degree)]
      simp
    have hdX : (1 - X : ℤ[X]).natDegree ≠ 0 := by
      simpa [reflect] using (natDegree_reflect (X : ℤ[X])).trans_ne (by simp)
    rw [reflect, Polynomial.leadingCoeff_comp hdX, (minpoly.monic hx).leadingCoeff, one_mul, h]
    exact (isUnit_neg_one (α := ℤ)).pow _
  have he := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hy) (minpoly_reflect_dvd hx) (by rw [natDegree_reflect, hd])
  exact ⟨he ▸ logMeasure_const_mul _ (minpoly.ne_zero hy) hu, hd⟩

private theorem lower_bound_of_roots {p : ℤ[X]} (hp : p.Monic) (H : ℝ)
    (h : ∀ x : AlgebraicClosure ℚ, p.aeval x = 0 → H ≤ zhangZagierHeight x) :
    (p.natDegree : ℝ) * H ≤ logMeasure p + logMeasure (reflect p) := by
  classical
  generalize hd : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
      by_cases hn : n = 0
      · have he : p = 1 := hp.natDegree_eq_zero.mp (hd.trans hn)
        simp [he, hn, logMeasure, reflect]
      have hmap := hp.map (algebraMap ℤ (AlgebraicClosure ℚ))
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
        (p.map (algebraMap ℤ (AlgebraicClosure ℚ))) (by
          rw [Polynomial.degree_eq_natDegree hmap.ne_zero, hp.natDegree_map, hd]
          exact_mod_cast hn)
      have hx' : p.aeval x = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hx
      have hxint : IsIntegral ℤ x := ⟨p, hp, hx'⟩
      obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hxint hx'
      have hm := minpoly.monic hxint
      have hqm : q.Monic := by
        have hlead := hp.leadingCoeff
        rw [hq, Polynomial.leadingCoeff_mul, hm.leadingCoeff, one_mul] at hlead
        exact hlead
      have hsum : (minpoly ℤ x).natDegree + q.natDegree = n := by
        rw [← hd, hq, Polynomial.natDegree_mul hm.ne_zero hqm.ne_zero]
      have hqdeg : q.natDegree < n := by have := minpoly.natDegree_pos hxint; omega
      have hqlo := ih q.natDegree hqdeg hqm (fun y hy => h y (by simp [hq, hy])) rfl
      obtain ⟨hrefl, hrefd⟩ := logMeasure_minpoly_reflect hxint
      have hmin : ((minpoly ℤ x).natDegree : ℝ) * H ≤
          logMeasure (minpoly ℤ x) + logMeasure (reflect (minpoly ℤ x)) := by
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_left (h _ hx') (Nat.cast_nonneg _)
          _ = _ := by
            rw [zhangZagierHeight, mul_add, natDegree_mul_height hxint, hrefl, ← hrefd,
              natDegree_mul_height (isIntegral_one.sub hxint)]
      have hmul : reflect p = reflect (minpoly ℤ x) * reflect q := by
        rw [hq, reflect, Polynomial.mul_comp]
        rfl
      rw [hmul, hq, logMeasure_mul hm.ne_zero hqm.ne_zero,
        logMeasure_mul (reflect_ne_zero hm.ne_zero) (reflect_ne_zero hqm.ne_zero),
        ← hsum, Nat.cast_add, add_mul]
      linarith


private def addCoeffs {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private def mulCoeffs {R : Type*} [Semiring R] : List R → List R → List R
  | [], _ => []
  | a :: as, b => addCoeffs (b.map (a * ·)) (0 :: mulCoeffs as b)

private noncomputable def polyOfCoeffs {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: as => C a + X * polyOfCoeffs as

private theorem polyOfCoeffs_add {R : Type*} [Semiring R] (a b : List R) :
    polyOfCoeffs (addCoeffs a b) = polyOfCoeffs a + polyOfCoeffs b := by
  induction a generalizing b with
  | nil => simp [polyOfCoeffs, addCoeffs]
  | cons a as ih =>
    cases b with
    | nil => simp [polyOfCoeffs, addCoeffs]
    | cons b bs =>
      simp only [addCoeffs, polyOfCoeffs, ih, C_add, mul_add]
      ac_rfl

private theorem polyOfCoeffs_smul {R : Type*} [CommSemiring R] (a : R) (b : List R) :
    polyOfCoeffs (b.map (a * ·)) = C a * polyOfCoeffs b := by
  induction b with
  | nil => simp [polyOfCoeffs]
  | cons b bs ih =>
    simp only [List.map_cons, polyOfCoeffs, ih, C_mul, mul_add]
    rw [mul_left_comm]

private theorem polyOfCoeffs_mul {R : Type*} [CommSemiring R] (a b : List R) :
    polyOfCoeffs (mulCoeffs a b) = polyOfCoeffs a * polyOfCoeffs b := by
  induction a with
  | nil => simp [mulCoeffs, polyOfCoeffs]
  | cons a as ih =>
    simp only [mulCoeffs, polyOfCoeffs_add, polyOfCoeffs_smul, polyOfCoeffs, map_zero, zero_add,
      ih, add_mul, mul_assoc]

private def powCoeffs {R : Type*} [Semiring R] (p : List R) : ℕ → List R
  | 0 => [1]
  | n + 1 => mulCoeffs (powCoeffs p n) p

private def compCoeffs {R : Type*} [Semiring R] : List R → List R → List R
  | [], _ => []
  | [a], _ => [a]
  | a :: b :: bs, q => addCoeffs [a] (mulCoeffs q (compCoeffs (b :: bs) q))

private def alternatingCoeffs {R : Type*} : List R → List R
  | [] => []
  | [a] => [a]
  | a :: _ :: as => a :: alternatingCoeffs as

private def graeffeCoeffs (p : List ℤ) : List ℤ :=
  let a := alternatingCoeffs p
  let b := alternatingCoeffs p.tail
  addCoeffs (mulCoeffs a a) (0 :: (mulCoeffs b b).map (- ·))

private def q₁ : List ℤ :=
  [1, -19, 178, -1084, 4786, -16221, 43677, -95554,
    172556, -260367, 331775, -360911, 339335, -279897, 206152,
    -138288, 86189, -50741, 28457, -15180, 7646, -3618,
    1612, -679, 269, -97, 30, -7, 1]

private def q₂ : List ℤ :=
  [1, -19, 178, -1084, 4786, -16221, 43677, -95553,
    172542, -260271, 331349, -359545, 335981, -273368, 195848,
    -124910, 71770, -37783, 18749, -9148, 4573, -2360,
    1212, -586, 255, -96, 30, -7, 1]

private def numeratorCoeffs : List ℤ :=
  eval% mulCoeffs (mulCoeffs (powCoeffs [0, 1] 14) (powCoeffs [1, -1] 11))
    (mulCoeffs (powCoeffs [1, -3, 4, -2, 1] 2)
      (mulCoeffs [1, -5, 12, -16, 13, -7, 4, -2, 1] [1, -6, 17, -27, 26, -16, 8, -3, 1]))

private def denominatorCoeffs : List ℤ :=
  eval% mulCoeffs q₁ q₂

private def numeratorOnCircle : List ℤ :=
  eval% compCoeffs numeratorCoeffs [0, 1, -1]

private def denominatorOnCircle : List ℤ :=
  eval% compCoeffs denominatorCoeffs [0, 1, -1]

private def reverseCoeffs (n : ℕ) (p : List ℤ) : List ℤ :=
  (p ++ List.replicate (n + 1 - p.length) 0).reverse

private def controlCoeffs : List ℤ :=
  addCoeffs (mulCoeffs numeratorOnCircle (reverseCoeffs 112 numeratorOnCircle))
    (mulCoeffs denominatorOnCircle (reverseCoeffs 112 denominatorOnCircle))

private def coeffNorm (p : List ℤ) : ℕ := (p.map Int.natAbs).sum

open MeasureTheory in
private theorem logMahlerMeasure_le_of_norm_eval_le {p q : ℂ[X]} (hp : p ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ ‖q.eval z‖) :
    p.logMahlerMeasure ≤ q.logMahlerMeasure := by
  rw [logMahlerMeasure_def, logMahlerMeasure_def, Real.circleAverage_def, Real.circleAverage_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_ae_restrict (by positivity)
    p.intervalIntegrable_mahlerMeasure q.intervalIntegrable_mahlerMeasure
  have hfinite : {t ∈ Set.Ico 0 (2 * Real.pi) | p.eval (circleMap 0 1 t) = 0}.Finite := by
    apply Set.Finite.of_finite_image (f := circleMap 0 1)
    · apply (Multiset.finite_toSet p.roots).subset
      rintro _ ⟨t, ht, rfl⟩
      exact Polynomial.mem_roots hp |>.mpr ht.2
    · have hi : Set.InjOn (circleMap 0 1) (Set.Ico 0 (2 * Real.pi)) :=
        injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp)
      exact hi.mono fun _ ht => ht.1
  have hne : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (2 * Real.pi)),
      p.eval (circleMap 0 1 t) ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' (by simp)]
    apply Set.Finite.measure_zero _ volume
    apply (hfinite.union (Set.finite_singleton (2 * Real.pi))).subset
    intro t ht
    change ¬ ¬ p.eval (circleMap 0 1 t) = 0 ∧ t ∈ Set.Icc 0 (2 * Real.pi) at ht
    by_cases ht' : t = 2 * Real.pi
    · exact Or.inr ht'
    · exact Or.inl ⟨⟨ht.2.1, lt_of_le_of_ne ht.2.2 ht'⟩, not_not.mp ht.1⟩
  filter_upwards [hne] with t ht
  exact Real.log_le_log (norm_pos_iff.mpr ht) (h _ (by simp [circleMap]))

private theorem logMahlerMeasure_comp_neg_X (p : ℂ[X]) :
    (p.comp (-X)).logMahlerMeasure = p.logMahlerMeasure := by
  rw [Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def,
    ← Real.circleAverage_neg_radius (f := fun z => Real.log ‖p.eval z‖) (c := 0) (R := 1)]
  simp [Real.circleAverage_def, Polynomial.eval_comp, circleMap]

private theorem logMahlerMeasure_comp_square (p : ℂ[X]) :
    (p.comp (X ^ 2)).logMahlerMeasure = p.logMahlerMeasure := by
  let f : ℝ → ℝ := fun t => Real.log ‖p.eval (circleMap 0 1 t)‖
  have hf : Function.Periodic f (2 * Real.pi) := fun t =>
    congrArg (fun z => Real.log ‖p.eval z‖) (periodic_circleMap 0 1 t)
  have hsq : ∀ t : ℝ, (circleMap 0 1 t) ^ 2 = circleMap 0 1 (2 * t) := by
    intro t
    simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X, hsq]
  change (2 * Real.pi)⁻¹ • (∫ t in (0 : ℝ)..2 * Real.pi, f (2 * t)) =
    (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, f t
  rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (2 : ℝ) ≠ 0), mul_zero]
  have he := hf.intervalIntegral_add_zsmul_eq 2 0
    (hf.intervalIntegrable₀ Real.two_pi_pos.ne' p.intervalIntegrable_mahlerMeasure)
  simp only [zero_add, zsmul_eq_mul, Int.cast_ofNat] at he
  rw [he]
  simp only [smul_eq_mul]
  ring

private theorem polyOfCoeffs_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : List R) :
    (polyOfCoeffs p).map f = polyOfCoeffs (p.map f) := by
  induction p with
  | nil => simp [polyOfCoeffs]
  | cons a p ih => simp [polyOfCoeffs, ih]

private theorem polyOfCoeffs_neg (p : List ℤ) :
    polyOfCoeffs (p.map (- ·)) = -polyOfCoeffs p := by
  induction p with
  | nil => simp [polyOfCoeffs]
  | cons a p ih =>
    simp only [List.map_cons, polyOfCoeffs, ih, C_neg]
    ring

private theorem polyOfCoeffs_split (p : List ℤ) :
    polyOfCoeffs p = (polyOfCoeffs (alternatingCoeffs p)).comp (X ^ 2) +
      X * (polyOfCoeffs (alternatingCoeffs p.tail)).comp (X ^ 2) := by
  match p with
  | [] => simp [alternatingCoeffs, polyOfCoeffs]
  | [a] => simp [alternatingCoeffs, polyOfCoeffs]
  | a :: b :: p =>
    have ih := polyOfCoeffs_split p
    simp only [List.tail_cons, alternatingCoeffs, polyOfCoeffs, Polynomial.add_comp,
      Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
    have hb : alternatingCoeffs (b :: p) = b :: alternatingCoeffs p.tail := by
      cases p <;> rfl
    rw [ih, hb]
    simp only [polyOfCoeffs, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp]
    ring

private theorem graeffe_identity (p : List ℤ) :
    (polyOfCoeffs (graeffeCoeffs p)).comp (X ^ 2) =
      polyOfCoeffs p * (polyOfCoeffs p).comp (-X) := by
  let a := polyOfCoeffs (alternatingCoeffs p)
  let b := polyOfCoeffs (alternatingCoeffs p.tail)
  simp only [graeffeCoeffs, polyOfCoeffs_add, polyOfCoeffs_mul, polyOfCoeffs,
    polyOfCoeffs_neg, map_zero, zero_add]
  change (a * a + X * -(b * b)).comp (X ^ 2) = _
  rw [polyOfCoeffs_split p]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.neg_comp,
    Polynomial.X_comp, Polynomial.comp_assoc, Polynomial.pow_comp, neg_sq]
  dsimp only [a, b]
  ring

private theorem logMeasure_graeffe (p : List ℤ) (hp : polyOfCoeffs p ≠ 0) :
    logMeasure (polyOfCoeffs (graeffeCoeffs p)) = 2 * logMeasure (polyOfCoeffs p) := by
  let f := Int.castRingHom ℂ
  have h := congrArg (Polynomial.map f) (graeffe_identity p)
  simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_neg] at h
  change (polyOfCoeffs (graeffeCoeffs p) |>.map f).comp (X ^ 2) =
    (polyOfCoeffs p |>.map f) * (polyOfCoeffs p |>.map f).comp (-X) at h
  have hnz : (polyOfCoeffs p |>.map f).comp (-X) ≠ 0 := by
    intro hz
    have := congrArg (fun q : ℂ[X] => q.comp (-X)) hz
    simp only [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp,
      neg_neg, Polynomial.comp_X, Polynomial.zero_comp] at this
    exact (map_int_ne_zero hp) this
  unfold logMeasure
  rw [← logMahlerMeasure_comp_square, h,
    logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero (map_int_ne_zero hp) hnz),
    logMahlerMeasure_comp_neg_X, two_mul]

private theorem polyOfCoeffs_graeffe_ne_zero (p : List ℤ) (hp : polyOfCoeffs p ≠ 0) :
    polyOfCoeffs (graeffeCoeffs p) ≠ 0 := by
  intro h
  have he := graeffe_identity p
  rw [h, Polynomial.zero_comp, eq_comm, mul_eq_zero] at he
  rcases he with he | he
  · exact hp he
  · have := congrArg (fun q : ℤ[X] => q.comp (-X)) he
    exact hp (by simpa [Polynomial.comp_assoc, Polynomial.neg_comp] using this)

private theorem logMeasure_graeffe_iterate (p : List ℤ) (hp : polyOfCoeffs p ≠ 0)
    (n : ℕ) :
    logMeasure (polyOfCoeffs (graeffeCoeffs^[n] p)) =
      (2 : ℝ) ^ n * logMeasure (polyOfCoeffs p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih _ (polyOfCoeffs_graeffe_ne_zero _ hp),
      logMeasure_graeffe p hp, pow_succ, mul_assoc]

private theorem coeffNorm_eval_bound (p : List ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((polyOfCoeffs p).map (Int.castRingHom ℂ)).eval z‖ ≤ (coeffNorm p : ℝ) := by
  induction p with
  | nil => simp [polyOfCoeffs, coeffNorm]
  | cons a p ih =>
    simp only [polyOfCoeffs, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, coeffNorm, List.map_cons, List.sum_cons, Nat.cast_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, one_mul]
    have ha : ‖(Int.castRingHom ℂ) a‖ = (a.natAbs : ℝ) := by
      change ‖(a : ℂ)‖ = _
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [ha]
    exact add_le_add_right ih _

private theorem logMeasure_le_log_of_bound (p : List ℤ) (hp : polyOfCoeffs p ≠ 0)
    (c : ℝ) (hc : (coeffNorm p : ℝ) ≤ c) (hcpos : 0 < c) :
    logMeasure (polyOfCoeffs p) ≤ Real.log c := by
  let q : ℂ[X] := C (c : ℂ)
  calc
    _ ≤ q.logMahlerMeasure :=
      logMahlerMeasure_le_of_norm_eval_le (map_int_ne_zero hp) fun z hz => by
        simpa [q, abs_of_pos hcpos] using (coeffNorm_eval_bound p z hz).trans hc
    _ = _ := by simp [q, logMahlerMeasure_const, abs_of_pos hcpos]

private theorem polyOfCoeffs_append {R : Type*} [Semiring R] (p q : List R) :
    polyOfCoeffs (p ++ q) = polyOfCoeffs p + X ^ p.length * polyOfCoeffs q := by
  induction p with
  | nil => simp [polyOfCoeffs]
  | cons a p ih =>
    simp only [List.cons_append, List.length_cons, polyOfCoeffs, ih, mul_add, pow_succ']
    simp only [mul_assoc, add_assoc]

private theorem polyOfCoeffs_replicate_zero {R : Type*} [Semiring R] (n : ℕ) :
    polyOfCoeffs (List.replicate n (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, polyOfCoeffs, ih]

private theorem eval_polyOfCoeffs_reverse (p : List ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    ((polyOfCoeffs p.reverse).map (Int.castRingHom ℂ)).eval z =
      z ^ (p.length - 1) * (starRingEnd ℂ) (((polyOfCoeffs p).map (Int.castRingHom ℂ)).eval z) := by
  have hunit : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj]
    have hnorm : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
    simp [hnorm]
  induction p with
  | nil => simp [polyOfCoeffs]
  | cons a p ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [polyOfCoeffs]
    rw [List.reverse_cons, polyOfCoeffs_append]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      List.length_reverse, List.length_cons, Nat.add_sub_cancel, polyOfCoeffs,
      Polynomial.map_C, Polynomial.eval_intCast, mul_zero, add_zero, map_add, map_mul,
      Int.coe_castRingHom, map_intCast] at ih ⊢
    rw [ih]
    have hstep : z ^ (p.length + 1) * (starRingEnd ℂ) z = z ^ p.length := by
      rw [pow_succ, mul_assoc, hunit, mul_one]
    simp only [mul_add, ← mul_assoc] at *
    rw [hstep]
    ring

private theorem eval_reverseCoeffs (p : List ℤ) (h : p.length ≤ 113)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ((polyOfCoeffs (reverseCoeffs 112 p)).map (Int.castRingHom ℂ)).eval z =
      z ^ 112 * (starRingEnd ℂ) (((polyOfCoeffs p).map (Int.castRingHom ℂ)).eval z) := by
  rw [reverseCoeffs, eval_polyOfCoeffs_reverse _ z hz]
  rw [polyOfCoeffs_append, polyOfCoeffs_replicate_zero, mul_zero, add_zero]
  have he : (p ++ List.replicate (112 + 1 - p.length) (0 : ℤ)).length - 1 = 112 := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [he]

private noncomputable def A : ℤ[X] := polyOfCoeffs numeratorOnCircle
private noncomputable def B : ℤ[X] := polyOfCoeffs denominatorOnCircle
private noncomputable def R : ℤ[X] := polyOfCoeffs controlCoeffs

private theorem control_norm (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(R.map (Int.castRingHom ℂ)).eval z‖ =
      ‖(A.map (Int.castRingHom ℂ)).eval z‖ ^ 2 + ‖(B.map (Int.castRingHom ℂ)).eval z‖ ^ 2 := by
  unfold R controlCoeffs
  simp only [polyOfCoeffs_add, polyOfCoeffs_mul, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.eval_add, Polynomial.eval_mul]
  rw [eval_reverseCoeffs _ (by decide) z hz, eval_reverseCoeffs _ (by decide) z hz]
  let a := (A.map (Int.castRingHom ℂ)).eval z
  let b := (B.map (Int.castRingHom ℂ)).eval z
  change ‖a * (z ^ 112 * (starRingEnd ℂ) a) + b * (z ^ 112 * (starRingEnd ℂ) b)‖ = ‖a‖ ^ 2 + ‖b‖ ^ 2
  have h : a * (z ^ 112 * (starRingEnd ℂ) a) + b * (z ^ 112 * (starRingEnd ℂ) b) =
      z ^ 112 * (a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b) := by ring
  rw [h, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
    ← Complex.sq_norm, ← Complex.sq_norm]

private theorem coeff_polyOfCoeffs {R : Type*} [Semiring R] (p : List R) (n : ℕ) :
    (polyOfCoeffs p).coeff n = p[n]?.getD 0 := by
  induction p generalizing n with
  | nil => simp [polyOfCoeffs]
  | cons a p ih =>
    cases n with
    | zero => simp [polyOfCoeffs]
    | succ n => simp [polyOfCoeffs, ih, Polynomial.coeff_X_mul]

private theorem natDegree_polyOfCoeffs_le {R : Type*} [Semiring R] (p : List R) (n : ℕ)
    (h : p.length ≤ n + 1) : (polyOfCoeffs p).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_polyOfCoeffs, List.getElem?_eq_none (by omega)]
  rfl

private theorem monic_polyOfCoeffs {R : Type*} [Semiring R] [Nontrivial R]
    (p : List R) (n : ℕ) (h : p.length ≤ n + 1) (hc : p[n]?.getD 0 = 1) :
    (polyOfCoeffs p).Monic ∧ (polyOfCoeffs p).natDegree = n := by
  have he : (polyOfCoeffs p).coeff n = 1 := (coeff_polyOfCoeffs p n).trans hc
  have hd := le_antisymm (natDegree_polyOfCoeffs_le p n h)
    (Polynomial.le_natDegree_of_ne_zero (he.trans_ne one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, he], hd⟩

private theorem B_monic_degree : B.Monic ∧ B.natDegree = 112 :=
  monic_polyOfCoeffs _ _ (by decide) (by decide)

private theorem A_degree : A.natDegree ≤ 98 :=
  natDegree_polyOfCoeffs_le _ _ (by decide)

private def packCoeffs (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + base * packCoeffs base p

private theorem packCoeffs_eq_eval (base : ℤ) (p : List ℤ) :
    packCoeffs base p = (polyOfCoeffs p).eval base := by
  induction p with
  | nil => simp [packCoeffs, polyOfCoeffs]
  | cons a p ih => simp [packCoeffs, polyOfCoeffs, ih]

private theorem quadratic_comp_eq (p q : List ℤ)
    (hp : p.length ≤ 57) (hq : q.length ≤ 113)
    (he : (List.range 113).all fun i =>
      packCoeffs i q == packCoeffs ((i : ℤ) * (1 - i)) p) :
    polyOfCoeffs q = (polyOfCoeffs p).comp (X * (1 - X)) := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range 113)
    (v := (Nat.cast : ℕ → ℤ)) Nat.cast_injective.injOn
  · rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt <| WithBot.coe_lt_coe.mpr <|
      (natDegree_polyOfCoeffs_le q 112 hq).trans_lt (by decide)
  · rw [Finset.card_range]
    apply Polynomial.degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    rw [Polynomial.natDegree_comp]
    have hd : (X * (1 - X) : ℤ[X]).natDegree ≤ 2 := by
      calc
        _ ≤ (X : ℤ[X]).natDegree + (1 - X : ℤ[X]).natDegree := Polynomial.natDegree_mul_le
        _ = 2 := by
          have hX : (1 - X : ℤ[X]).natDegree = 1 := by
            simpa [reflect] using natDegree_reflect (X : ℤ[X])
          simp [hX]
    exact (Nat.mul_le_mul (natDegree_polyOfCoeffs_le p 56 hp) hd).trans_lt (by decide)
  · intro i hi
    have h := List.all_eq_true.mp he i (List.mem_range.mpr (Finset.mem_range.mp hi))
    simpa [packCoeffs_eq_eval, Polynomial.eval_comp] using beq_iff_eq.mp h

private theorem A_comp : A = (polyOfCoeffs numeratorCoeffs).comp (X * (1 - X)) :=
  quadratic_comp_eq _ _ (by decide) (by decide) (by decide +kernel)

private theorem B_comp : B = (polyOfCoeffs denominatorCoeffs).comp (X * (1 - X)) :=
  quadratic_comp_eq _ _ (by decide) (by decide) (by decide +kernel)

private def bezoutCoeffs : List (ZMod 2) :=
  addCoeffs
    (mulCoeffs [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1,
      0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1]
      (numeratorCoeffs.map (Int.castRingHom (ZMod 2))))
    (mulCoeffs [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
      1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1]
      (denominatorCoeffs.map (Int.castRingHom (ZMod 2))))

private theorem no_common_root_base (x : AlgebraicClosure ℚ)
    (ha : (polyOfCoeffs numeratorCoeffs).aeval x = 0)
    (hb : (polyOfCoeffs denominatorCoeffs).aeval x = 0) : False := by
  have hbmonic := (monic_polyOfCoeffs denominatorCoeffs 56 (by decide) (by decide)).1
  have hx : IsIntegral ℤ x := ⟨_, hbmonic, hb⟩
  let f := Int.castRingHom (ZMod 2)
  have hB := map_dvd f (minpoly.isIntegrallyClosed_dvd hx hb)
  have hA := map_dvd f (minpoly.isIntegrallyClosed_dvd hx ha)
  rw [polyOfCoeffs_map] at hA hB
  have hsum : (minpoly ℤ x).map f ∣ polyOfCoeffs bezoutCoeffs := by
    unfold bezoutCoeffs
    rw [polyOfCoeffs_add, polyOfCoeffs_mul, polyOfCoeffs_mul]
    exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)
  have hbz : bezoutCoeffs = 1 :: List.replicate (bezoutCoeffs.length - 1) 0 := by decide +kernel
  rw [hbz, polyOfCoeffs, polyOfCoeffs_replicate_zero, mul_zero, add_zero, C_1] at hsum
  have hd := Polynomial.natDegree_le_of_dvd hsum one_ne_zero
  rw [(minpoly.monic hx).natDegree_map, Polynomial.natDegree_one] at hd
  exact (minpoly.natDegree_pos hx).not_ge hd

private theorem no_common_root (x : AlgebraicClosure ℚ)
    (ha : A.aeval x = 0) (hb : B.aeval x = 0) : False := by
  rw [A_comp, Polynomial.aeval_comp] at ha
  rw [B_comp, Polynomial.aeval_comp] at hb
  exact no_common_root_base _ ha hb

private theorem reflect_comp (p : ℤ[X]) :
    reflect (p.comp (X * (1 - X))) = p.comp (X * (1 - X)) := by
  simp [reflect, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.sub_comp, mul_comm]

private theorem reflect_A : reflect A = A := by
  rw [A_comp, reflect_comp]

private theorem reflect_B : reflect B = B := by
  rw [B_comp, reflect_comp]

private theorem R_ne_zero : R ≠ 0 := by
  intro hr
  have h := control_norm 1 (by simp)
  rw [hr] at h
  have hb : (B.map (Int.castRingHom ℂ)).eval 1 = 1 := by
    rw [B_comp, Polynomial.map_comp, Polynomial.eval_comp]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_self, mul_zero]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_polyOfCoeffs]
    norm_num [show denominatorCoeffs[0]?.getD 0 = 1 by decide]
  rw [hb] at h
  simp only [Polynomial.map_zero, Polynomial.eval_zero, norm_zero, norm_one, one_pow] at h
  nlinarith [sq_nonneg ‖(A.map (Int.castRingHom ℂ)).eval 1‖]

private theorem polyOfCoeffs_graeffe_iterate_ne_zero (p : List ℤ)
    (hp : polyOfCoeffs p ≠ 0) (n : ℕ) :
    polyOfCoeffs (graeffeCoeffs^[n] p) ≠ 0 := by
  induction n generalizing p with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih _ (polyOfCoeffs_graeffe_ne_zero _ hp)

private theorem control_logMeasure_le
    (control_certificate : coeffNorm (graeffeCoeffs^[7] controlCoeffs) < 2 ^ 5290) :
    logMeasure R ≤ (5290 / 128 : ℝ) * Real.log 2 := by
  have hc : (coeffNorm (graeffeCoeffs^[7] controlCoeffs) : ℝ) ≤ (2 : ℝ) ^ 5290 := by
    exact_mod_cast control_certificate.le
  have h := logMeasure_le_log_of_bound _ (polyOfCoeffs_graeffe_iterate_ne_zero _ R_ne_zero 7)
    _ hc (by positivity)
  rw [logMeasure_graeffe_iterate _ R_ne_zero, Real.log_pow] at h
  change (2 : ℝ) ^ 7 * logMeasure R ≤ _ at h
  norm_num at h
  linarith

-- Each intermediate vector is checked against the preceding Graeffe step.
private def graeffeStage0 : List ℤ := eval% controlCoeffs
private def graeffeStage1 : List ℤ := eval% graeffeCoeffs graeffeStage0
private def graeffeStage2 : List ℤ := eval% graeffeCoeffs graeffeStage1
private def graeffeStage3 : List ℤ := eval% graeffeCoeffs graeffeStage2
private def graeffeStage4 : List ℤ := eval% graeffeCoeffs graeffeStage3
private def graeffeStage5 : List ℤ := eval% graeffeCoeffs graeffeStage4
private def graeffeStage6 : List ℤ := eval% graeffeCoeffs graeffeStage5
private def graeffeStage7 : List ℤ := eval% graeffeCoeffs graeffeStage6

set_option maxHeartbeats 1500000 in
-- The kernel checks seven products of degree-112 polynomials with large coefficients.
set_option maxRecDepth 4096 in
private theorem control_certificate :
    coeffNorm (graeffeCoeffs^[7] controlCoeffs) < 2 ^ 5290 := by
  have h0 : controlCoeffs = graeffeStage0 := by decide +kernel
  have h1 : graeffeCoeffs graeffeStage0 = graeffeStage1 := by decide +kernel
  have h2 : graeffeCoeffs graeffeStage1 = graeffeStage2 := by decide +kernel
  have h3 : graeffeCoeffs graeffeStage2 = graeffeStage3 := by decide +kernel
  have h4 : graeffeCoeffs graeffeStage3 = graeffeStage4 := by decide +kernel
  have h5 : graeffeCoeffs graeffeStage4 = graeffeStage5 := by decide +kernel
  have h6 : graeffeCoeffs graeffeStage5 = graeffeStage6 := by decide +kernel
  have h7 : graeffeCoeffs graeffeStage6 = graeffeStage7 := by decide +kernel
  rw [h0]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

private noncomputable def witnessPoly (n : ℕ) : ℤ[X] :=
  B ^ (2 ^ (n + 10)) + A ^ (2 ^ (n + 10))

private theorem witnessPoly_monic_degree (n : ℕ) :
    (witnessPoly n).Monic ∧ (witnessPoly n).natDegree = 112 * 2 ^ (n + 10) := by
  obtain ⟨hb, hd⟩ := B_monic_degree
  have hdeg : (A ^ (2 ^ (n + 10))).natDegree < (B ^ (2 ^ (n + 10))).natDegree := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hd]
    exact Nat.mul_lt_mul_of_pos_left (A_degree.trans_lt (by decide : 98 < 112)) (by positivity)
  constructor
  · unfold witnessPoly Polynomial.Monic
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hdeg)]
    exact (hb.pow _).leadingCoeff
  · rw [witnessPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg,
      Polynomial.natDegree_pow, hd, Nat.mul_comm]

private theorem reflect_witnessPoly (n : ℕ) : reflect (witnessPoly n) = witnessPoly n := by
  unfold witnessPoly reflect
  rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.pow_comp]
  change reflect B ^ _ + reflect A ^ _ = _
  rw [reflect_B, reflect_A]

private theorem logMeasure_witnessPoly_le (n : ℕ) :
    2 * logMeasure (witnessPoly n) ≤
      2 * Real.log 2 + (2 ^ (n + 10) : ℕ) * logMeasure R := by
  let N : ℕ := 2 ^ (n + 10)
  let f := Int.castRingHom ℂ
  let p := (witnessPoly n).map f
  let r := R.map f
  have hp : p ≠ 0 := map_int_ne_zero (witnessPoly_monic_degree n).1.ne_zero
  have hr : r ≠ 0 := map_int_ne_zero R_ne_zero
  have hn : ∀ z : ℂ, ‖z‖ = 1 → ‖(p ^ 2).eval z‖ ≤ ‖(C 4 * r ^ N).eval z‖ := by
    intro z hz
    let a := ‖(A.map f).eval z‖
    let b := ‖(B.map f).eval z‖
    have hR : ‖r.eval z‖ = a ^ 2 + b ^ 2 := control_norm z hz
    have hsum : ‖p.eval z‖ ≤ 2 * (max a b) ^ N := by
      simp only [p, witnessPoly, ← show 2 ^ (n + 10) = N from rfl,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_pow]
      calc
        _ ≤ b ^ N + a ^ N := by
          simpa only [norm_pow] using norm_add_le ((B.map f).eval z ^ N) ((A.map f).eval z ^ N)
        _ ≤ _ := by
          rw [two_mul]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    have hmax : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [max_eq_left hba]; exact le_add_of_nonneg_right (sq_nonneg _)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, norm_mul, norm_pow]
    rw [hR, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc
      _ ≤ (2 * (max a b) ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum _
      _ = 4 * ((max a b) ^ 2) ^ N := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hmax _) (by norm_num)
  have he := logMahlerMeasure_le_of_norm_eval_le (pow_ne_zero 2 hp) hn
  have hpow : ∀ k : ℕ, (r ^ k).logMahlerMeasure = k * r.logMahlerMeasure := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, logMahlerMeasure_mul_eq_add_logMahlerMeasure
        (mul_ne_zero (pow_ne_zero _ hr) hr), ih, Nat.cast_succ, add_mul, one_mul]
  rw [pow_two, logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero hp hp),
    logMahlerMeasure_C_mul (by norm_num) (pow_ne_zero _ hr), hpow,
    show ‖(4 : ℂ)‖ = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, ← two_mul] at he
  exact he

private theorem root_ratio {n : ℕ} {x : AlgebraicClosure ℚ}
    (hx : (witnessPoly n).aeval x = 0) :
    (A.aeval x / B.aeval x) ^ (2 ^ (n + 10)) = -1 := by
  simp only [witnessPoly, map_add, map_pow] at hx
  have hB : B.aeval x ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by positivity), zero_add] at hx
    exact no_common_root x (by_contra fun h => (pow_ne_zero _ h) hx) hb
  rw [div_pow, div_eq_iff (pow_ne_zero _ hB)]
  rw [neg_one_mul, eq_neg_iff_add_eq_zero, add_comm]
  exact hx

private theorem witness_roots_disjoint {n m : ℕ} (hnm : n < m) (x : AlgebraicClosure ℚ)
    (hn : (witnessPoly n).aeval x = 0) (hm : (witnessPoly m).aeval x = 0) : False := by
  let y := A.aeval x / B.aeval x
  have hn' : y ^ (2 ^ (n + 10)) = -1 := root_ratio hn
  have hm' : y ^ (2 ^ (m + 10)) = -1 := root_ratio hm
  have hle : n + 10 ≤ m + 10 := by omega
  have hadd := Nat.add_sub_of_le hle
  have heven : Even (2 ^ (m + 10 - (n + 10))) := by
    exact Nat.even_pow.mpr ⟨by decide, by omega⟩
  have hone : y ^ (2 ^ (m + 10)) = 1 := by
    nth_rw 1 [← hadd]
    rw [Nat.pow_add, pow_mul, hn', heven.neg_one_pow]
  rw [hm'] at hone
  norm_num at hone

private theorem exists_bounded_witness
    (hcontrol : logMeasure R ≤ (5290 / 128 : ℝ) * Real.log 2) (n : ℕ) :
    ∃ x : AlgebraicClosure ℚ,
      (witnessPoly n).aeval x = 0 ∧ zhangZagierHeight x ≤ 0.25594 := by
  by_contra! h
  have hlo := lower_bound_of_roots (witnessPoly_monic_degree n).1 (0.25594 : ℝ)
    (fun x hx => (h x hx).le)
  rw [reflect_witnessPoly, (witnessPoly_monic_degree n).2, Nat.cast_mul, ← two_mul] at hlo
  have hhi := logMeasure_witnessPoly_le n
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hR : logMeasure R ≤ (28.6465 : ℝ) := by
    linarith
  have hn : (1024 : ℝ) ≤ (↑(2 ^ (n + 10) : ℕ) : ℝ) := by
    exact_mod_cast (show 1024 ≤ 2 ^ (n + 10) by
      rw [Nat.pow_add]
      have hpow : 0 < 2 ^ n := by positivity
      omega)
  nlinarith [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (2 ^ (n + 10))),
    logMeasure_witnessPoly_le n]

/-- Doche's 2001 upper bound from *On the spectrum of the Zhang-Zagier height*.

Source: Christophe Doche, “On the spectrum of the Zhang-Zagier height,” Math. Comp. 70
(2001), no. 233, 419–430; also recorded in teorth/optimizationproblems,
`constants/82a.md`.
-/
public theorem zhangZagierEssentialMinimum_le_doche2001Spectrum :
    zhangZagierEssentialMinimum ≤ 0.25594 := by
  classical
  choose x hx hh using exists_bounded_witness (control_logMeasure_le control_certificate)
  have hInjective : Function.Injective x := by
    intro n m he
    rcases lt_trichotomy n m with hn | h | hm
    · exact (witness_roots_disjoint hn (x n) (hx n) (he ▸ hx m)).elim
    · exact h
    · exact (witness_roots_disjoint hm (x m) (hx m) (he.symm ▸ hx n)).elim
  apply csSup_le ⟨-1, isZhangZagierFiniteThreshold_of_neg (by norm_num)⟩
  intro H hH
  by_contra! hlt
  have hsubset : Set.range x ⊆ zhangZagierSublevelSet H := by
    rintro _ ⟨n, rfl⟩
    exact (hh n).trans hlt.le
  exact (Set.infinite_range_of_injective hInjective).not_finite (hH.subset hsubset)

end MathlibExt.NumberTheory.Height
