/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The monic polynomial of smallest integral absolute value

Alternating ordinary interval integrals at the second-kind Chebyshev zeros give a linear
functional which vanishes on every lower-degree perturbation of the minimizing polynomial.
-/

public noncomputable section
namespace Polynomial.Chebyshev
namespace IntegralMinimum
open Real Finset intervalIntegral

private def angle (N j : ℕ) : ℝ := j * π / N
private def x (N j : ℕ) := cos (angle N j)
private def s (j : ℕ) : ℝ := (-1) ^ j
private lemma ss (j : ℕ) : s j * s j = 1 := by simp [s, ← mul_pow]
private lemma succ_s (j : ℕ) : s (j + 1) = -s j := by simp [s, pow_succ]
private lemma arc {N : ℕ} (hp : 0 < N) {j : ℕ} (hj : j ≤ N) :
    angle N j ∈ Set.Icc 0 π := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hp
  refine ⟨by dsimp [angle]; positivity, (div_le_iff₀ h).mpr ?_⟩
  simpa [mul_comm π] using mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ≤ N) pi_pos.le

private lemma desc {N i j : ℕ} (hi : i < j) (hj : j ≤ N) : x N j < x N i := by
  have hp : 0 < N := by omega
  apply cos_lt_cos_of_nonneg_of_le_pi (arc hp (hi.le.trans hj)).1 (arc hp hj).2
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hi) pi_pos)
    (by exact_mod_cast hp)

private def L (N : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ j ∈ range N, s j * ∫ t in x N (j + 1)..x N j, p.eval t
  map_add' p q := by
    simp only [eval_add, integral_add (p.differentiable.continuous.intervalIntegrable ..)
      (q.differentiable.continuous.intervalIntegrable ..),
      mul_add, sum_add_distrib]
  map_smul' a p := by
    simp [eval_smul, smul_eq_mul, integral_const_mul, mul_left_comm, mul_sum]

private lemma primitive (m : ℕ) (a b : ℝ) :
    ((m : ℝ) + 1) * (∫ t in a..b, (U ℝ m).eval t) =
      (T ℝ (m + 1)).eval b - (T ℝ (m + 1)).eval a := by
  rw [← integral_const_mul]
  apply integral_eq_sub_of_hasDerivAt
  · intro t _; convert (T ℝ ((m : ℤ) + 1)).hasDerivAt t using 1
    simp [T_derivative_eq_U]
  · exact (continuous_const.mul (U ℝ m).differentiable.continuous).intervalIntegrable a b

private lemma weighted_diff (a b : ℝ) :
    (1 + cos b) * (cos a - cos (a + b)) = sin b * (sin a + sin (a + b)) := by
  rw [cos_add, sin_add]; linear_combination -(cos a) * (sin_sq_add_cos_sq b)

private lemma signed_cos_sum {N m : ℕ} (hm : m < N) :
    ∑ j ∈ range N, s j * (cos (m * angle N j) - cos (m * angle N (j + 1))) = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let b := m * π / (N : ℝ)
  have hb : b < π := (div_lt_iff₀ hn).mpr (by
    simpa [mul_comm π] using mul_lt_mul_of_pos_right (by exact_mod_cast hm : (m : ℝ) < N) pi_pos)
  have dpos : 0 < 1 + cos b := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ b by dsimp [b]; positivity) le_rfl hb
    rw [cos_pi] at h; linarith
  have arg (j : ℕ) : m * angle N j = j * b := by dsimp [angle, b]; ring
  simp_rw [arg]; apply mul_left_cancel₀ dpos.ne'; rw [mul_zero, mul_sum]
  let v (j : ℕ) := s j * sin (j * b) * sin b
  have e (j : ℕ) : (1 + cos b) * (s j * (cos (j * b) - cos ((j + 1 : ℕ) * b))) =
      v j - v (j + 1) := by
    dsimp [v]; rw [succ_s]; push_cast; simp only [add_mul, one_mul]
    linear_combination (s j) * weighted_diff (j * b) b
  simp_rw [e]; have tel := sum_range_sub v N
  have en : (N : ℝ) * b = m * π := by dsimp [b]; field_simp
  have a : v 0 = 0 := by simp [v]
  have c : v N = 0 := by simp [v, en, sin_nat_mul_pi]
  rw [sum_sub_distrib] at tel ⊢; linarith

private lemma kills_U {N m : ℕ} (hm : m + 1 < N) : L N (U ℝ m) = 0 := by
  change (∑ j ∈ range N, s j * _) = 0
  apply mul_left_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0); rw [mul_zero, mul_sum]
  convert signed_cos_sum hm using 1; apply sum_congr rfl; intro j _
  rw [mul_left_comm, primitive]; simp [x, T_real_cos]

private lemma lower {N : ℕ} (p : ℝ[X]) (hp : p.degree < (↑(N - 1) : WithBot ℕ)) : L N p = 0 := by
  let seq : Polynomial.Sequence ℝ := ⟨fun i ↦ U ℝ i, degree_U_natCast ℝ⟩
  have e := seq.span_degreeLT (m := N - 1) (fun i _ ↦ isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (seq.ne_zero i)))
  have sub : Submodule.span ℝ (seq '' Set.Iio (N - 1)) ≤ LinearMap.ker (L N) := by
    apply Submodule.span_le.mpr; rintro _ ⟨k, hk, rfl⟩
    exact kills_U (by change k < N - 1 at hk; omega)
  apply sub; rw [e, mem_degreeLT]; exact hp

private lemma at_top (n : ℕ) : L (n + 1) (U ℝ n) = 2 := by
  let N := n + 1
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have ev (j : ℕ) : (T ℝ ((n : ℤ) + 1)).eval (x N j) = s j := by
    rw [x, T_real_cos]; push_cast
    have e : (N : ℝ) * angle N j = j * π := by dsimp [angle]; field_simp
    simp only [N, Nat.cast_add, Nat.cast_one] at e; rw [e, cos_nat_mul_pi]; rfl
  change (∑ j ∈ range N, s j * _) = 2
  apply mul_left_cancel₀ hn; rw [mul_sum]
  calc
    _ = ∑ _j ∈ range N, (2 : ℝ) := by
      apply sum_congr rfl; intro j _; rw [show (N : ℝ) = (n : ℝ) + 1 by simp [N]]
      rw [mul_left_comm, primitive, ev, ev, succ_s]; nlinarith only [ss j]
    _ = _ := by simp

private lemma sign_inside {n j : ℕ} (hj : j < n + 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (x (n + 1) (j + 1)) (x (n + 1) j)) :
    0 ≤ s j * (U ℝ n).eval t := by
  let N := n + 1; let θ := arccos t
  have hn : (0 : ℝ) < N := by dsimp [N]; positivity
  have ta : -1 < t := (neg_one_le_cos _).trans_lt ht.1
  have tb : t < 1 := ht.2.trans_le (cos_le_one _)
  have left : angle N j < θ := by
    have e := arccos_lt_arccos ta.le ht.2 (cos_le_one _)
    simpa [x, arccos_cos (arc (Nat.succ_pos n) hj.le).1 (arc (Nat.succ_pos n) hj.le).2] using e
  have right : θ < angle N (j + 1) := by
    have e := arccos_lt_arccos (neg_one_le_cos _) ht.1 tb.le
    simpa [x, arccos_cos (arc (Nat.succ_pos n) hj).1 (arc (Nat.succ_pos n) hj).2] using e
  have a := (div_lt_iff₀ hn).mp left; have b := (lt_div_iff₀ hn).mp right
  push_cast at b
  have hsin : 0 ≤ sin (N * θ - j * π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have eq := sin_add_nat_mul_pi (N * θ - j * π) j; rw [sub_add_cancel] at eq
  have uv := U_real_cos θ (n : ℤ); push_cast at uv
  rw [show cos θ = t from cos_arccos ta.le tb.le] at uv
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr tb) (arccos_lt_pi.mpr ta)
  have vv : (U ℝ n).eval t * sin θ = s j * sin (N * θ - j * π) :=
    uv.trans (by simpa [N, s] using eq)
  apply (mul_nonneg_iff_of_pos_right st).mp
  calc
    0 ≤ sin (N * θ - j * π) := hsin
    _ = (s j * (U ℝ n).eval t) * sin θ := by
      rw [mul_assoc, vv, ← mul_assoc, ss, one_mul]

private def mass (N j : ℕ) (p : ℝ[X]) := ∫ t in x N (j + 1)..x N j, |p.eval t|
private def piece (N j : ℕ) (p : ℝ[X]) := s j * ∫ t in x N (j + 1)..x N j, p.eval t
private def norm₁ (p : ℝ[X]) := ∫ t in (-1 : ℝ)..1, |p.eval t|
private lemma total {N : ℕ} (hn : 0 < N) (p : ℝ[X]) :
    ∑ j ∈ range N, mass N j p = norm₁ p := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e := sum_integral_adjacent_intervals (a := x N) (n := N) (μ := MeasureTheory.volume)
    (fun _ _ ↦ p.differentiable.continuous.abs.intervalIntegrable ..)
  have first : x N 0 = 1 := by simp [x, angle]
  have last : x N N = -1 := by simp [x, angle, hN]
  simp only [first, last] at e
  have step (j : ℕ) : mass N j p = -(∫ t in x N j..x N (j+1), |p.eval t|) :=
    integral_symm _ _
  simp_rw [step]; rw [sum_neg_distrib, e, ← integral_symm]; rfl

private lemma point_le (j : ℕ) (y : ℝ) : s j * y ≤ |y| := by
  apply le_trans (le_abs_self _); simp [s, abs_mul]

private lemma domination {N j : ℕ} (hj : j < N) (p : ℝ[X]) : piece N j p ≤ mass N j p := by
  rw [piece, ← integral_const_mul]; apply integral_mono_on (desc (Nat.lt_succ_self j) hj).le
    ((continuous_const.mul p.differentiable.continuous).intervalIntegrable ..)
    (p.differentiable.continuous.abs.intervalIntegrable ..)
  exact fun t _ ↦ point_le j _

private lemma norm_U (n : ℕ) : norm₁ (U ℝ n) = 2 := by
  rw [← total (Nat.succ_pos n), ← at_top n]; change _ = ∑ j ∈ range (n + 1), piece _ j _
  apply sum_congr rfl; intro j hj; have lt := mem_range.mp hj
  rw [mass, piece, ← integral_const_mul]
  apply integral_congr_Ioo_of_le (desc (Nat.lt_succ_self j) lt).le
  intro t ht
  have pos := sign_inside lt ht
  calc
    _ = |s j * (U ℝ n).eval t| := by simp [s, abs_mul]
    _ = _ := abs_of_nonneg pos

private lemma rigid {N : ℕ} (hn : 0 < N) (p : ℝ[X]) (hp : L N p = norm₁ p)
    {j : ℕ} (hj : j + 1 < N) : p.eval (x N (j + 1)) = 0 := by
  have sum0 : ∑ i ∈ range N, (mass N i p - piece N i p) = 0 := by
    rw [sum_sub_distrib, total hn]; exact sub_eq_zero.mpr hp.symm
  have each := (sum_eq_zero_iff_of_nonneg
    (fun i hi ↦ sub_nonneg.mpr (domination (mem_range.mp hi) p))).mp sum0
  have equal (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ Set.Icc (x N (i + 1)) (x N i)) :
      s i * p.eval t = |p.eval t| := by
    apply le_antisymm (point_le ..); by_contra! less
    have strict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (desc (Nat.lt_succ_self i) hi) (continuous_const.mul p.differentiable.continuous).continuousOn
      p.differentiable.continuous.abs.continuousOn (fun t _ ↦ point_le i (p.eval t)) ⟨t, ht, less⟩
    simp only [Pi.mul_apply, integral_const_mul] at strict
    exact strict.ne (sub_eq_zero.mp (each i (mem_range.mpr hi))).symm
  have a := equal j (by omega) (x N (j + 1)) ⟨le_rfl, (desc (Nat.lt_succ_self j) hj.le).le⟩
  have b := equal (j + 1) hj (x N (j + 1)) ⟨(desc (Nat.lt_succ_self _) hj).le, le_rfl⟩
  rw [succ_s, neg_mul] at b; exact abs_eq_zero.mp (by linarith only [a, b])

private def Q (n : ℕ) := ((2 : ℝ) ^ n)⁻¹ • U ℝ n
private lemma monic_Q (n : ℕ) : (Q n).Monic := by
  simp [Monic, Q, smul_eq_C_mul, leadingCoeff_mul]
private lemma degree_Q (n : ℕ) : (Q n).degree = n := by
  rw [Q, smul_eq_C_mul, degree_C_mul (by positivity), degree_U_natCast]
private lemma norm_Q (n : ℕ) : norm₁ (Q n) = 2 / 2 ^ n := by
  dsimp [norm₁, Q]
  simp_rw [eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹)]
  rw [integral_const_mul]; change _ * norm₁ (U ℝ n) = _; rw [norm_U]; ring
private lemma value (n : ℕ) : L (n + 1) (Q n) = 2 / 2 ^ n := by
  rw [Q, map_smul, at_top, smul_eq_mul]; ring

end IntegralMinimum
open IntegralMinimum Finset in
/-- **Monic polynomials of smallest integral absolute value on an interval.** Among the real
monic polynomials $P$ of degree $n$, the minimum of $\int_{-1}^1 |P(x)|\,dx$ is $2/2^n$.
The unique minimizer is $2^{-n}U_n$, where $U_n$ is the Chebyshev polynomial of the second
kind. This includes the monic constant $1$ when $n=0$.

Source: E. Talvila, *Higher order corrected trapezoidal rules in Lebesgue and Alexiewicz spaces*,
[arXiv:1604.08643v1](https://arxiv.org/pdf/1604.08643v1), proof of Corollary 2.5, p. 6,
for the normalized minimizer and the integral of $|U_n|$, with references [3], [11] and [21].
See also Lemma 3.1(g), p. 9, for uniqueness. The degree-zero case is proved here. -/
theorem monic_integral_abs_minimum (n : ℕ) :
    let q := ((2 : ℝ) ^ n)⁻¹ • U ℝ n
    q.Monic ∧ q.natDegree = n ∧ ∀ p : ℝ[X], p.Monic → p.natDegree = n →
      let I := ∫ t in (-1 : ℝ)..1, |p.eval t|
      2 / (2 : ℝ) ^ n ≤ I ∧ (I = 2 / (2 : ℝ) ^ n ↔ p = q) := by
  refine ⟨monic_Q n, natDegree_eq_of_degree_eq_some (degree_Q n), ?_⟩
  intro p pm pd
  have deg : p.degree = n := (degree_eq_natDegree pm.ne_zero).trans (by rw [pd])
  have lt := degree_sub_lt_left (deg.trans (degree_Q n).symm) pm.ne_zero
    (pm.trans (monic_Q n).symm)
  rw [deg] at lt
  have kill : L (n + 1) (p - Q n) = 0 := lower _ (by simpa using lt)
  rw [map_sub, sub_eq_zero, value] at kill
  have ub := sum_le_sum (s := range (n + 1)) (fun j hj ↦ domination (mem_range.mp hj) p)
  rw [total (Nat.succ_pos n)] at ub; change L (n + 1) p ≤ norm₁ p at ub
  refine ⟨kill ▸ ub, ?_, ?_⟩
  · intro eq; change norm₁ p = _ at eq
    change p = Q n; apply sub_eq_zero.mp; by_contra nz
    have inj : Function.Injective (fun i : Fin n ↦ x (n + 1) (i.val + 1)) := by
      apply StrictAnti.injective; intro i j ij
      exact desc (by change i.val < j.val at ij; omega) (by omega)
    apply nz; apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro i; have hi : i.val + 1 < n + 1 := by omega
      rw [eval_sub, rigid (Nat.succ_pos n) p (kill.trans eq.symm) hi,
        rigid (Nat.succ_pos n) (Q n) ((value n).trans (norm_Q n).symm) hi, sub_self]
    · simpa using (natDegree_lt_iff_degree_lt nz).mpr lt
  · rintro rfl; exact norm_Q n

end Polynomial.Chebyshev
