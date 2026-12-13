/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Egerváry–Szász inequalities for nonnegative trigonometric polynomials -/

public noncomputable section
open Finset Real
open scoped ComplexOrder ComplexConjugate
namespace TrigonometricPolynomial
namespace EgervarySzasz

private def symbol (N : ℕ) (c : ℤ → ℂ) (z : ℂ) := ∑ t ∈ Icc (-(N : ℤ)) N, c t * z ^ t

private lemma unit_of_pow {z : ℂ} {k : ℕ} (hk : 0 < k) (h : ‖z ^ k‖ = 1) : ‖z‖ = 1 := by
  rw [norm_pow] at h; rcases lt_trichotomy ‖z‖ 1 with t | t | t
  · exact ((pow_lt_one₀ (norm_nonneg _) t hk.ne').ne h).elim
  · exact t
  · exact ((one_lt_pow₀ t hk.ne').ne' h).elim

-- The nearest arguments of an s-th root of -1 to zero are ±π/s.
private lemma half_step {s : ℕ} (hs : 0 < s) {v : ℂ} (root : v ^ s = -1) :
    v.re ≤ Real.cos (π / s) := by
  have sp : (0 : ℝ) < s := by exact_mod_cast hs
  have unit : ‖v‖ = 1 := unit_of_pow hs (by rw [root]; simp)
  have lower : π / s ≤ |v.arg| := by
    by_contra! t
    have ha : |(s : ℝ) * v.arg| < π := by
      rw [abs_mul, abs_of_pos sp]; linarith [(lt_div_iff₀ sp).mp t]
    have ev : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
      simpa only [unit, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I v
    have exp_eq : Complex.exp ((((s : ℝ) * v.arg : ℝ) : ℂ) * Complex.I) = -1 := by
      push_cast; rw [mul_assoc, Complex.exp_nat_mul, ev, root]
    have angle := congrArg Complex.arg exp_eq
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨(abs_lt.mp ha).1, by linarith [(abs_lt.mp ha).2]⟩,
      Complex.arg_neg_one] at angle
    linarith [(abs_lt.mp ha).2]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg pi_pos.le sp.le)
    (Complex.abs_arg_le_pi v) lower
  have nz : v ≠ 0 := norm_ne_zero_iff.mp (unit ▸ one_ne_zero)
  simpa only [Real.cos_abs, Complex.cos_arg nz, unit, div_one] using h

-- Discrete Fourier inversion without aliasing: all nonzero shifted frequencies are smaller than K.
private lemma sample (N K a : ℕ) (ak : a ≤ N) (large : N + a < K) (c : ℤ → ℂ)
    {ζ w : ℂ} (prim : IsPrimitiveRoot ζ K) (wn : w ≠ 0) :
    ∑ j ∈ range K, (w * ζ ^ j) ^ (-(a : ℤ)) * symbol N c (w * ζ ^ j) = K * c a := by
  have zn := prim.ne_zero (by omega : K ≠ 0)
  have term (j : ℕ) : (w * ζ ^ j) ^ (-(a : ℤ)) * symbol N c (w * ζ ^ j) =
      ∑ t ∈ Icc (-(N : ℤ)) N, (c t * w ^ (t - a)) * (ζ ^ (t - a)) ^ j := by
    rw [symbol, mul_sum]; apply sum_congr rfl; intro t _
    have ne := mul_ne_zero wn (pow_ne_zero j zn)
    have swap (b : ℤ) : (ζ ^ j) ^ b = (ζ ^ b) ^ j := by
      simpa only [zpow_natCast] using zpow_comm ζ (j : ℤ) b
    rw [mul_left_comm, ← zpow_add₀ ne, neg_add_eq_sub, mul_zpow, swap]; ring
  simp_rw [term]; rw [sum_comm]
  calc
    _ = ∑ t ∈ Icc (-(N : ℤ)) N, if t = a then (K : ℂ) * c a else 0 := by
      apply sum_congr rfl; intro t ht; rw [← mul_sum]
      by_cases e : t = a
      · simp [e, mul_comm]
      · have ne : ζ ^ (t - a) ≠ 1 := by
          intro h; have dvd := (prim.zpow_eq_one_iff_dvd _).mp h
          have ht' := mem_Icc.mp ht
          have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega); omega
        have pow : (ζ ^ (t - (a : ℤ))) ^ K = 1 := by
          have eq := zpow_comm ζ (t - (a : ℤ)) (K : ℤ)
          simpa only [zpow_natCast, prim.pow_eq_one, one_zpow] using eq
        simp [e, geom_sum_eq ne, pow]
    _ = _ := by simp [ak]

private lemma phase (x : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * x = (‖x‖ : ℂ) := by
  by_cases e : x = 0
  · exact ⟨1, norm_one, by simp [e]⟩
  · exact ⟨(‖x‖ : ℂ) / x, by simp [e], div_mul_cancel₀ _ e⟩

end EgervarySzasz

open EgervarySzasz in
/-- **Egerváry–Szász coefficient inequality.** Suppose $F(z)=\sum_{j=-N}^N c_jz^j$ is real and
nonnegative on the unit circle. For $1\le k\le N$,
$|c_k|\le c_0\cos(\pi/(\lfloor N/k\rfloor+2))$. The first coefficient gives Fejér's inequality.

Source: H. Gaaya, *On the numerical radius of the truncated adjoint shift*, Extracta Math. 25
(2010), no. 2, 165–182, read in [arXiv:1202.3963v1](https://arxiv.org/pdf/1202.3963v1), §2,
Corollary 2.3, p. 5, with $N=n-1$. Gaaya attributes the bound to Egerváry and Szász [4] and
the first-coefficient case to Fejér (1915) in Remark 2.1, p. 5 (originals not read). -/
theorem egervary_szasz (N k : ℕ) (hk : 0 < k) (kn : k ≤ N) (c : ℤ → ℂ)
    (pos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ ∑ j ∈ Icc (-(N : ℤ)) N, c j * z ^ j) :
    ‖c (k : ℤ)‖ ≤ (c 0).re * Real.cos (π / ((N / k : ℕ) + 2 : ℝ)) := by
  let s := N / k + 2; let K := k * s
  have sp : 0 < s := Nat.succ_pos _
  have large : N + k < K := by
    have a := Nat.mod_add_div N k; have b := Nat.mod_lt N hk; dsimp [K, s]; rw [Nat.mul_add]; omega
  let ζ := Complex.exp (2 * π * Complex.I / K)
  have prim : IsPrimitiveRoot ζ K := Complex.isPrimitiveRoot_exp K (by omega)
  obtain ⟨u, un, align⟩ := phase (c k)
  obtain ⟨β, bet⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) sp
  have bn := unit_of_pow sp (by rw [bet]; simp)
  obtain ⟨w, wr⟩ := IsAlgClosed.exists_pow_nat_eq (u / β) hk
  have wu := unit_of_pow hk (by rw [wr, norm_div, un, bn, div_one])
  have wn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [wu]; exact one_ne_zero)
  have un' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [un]; exact one_ne_zero)
  have bn' : β ≠ 0 := norm_ne_zero_iff.mp (by rw [bn]; exact one_ne_zero)
  let z (j : ℕ) := w * ζ ^ j
  let v (j : ℕ) := u * (z j) ^ (-(k : ℤ))
  have zu j : ‖z j‖ = 1 := by simp [z, norm_pow, wu, prim.norm'_eq_one (by omega)]
  have vr j : (v j) ^ s = -1 := by
    have perm : ((ζ ^ j) ^ k) ^ s = 1 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j, pow_mul,
      show k * s = K from rfl, prim.pow_eq_one, one_pow]
    simp only [v, zpow_neg, zpow_natCast, z, mul_pow, inv_pow, wr, div_pow, perm, mul_one]
    rw [← bet]; field_simp [un', bn']
  let b := Real.cos (π / (s : ℝ))
  have each (j : ℕ) : (v j * symbol N c (z j)).re ≤ b * (symbol N c (z j)).re := by
    have h := RCLike.nonneg_iff.mp (pos _ (zu j))
    rw [Complex.mul_re]; change 0 ≤ (symbol N c (z j)).re ∧ (symbol N c (z j)).im = 0 at h
    rw [h.2, mul_zero, sub_zero]; exact mul_le_mul_of_nonneg_right (half_step sp (vr j)) h.1
  have a := sample N K k kn large c prim wn
  have a0 := sample N K 0 (Nat.zero_le _) (by omega) c prim wn
  change ∑ j ∈ range K, z j ^ (-(k : ℤ)) * symbol N c (z j) = _ at a
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul] at a0
  change ∑ j ∈ range K, symbol N c (z j) = (K : ℂ) * c 0 at a0
  have e : ∑ j ∈ range K, v j * symbol N c (z j) = (K : ℂ) * (‖c k‖ : ℂ) := by
    simp only [v, mul_assoc, ← mul_sum, a]; rw [mul_left_comm, align]
  have bound := sum_le_sum (s := range K) (fun j _ ↦ each j)
  rw [← Complex.re_sum, e, ← mul_sum, ← Complex.re_sum, a0] at bound
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at bound
  rw [mul_left_comm] at bound
  simpa [b, s, mul_comm] using le_of_mul_le_mul_left bound (by exact_mod_cast (show 0 < K by omega))

namespace EgervarySzasz

-- Autocorrelation of a real finite vector, with consecutive entries k frequencies apart.
private def corr (m k : ℕ) (b : ℕ → ℝ) (t : ℤ) : ℂ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
    if ((i : ℤ) - j) * k = t then ((b i * b j : ℝ) : ℂ) else 0

private lemma corr_pos {N m k : ℕ} (deg : m * k ≤ N) (b : ℕ → ℝ) {z : ℂ} (unit : ‖z‖ = 1) :
    0 ≤ symbol N (corr m k b) z := by
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (unit ▸ one_ne_zero)
  let f (i : ℕ) := (b i : ℂ) * z ^ (i * k)
  have e : symbol N (corr m k b) z =
      (∑ i ∈ range (m + 1), f i) * conj (∑ i ∈ range (m + 1), f i) := by
    dsimp only [symbol, corr]; simp_rw [sum_mul]; rw [sum_comm]
    rw [map_sum]; apply sum_congr rfl; intro i hi
    rw [sum_comm, mul_sum]; apply sum_congr rfl; intro j hj
    let l : ℤ := ((i : ℤ) - j) * k
    have hmem : l ∈ Icc (-(N : ℤ)) N := by
      have ii : (i : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      have jj : (j : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      have d : (m : ℤ) * k ≤ N := by exact_mod_cast deg
      apply mem_Icc.mpr; dsimp [l]; constructor <;> nlinarith [mul_le_mul_of_nonneg_right
        (show -(m : ℤ) ≤ (i : ℤ) - j by omega) (Int.natCast_nonneg k), mul_le_mul_of_nonneg_right
        (show (i : ℤ) - j ≤ m by omega) (Int.natCast_nonneg k)]
    change (∑ t ∈ Icc (-(N : ℤ)) N, (if l = t then _ else 0) * z ^ t) = _
    simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hmem]
    have power : z ^ l = z ^ (i * k) * (z ^ (j * k))⁻¹ := by
      dsimp [l]; rw [sub_mul, ← Nat.cast_mul, ← Nat.cast_mul, zpow_sub₀ zn, zpow_natCast,
        zpow_natCast, div_eq_mul_inv]
    rw [power]; simp only [f, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul,
      ← Complex.inv_eq_conj unit, inv_pow]; ring
  rw [e, Complex.mul_conj']; exact_mod_cast sq_nonneg ‖∑ i ∈ range (m + 1), f i‖

private lemma coeffs {m k : ℕ} (hk : 0 < k) (b : ℕ → ℝ) (last : b (m + 1) = 0) :
    corr m k b 0 = ((∑ j ∈ range (m + 1), b j ^ 2 : ℝ) : ℂ) ∧
    corr m k b k = ((∑ j ∈ range (m + 1), b j * b (j + 1) : ℝ) : ℂ) := by
  have kn : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have diag (i j : ℕ) : ((i : ℤ) - j) * k = 0 ↔ i = j := by simp [hk.ne', sub_eq_zero]
  have off (i j : ℕ) : ((i : ℤ) - j) * k = k ↔ j + 1 = i := by
    nth_rw 2 [← one_mul (k : ℤ)]; rw [mul_left_inj' kn]; omega
  constructor
  · simp only [corr, diag, sum_ite_eq, Complex.ofReal_sum]; apply sum_congr rfl;
    intro i hi; simp [hi, sq]
  · rw [corr, sum_comm]; push_cast; apply sum_congr rfl; intro j hj
    simp_rw [off]; rw [sum_ite_eq]; by_cases hi : j + 1 ∈ range (m + 1)
    · simp [hi, mul_comm]
    · have eq : j = m := by simp only [mem_range] at hj hi; omega
      subst j; simp [hi, last]

private lemma sine_vector (m : ℕ) :
    let θ := π / ((m : ℝ) + 2)
    let b (i : ℕ) := Real.sin (((i : ℝ) + 1) * θ)
    b (m + 1) = 0 ∧ 0 < (∑ j ∈ range (m + 1), b j ^ 2) ∧
      ∑ j ∈ range (m + 1), b j * b (j + 1) = (∑ j ∈ range (m + 1), b j ^ 2) * Real.cos θ := by
  intro θ b
  let a (j : ℕ) := Real.sin ((j : ℝ) * θ)
  have a0 : a 0 = 0 := by simp [a]
  have next (j : ℕ) : a (j + 1) = b j := by simp [a, b]
  have last : b (m + 1) = 0 := by
    have e : (((m + 1 : ℕ) : ℝ) + 1) * θ = π := by
      dsimp [θ]; push_cast; field_simp; ring
    change Real.sin _ = _; rw [e, Real.sin_pi]
  have bpos : 0 < b 0 := by
    simp only [b, Nat.cast_zero, zero_add, one_mul]; apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos pi_pos (by positivity)
    · dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg m) pi_pos.le, pi_pos]
  refine ⟨last, sum_pos' (fun j _ ↦ sq_nonneg _) ⟨0, by simp, sq_pos_of_pos bpos⟩, ?_⟩
  have recurrence (j : ℕ) : a j + b (j + 1) = 2 * b j * Real.cos θ := by
    dsimp [a, b]; push_cast
    rw [show (j : ℝ) * θ = ((j : ℝ) + 1) * θ - θ by ring,
      show ((j : ℝ) + 1 + 1) * θ = ((j : ℝ) + 1) * θ + θ by ring, Real.sin_sub, Real.sin_add]; ring
  have shifted : (∑ j ∈ range (m + 1), b j * a j) = ∑ j ∈ range (m + 1), b j * b (j + 1) := by
    rw [sum_range_succ' (fun j ↦ b j * a j), sum_range_succ (fun j ↦ b j * b (j + 1))]
    simp [a0, next, last, mul_comm]
  have h := sum_congr (s₁ := range (m + 1)) rfl (fun j _ ↦ show
    b j * a j + b j * b (j + 1) = (b j ^ 2 * Real.cos θ) * 2 by
      nlinarith [congrArg (b j * ·) (recurrence j)])
  rw [sum_add_distrib, shifted, ← sum_mul, ← sum_mul] at h; linarith

end EgervarySzasz

open EgervarySzasz in
/-- **Sharpness of the Egerváry–Szász bound.** For every $1\le k\le N$ there is a nonnegative
trigonometric polynomial of bandwidth at most $N$ with $c_0>0$ and
$|c_k|=c_0\cos(\pi/(\lfloor N/k\rfloor+2))$.

Source: H. Gaaya, *On the numerical radius of the truncated adjoint shift*, Extracta Math. 25
(2010), no. 2, 165–182, read in [arXiv:1202.3963v1](https://arxiv.org/pdf/1202.3963v1), §2,
Corollary 2.3 and its proof, p. 5, for the bound and its cosine factor. The equality case is
proved here. -/
theorem egervary_szasz_sharp (N k : ℕ) (hk : 0 < k) (kn : k ≤ N) : ∃ c : ℤ → ℂ,
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ ∑ j ∈ Icc (-(N : ℤ)) N, c j * z ^ j) ∧ 0 < (c 0).re ∧
      ‖c (k : ℤ)‖ = (c 0).re * Real.cos (π / ((N / k : ℕ) + 2 : ℝ)) := by
  let m := N / k
  let θ := π / ((m : ℝ) + 2)
  let b (i : ℕ) := Real.sin (((i : ℝ) + 1) * θ)
  obtain ⟨last, pos, recurrence⟩ := sine_vector m
  obtain ⟨zero, coeff⟩ := coeffs hk b last
  refine ⟨corr m k b, fun z hz ↦ corr_pos (Nat.div_mul_le_self N k) b hz, ?_, ?_⟩
  · simpa only [zero, Complex.ofReal_re] using pos
  · rw [coeff, zero, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [recurrence]
    apply abs_of_nonneg; apply mul_nonneg pos.le; apply Real.cos_nonneg_of_mem_Icc
    have mp : 1 ≤ m := Nat.div_pos kn hk
    constructor
    · have h : 0 < π / ((m : ℝ) + 2) := by positivity
      linarith [Real.pi_pos]
    · apply div_le_div_of_nonneg_left pi_pos.le (by norm_num : (0 : ℝ) < 2)
      linarith [Nat.cast_nonneg (α := ℝ) m]

end TrigonometricPolynomial
