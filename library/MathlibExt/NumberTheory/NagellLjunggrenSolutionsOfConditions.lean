/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import MathlibExt.NumberTheory.FLT.FourDifference
import MathlibExt.NumberTheory.NagellLjunggrenConsecutive
import MathlibExt.NumberTheory.NagellLjunggrenCubeNoSolution
import MathlibExt.NumberTheory.NagellLjunggrenCubeResidues
import MathlibExt.NumberTheory.NagellLjunggrenOddSquare
import MathlibExt.NumberTheory.NagellLjunggrenThue
import MathlibExt.NumberTheory.SqAddAddOneEqThreeMulCube

/-!
# Ljunggren's theorem on the Nagell–Ljunggren equation

`MetaMathlibExt.nagell_ljunggren_solutions_of_conditions` lists the integer solutions of
`xⁿ - 1 = (x - 1) y^q` with `|x| > 1`, `y > 1`, `n > 2`, `q ≥ 2` when `q = 2`, `3 ∣ n`,
`4 ∣ n`, or `q = 3` and `n ≢ 5 (mod 6)`.
-/

namespace MetaMathlibExt

namespace nagell_ljunggren_solutions_of_conditions

/-! ### Small facts -/

private theorem one_lt_natAbs_pow {x : ℤ} {s : ℕ} (hx : 1 < x.natAbs) (hs : 0 < s) :
    1 < (x ^ s).natAbs := by
  rw [Int.natAbs_pow]
  exact one_lt_pow₀ hx hs.ne'

/-- None of `2, 7, 11, 18, 19, 20` is a proper power. -/
private theorem pow_eq_small {a s N : ℕ} (ha : 1 < a) (hs : 0 < s) (h : a ^ s = N)
    (hN : N = 2 ∨ N = 7 ∨ N = 11 ∨ N = 18 ∨ N = 19 ∨ N = 20) : s = 1 := by
  by_contra hs1
  have hs2 : 2 ≤ s := by omega
  have hN20 : N ≤ 20 := by omega
  have h1 : a ^ 2 ≤ a ^ s := Nat.pow_le_pow_right (by omega) hs2
  have ha4 : a ≤ 4 := by nlinarith
  have h2 : 2 ^ s ≤ a ^ s := Nat.pow_le_pow_left ha s
  have hs4 : s ≤ 4 := by
    by_contra hc
    have : 2 ^ 5 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases a <;> interval_cases s <;> omega

private theorem sq_ne_of_lt_of_lt {u k N : ℤ} (hk : 0 ≤ k) (h1 : k ^ 2 < N)
    (h2 : N < (k + 1) ^ 2) : u ^ 2 ≠ N := by
  intro h
  rcases le_or_gt 0 u with hu | hu
  · have h3 : k < u := by nlinarith
    have h4 : u < k + 1 := by nlinarith
    omega
  · have h3 : k < -u := by nlinarith
    have h4 : -u < k + 1 := by nlinarith
    omega

private theorem not_two_dvd_sq_add_one {Z : ℤ} (h : Even Z) : ¬ (2 : ℤ) ∣ Z ^ 2 + 1 := by
  obtain ⟨r, rfl⟩ := h
  rintro ⟨k, hk⟩
  have h' : (1 : ℤ) = 2 * (k - 2 * r ^ 2) := by linear_combination hk
  generalize k - 2 * r ^ 2 = w at h'
  omega

private theorem sq_add_one_of_odd {Z : ℤ} (h : Odd Z) :
    ∃ u : ℤ, Z ^ 2 + 1 = 2 * u ∧ ¬ (2 : ℤ) ∣ u := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨2 * r ^ 2 + 2 * r + 1, by ring, ?_⟩
  rintro ⟨k, hk⟩
  have h' : (1 : ℤ) = 2 * (k - r ^ 2 - r) := by linear_combination hk
  generalize k - r ^ 2 - r = w at h'
  omega

private theorem geom_sum_emod_two {x : ℤ} (hx : Odd x) (m : ℕ) :
    (∑ i ∈ Finset.range m, x ^ i) % 2 = (m : ℤ) % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Int.add_emod, ih, Int.odd_iff.mp (hx.pow)]
    push_cast
    omega

private theorem isCoprime_of_two_add {a b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) (w : ℤ)
    (h : a = 2 + b * w) : IsCoprime b a := by
  rw [h]
  exact IsCoprime.add_mul_left_right_iff.mpr (Int.prime_two.coprime_iff_not_dvd.mpr hb).symm

private theorem isCoprime_of_add_two {a b w : ℤ} (ha : ¬ (2 : ℤ) ∣ a) (h : a = 2 + b * w) :
    IsCoprime a b := by
  have h1 : IsCoprime a 2 := (Int.prime_two.coprime_iff_not_dvd.mpr ha).symm
  have h2 : IsCoprime a (b * (-w)) := by
    have h3 : b * (-w) = 2 + a * (-1) := by linear_combination h
    rw [h3]
    exact IsCoprime.add_mul_left_right_iff.mpr h1
  exact h2.of_mul_right_left

private theorem sub_one_ne_zero {x : ℤ} (hx : 1 < x.natAbs) : x - 1 ≠ 0 := by
  intro h
  rw [show x = 1 by omega] at hx
  simp at hx

private theorem fermat_quartic_diff {x y z : ℤ} (h : x ^ 4 - y ^ 4 = z ^ 2) :
    x = 0 ∨ y = 0 ∨ z = 0 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hx, hy, hz⟩ := hc
  have e4 : Even 4 := ⟨2, rfl⟩
  have e2 : Even 2 := ⟨1, rfl⟩
  exact Int.not_pow_four_sub_pow_four_eq_sq (abs_pos.mpr hx) (abs_pos.mpr hy) (abs_pos.mpr hz)
    (by rw [e4.pow_abs, e4.pow_abs, e2.pow_abs]; exact h)

private theorem sq_of_coprime {a b c : ℤ} (hab : IsCoprime a b) (ha : 0 < a)
    (h : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 := by
  obtain ⟨a0, ha0⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hab) h
  rcases ha0 with h' | h'
  · exact ⟨a0, h'⟩
  · nlinarith [sq_nonneg a0]

private theorem pow_four_of_coprime {a b c : ℤ} (hab : IsCoprime a b) (ha : 0 < a) (hb : 0 < b)
    (h : a * b = c ^ 4) : ∃ u, a = u ^ 4 := by
  have e2 : Even 2 := ⟨1, rfl⟩
  have h2 : a * b = (c ^ 2) ^ 2 := by rw [h]; ring
  obtain ⟨α, hα⟩ := sq_of_coprime hab ha h2
  obtain ⟨β, hβ⟩ := sq_of_coprime hab.symm hb (by rw [mul_comm]; exact h2)
  rw [← e2.pow_abs α] at hα
  rw [← e2.pow_abs β] at hβ
  have hα0 : 0 < |α| := by
    rcases (abs_nonneg α).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hα; norm_num at hα; omega
  have hcop : IsCoprime |α| |β| := by
    rw [hα, hβ] at hab
    exact (IsCoprime.pow_iff two_pos two_pos).mp hab
  have hprod : |α| * |β| = c ^ 2 := by
    have h3 : (|α| * |β|) ^ 2 = (c ^ 2) ^ 2 := by rw [mul_pow, ← hα, ← hβ, h2]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h3
  obtain ⟨u, hu⟩ := sq_of_coprime hcop hα0 hprod
  exact ⟨u, by rw [hα, hu]; ring⟩

private theorem isCoprime_sub_add {m n : ℤ} (h : IsCoprime m n) (hodd : ¬ (2 : ℤ) ∣ m - n) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  have h2 : IsCoprime (m - n) 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  have h3 : (2 : ℤ) = (u + v) * (m + n) + (m - n) * (u - v) := by linear_combination -2 * huv
  rw [h3, IsCoprime.add_mul_left_right_iff] at h2
  exact h2.of_mul_right_right

/-- `v⁴ - 2u⁴ = 1` only for `u = 0`. -/
private theorem pow_four_sub_two_mul_pow_four {u v : ℤ} (h : v ^ 4 - 2 * u ^ 4 = 1) : u = 0 := by
  rcases Int.even_or_odd v with ⟨r, hr⟩ | ⟨s, hs⟩
  · subst hr
    have h' : (1 : ℤ) = 2 * (8 * r ^ 4 - u ^ 4) := by linear_combination -h
    omega
  subst hs
  obtain ⟨T, hT⟩ : ∃ T, T = s ^ 2 + s := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by nlinarith
  have hu4 : 4 * T * (2 * T + 1) = u ^ 4 := by
    have h' : 2 * (4 * T * (2 * T + 1)) = 2 * u ^ 4 := by rw [hT]; linear_combination h
    exact mul_left_cancel₀ two_ne_zero h'
  obtain ⟨w, rfl⟩ : (2 : ℤ) ∣ u :=
    Int.prime_two.dvd_of_dvd_pow (n := 4) ⟨2 * T * (2 * T + 1), by rw [← hu4]; ring⟩
  have hw : T * (2 * T + 1) = 4 * w ^ 4 := by
    have h' : 4 * (T * (2 * T + 1)) = 4 * (4 * w ^ 4) := by linear_combination hu4
    exact mul_left_cancel₀ (by norm_num) h'
  obtain ⟨T', rfl⟩ : (4 : ℤ) ∣ T := by
    have hz := congrArg (fun z : ℤ => (z : ZMod 4)) hw
    push_cast at hz
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd T 4).mp
      ((by decide : ∀ t : ZMod 4, t * (2 * t + 1) = 0 → t = 0) _ hz)
  have hw' : T' * (2 * (4 * T') + 1) = w ^ 4 := by
    have h' : 4 * (T' * (2 * (4 * T') + 1)) = 4 * w ^ 4 := by linear_combination hw
    exact mul_left_cancel₀ (by norm_num) h'
  by_contra hw0
  have hw0' : w ≠ 0 := fun h0 => hw0 (by rw [h0]; ring)
  have hT'0 : 0 < T' := by
    have : 0 < w ^ 4 := by positivity
    nlinarith
  have hcop : IsCoprime T' (2 * (4 * T') + 1) := ⟨-8, 1, by ring⟩
  have hsq2 : T' * (2 * (4 * T') + 1) = (w ^ 2) ^ 2 := by rw [hw']; ring
  obtain ⟨d, hd⟩ := sq_of_coprime hcop hT'0 hsq2
  have hd0 : 0 < |d| := abs_pos.mpr (by rintro rfl; simp at hd; omega)
  have e2 : Even 2 := ⟨1, rfl⟩
  have hsq : (2 * s + 1) ^ 2 = 16 * |d| ^ 2 + 1 := by
    rw [e2.pow_abs, ← hd]; linear_combination -4 * hT
  exact sq_ne_of_lt_of_lt (u := 2 * s + 1) (k := 4 * |d|) (by positivity) (by nlinarith)
    (by nlinarith) hsq

/-! ### A `2`-adic estimate for binomial sums -/

private theorem le_sub_two_of_two_pow_dvd {m e : ℕ} (hm : 3 ≤ m) (h : 2 ^ e ∣ m * (m - 1)) :
    e ≤ m - 2 := by
  by_contra he
  push Not at he
  have h1 : 2 ^ (m - 1) ∣ m * (m - 1) := (Nat.pow_dvd_pow 2 (by omega)).trans h
  have hlt : m < 2 ^ (m - 1) := by
    have h3 := Nat.lt_two_pow_self (n := m - 2)
    have h2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  rcases Nat.even_or_odd m with hme | hmo
  · have hc : Nat.Coprime (2 ^ (m - 1)) (m - 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      obtain ⟨r, hr⟩ := hme
      exact ⟨r - 1, by omega⟩
    have h2 := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right h1)
    omega
  · have hc : Nat.Coprime (2 ^ (m - 1)) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hmo)
    have h2 := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left h1)
    omega

/-- For a nonzero even `a` and odd `w₂`, the term `m = 2` of `∑ C(p, m) aᵐ wₘ` has the least
`2`-adic valuation, so the sum is nonzero. -/
private theorem binom_sum_ne_zero {p : ℕ} (hp : 2 ≤ p) {a : ℤ} (ha : Even a) (ha0 : a ≠ 0)
    (w : ℕ → ℤ) (hw : Odd (w 2)) :
    ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * a ^ m * w m ≠ 0 := by
  set M : ℤ := (p.choose 2 : ℤ) * a ^ 2 with hM
  have hM0 : M ≠ 0 := by
    have : (0 : ℤ) < p.choose 2 := by exact_mod_cast Nat.choose_pos hp
    have : 0 < a ^ 2 := by positivity
    positivity
  have hterm (m : ℕ) : ∃ o : ℤ, Odd o ∧
      (3 ≤ m → 2 * M ∣ o * ((p.choose m : ℤ) * a ^ m * w m)) := by
    by_cases hm : 3 ≤ m
    · obtain ⟨e, o, ho, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := m * (m - 1))
        (Nat.mul_ne_zero (by omega) (by omega))
      have hem : e ≤ m - 2 := le_sub_two_of_two_pow_dvd hm ⟨o, he⟩
      obtain ⟨r, hr⟩ : (2 : ℤ) ^ e ∣ a ^ (m - 2) := by
        obtain ⟨b, rfl⟩ := ha
        refine (pow_dvd_pow 2 hem).trans ?_
        rw [show b + b = 2 * b by ring, mul_pow]
        exact dvd_mul_right _ _
      refine ⟨o, by exact_mod_cast ho, fun _ => ⟨((p - 2).choose (m - 2) : ℤ) * r * w m, ?_⟩⟩
      have hm2 : m * (m - 1) = 2 * m.choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      have hidN : p.choose m * (2 ^ e * o) = 2 * (p.choose 2 * (p - 2).choose (m - 2)) := by
        rw [← he, hm2, ← Nat.choose_mul (by omega : 2 ≤ m)]
        ring
      have hid : (p.choose m : ℤ) * (2 ^ e * o) =
          2 * ((p.choose 2 : ℤ) * (p - 2).choose (m - 2)) := by
        exact_mod_cast hidN
      have ham : a ^ m = a ^ 2 * a ^ (m - 2) := by
        rw [← pow_add]
        congr 1
        omega
      apply mul_left_cancel₀ (pow_ne_zero e (two_ne_zero : (2 : ℤ) ≠ 0))
      rw [hM]
      linear_combination (a ^ m * w m) * hid +
        (2 * (p.choose 2 : ℤ) * ((p - 2).choose (m - 2) : ℤ) * w m) * (ham + a ^ 2 * hr)
    · exact ⟨1, odd_one, fun h => absurd h hm⟩
  choose o ho hdiv using hterm
  set O := ∏ m ∈ Finset.Icc 3 p, o m with hO
  have hOodd : Odd O := Finset.prod_induction _ Odd (fun _ _ h1 h2 => h1.mul h2) odd_one
    (fun m _ => ho m)
  have hsplit : Finset.Icc 2 p = insert 2 (Finset.Icc 3 p) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  intro hS
  rw [hsplit, Finset.sum_insert (by simp)] at hS
  have hrest : 2 * M ∣ ∑ m ∈ Finset.Icc 3 p, O * ((p.choose m : ℤ) * a ^ m * w m) := by
    apply Finset.dvd_sum
    intro m hm
    obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem o hm
    rw [← hO] at hR
    rw [hR, mul_comm (o m) R, mul_assoc]
    exact dvd_mul_of_dvd_right (hdiv m (Finset.mem_Icc.mp hm).1) R
  have h2 : 2 * M ∣ M * (O * w 2) := by
    have hsum : M * (O * w 2) = -(∑ m ∈ Finset.Icc 3 p, O * ((p.choose m : ℤ) * a ^ m * w m)) := by
      rw [← Finset.mul_sum]
      linear_combination O * hS
    rw [hsum]
    exact (dvd_neg).mpr hrest
  rw [mul_comm 2 M] at h2
  have h3 := (mul_dvd_mul_iff_left hM0).mp h2
  exact (Int.not_even_iff_odd.mpr (hOodd.mul hw)) (even_iff_two_dvd.mpr h3)

/-! ### Gaussian integers -/

private abbrev GI := QuadraticAlgebra ℤ (-1) 0

private theorem gi_norm (z : GI) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private theorem gi_unit_pow_four (u : GIˣ) : (u : GI) ^ 4 = 1 := by
  have hn : IsUnit (u : GI).norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit
  generalize (u : GI) = z at hn ⊢
  obtain ⟨x, y⟩ := z
  rw [Int.isUnit_iff, gi_norm] at hn
  dsimp only at hn
  have hn' : x ^ 2 + y ^ 2 = 1 := by
    rcases hn with h | h
    · exact h
    · nlinarith [sq_nonneg x, sq_nonneg y]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  interval_cases x <;> interval_cases y <;> norm_num at hn' <;> decide

/-- A factor coprime to its cofactor in a `p`-th power is a `p`-th power, `p` odd. -/
private theorem gi_eq_pow_of_coprime {z w c : GI} {p : ℕ} (hodd : Odd p)
    (hcop : IsCoprime z w) (h : z * w = c ^ p) : ∃ g : GI, z = g ^ p := by
  let _ : EuclideanDomain GI :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by norm_num) (by norm_num)
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  obtain ⟨r, rfl⟩ := hodd
  refine ⟨d * (u : GI) ^ (2 * r + 1), ?_⟩
  rw [← hu, mul_pow, ← pow_mul]
  congr 1
  rw [show (2 * r + 1) * (2 * r + 1) = 4 * (r * r + r) + 1 by ring, pow_succ, pow_mul,
    gi_unit_pow_four, one_pow, one_mul]

private theorem qa_im_dvd_im_pow {A B : ℤ} (g : QuadraticAlgebra ℤ A B) (k : ℕ) :
    g.im ∣ (g ^ k).im := by
  induction k with
  | zero => simp [QuadraticAlgebra.im_one]
  | succ k ih =>
    rw [pow_succ, QuadraticAlgebra.im_mul]
    exact dvd_add (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ih _) _)

private theorem qa_im_intCast_mul {A B : ℤ} (n : ℤ) (z : QuadraticAlgebra ℤ A B) :
    ((n : QuadraticAlgebra ℤ A B) * z).im = n * z.im := by
  simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]

private theorem qa_re_intCast_mul {A B : ℤ} (n : ℤ) (z : QuadraticAlgebra ℤ A B) :
    ((n : QuadraticAlgebra ℤ A B) * z).re = n * z.re := by
  simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]

private theorem qa_im_sum {A B : ℤ} {ι : Type*} (s : Finset ι) (f : ι → QuadraticAlgebra ℤ A B) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, QuadraticAlgebra.im_add, ih]

/-- The binomial expansion of the imaginary part of `(a + ι)ᵖ`. -/
private theorem qa_im_add_pow {A B : ℤ} (a : ℤ) (ι : QuadraticAlgebra ℤ A B) {p : ℕ}
    (hp : 2 ≤ p) :
    (((a : QuadraticAlgebra ℤ A B) + ι) ^ p).im =
      ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * a ^ m * (ι ^ (p - m)).im +
        (p * a * (ι ^ (p - 1)).im + (ι ^ p).im) := by
  rw [add_pow, qa_im_sum]
  have hterm (m : ℕ) : ((a : QuadraticAlgebra ℤ A B) ^ m * ι ^ (p - m) *
      (p.choose m : QuadraticAlgebra ℤ A B)).im = (p.choose m : ℤ) * a ^ m * (ι ^ (p - m)).im := by
    rw [show (a : QuadraticAlgebra ℤ A B) ^ m * ι ^ (p - m) *
        (p.choose m : QuadraticAlgebra ℤ A B) =
      (((p.choose m : ℤ) * a ^ m : ℤ) : QuadraticAlgebra ℤ A B) * ι ^ (p - m) by push_cast; ring,
      qa_im_intCast_mul]
  simp only [hterm]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega),
    show Finset.Ico (0 + 1 + 1) (p + 1) = Finset.Icc 2 p by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  simp
  ring

/-- The linear term dominates `2`-adically: for a nonzero even `t` and odd `p w₁`,
`∑_{m=2}^p C(p, m) tᵐ wₘ + p t w₁ ≠ 0`. -/
private theorem binom_sum_add_linear_ne_zero {p : ℕ} (hp : Odd p) {t : ℤ} (ht : Even t)
    (ht0 : t ≠ 0) (w : ℕ → ℤ) (hw : Odd (w 1)) :
    ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * t ^ m * w m + p * t * w 1 ≠ 0 := by
  obtain ⟨K, hK⟩ : t ^ 2 ∣ ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * t ^ m * w m := by
    apply Finset.dvd_sum
    intro m hm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (Finset.mem_Icc.mp hm).1) _) _
  intro h
  have h1 : t * (t * K + p * w 1) = 0 := by rw [hK] at h; linear_combination h
  have h2 : t * K + p * w 1 = 0 := (mul_eq_zero.mp h1).resolve_left ht0
  have h3 : Odd ((p : ℤ) * w 1) := (by exact_mod_cast hp : Odd (p : ℤ)).mul hw
  have h4 : Even ((p : ℤ) * w 1) := by
    rw [show (p : ℤ) * w 1 = -(t * K) by linarith]
    exact (ht.mul_right K).neg
  exact (Int.not_even_iff_odd.mpr h3) h4

private theorem qa_re_sum {A B : ℤ} {ι : Type*} (s : Finset ι) (f : ι → QuadraticAlgebra ℤ A B) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, QuadraticAlgebra.re_add, ih]

/-- The binomial expansion of the real part of `q (c u + v)ᵖ`. -/
private theorem qa_re_mul_mul_add_pow {A B : ℤ} (q : QuadraticAlgebra ℤ A B) (c : ℤ)
    (u v : QuadraticAlgebra ℤ A B) {p : ℕ} (hp : 2 ≤ p) :
    (q * ((c : QuadraticAlgebra ℤ A B) * u + v) ^ p).re =
      ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * c ^ m * (q * (u ^ m * v ^ (p - m))).re +
        (p * c * (q * (u * v ^ (p - 1))).re + (q * v ^ p).re) := by
  rw [add_pow, Finset.mul_sum, qa_re_sum]
  have hterm (m : ℕ) : (q * (((c : QuadraticAlgebra ℤ A B) * u) ^ m * v ^ (p - m) *
      (p.choose m : QuadraticAlgebra ℤ A B))).re =
      (p.choose m : ℤ) * c ^ m * (q * (u ^ m * v ^ (p - m))).re := by
    rw [show q * (((c : QuadraticAlgebra ℤ A B) * u) ^ m * v ^ (p - m) *
        (p.choose m : QuadraticAlgebra ℤ A B)) =
        (((p.choose m : ℤ) * c ^ m : ℤ) : QuadraticAlgebra ℤ A B) * (q * (u ^ m * v ^ (p - m))) by
      push_cast; ring, qa_re_intCast_mul]
  simp only [hterm]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega),
    show Finset.Ico (0 + 1 + 1) (p + 1) = Finset.Icc 2 p by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  simp
  ring

/-- The binomial expansion of the real part of `(c u + v)ᵖ`. -/
private theorem qa_re_mul_add_pow {A B : ℤ} (c : ℤ) (u v : QuadraticAlgebra ℤ A B) {p : ℕ}
    (hp : 2 ≤ p) :
    (((c : QuadraticAlgebra ℤ A B) * u + v) ^ p).re =
      ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * c ^ m * (u ^ m * v ^ (p - m)).re +
        (p * c * (u * v ^ (p - 1)).re + (v ^ p).re) := by
  simpa only [one_mul] using qa_re_mul_mul_add_pow 1 c u v hp

/-- Modulo `p`, only the two outer binomial terms of `q (t u + v)ᵖ` survive. -/
private theorem qa_re_mul_add_pow_modp {A B : ℤ} (q : QuadraticAlgebra ℤ A B) (t : ℤ)
    (u v : QuadraticAlgebra ℤ A B) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ (q * ((t : QuadraticAlgebra ℤ A B) * u + v) ^ p).re - (q * v ^ p).re -
      t ^ p * (q * u ^ p).re := by
  have h2 := hp.two_le
  rw [qa_re_mul_mul_add_pow q t u v h2]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hsplit : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * t ^ m * (q * (u ^ m * v ^ (p - m))).re =
      ∑ m ∈ Finset.Icc 2 k, (p.choose m : ℤ) * t ^ m * (q * (u ^ m * v ^ (p - m))).re +
        t ^ p * (q * u ^ p).re := by
    rw [hk, Finset.sum_Icc_succ_top (by omega), ← hk]
    simp
  have hS : (p : ℤ) ∣ ∑ m ∈ Finset.Icc 2 k, (p.choose m : ℤ) * t ^ m *
      (q * (u ^ m * v ^ (p - m))).re := by
    apply Finset.dvd_sum
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by exact_mod_cast hp.dvd_choose_self (by omega) (by omega)) _) _
  rw [hsplit]
  obtain ⟨e, he⟩ := hS
  exact ⟨e + t * (q * (u * v ^ (p - 1))).re, by rw [he]; ring⟩

/-- The last step of Størmer's argument: a nonzero even value of `t` cannot give
`(q (t u + v)ᵖ).re = 1`, so two such values `a` and `1 - a` force `a ∈ {0, 1}`. -/
private theorem gi_two_values {p : ℕ} (hpo : Odd p) (hp3 : 3 ≤ p) (q u v : GI)
    (hu : ∀ m, 2 ≤ m → 2 ∣ (q * (u ^ m * v ^ (p - m))).re)
    (hw0 : (q * v ^ p).re = 1)
    (hw12 : ((q * (u * v ^ (p - 1))).re = 0 ∧ (q * (u ^ 2 * v ^ (p - 2))).re = -2) ∨
      (q * (u * v ^ (p - 1))).re = -2)
    {a : ℤ} (h1 : (q * ((a : GI) * u + v) ^ p).re = 1)
    (h2 : (q * (((1 - a : ℤ) : GI) * u + v) ^ p).re = 1) : a = 0 ∨ a = 1 := by
  let w : ℕ → ℤ := fun m => (q * (u ^ m * v ^ (p - m))).re
  have hw1e : 2 ∣ w 1 := by
    rcases hw12 with ⟨h, -⟩ | h
    · change 2 ∣ (q * (u ^ 1 * v ^ (p - 1))).re; rw [pow_one, h]; exact dvd_zero 2
    · change 2 ∣ (q * (u ^ 1 * v ^ (p - 1))).re; rw [pow_one, h]; exact ⟨-1, by norm_num⟩
  have key (e : ℤ) (he : Even e) (hE : (q * ((e : GI) * u + v) ^ p).re = 1) : e = 0 := by
    by_contra he0
    have hexp := qa_re_mul_mul_add_pow q e u v (by omega : 2 ≤ p)
    rw [hE, hw0] at hexp
    have hS : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * e ^ m * (w m / 2) +
        p * e * (w 1 / 2) = 0 := by
      have h2S : 2 * (∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * e ^ m * (w m / 2) +
          p * e * (w 1 / 2)) = 0 := by
        rw [mul_add, Finset.mul_sum]
        have h3 : ∑ m ∈ Finset.Icc 2 p, 2 * ((p.choose m : ℤ) * e ^ m * (w m / 2)) =
            ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * e ^ m * w m := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [show (p.choose m : ℤ) * e ^ m * w m =
            (p.choose m : ℤ) * e ^ m * (2 * (w m / 2)) by
              rw [Int.mul_ediv_cancel' (hu m (Finset.mem_Icc.mp hm).1)]]
          ring
        rw [h3]
        have h4 : 2 * (p * e * (w 1 / 2)) = p * e * w 1 := by
          rw [show (p : ℤ) * e * w 1 = p * e * (2 * (w 1 / 2)) by
            rw [Int.mul_ediv_cancel' hw1e]]
          ring
        rw [h4]
        simp only [w, pow_one] at hexp ⊢
        linarith
      linarith
    rcases hw12 with ⟨h10, h20⟩ | h10
    · have hw1 : w 1 / 2 = 0 := by
        change (q * (u ^ 1 * v ^ (p - 1))).re / 2 = 0
        rw [pow_one, h10]; rfl
      rw [hw1, mul_zero, add_zero] at hS
      exact binom_sum_ne_zero (p := p) (by omega) he he0 (fun m => w m / 2)
        (by change Odd ((q * (u ^ 2 * v ^ (p - 2))).re / 2); rw [h20]; exact ⟨-1, by norm_num⟩) hS
    · exact binom_sum_add_linear_ne_zero (p := p) hpo he he0 (fun m => w m / 2)
        (by change Odd ((q * (u ^ 1 * v ^ (p - 1))).re / 2); rw [pow_one, h10];
            exact ⟨-1, by norm_num⟩) hS
  rcases Int.even_or_odd a with he | ho
  · exact Or.inl (key a he h1)
  · have he : Even (1 - a) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨-k, by omega⟩
    have := key (1 - a) he h2
    exact Or.inr (by omega)

/-! ### Eisenstein integers -/

private abbrev EI := QuadraticAlgebra ℤ (-1) (-1)

private theorem ei_norm (z : EI) : z.norm = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private theorem ei_unit_pow_six (u : EIˣ) : (u : EI) ^ 6 = 1 := by
  have hn : IsUnit (u : EI).norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit
  generalize (u : EI) = z at hn ⊢
  obtain ⟨x, y⟩ := z
  rw [Int.isUnit_iff, ei_norm] at hn
  dsimp only at hn
  have hn' : x ^ 2 - x * y + y ^ 2 = 1 := by
    rcases hn with h | h
    · exact h
    · nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg (2 * y - x), sq_nonneg x]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg (2 * y - x), sq_nonneg x]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
  interval_cases x <;> interval_cases y <;> norm_num at hn' <;> decide

private theorem ei_eq_pow_of_coprime {z w c : EI} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : IsCoprime z w) (h : z * w = c ^ p) : ∃ g : EI, z = g ^ p := by
  let _ : EuclideanDomain EI :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by norm_num) (by norm_num)
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  obtain ⟨k, hk⟩ : ∃ k, p * p = 6 * k + 1 := by
    obtain ⟨q, hq | hq⟩ : ∃ q, p = 6 * q + 1 ∨ p = 6 * q + 5 := ⟨p / 6, by omega⟩
    · exact ⟨6 * q ^ 2 + 2 * q, by rw [hq]; ring⟩
    · exact ⟨6 * q ^ 2 + 10 * q + 4, by rw [hq]; ring⟩
  refine ⟨d * (u : EI) ^ p, ?_⟩
  rw [← hu, mul_pow, ← pow_mul]
  congr 1
  rw [hk, pow_succ, pow_mul, ei_unit_pow_six, one_pow, one_mul]

private theorem ei_omega_cube : (⟨0, 1⟩ : EI) ^ 3 = 1 := by decide

private theorem ei_im_omega_pow (j : ℕ) :
    ((⟨0, 1⟩ : EI) ^ (3 * j)).im = 0 ∧ ((⟨0, 1⟩ : EI) ^ (3 * j + 1)).im = 1 ∧
      ((⟨0, 1⟩ : EI) ^ (3 * j + 2)).im = -1 := by
  simp only [pow_add, pow_mul, ei_omega_cube, one_pow, one_mul]
  refine ⟨rfl, rfl, by decide⟩

/-! ### Equations the cases reduce to -/

private lemma ei_trivial_norm (z : EI) (hz : IsUnit z) : z.norm = 1 := by
  rcases Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hz) with h | h
  · exact h
  · rw [ei_norm] at h
    nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

private lemma ei_small_of_cube {g z : EI} (hz : IsUnit z) (h : (g ^ 3 * z).im = -1) :
    g.norm ≤ 9 := by
  have hn := ei_trivial_norm z hz
  obtain ⟨u, v⟩ := g
  obtain ⟨r, s⟩ := z
  rw [ei_norm] at hn ⊢
  simp only at hn ⊢
  have hh : (u ^ 3 - 3 * u * v ^ 2 + v ^ 3) * s + 3 * u * v * (u - v) * (r - s) = -1 := by
    simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul] at h
    linear_combination h
  have hs : s ≠ 0 := by
    intro h0
    have : (3 : ℤ) ∣ -1 := ⟨u * v * (u - v) * r, by rw [h0] at hh; linear_combination -hh⟩
    omega
  have hs2 : s = 1 ∨ s = -1 := by
    have : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * r - s)]
    have : -1 ≤ s := by nlinarith
    have : s ≤ 1 := by nlinarith
    omega
  have hr : r * (r - s) = 0 := by rcases hs2 with e | e <;> rw [e] at hn ⊢ <;> nlinarith
  rcases mul_eq_zero.mp hr with e | e
  · subst r
    rcases hs2 with rfl | rfl
    · have := NagellLjunggren.cubic_norm_bound (u := v - u) (v := v) (by linear_combination -hh)
      nlinarith
    · have := NagellLjunggren.cubic_norm_bound (u := u - v) (v := -v) (by linear_combination -hh)
      nlinarith
  · rw [sub_eq_zero.mp e] at hh
    rcases hs2 with rfl | rfl
    · have := NagellLjunggren.cubic_norm_bound (u := -u) (v := -v) (by linear_combination -hh)
      nlinarith
    · exact NagellLjunggren.cubic_norm_bound (by linear_combination -hh)

private theorem sq_add_add_one_eq_cube_of_mod_nine {X c : ℤ} (h9 : X % 9 = 0 ∨ X % 9 = 8)
    (h : X ^ 2 + X + 1 = c ^ 3) : X = 0 ∨ X = -1 ∨ X = 18 ∨ X = -19 := by
  let _ : EuclideanDomain EI :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by norm_num) (by norm_num)
  let z : EI := ⟨X, -1⟩
  let w : EI := ⟨X + 1, 1⟩
  have hzw : z * w = (c : EI) ^ 3 := by
    rw [← Int.cast_pow, ← h]
    ext <;> simp only [z, w, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id] <;> ring
  have hcop : IsCoprime z w := by
    let s : EI := ⟨1, 2⟩
    have hdiff : w - z = s := by ext <;> simp [z, w, s]
    have hs2 : s * s = -3 := by decide
    have h3 : ¬ (3 : ℤ) ∣ X ^ 2 + X + 1 := by
      have hx3 : (x : ℤ) → x % 9 = 0 ∨ x % 9 = 8 → ¬ (3 : ℤ) ∣ x ^ 2 + x + 1 := by
        intro x hx
        obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, x = 3*k ∨ x = 3*k-1 := ⟨(x+1)/3, by omega⟩
        · rw [hk]; ring_nf; omega
        · rw [hk]; ring_nf; omega
      exact hx3 X h9
    obtain ⟨u, v, huv⟩ := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
    rw [h] at huv
    have huv' : (u : EI) * (c : EI) ^ 3 + (v : EI) * 3 = 1 := by exact_mod_cast huv
    refine ⟨(u : EI) * w + v * s, -((v : EI) * s), ?_⟩
    linear_combination (u : EI) * hzw - (v : EI) * s * hdiff - (v : EI) * hs2 + huv'
  obtain ⟨g, ε, hg⟩ := exists_associated_pow_of_mul_eq_pow' hcop hzw
  have him : (g ^ 3 * ε.val).im = -1 := by rw [hg]
  have hsmall := ei_small_of_cube ε.isUnit him
  have hN : X ^ 2 + X + 1 = g.norm ^ 3 := by
    have hi := congrArg QuadraticAlgebra.norm hg
    rw [map_mul, map_pow, ei_trivial_norm _ ε.isUnit, mul_one] at hi
    rw [hi, ei_norm]; simp [z]
  have hX : X ^ 2 + X + 1 ≤ 729 := hN.trans_le ((by decide : Odd 3).pow_le_pow.mpr hsmall)
  have h1 : -27 ≤ X := by nlinarith
  have h2 : X ≤ 26 := by nlinarith
  have hc : 0 < c := (by decide : Odd 3).pow_lt_pow.mp (by nlinarith [sq_nonneg (2 * X + 1)])
  have hc' : c ≤ 9 := (by decide : Odd 3).pow_le_pow.mp (by linarith)
  obtain hX | hX | hX | hX | hX | hX | hX | hX | hX | hX | hX | hX :
      X = -27 ∨ X = -19 ∨ X = -18 ∨ X = -10 ∨ X = -9 ∨ X = -1 ∨ X = 0 ∨ X = 8 ∨ X = 9 ∨
      X = 17 ∨ X = 18 ∨ X = 26 := by omega
  all_goals first | omega | subst X; interval_cases c <;> norm_num at h

private theorem sq_add_add_one_eq_cube {X c : ℤ} (h : X ^ 2 + X + 1 = c ^ 3) :
    X = 0 ∨ X = -1 ∨ X = 18 ∨ X = -19 := by
  by_cases h9 : X % 9 = 0 ∨ X % 9 = 8
  · exact sq_add_add_one_eq_cube_of_mod_nine h9 h
  exfalso
  by_cases h2356 : X % 9 = 2 ∨ X % 9 = 3 ∨ X % 9 = 5 ∨ X % 9 = 6
  · exact nagell_ljunggren_cube_no_solution 3 le_rfl X c h2356 (by linear_combination (X - 1) * h)
  · obtain ⟨t, ht⟩ : ∃ t, X = 3 * t + 1 := ⟨X / 3, by omega⟩
    have hc3 : (3 : ℤ) ∣ c := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 3)
      exact ⟨3 * t ^ 2 + 3 * t + 1, by rw [← h, ht]; ring⟩
    obtain ⟨d, rfl⟩ := hc3
    have h' : (3 : ℤ) = 9 * (3 * d ^ 3 - t ^ 2 - t) := by
      rw [ht] at h
      linear_combination h
    omega

private theorem sq_add_add_one_eq_pow_prime {X c : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : X ^ 2 + X + 1 = c ^ p) : X = 0 ∨ X = -1 := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  -- `3 ∤ X² + X + 1`, since `X² + X + 1` is never divisible by `9`.
  have h3 : ¬ (3 : ℤ) ∣ X ^ 2 + X + 1 := by
    intro hd
    obtain ⟨c', rfl⟩ : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow (n := p) (h ▸ hd)
    have h9 : (9 : ℤ) ∣ X ^ 2 + X + 1 := by
      have h32 : (3 : ℤ) ^ 2 ∣ 3 ^ p := pow_dvd_pow 3 (by omega)
      norm_num at h32
      rw [h, mul_pow]
      exact dvd_mul_of_dvd_left h32 _
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (X ^ 2 + X + 1) 9).mpr (by exact_mod_cast h9)
    push_cast at hz
    exact (by decide : ∀ x : ZMod 9, x ^ 2 + x + 1 ≠ 0) _ hz
  -- Factor `X² + X + 1 = (X - ω)(X - ω²)` into coprime factors.
  set N := X ^ 2 + X + 1 with hN
  obtain ⟨u, v, huv⟩ := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  let z : EI := ⟨X, -1⟩
  let zb : EI := ⟨X + 1, 1⟩
  let s : EI := ⟨1, 2⟩
  have hzzb : z * zb = (N : EI) := by
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id, z, zb, hN]
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast, z, zb]
      ring
  have hdiff : zb - z = s := by
    ext <;> simp [z, zb, s]
  have hs2 : s * s = -3 := by decide
  have huv' : (u : EI) * (N : EI) + (v : EI) * 3 = 1 := by exact_mod_cast huv
  have hcop : IsCoprime z zb := ⟨(u : EI) * zb + (v : EI) * s, -((v : EI) * s), by
    linear_combination (u : EI) * hzzb - (v : EI) * s * hdiff - (v : EI) * hs2 + huv'⟩
  obtain ⟨g, hg⟩ := ei_eq_pow_of_coprime (c := (c : EI)) hp hp5 hcop
    (by rw [hzzb, h]; push_cast; rfl)
  have hb : g.im = 1 ∨ g.im = -1 := by
    have h1 := qa_im_dvd_im_pow g p
    rw [← hg] at h1
    change g.im ∣ -1 at h1
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one ((dvd_neg).mp h1))
  -- It suffices to show that `g` has norm one.
  have hnorm : g.norm ^ p = N := by
    have h1 := congrArg QuadraticAlgebra.norm hg
    rw [map_pow] at h1
    rw [← h1, ei_norm, hN]
    simp only [z]
    ring
  suffices hg1 : g.norm = 1 by
    rw [hg1, one_pow, hN] at hnorm
    have h0 : X * (X + 1) = 0 := by linear_combination -hnorm
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by omega)
  -- The imaginary parts of `(t + ω)ᵖ`.
  let ω : EI := ⟨0, 1⟩
  have hzb : star z = zb := by
    ext <;> simp [z, zb]
  have hgs : (star g) ^ p = zb := by rw [← star_pow, ← hg, hzb]
  have hexp (t : ℤ) := qa_im_add_pow t ω (by omega : 2 ≤ p)
  have hmodp (t : ℤ) : (p : ℤ) ∣ ((((t : EI) + ω) ^ p).im - (ω ^ p).im) := by
    rw [hexp t, add_sub_assoc, add_sub_cancel_right]
    refine dvd_add (Finset.dvd_sum fun m hm => ?_) ⟨t * (ω ^ (p - 1)).im, by ring⟩
    obtain ⟨hm2, hmp⟩ := Finset.mem_Icc.mp hm
    rcases hmp.lt_or_eq with hlt | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by exact_mod_cast hp.dvd_choose_self (by omega) hlt) _) _
    · simp [QuadraticAlgebra.im_one]
  have h3p : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  -- An odd prime cannot divide `±2`.
  have hnot2 (t : ℤ) (hF : (((t : EI) + ω) ^ p).im = -(ω ^ p).im)
      (hw : (ω ^ p).im = 1 ∨ (ω ^ p).im = -1) : False := by
    have h1 := hmodp t
    rw [hF] at h1
    have h2 : (p : ℤ) ∣ 2 := by
      rcases hw with h' | h' <;> rw [h'] at h1 <;> norm_num at h1 <;> exact h1
    have := Int.le_of_dvd (by norm_num) h2
    omega
  -- The imaginary part of `(t + ω)ᵖ` takes the value `(ωᵖ).im` at an even `t` only for `t = 0`.
  have heven0 (t : ℤ) (ht : Even t) (hF : (((t : EI) + ω) ^ p).im = (ω ^ p).im)
      (hw : ((ω ^ (p - 1)).im = 0 ∧ (ω ^ (p - 2)).im = -1) ∨ (ω ^ (p - 1)).im = 1) : t = 0 := by
    by_contra ht0
    have hS := hexp t
    rw [hF] at hS
    rcases hw with ⟨h1, h2⟩ | h1
    · rw [h1] at hS
      have hS0 : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * t ^ m * (ω ^ (p - m)).im = 0 := by
        linarith
      exact binom_sum_ne_zero (p := p) (by omega) ht ht0 (fun m => (ω ^ (p - m)).im)
        (by show Odd ((ω ^ (p - 2)).im); rw [h2]; exact ⟨-1, by norm_num⟩) hS0
    · have hS0 : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * t ^ m * (ω ^ (p - m)).im +
          p * t * (ω ^ (p - 1)).im = 0 := by
        linarith
      exact binom_sum_add_linear_ne_zero (p := p) hpo ht ht0 (fun m => (ω ^ (p - m)).im)
        (by show Odd ((ω ^ (p - 1)).im); rw [h1]; exact odd_one) hS0
  -- Write `g` and its conjugate through `t + ω`.
  have hnormg : g.norm = g.re ^ 2 - g.re * g.im + g.im ^ 2 := ei_norm g
  rcases hb with hb | hb
  · have hg1 : g = (g.re : EI) + ω := by
      ext <;> simp [ω, hb, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
    have hs1 : star g = -((((1 - g.re) : ℤ) : EI) + ω) := by
      ext <;> simp [ω, hb, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring
    have hf1 : ((((g.re : ℤ) : EI) + ω) ^ p).im = -1 := by rw [← hg1, ← hg]
    have hf2 : ((((1 - g.re : ℤ) : EI) + ω) ^ p).im = -1 := by
      have h1 : ((star g) ^ p).im = 1 := by rw [hgs]
      rw [hs1, hpo.neg_pow, QuadraticAlgebra.im_neg] at h1
      linarith
    obtain ⟨j, hj | hj⟩ : ∃ j, p = 3 * j + 1 ∨ p = 3 * j + 2 := ⟨p / 3, by omega⟩
    · exfalso
      have hw0 : (ω ^ p).im = 1 := by rw [hj]; exact (ei_im_omega_pow j).2.1
      exact hnot2 g.re (by rw [hf1, hw0]) (Or.inl hw0)
    · have hw0 : (ω ^ p).im = -1 := by rw [hj]; exact (ei_im_omega_pow j).2.2
      have hw1 : (ω ^ (p - 1)).im = 1 := by
        rw [show p - 1 = 3 * j + 1 by omega]; exact (ei_im_omega_pow j).2.1
      rw [hnormg, hb]
      rcases Int.even_or_odd g.re with he | ho
      · have := heven0 g.re he (by rw [hf1, hw0]) (Or.inr hw1)
        rw [this]; norm_num
      · have he : Even (1 - g.re) := by
          obtain ⟨k, hk⟩ := ho; exact ⟨-k, by omega⟩
        have := heven0 (1 - g.re) he (by rw [hf2, hw0]) (Or.inr hw1)
        rw [show g.re = 1 by omega]; norm_num
  · have hg1 : g = -((((-g.re) : ℤ) : EI) + ω) := by
      ext <;> simp [ω, hb, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
    have hs1 : star g = (((g.re + 1 : ℤ)) : EI) + ω := by
      ext <;> simp [ω, hb, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have hf1 : ((((-g.re : ℤ) : EI) + ω) ^ p).im = 1 := by
      have h1 : (g ^ p).im = -1 := by rw [← hg]
      rw [hg1, hpo.neg_pow, QuadraticAlgebra.im_neg] at h1
      linarith
    have hf2 : ((((g.re + 1 : ℤ) : EI) + ω) ^ p).im = 1 := by
      rw [← hs1, hgs]
    obtain ⟨j, hj | hj⟩ : ∃ j, p = 3 * j + 1 ∨ p = 3 * j + 2 := ⟨p / 3, by omega⟩
    · have hw0 : (ω ^ p).im = 1 := by rw [hj]; exact (ei_im_omega_pow j).2.1
      have hw1 : (ω ^ (p - 1)).im = 0 := by
        rw [show p - 1 = 3 * j by omega]; exact (ei_im_omega_pow j).1
      have hw2 : (ω ^ (p - 2)).im = -1 := by
        rw [show p - 2 = 3 * (j - 1) + 2 by omega]; exact (ei_im_omega_pow (j - 1)).2.2
      rw [hnormg, hb]
      rcases Int.even_or_odd g.re with he | ho
      · have := heven0 (-g.re) he.neg (by rw [hf1, hw0]) (Or.inl ⟨hw1, hw2⟩)
        rw [show g.re = 0 by omega]; norm_num
      · have he : Even (g.re + 1) := ho.add_one
        have := heven0 (g.re + 1) he (by rw [hf2, hw0]) (Or.inl ⟨hw1, hw2⟩)
        rw [show g.re = -1 by omega]; norm_num
    · exfalso
      have hw0 : (ω ^ p).im = -1 := by rw [hj]; exact (ei_im_omega_pow j).2.2
      exact hnot2 (-g.re) (by rw [hf1, hw0]; norm_num) (Or.inr hw0)

private theorem sq_add_add_one_eq_three_mul_pow_prime {X d : ℤ} {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (h : X ^ 2 + X + 1 = 3 * d ^ p) : X = 1 ∨ X = -2 := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have h3p : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  -- `X = 3t + 1` and `3t² + 3t + 1 = dᵖ`.
  obtain ⟨t, ht⟩ : ∃ t, X = 3 * t + 1 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (X ^ 2 + X + 1) 3).mpr
      (by exact_mod_cast (⟨d ^ p, h⟩ : (3 : ℤ) ∣ X ^ 2 + X + 1))
    push_cast at hz
    have h1 : ((X - 1 : ℤ) : ZMod 3) = 0 := by
      push_cast
      exact (by decide : ∀ x : ZMod 3, x ^ 2 + x + 1 = 0 → x - 1 = 0) _ hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (X - 1) 3).mp h1
    exact ⟨k, by push_cast at hk; omega⟩
  have hd : 3 * t ^ 2 + 3 * t + 1 = d ^ p := by
    have h' : 3 * (3 * t ^ 2 + 3 * t + 1) = 3 * d ^ p := by rw [← h, ht]; ring
    exact mul_left_cancel₀ (by norm_num) h'
  suffices hM : 3 * t ^ 2 + 3 * t + 1 = 1 by
    have h0 : 3 * (t * (t + 1)) = 0 := by linear_combination hM
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num)) with h' | h'
    · left; rw [ht, h']; norm_num
    · right; rw [ht, show t = -1 by omega]; norm_num
  set M := 3 * t ^ 2 + 3 * t + 1 with hMdef
  -- `M = β β̄` with `β = (t + 1) - tω`, and the two factors are coprime.
  let β : EI := ⟨t + 1, -t⟩
  let βb : EI := ⟨2 * t + 1, t⟩
  have hβb : star β = βb := by ext <;> simp [β, βb]; ring
  have hββ : β * βb = (M : EI) := by
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id, β, βb, hMdef]
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast, β, βb]
      ring
  have hsum : β + βb = ((3 * t + 2 : ℤ) : EI) := by
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, Int.cast_id, β, βb]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, β, βb]
      ring
  have hcop : IsCoprime β βb := by
    refine ⟨3 * βb - ((3 * t + 1 : ℤ) : EI), -((3 * t + 1 : ℤ) : EI), ?_⟩
    have h1 : ((3 * M - (3 * t + 1) * (3 * t + 2) : ℤ) : EI) = 1 := by
      rw [show 3 * M - (3 * t + 1) * (3 * t + 2) = 1 by rw [hMdef]; ring]
      simp
    push_cast at h1 hsum ⊢
    linear_combination 3 * hββ - (3 * (t : EI) + 1) * hsum + h1
  obtain ⟨g, hg⟩ := ei_eq_pow_of_coprime (c := (d : EI)) hp hp5 hcop
    (by rw [hββ, hd, Int.cast_pow])
  -- Twist by a root `ρ` of `ω` so that `ωβ = Pᵖ` and `ω²β̄ = P̄ᵖ`.
  let ω : EI := ⟨0, 1⟩
  have hω3 : ω ^ 3 = 1 := ei_omega_cube
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ : EI, ρ ^ p = ω ∧ (star ρ) ^ p = ω ^ 2 := by
    have hs1 : star ω = ω ^ 2 := by decide
    have hs2 : star (ω ^ 2) = ω := by decide
    obtain ⟨j, hj | hj⟩ : ∃ j, p = 3 * j + 1 ∨ p = 3 * j + 2 := ⟨p / 3, by omega⟩
    · refine ⟨ω, ?_, ?_⟩
      · rw [hj, pow_succ, pow_mul, hω3, one_pow, one_mul]
      · rw [hs1, ← pow_mul, show 2 * p = 3 * (2 * j) + 2 by omega, pow_add, pow_mul, hω3,
          one_pow, one_mul]
    · refine ⟨ω ^ 2, ?_, ?_⟩
      · rw [← pow_mul, show 2 * p = 3 * (2 * j + 1) + 1 by omega, pow_succ, pow_mul, hω3,
          one_pow, one_mul]
      · rw [hs2, hj, pow_add, pow_mul, hω3, one_pow, one_mul]
  set P := ρ * g with hPdef
  have hPp : P ^ p = ω * β := by rw [hPdef, mul_pow, hρ, ← hg]
  have hPs : (star P) ^ p = ω ^ 2 * βb := by
    rw [hPdef, star_mul', mul_pow, hρs, ← star_pow, ← hg, hβb]
  have hL : P ^ p + (star P) ^ p = -1 := by
    rw [hPp, hPs]
    ext <;> simp [ω, β, βb, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
  -- The trace `2 P.re - P.im` divides `-1`.
  have htr : P + star P = ((2 * P.re - P.im : ℤ) : EI) := by
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_intCast,
        Int.cast_id]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_star, QuadraticAlgebra.im_intCast]
      ring
  have hs : 2 * P.re - P.im = 1 ∨ 2 * P.re - P.im = -1 := by
    have h1 : P + star P ∣ 1 := by
      have := Odd.add_dvd_pow_add_pow P (star P) hpo
      rw [hL] at this
      exact dvd_neg.mp this
    rw [htr] at h1
    have h2 := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp (isUnit_of_dvd_one h1)
    rw [Int.isUnit_iff, ei_norm] at h2
    simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id] at h2
    rcases h2 with h2 | h2
    · have h3 : (2 * P.re - P.im - 1) * (2 * P.re - P.im + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left; linarith
      · right; linarith
    · nlinarith [sq_nonneg (2 * P.re - P.im)]
  -- The family `Q c = c s₀ + ω` with `s₀ = 1 + 2ω`, and the real number `Q cᵖ + Q̄ cᵖ`.
  let s0 : EI := ⟨1, 2⟩
  let Q : ℤ → EI := fun c => (c : EI) * s0 + ω
  have hQs (c : ℤ) : star (Q c) = Q (-1 - c) := by
    ext <;> simp [Q, s0, ω] <;> ring
  have hQs2 (c : ℤ) : star (Q c) = ((-c : ℤ) : EI) * s0 + ω ^ 2 := by
    ext <;> simp [Q, s0, ω, sq]; ring
  let A : ℕ → ℤ := fun m => (s0 ^ m * ω ^ (p - m)).re
  let B : ℕ → ℤ := fun m => (s0 ^ m * (ω ^ 2) ^ (p - m)).re
  let w : ℕ → ℤ := fun m => A m + (-1) ^ m * B m
  have hexpG (c : ℤ) : ((Q c) ^ p + (star (Q c)) ^ p).re =
      ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * c ^ m * w m + (p * c * w 1 + w 0) := by
    rw [QuadraticAlgebra.re_add, hQs2, qa_re_mul_add_pow c s0 ω (by omega),
      qa_re_mul_add_pow (-c) s0 (ω ^ 2) (by omega)]
    have hsplit : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * c ^ m * w m =
        ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * c ^ m * A m +
          ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * (-c) ^ m * B m := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      simp only [w, neg_pow c m]
      ring
    rw [hsplit]
    simp only [w, A, B, pow_one, pow_zero, one_mul, Nat.sub_zero]
    ring
  -- Values of `w`.
  have hpowω (n : ℕ) : ω ^ n = ω ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hw0 : w 0 = -1 := by
    simp only [w, A, B, pow_zero, one_mul, Nat.sub_zero]
    rw [← pow_mul, hpowω p, hpowω (2 * p)]
    obtain ⟨j, hj | hj⟩ : ∃ j, p = 3 * j + 1 ∨ p = 3 * j + 2 := ⟨p / 3, by omega⟩
    · rw [show p % 3 = 1 by omega, show 2 * p % 3 = 2 by omega]
      rfl
    · rw [show p % 3 = 2 by omega, show 2 * p % 3 = 1 by omega]
      rfl
  have hwp : w p = 0 := by
    simp only [w, A, B, Nat.sub_self, pow_zero, mul_one, hpo.neg_one_pow]
    ring
  have hmod (c : ℤ) : (p : ℤ) ∣ ((Q c) ^ p + (star (Q c)) ^ p).re - w 0 := by
    rw [hexpG c, add_sub_assoc, add_sub_cancel_right]
    refine dvd_add (Finset.dvd_sum fun m hm => ?_) ⟨c * w 1, by ring⟩
    obtain ⟨hm2, hmp⟩ := Finset.mem_Icc.mp hm
    rcases hmp.lt_or_eq with hlt | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by exact_mod_cast hp.dvd_choose_self (by omega) hlt) _) _
    · rw [hwp, mul_zero]
      exact dvd_zero _
  -- An even `e` with `Q eᵖ + Q̄ eᵖ = -1` is zero.
  have key (e : ℤ) (he : Even e) (hGe : ((Q e) ^ p + (star (Q e)) ^ p).re = -1) : e = 0 := by
    by_contra he0
    have h1 := hexpG e
    rw [hGe, hw0] at h1
    obtain ⟨j, hj | hj⟩ : ∃ j, p = 3 * j + 1 ∨ p = 3 * j + 2 := ⟨p / 3, by omega⟩
    · have hw1 : w 1 = 0 := by
        simp only [w, A, B]
        rw [← pow_mul, hpowω (p - 1), hpowω (2 * (p - 1)), show (p - 1) % 3 = 0 by omega,
          show 2 * (p - 1) % 3 = 0 by omega]
        rfl
      have hw2 : w 2 = 3 := by
        simp only [w, A, B]
        rw [← pow_mul, hpowω (p - 2), hpowω (2 * (p - 2)), show (p - 2) % 3 = 2 by omega,
          show 2 * (p - 2) % 3 = 1 by omega]
        rfl
      rw [hw1] at h1
      have hS0 : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * e ^ m * w m = 0 := by linarith
      exact binom_sum_ne_zero (p := p) (by omega) he he0 w (by rw [hw2]; exact ⟨1, rfl⟩) hS0
    · have hw1 : w 1 = -3 := by
        simp only [w, A, B]
        rw [← pow_mul, hpowω (p - 1), hpowω (2 * (p - 1)), show (p - 1) % 3 = 1 by omega,
          show 2 * (p - 1) % 3 = 2 by omega]
        rfl
      have hS0 : ∑ m ∈ Finset.Icc 2 p, (p.choose m : ℤ) * e ^ m * w m + p * e * w 1 = 0 := by
        linarith
      exact binom_sum_add_linear_ne_zero (p := p) hpo he he0 w
        (by rw [hw1]; exact ⟨-2, by norm_num⟩) hS0
  -- It suffices that `P` has norm one.
  have hNP : P.norm = 1 → M = 1 := by
    intro h1
    have h2 := congrArg QuadraticAlgebra.norm hPp
    rw [map_pow, h1, one_pow, map_mul, ei_norm ω, ei_norm β] at h2
    simp only [ω, β] at h2
    rw [hMdef]
    linarith
  apply hNP
  rcases hs with hs | hs
  · exfalso
    have hPQ : P = -(Q (-P.re)) := by
      ext <;> simp [Q, s0, ω]; linarith
    have hG : ((Q (-P.re)) ^ p + (star (Q (-P.re))) ^ p).re = 1 := by
      have h1 := congrArg QuadraticAlgebra.re hL
      rw [hPQ, star_neg, hpo.neg_pow, hpo.neg_pow, ← neg_add, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at h1
      linarith
    have h2 := hmod (-P.re)
    rw [hG, hw0] at h2
    have := Int.le_of_dvd (by norm_num) h2
    omega
  · have hPQ : P = Q P.re := by
      ext <;> simp [Q, s0, ω]; linarith
    have hG : ((Q P.re) ^ p + (star (Q P.re)) ^ p).re = -1 := by
      rw [← hPQ, hL, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
    have hG' : ((Q (-1 - P.re)) ^ p + (star (Q (-1 - P.re))) ^ p).re = -1 := by
      rw [← hQs, star_star, add_comm]
      exact hG
    rcases Int.even_or_odd P.re with he | ho
    · have h0 := key P.re he hG
      rw [hPQ, h0, ei_norm]
      norm_num [Q, s0, ω, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
    · have he : Even (-1 - P.re) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨-k - 1, by omega⟩
      have h0 := key (-1 - P.re) he hG'
      rw [hPQ, show P.re = -1 by omega, ei_norm]
      norm_num [Q, s0, ω, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]

private theorem sq_add_one_eq_pow_prime {Z c : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Z ^ 2 + 1 = c ^ p) : Z = 0 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨n, hn⟩ := hodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- `Z` is even.
  have hZe : Even Z := by
    rcases Int.even_or_odd Z with he | ho
    · exact he
    obtain ⟨u, hu, hu2⟩ := sq_add_one_of_odd ho
    exfalso
    obtain ⟨c', rfl⟩ : (2 : ℤ) ∣ c := Int.prime_two.dvd_of_dvd_pow (n := p) ⟨u, by rw [← h, hu]⟩
    apply hu2
    have h4 : (2 : ℤ) ^ 2 ∣ 2 * u := by
      rw [← hu, h, mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
    obtain ⟨k, hk⟩ := h4
    exact ⟨k, by norm_num at hk; omega⟩
  obtain ⟨r, hr⟩ := hZe
  have ht : Z ^ 2 = 2 * (2 * r ^ 2) := by rw [hr]; ring
  -- Factor `Z² + 1 = (Z + i)(Z - i)` into coprime factors.
  let z : GI := ⟨Z, 1⟩
  let zb : GI := ⟨Z, -1⟩
  have hzz : z * zb = (c : GI) ^ p := by
    have h1 : z * zb = ((Z ^ 2 + 1 : ℤ) : GI) := by
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id, z, zb]
        ring
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast, z, zb]
        ring
    rw [h1, h]
    push_cast
    rfl
  have hcop : IsCoprime z zb := ⟨⟨Z, 2 * r ^ 2 - 1⟩, ⟨0, -(2 * r ^ 2)⟩, by
    ext <;> simp [z, zb, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> linarith⟩
  obtain ⟨g, hg⟩ := gi_eq_pow_of_coprime ⟨n, hn⟩ hcop hzz
  have him : g.im ∣ 1 := by
    have := qa_im_dvd_im_pow g p
    rwa [← hg] at this
  have hε : g.im = 1 ∨ g.im = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one him)
  have hε2 : g.im ^ 2 = 1 := by rcases hε with h' | h' <;> rw [h'] <;> norm_num
  let ι : GI := ⟨0, g.im⟩
  have hgι : g = (g.re : GI) + ι := by
    ext <;> simp [ι, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  have hι2 : ι ^ 2 = -1 := by
    ext <;> simp [ι, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; nlinarith [hε2]
  have hιeven (j : ℕ) : ι ^ (2 * j) = (((-1 : ℤ) ^ j : ℤ) : GI) := by
    rw [pow_mul, hι2]
    push_cast
    rfl
  have hιodd (j : ℕ) : ι ^ (2 * j + 1) = (((-1 : ℤ) ^ j : ℤ) : GI) * ι := by
    rw [pow_succ, hιeven]
  have himeven (j : ℕ) : (ι ^ (2 * j)).im = 0 := by
    rw [hιeven]
    rfl
  have himodd (j : ℕ) : (ι ^ (2 * j + 1)).im = (-1) ^ j * g.im := by
    rw [hιodd, qa_im_intCast_mul]
  -- `g.re` is even.
  have hnorm : (g.re ^ 2 + g.im ^ 2) ^ p = Z ^ 2 + 1 := by
    have h1 := congrArg QuadraticAlgebra.norm hg
    rw [map_pow, gi_norm, gi_norm] at h1
    simpa [z] using h1.symm
  have hae : Even g.re := by
    rcases Int.even_or_odd g.re with he | ho
    · exact he
    exfalso
    have h1 : Even (g.re ^ 2 + g.im ^ 2) := by
      rw [hε2]
      exact ho.pow.add_odd odd_one
    have h2 : Even (Z ^ 2 + 1) := by
      rw [← hnorm]
      exact h1.pow_of_ne_zero (by omega)
    rw [ht] at h2
    obtain ⟨k, hk⟩ := h2
    omega
  -- The imaginary part of `(a + ι)ᵖ`.
  have hexp := qa_im_add_pow g.re ι (by omega : 2 ≤ p)
  rw [← hgι, ← hg] at hexp
  have hp1 : p - 1 = 2 * n := by omega
  rw [hp1, himeven, hn, himodd] at hexp
  change (1 : ℤ) = _ at hexp
  set S := ∑ m ∈ Finset.Icc 2 (2 * n + 1), ((2 * n + 1).choose m : ℤ) * g.re ^ m *
    (ι ^ (2 * n + 1 - m)).im with hS
  have hw2 : Odd ((ι ^ (2 * n + 1 - 2)).im) := by
    rw [show 2 * n + 1 - 2 = 2 * (n - 1) + 1 by omega, himodd]
    rcases neg_one_pow_eq_or ℤ (n - 1) with h1 | h1 <;> rcases hε with h2 | h2 <;>
      rw [h1, h2] <;> exact Int.odd_iff.mpr (by norm_num)
  have hσ : (-1 : ℤ) ^ n * g.im = 1 ∨ (-1 : ℤ) ^ n * g.im = -1 := by
    rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;> rcases hε with h2 | h2 <;> rw [h1, h2] <;>
      norm_num
  rcases hσ with hσ | hσ
  · -- The sum vanishes, so `g.re = 0` and then `Z = 0`.
    have hS0 : S = 0 := by rw [hσ] at hexp; linarith
    by_contra hZ0
    have ha0 : g.re ≠ 0 := by
      intro ha0
      apply hZ0
      have hgi : g = ι := by rw [hgι, ha0]; simp
      have hZr : Z = (g ^ p).re := by rw [← hg]
      rw [hZr, hgi, hn, hιodd, qa_re_intCast_mul]
      simp [ι]
    exact binom_sum_ne_zero (by omega) hae ha0 (fun m => (ι ^ (2 * n + 1 - m)).im) hw2 hS0
  · -- The sum is `2`, but it is a multiple of `g.re² ≠ ±1, ±2`.
    exfalso
    have hS2 : S = 2 := by rw [hσ] at hexp; linarith
    have hdvd : g.re ^ 2 ∣ S := by
      apply Finset.dvd_sum
      intro m hm
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (Finset.mem_Icc.mp hm).1) _) _
    rw [hS2] at hdvd
    obtain ⟨b, hb⟩ := hae
    rw [hb] at hdvd
    rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0] at hdvd
      norm_num at hdvd
    · have h1 := Int.le_of_dvd (by norm_num) hdvd
      have h2 : 0 < b ^ 2 := by positivity
      nlinarith

private theorem sq_add_one_eq_two_mul_pow_prime {Z c : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Z ^ 2 + 1 = 2 * c ^ p) : Z = 1 ∨ Z = -1 := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k, hk⟩ := hpo; omega
  obtain ⟨r, hr⟩ : Odd Z := by
    rcases Int.even_or_odd Z with he | ho
    · exact absurd ⟨c ^ p, h⟩ (not_two_dvd_sq_add_one he)
    · exact ho
  have hN : 2 * r ^ 2 + 2 * r + 1 = c ^ p := by
    have h' : 2 * (2 * r ^ 2 + 2 * r + 1) = 2 * c ^ p := by rw [← h, hr]; ring
    exact mul_left_cancel₀ two_ne_zero h'
  suffices hM : 2 * r ^ 2 + 2 * r + 1 = 1 by
    have h0 : 2 * (r * (r + 1)) = 0 := by linear_combination hM
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num)) with h' | h'
    · left; rw [hr, h']; norm_num
    · right; rw [hr, show r = -1 by omega]; norm_num
  set M := 2 * r ^ 2 + 2 * r + 1 with hMdef
  -- `(Z + i)/(1 + i) = γ = (r + 1) - r i` has norm `M`; `γ` and `γ̄` are coprime.
  let γ : GI := ⟨r + 1, -r⟩
  let γb : GI := ⟨r + 1, r⟩
  let I : GI := ⟨0, 1⟩
  let q : GI := ⟨1, -1⟩
  let q2 : GI := ⟨1, 1⟩
  have hγb : star γ = γb := by ext <;> simp [γ, γb]
  have hγγ : γ * γb = (M : GI) := by
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id, γ, γb, hMdef]
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast, γ, γb]
      ring
  have hlin : q * γ + q2 * γb = 2 := by
    ext <;> simp [q, q2, γ, γb, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
  have hcop : IsCoprime γ γb := by
    refine ⟨γb - ((r ^ 2 + r : ℤ) : GI) * q, -(((r ^ 2 + r : ℤ) : GI) * q2), ?_⟩
    have h1 : ((M - 2 * (r ^ 2 + r) : ℤ) : GI) = 1 := by
      rw [show M - 2 * (r ^ 2 + r) = 1 by rw [hMdef]; ring]
      simp
    push_cast at h1 ⊢
    linear_combination hγγ - ((r : GI) ^ 2 + r) * hlin + h1
  obtain ⟨g, hg⟩ := gi_eq_pow_of_coprime (c := (c : GI)) hpo hcop (by rw [hγγ, hN, Int.cast_pow])
  have hγ1 : (q * γ).re = 1 := by simp [q, γ]
  have hγ2 : (q * (I * γb)).re = 1 := by simp [q, γb, I]
  have hnγ : g.norm ^ p = M := by
    have h1 := congrArg QuadraticAlgebra.norm hg
    rw [map_pow] at h1
    rw [← h1, gi_norm, hMdef]
    simp only [γ]
    ring
  -- With `σ = ±1`, `ρ = σ i` is a `p`-th root of `i`; then `g + ρ ḡ ∣ 1 + i`.
  have finish (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hρ : ((σ : GI) * I) ^ p = I)
      (hu : ∀ m, 2 ≤ m → 2 ∣ (q * ((⟨1, -σ⟩ : GI) ^ m * (⟨0, σ⟩ : GI) ^ (p - m))).re)
      (hw0 : (q * (⟨0, σ⟩ : GI) ^ p).re = 1) (hwp : (q * (⟨1, -σ⟩ : GI) ^ p).re = 0)
      (hw12 : ((q * ((⟨1, -σ⟩ : GI) * (⟨0, σ⟩ : GI) ^ (p - 1))).re = 0 ∧
          (q * ((⟨1, -σ⟩ : GI) ^ 2 * (⟨0, σ⟩ : GI) ^ (p - 2))).re = -2) ∨
        (q * ((⟨1, -σ⟩ : GI) * (⟨0, σ⟩ : GI) ^ (p - 1))).re = -2) : M = 1 := by
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσp : σ ^ p = σ := by rcases hσ with rfl | rfl <;> simp [hpo.neg_one_pow]
    set H := ((σ : GI) * I) * star g with hH
    have hHp : H ^ p = I * γb := by rw [hH, mul_pow, hρ, ← star_pow, ← hg, hγb]
    have hsum : g ^ p + H ^ p = q2 := by
      rw [hHp, ← hg]
      ext <;> simp [γ, γb, I, q2]
    set s := g.re + σ * g.im with hsdef
    have hgH : g + H = (s : GI) * ⟨1, σ⟩ := by
      ext
      · simp [hH, I, s, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      · simp [hH, I, s, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
        linear_combination -g.im * hσ2
    have hs : s = 1 ∨ s = -1 := by
      have hn := map_dvd QuadraticAlgebra.norm
        (show g + H ∣ q2 by rw [← hsum]; exact Odd.add_dvd_pow_add_pow g H hpo)
      rw [hgH, map_mul, gi_norm, gi_norm, gi_norm] at hn
      simp only [q2, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id] at hn
      have hn2 : s ^ 2 * 2 ∣ 1 * 2 := by
        convert hn using 1 <;> [rw [show σ ^ 2 = σ * σ by ring, hσ2]; norm_num]; ring
      have h3 : s ^ 2 ∣ 1 := (mul_dvd_mul_iff_right (by norm_num : (2 : ℤ) ≠ 0)).mp hn2
      have h4 : IsUnit (s ^ 2) := isUnit_of_dvd_one h3
      rw [Int.isUnit_iff] at h4
      rcases h4 with h4 | h4
      · have h5 : (s - 1) * (s + 1) = 0 := by linear_combination h4
        rcases mul_eq_zero.mp h5 with h6 | h6
        · left; linarith
        · right; linarith
      · nlinarith [sq_nonneg s]
    have hg' : g = (g.re : GI) * ⟨1, -σ⟩ + (s : GI) * ⟨0, σ⟩ := by
      ext
      · simp
      · simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, s]
        linear_combination -g.im * hσ2
    -- `s = 1` modulo `p`.
    have hs1 : s = 1 := by
      have hmod := qa_re_mul_add_pow_modp q g.re ⟨1, -σ⟩ ((s : GI) * ⟨0, σ⟩) hp
      rw [← hg', ← hg, hwp, mul_zero, sub_zero, hγ1, mul_pow, ← Int.cast_pow,
        mul_left_comm, qa_re_intCast_mul, hw0, mul_one] at hmod
      rcases hs with h' | h'
      · exact h'
      · exfalso
        rw [h'] at hmod
        have h2 : (p : ℤ) ∣ 2 := by simpa [hpo.neg_one_pow] using hmod
        have := Int.le_of_dvd (by norm_num) h2
        omega
    rw [hs1, Int.cast_one, one_mul] at hg'
    have hH' : H = (((1 - g.re) : ℤ) : GI) * ⟨1, -σ⟩ + ⟨0, σ⟩ := by
      ext
      · simp [hH, I, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
        linear_combination hs1
      · simp [hH, I, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
        ring
    have h1 : (q * ((g.re : GI) * ⟨1, -σ⟩ + ⟨0, σ⟩) ^ p).re = 1 := by rw [← hg', ← hg, hγ1]
    have h2 : (q * ((((1 - g.re) : ℤ) : GI) * ⟨1, -σ⟩ + ⟨0, σ⟩) ^ p).re = 1 := by
      rw [← hH', hHp, hγ2]
    have ha := gi_two_values hpo hp3 q ⟨1, -σ⟩ ⟨0, σ⟩ hu hw0 hw12 h1 h2
    have hre : ((g.re : GI) * ⟨1, -σ⟩ + ⟨0, σ⟩).re = g.re := by
      simp
    have him : ((g.re : GI) * ⟨1, -σ⟩ + ⟨0, σ⟩).im = σ * (1 - g.re) := by
      simp
      ring
    have hng : g.norm = 1 := by
      rw [hg', gi_norm, hre, him]
      rcases ha with ha | ha <;> rw [ha]
      · linear_combination hσ2
      · ring
    rw [← hnγ, hng, one_pow]
  have hI4 : I ^ 4 = 1 := by decide
  obtain ⟨k, hk | hk⟩ : ∃ k, p = 4 * k + 1 ∨ p = 4 * k + 3 :=
    ⟨p / 4, by obtain ⟨j, hj⟩ := hpo; omega⟩
  · -- `p ≡ 1 (mod 4)`: `σ = 1`.
    have hk1 : 1 ≤ k := by omega
    refine finish 1 (Or.inl rfl) ?_ ?_ ?_ ?_ ?_
    · rw [Int.cast_one, one_mul, hk, pow_succ, pow_mul, hI4, one_pow, one_mul]
    · intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      rw [pow_add, show (⟨1, -1⟩ : GI) ^ 2 = ((2 : ℤ) : GI) * ⟨0, -1⟩ by decide,
        show q * ((⟨1, -1⟩ : GI) ^ j * (((2 : ℤ) : GI) * ⟨0, -1⟩) * (⟨0, 1⟩ : GI) ^ (p - (j + 2))) =
          ((2 : ℤ) : GI) * (q * ((⟨1, -1⟩ : GI) ^ j * ⟨0, -1⟩ * (⟨0, 1⟩ : GI) ^ (p - (j + 2)))) by
          ring, qa_re_intCast_mul]
      exact dvd_mul_right _ _
    · rw [hk, pow_succ, pow_mul, show (⟨0, 1⟩ : GI) ^ 4 = 1 by decide, one_pow, one_mul]
      rfl
    · rw [hk, pow_succ, pow_mul, show (⟨1, -1⟩ : GI) ^ 4 = (((-4 : ℤ)) : GI) by decide,
        ← Int.cast_pow, mul_left_comm, qa_re_intCast_mul,
        show (q * (⟨1, -1⟩ : GI)).re = 0 by rfl, mul_zero]
    · left
      constructor
      · rw [show p - 1 = 4 * k by omega, pow_mul, show (⟨0, 1⟩ : GI) ^ 4 = 1 by decide, one_pow,
          mul_one]
        rfl
      · rw [show p - 2 = 4 * (k - 1) + 3 by omega, pow_add, pow_mul,
          show (⟨0, 1⟩ : GI) ^ 4 = 1 by decide, one_pow, one_mul]
        rfl
  · -- `p ≡ 3 (mod 4)`: `σ = -1`.
    refine finish (-1) (Or.inr rfl) ?_ ?_ ?_ ?_ ?_
    all_goals try simp only [neg_neg]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, hk, pow_add, pow_mul,
        show (-I) ^ 4 = 1 by decide, one_pow, one_mul]
      decide
    · intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      rw [pow_add, show (⟨1, 1⟩ : GI) ^ 2 = ((2 : ℤ) : GI) * ⟨0, 1⟩ by decide,
        show q * ((⟨1, 1⟩ : GI) ^ j * (((2 : ℤ) : GI) * ⟨0, 1⟩) * (⟨0, -1⟩ : GI) ^ (p - (j + 2))) =
          ((2 : ℤ) : GI) * (q * ((⟨1, 1⟩ : GI) ^ j * ⟨0, 1⟩ * (⟨0, -1⟩ : GI) ^ (p - (j + 2)))) by
          ring, qa_re_intCast_mul]
      exact dvd_mul_right _ _
    · rw [hk, pow_add, pow_mul, show (⟨0, -1⟩ : GI) ^ 4 = 1 by decide, one_pow, one_mul]
      rfl
    · rw [hk, pow_add, pow_mul, show (⟨1, 1⟩ : GI) ^ 4 = (((-4 : ℤ)) : GI) by decide,
        ← Int.cast_pow, mul_left_comm, qa_re_intCast_mul,
        show (q * (⟨1, 1⟩ : GI) ^ 3).re = 0 by rfl, mul_zero]
    · right
      rw [show p - 1 = 4 * k + 2 by omega, pow_add, pow_mul,
        show (⟨0, -1⟩ : GI) ^ 4 = 1 by decide, one_pow, one_mul]
      rfl

private theorem mul_pow_cube_sub_ne_one_of_mod_nine {x V : ℤ} {k : ℕ} (hx : 1 < x.natAbs)
    (hk : 0 < k) (h9 : x % 9 = 0 ∨ (x % 9 = 8 ∧ Odd k)) :
    x * (x ^ k) ^ 3 - (x - 1) * V ^ 3 ≠ 1 := by
  intro heq
  have hd : (3 : ℤ) ∣ x ^ k - V := by
    rcases le_or_gt 2 x with hx' | hx'
    · exact NagellLjunggren.consecutive_cubic_mod_three (a := x) (b := x - 1)
        (by ring) (by omega) heq
    · rw [← neg_sub V, dvd_neg]
      apply NagellLjunggren.consecutive_cubic_mod_three (a := 1 - x) (b := -x)
        (by ring) (by omega)
      linear_combination heq
  have hmod := congrArg (fun z : ℤ => (z : ZMod 3)) heq
  have hV : ((x ^ k : ℤ) : ZMod 3) = (V : ZMod 3) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← neg_sub (x ^ k), dvd_neg]; exact hd
  push_cast at hV hmod
  rw [← hV] at hmod
  have hu : ((x : ZMod 3) ^ k) ^ 3 = 1 := by linear_combination hmod
  rcases h9 with h0 | ⟨h8, ho⟩
  · have hx3 : (x : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by omega)
    rw [hx3, zero_pow hk.ne'] at hu
    exact (by decide : (0 : ZMod 3) ^ 3 ≠ 1) hu
  · have hx3 : (x : ZMod 3) = -1 := by
      rw [← ZMod.intCast_mod x 3]; simp [show x % 3 = 2 by omega]; rfl
    rw [hx3, ho.neg_one_pow] at hu
    exact (by decide : (-1 : ZMod 3) ^ 3 ≠ 1) hu

private theorem geom_sum_zmod_three {x : ℤ} (hx : x % 3 = 1) (m : ℕ) :
    (((∑ i ∈ Finset.range m, x ^ i : ℤ)) : ZMod 3) = m := by
  have hx3 : (x : ZMod 3) = 1 := by
    rw [← ZMod.intCast_mod x 3]
    simp [hx]
  push_cast
  simp [hx3]

private theorem mul_pow_cube_sub_ne_one {x V : ℤ} {k : ℕ} (hx : 1 < x.natAbs) (hk : 0 < k) :
    x * (x ^ k) ^ 3 - (x - 1) * V ^ 3 ≠ 1 := by
  intro h
  have hn : x ^ (3 * k + 1) - 1 = (x - 1) * V ^ 3 := by
    rw [pow_succ, pow_mul']
    linear_combination h
  by_cases h2356 : x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 5 ∨ x % 9 = 6
  · exact nagell_ljunggren_cube_no_solution (3 * k + 1) (by omega) x V h2356 hn
  by_cases h08 : x % 9 = 0 ∨ (x % 9 = 8 ∧ Odd k)
  · exact mul_pow_cube_sub_ne_one_of_mod_nine hx hk h08 h
  -- Otherwise `x ^ k ≡ V ≡ 1 (mod 3)` and `eq_of_succ_mul_cube_sub_mul_cube_eq_one` applies.
  have hcube : ∀ v : ZMod 3, v ^ 3 = 1 → v = 1 := by decide
  have hUV : ((x ^ k : ℤ) : ZMod 3) = 1 ∧ (V : ZMod 3) = 1 := by
    by_cases h1 : x % 3 = 1
    · have hx3 : (x : ZMod 3) = 1 := by
        rw [← ZMod.intCast_mod x 3]
        simp [h1]
      refine ⟨by push_cast; rw [hx3, one_pow], hcube _ ?_⟩
      have hx1 := sub_one_ne_zero hx
      have hB : V ^ 3 = ∑ i ∈ Finset.range (3 * k + 1), x ^ i := by
        apply mul_left_cancel₀ hx1
        rw [← hn]
        exact (geom_sum_mul x (3 * k + 1)).symm.trans (mul_comm _ _)
      have := congrArg (fun z : ℤ => (z : ZMod 3)) hB
      rw [geom_sum_zmod_three h1] at this
      push_cast at this
      rw [this]
      simp [show (3 : ZMod 3) = 0 from rfl]
    · have h8 : x % 9 = 8 ∧ Even k := by
        refine ⟨by omega, ?_⟩
        rcases Nat.even_or_odd k with he | ho
        · exact he
        · exact absurd (Or.inr ⟨by omega, ho⟩) h08
      have hx3 : (x : ZMod 3) = 2 := by
        rw [← ZMod.intCast_mod x 3]
        simp [show x % 3 = 2 by omega]
      obtain ⟨j, hj⟩ := h8.2
      have h2k : (2 : ZMod 3) ^ k = 1 := by
        rw [hj, ← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 from rfl, one_pow]
      have hU : ((x ^ k : ℤ) : ZMod 3) = 1 := by
        push_cast
        rw [hx3, h2k]
      refine ⟨hU, hcube _ ?_⟩
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h
      push_cast at this
      rw [hx3, h2k] at this
      linear_combination -this
  have heq : x ^ k = V := by
    rcases le_or_gt 2 x with hx2 | hxn
    · exact NagellLjunggren.eq_of_succ_mul_cube_sub_mul_cube_eq_one (a := x) (b := x - 1)
        (by omega) (by ring) h hUV.1 hUV.2
    · exact (NagellLjunggren.eq_of_succ_mul_cube_sub_mul_cube_eq_one (a := 1 - x) (b := -x)
        (U := V) (V := x ^ k) (by omega) (by ring) (by linear_combination h) hUV.2 hUV.1).symm
  rw [← heq] at h
  have h1 : (x ^ k) ^ 3 = 1 := by linear_combination h
  have hX := one_lt_natAbs_pow hx hk
  have h3 : (x ^ k).natAbs ^ 3 = 1 := by rw [← Int.natAbs_pow, h1]; rfl
  have : 2 ^ 3 ≤ (x ^ k).natAbs ^ 3 := Nat.pow_le_pow_left hX 3
  omega

private theorem sq_add_one_and_add_one {X a b : ℤ} (h1 : X ^ 2 + 1 = 2 * a ^ 2)
    (h2 : X + 1 = 2 * b ^ 2) : X = -1 ∨ X = 1 ∨ X = 7 := by
  have hX : X = 2 * b ^ 2 - 1 := by linarith
  subst hX
  have e2 : Even 2 := ⟨1, rfl⟩
  have ha2 : b ^ 2 * b ^ 2 + (b ^ 2 - 1) * (b ^ 2 - 1) = |a| * |a| := by
    have h' : 2 * (|a| * |a|) = 2 * (b ^ 2 * b ^ 2 + (b ^ 2 - 1) * (b ^ 2 - 1)) := by
      rw [← sq, e2.pow_abs]; linear_combination -h1
    exact (mul_left_cancel₀ two_ne_zero h').symm
  by_cases hb : b ^ 2 ≤ 1
  · have hb1 : -1 ≤ b := by nlinarith
    have hb2 : b ≤ 1 := by nlinarith
    interval_cases b <;> norm_num
  push Not at hb
  have hapos : 0 < |a| := by
    rcases (abs_nonneg a).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at ha2; nlinarith
  have hcop : Int.gcd (b ^ 2) (b ^ 2 - 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -1, by ring⟩
  rcases Int.even_or_odd b with ⟨c, hc⟩ | hbo
  · -- `b` even: the even leg is `b²`.
    right; right
    have hb2c : b ^ 2 = 4 * c ^ 2 := by rw [hc]; ring
    have hpar : (b ^ 2 - 1) % 2 = 1 := by omega
    have ha2' : (b ^ 2 - 1) * (b ^ 2 - 1) + b ^ 2 * b ^ 2 = |a| * |a| := by linarith
    obtain ⟨m, n, hm1, hm2, -, hmn, hpar', hm0⟩ :=
      PythagoreanTriple.coprime_classification' (x := b ^ 2 - 1) (y := b ^ 2) (z := |a|) ha2'
        (by rw [Int.gcd_comm]; exact hcop) hpar hapos
    have hmn0 : 0 < m * n := by nlinarith
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hmn0; simp at hmn0
    have hn : 0 < n := by
      by_contra hc'
      push Not at hc'
      nlinarith
    have hpell : (m - n) ^ 2 - 2 * n ^ 2 = -1 := by linear_combination -hm1 + hm2
    have hmn2 : m * n = 2 * c ^ 2 := by
      have h' : 2 * (m * n) = 2 * (2 * c ^ 2) := by linear_combination -hm2 + hb2c
      exact mul_left_cancel₀ two_ne_zero h'
    have hcmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    rcases hpar' with ⟨hme, hno⟩ | ⟨hmo, hne⟩
    · obtain ⟨m', hm'⟩ : (2 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero hme
      have hmn3 : m' * n = c ^ 2 := by
        have h' : 2 * (m' * n) = 2 * c ^ 2 := by rw [hm'] at hmn2; linear_combination hmn2
        exact mul_left_cancel₀ two_ne_zero h'
      have hcop' : IsCoprime m' n := by
        rw [hm'] at hcmn
        exact hcmn.of_mul_left_right
      obtain ⟨g, hg⟩ := sq_of_coprime hcop' (by omega) hmn3
      obtain ⟨P, hP⟩ : ∃ P, m + n = 2 * P + 1 := ⟨(m + n - 1) / 2, by omega⟩
      have hPP : P * (P + 1) = 2 * g ^ 4 := by
        have h' : 4 * (P * (P + 1)) = 4 * (2 * g ^ 4) := by
          have hp2 : (m + n) ^ 2 - 2 * m ^ 2 = 1 := by linear_combination -hpell
          rw [hP, hm', hg] at hp2
          linear_combination hp2
        exact mul_left_cancel₀ (by norm_num) h'
      have hP0 : 0 < P := by omega
      rcases Int.even_or_odd P with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
      · exfalso
        have hQQ : Q * (2 * Q + 1) = g ^ 4 := by
          have h' : 2 * (Q * (2 * Q + 1)) = 2 * g ^ 4 := by
            rw [hQ] at hPP; linear_combination hPP
          exact mul_left_cancel₀ two_ne_zero h'
        have hQc : IsCoprime Q (2 * Q + 1) := ⟨-2, 1, by ring⟩
        obtain ⟨v, hv⟩ := pow_four_of_coprime hQc.symm (by omega) (by omega)
          (by rw [mul_comm]; exact hQQ)
        obtain ⟨u, hu⟩ := pow_four_of_coprime hQc (by omega) (by omega) hQQ
        have hu0 := pow_four_sub_two_mul_pow_four (u := u) (v := v) (by rw [← hv, ← hu]; ring)
        rw [hu0] at hu
        norm_num at hu
        omega
      · have hQQ : (2 * Q + 1) * (Q + 1) = g ^ 4 := by
          have h' : 2 * ((2 * Q + 1) * (Q + 1)) = 2 * g ^ 4 := by
            rw [hQ] at hPP; linear_combination hPP
          exact mul_left_cancel₀ two_ne_zero h'
        have hQ0 : 0 ≤ Q := by omega
        have hQc : IsCoprime (2 * Q + 1) (Q + 1) := ⟨-1, 2, by ring⟩
        obtain ⟨u, hu⟩ := pow_four_of_coprime hQc (by omega) (by omega) hQQ
        obtain ⟨v, hv⟩ := pow_four_of_coprime hQc.symm (by omega) (by omega)
          (by rw [mul_comm]; exact hQQ)
        have hF : (v ^ 2) ^ 4 - u ^ 4 = (v ^ 4 - 1) ^ 2 := by linear_combination hu - 2 * hv
        rcases fermat_quartic_diff hF with h0 | h0 | h0
        · exfalso
          have hv0 : v = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
          rw [hv0] at hv
          norm_num at hv
          omega
        · exfalso
          rw [h0] at hu
          norm_num at hu
          omega
        · have hQ0' : Q = 0 := by linarith
          have hmn' : m = 2 ∧ n = 1 := by omega
          rw [hm2, hmn'.1, hmn'.2]
          norm_num
    · exfalso
      obtain ⟨n', hn'⟩ : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero hne
      obtain ⟨r, hr⟩ : ∃ r, m - n = 2 * r + 1 := ⟨(m - n - 1) / 2, by omega⟩
      have h' : (2 : ℤ) = 4 * (2 * n' ^ 2 - r ^ 2 - r) := by
        rw [hr, hn'] at hpell
        linear_combination hpell
      omega
  · -- `b` odd: the odd leg is `b²`.
    exfalso
    have hpar : b ^ 2 % 2 = 1 := Int.odd_iff.mp hbo.pow
    obtain ⟨m, n, hm1, hm2, -, hmn, hpar', hm0⟩ :=
      PythagoreanTriple.coprime_classification' (x := b ^ 2) (y := b ^ 2 - 1) (z := |a|) ha2
        hcop hpar hapos
    have hmn0 : 0 < m * n := by nlinarith
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hmn0; simp at hmn0
    have hn : 0 < n := by
      by_contra hc'
      push Not at hc'
      nlinarith
    have hnm : n < m := by nlinarith
    have hpell : (m - n) ^ 2 - 2 * n ^ 2 = 1 := by linear_combination -hm1 + hm2
    have hcop2 : IsCoprime (m - n) (m + n) :=
      isCoprime_sub_add (Int.isCoprime_iff_gcd_eq_one.mpr hmn) (by omega)
    have hprod : (m - n) * (m + n) = b ^ 2 := by rw [hm1]; ring
    obtain ⟨e, he⟩ := sq_of_coprime hcop2 (by omega) hprod
    obtain ⟨f, hf⟩ := sq_of_coprime hcop2.symm (by omega) (by rw [mul_comm]; exact hprod)
    have h2m : 2 * m = e ^ 2 + f ^ 2 := by linarith
    have h2n : 2 * n = f ^ 2 - e ^ 2 := by linarith
    have hp4 : (2 * m - 2 * n) ^ 2 - 2 * (2 * n) ^ 2 = 4 := by linear_combination 4 * hpell
    rw [h2m, h2n] at hp4
    have hW : (e ^ 2 + f ^ 2) ^ 2 = 2 + 2 * f ^ 4 := by
      have h' : 2 * (e ^ 2 + f ^ 2) ^ 2 = 2 * (2 + 2 * f ^ 4) := by linear_combination hp4
      exact mul_left_cancel₀ two_ne_zero h'
    have key : (e ^ 2 + f ^ 2) ^ 4 - (2 * f) ^ 4 = ((e ^ 2 + f ^ 2) ^ 2 - 4) ^ 2 := by
      linear_combination 8 * hW
    rcases fermat_quartic_diff key with h0 | h0 | h0
    · omega
    · have hf0 : f = 0 := by omega
      rw [hf0] at hf
      norm_num at hf
      omega
    · have hW0 : 0 ≤ e ^ 2 + f ^ 2 := by positivity
      have h3 : (e ^ 2 + f ^ 2 - 2) * (e ^ 2 + f ^ 2 + 2) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp h3 with h | h
      · omega
      · omega

open NagellLjunggren (odd_sq_no_solution)

private theorem sq_add_add_one_eq_sq {x y : ℤ} (h : x ^ 2 + x + 1 = y ^ 2) :
    x = 0 ∨ x = -1 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · by_contra hc
    have hx2 : x ≤ -2 := by omega
    exact sq_ne_of_lt_of_lt (u := y) (k := -x - 1) (by omega) (by nlinarith) (by nlinarith) h.symm
  · exact Or.inl hx
  · exact absurd h.symm (sq_ne_of_lt_of_lt (k := x) hx.le (by nlinarith) (by nlinarith))

private theorem quartic_eq_sq {x y : ℤ} (h : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = y ^ 2) :
    x = 0 ∨ x = -1 ∨ x = 3 := by
  by_cases hr : -1 ≤ x ∧ x ≤ 3
  · obtain ⟨h1, h2⟩ := hr
    interval_cases x
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · norm_num at h
      exact absurd h.symm (sq_ne_of_lt_of_lt (k := 2) (by norm_num) (by norm_num) (by norm_num))
    · norm_num at h
      exact absurd h.symm (sq_ne_of_lt_of_lt (k := 5) (by norm_num) (by norm_num) (by norm_num))
    · exact Or.inr (Or.inr rfl)
  · exfalso
    have hk : 0 ≤ 2 * x ^ 2 + x := by nlinarith
    have hlt : 0 < (x - 3) * (x + 1) := by
      rcases not_and_or.mp hr with h' | h' <;> nlinarith
    exact sq_ne_of_lt_of_lt (u := 2 * y) (N := 4 * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) hk
      (by nlinarith [sq_nonneg (3 * x + 2)]) (by nlinarith) (by rw [h]; ring)

/-! ### Exponent two -/

private theorem sq_even {m : ℕ} {x y : ℤ} (hx : 1 < x.natAbs) (hm : 2 ≤ m)
    (heq : x ^ (2 * m) - 1 = (x - 1) * y ^ 2)
    (ih : ∀ k, 2 < k → k < 2 * m → ∀ {w : ℤ}, x ^ k - 1 = (x - 1) * w ^ 2 →
      (x = 3 ∧ k = 5) ∨ (x = 7 ∧ k = 4)) :
    x = 7 ∧ m = 2 := by
  have hx1 := sub_one_ne_zero hx
  have hX : 1 < (x ^ m).natAbs := one_lt_natAbs_pow hx (by omega)
  have hsq : x ^ (2 * m) = (x ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hX4 : 4 ≤ (x ^ m) ^ 2 := by
    rw [← Int.natAbs_sq]
    have : (2 : ℤ) ≤ ((x ^ m).natAbs : ℤ) := by exact_mod_cast hX
    nlinarith
  -- A negative base makes the right-hand side nonpositive.
  have hx2 : 2 ≤ x := by
    by_contra hneg
    have h1 : (x - 1) * y ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg y)
    rw [hsq] at heq
    linarith
  set B := ∑ i ∈ Finset.range m, x ^ i with hBdef
  have hB : B * (x - 1) = x ^ m - 1 := geom_sum_mul x m
  have hxm : 2 ≤ x ^ m := le_trans hx2 (le_self_pow₀ (by omega) (by omega))
  have hBpos : 0 < B := by nlinarith
  have hprod : (x ^ m + 1) * B = y ^ 2 := by
    apply mul_left_cancel₀ hx1
    rw [← heq, hsq]
    linear_combination (x ^ m + 1) * hB
  have hbz : x ^ m + 1 = 2 + B * (x - 1) := by linear_combination -hB
  rcases Int.even_or_odd x with hxe | hxo
  · have h2 : ¬ (2 : ℤ) ∣ x ^ m + 1 := by
      rw [← even_iff_two_dvd, Int.not_even_iff_odd]
      exact (hxe.pow_of_ne_zero (by omega)).add_one
    have hcop := isCoprime_of_add_two h2 hbz
    obtain ⟨a0, ha⟩ := sq_of_coprime hcop (by omega) hprod
    obtain ⟨b0, hb⟩ := sq_of_coprime hcop.symm hBpos (by rw [mul_comm]; exact hprod)
    exfalso
    by_cases hm2 : m = 2
    · subst hm2
      exact sq_ne_of_lt_of_lt (u := a0) (k := x) (by omega) (by nlinarith) (by nlinarith) ha.symm
    · rcases ih m (by omega) (by omega) (w := b0) (by rw [← hB, hb]; ring) with ⟨h3, -⟩ | ⟨h7, -⟩
      · rw [h3] at hxe; obtain ⟨r, hr⟩ := hxe; omega
      · rw [h7] at hxe; obtain ⟨r, hr⟩ := hxe; omega
  · rcases Nat.even_or_odd m with ⟨j, hj⟩ | hmo
    · -- `m = 2j`: both factors are twice squares.
      have hxj : x ^ m = (x ^ j) ^ 2 := by rw [hj, pow_add, sq]
      obtain ⟨u, hu, hu2⟩ := sq_add_one_of_odd (Z := x ^ j) hxo.pow
      rw [← hxj] at hu
      obtain ⟨β, hβ⟩ : (2 : ℤ) ∣ B := by
        have h1 : B % 2 = (m : ℤ) % 2 := geom_sum_emod_two hxo m
        omega
      have hy2 : (2 : ℤ) ∣ y := by
        apply Int.prime_two.dvd_of_dvd_pow (n := 2)
        rw [← hprod, hu, hβ]
        exact ⟨2 * u * β, by ring⟩
      obtain ⟨y', rfl⟩ := hy2
      have hprod' : u * β = y' ^ 2 := by
        have h4 : 4 * (u * β) = 4 * y' ^ 2 := by
          rw [hu, hβ] at hprod
          linear_combination hprod
        linarith
      have h2u : u = 1 + β * (x - 1) := by
        have h2 : 2 * u = 2 * (1 + β * (x - 1)) := by linear_combination -hu + hbz + (x - 1) * hβ
        exact mul_left_cancel₀ two_ne_zero h2
      have hcop : IsCoprime u β := ⟨1, -(x - 1), by rw [h2u]; ring⟩
      obtain ⟨a0, ha0⟩ := sq_of_coprime hcop (by omega) hprod'
      obtain ⟨b0, hb0⟩ := sq_of_coprime hcop.symm (by omega) (by rw [mul_comm]; exact hprod')
      have hu' : x ^ m + 1 = 2 * a0 ^ 2 := by rw [hu, ha0]
      have hB2 : B = 2 * b0 ^ 2 := by rw [hβ, hb0]
      set Bj := ∑ i ∈ Finset.range j, x ^ i with hBjdef
      have hBj : Bj * (x - 1) = x ^ j - 1 := geom_sum_mul x j
      have hsplit : B = (x ^ j + 1) * Bj := by
        apply mul_left_cancel₀ hx1
        linear_combination hB + hxj - (x ^ j + 1) * hBj
      have hbz' : x ^ j + 1 = 2 + Bj * (x - 1) := by linear_combination -hBj
      rcases (by omega : j = 1 ∨ 2 ≤ j) with hj1 | hj2
      · subst hj1
        have hBj1 : Bj = 1 := by simp [hBjdef]
        have hF := sq_add_one_and_add_one (X := x) (a := a0) (b := b0)
          (by rw [← hu', hxj, pow_one]) (by rw [← hB2, hsplit, hBj1, pow_one, mul_one])
        exact ⟨by omega, by omega⟩
      · exfalso
        have hxj4 : 4 ≤ x ^ j := by
          have : x ^ 2 ≤ x ^ j := pow_le_pow_right₀ (by omega) hj2
          nlinarith
        have hBjpos : 0 < Bj := by nlinarith
        rcases Nat.even_or_odd j with ⟨i, hi⟩ | hjo
        · have hxi : x ^ j = (x ^ i) ^ 2 := by rw [hi, pow_add, sq]
          obtain ⟨t, ht, ht2⟩ := sq_add_one_of_odd (Z := x ^ i) hxo.pow
          rw [← hxi] at ht
          have ht1 : Bj * (x - 1) = 2 * (t - 1) := by linear_combination -hbz' + ht
          have hcop2 : IsCoprime t 2 := (Int.prime_two.coprime_iff_not_dvd.mpr ht2).symm
          have hcopt : IsCoprime t Bj := by
            have h1 : IsCoprime t (Bj * (x - 1)) := by
              rw [ht1]
              exact hcop2.mul_right ⟨1, -1, by ring⟩
            exact h1.of_mul_right_left
          have htB : t * Bj = b0 ^ 2 := by
            have h2 : 2 * (t * Bj) = 2 * b0 ^ 2 := by rw [← hB2, hsplit, ht]; ring
            exact mul_left_cancel₀ two_ne_zero h2
          obtain ⟨s0, hs0⟩ := sq_of_coprime hcopt (by omega) htB
          have hF := sq_add_one_and_add_one (X := x ^ j) (a := a0) (b := s0)
            (by rw [← hxj, hu']) (by rw [ht, hs0])
          rcases hF with h | h | h
          · omega
          · omega
          · have := pow_eq_small (a := x.natAbs) (s := j) (N := 7) hx (by omega)
              (by rw [← Int.natAbs_pow, h]; rfl) (by norm_num)
            omega
        · have hjodd : Bj % 2 = 1 := by
            have h1 : Bj % 2 = (j : ℤ) % 2 := geom_sum_emod_two hxo j
            obtain ⟨k, hk⟩ := hjo
            omega
          obtain ⟨t, ht⟩ : (2 : ℤ) ∣ x ^ j + 1 := even_iff_two_dvd.mp hxo.pow.add_one
          have hcopB : IsCoprime Bj (x ^ j + 1) := isCoprime_of_two_add (by omega) (x - 1) hbz'
          have hcopt : IsCoprime Bj t := by
            rw [ht] at hcopB
            exact hcopB.of_mul_right_right
          have htB : Bj * t = b0 ^ 2 := by
            have h2 : 2 * (Bj * t) = 2 * b0 ^ 2 := by rw [← hB2, hsplit, ht]; ring
            exact mul_left_cancel₀ two_ne_zero h2
          obtain ⟨c0, hc0⟩ := sq_of_coprime hcopt hBjpos htB
          have hj3 : 2 < j := by obtain ⟨k, hk⟩ := hjo; omega
          rcases ih j hj3 (by omega) (w := c0) (by rw [← hBj, hc0]; ring) with ⟨h3, h5⟩ | ⟨h7, h4⟩
          · rw [h3, hj, h5] at hu'
            have h' : a0 ^ 2 = 29525 := by norm_num at hu'; linarith
            exact sq_ne_of_lt_of_lt (k := 171) (by norm_num) (by norm_num) (by norm_num) h'
          · obtain ⟨k, hk⟩ := hjo; omega
    · have hcop : IsCoprime B (x ^ m + 1) := by
        apply isCoprime_of_two_add _ (x - 1) hbz
        intro hd
        have h1 : B % 2 = (m : ℤ) % 2 := geom_sum_emod_two hxo m
        obtain ⟨k, hk⟩ := hmo
        omega
      obtain ⟨a0, ha⟩ := sq_of_coprime hcop.symm (by omega) hprod
      obtain ⟨b0, hb⟩ := sq_of_coprime hcop hBpos (by rw [mul_comm]; exact hprod)
      have hm3 : 2 < m := by obtain ⟨k, hk⟩ := hmo; omega
      rcases ih m hm3 (by omega) (w := b0) (by rw [← hB, hb]; ring) with ⟨h3, h5⟩ | ⟨h7, h4⟩
      · exfalso
        subst h3; subst h5
        norm_num at ha
        exact sq_ne_of_lt_of_lt (k := 15) (by norm_num) (by norm_num) (by norm_num) ha.symm
      · exfalso; obtain ⟨k, hk⟩ := hmo; omega

private theorem sq_case : ∀ (n : ℕ) {x y : ℤ}, 1 < x.natAbs → 2 < n →
    x ^ n - 1 = (x - 1) * y ^ 2 → (x = 3 ∧ n = 5) ∨ (x = 7 ∧ n = 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hx hn heq
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · obtain ⟨h7, h2⟩ := sq_even hx (by omega : 2 ≤ m) (by rw [two_mul, ← hm]; exact heq)
        (fun k hk hkn w hw => ih k (by omega) hx hk hw)
      exact Or.inr ⟨h7, by omega⟩
    · have hx1 := sub_one_ne_zero hx
      have hodd' := hodd
      obtain ⟨j, hj⟩ := hodd'
      rcases (by omega : n = 3 ∨ n = 5 ∨ 7 ≤ n) with rfl | rfl | h7
      · have h3 : x ^ 2 + x + 1 = y ^ 2 := by
          apply mul_left_cancel₀ hx1
          linear_combination heq
        rcases sq_add_add_one_eq_sq h3 with h | h <;> subst h <;> simp at hx
      · have h5 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = y ^ 2 := by
          apply mul_left_cancel₀ hx1
          linear_combination heq
        rcases quartic_eq_sq h5 with h | h | h
        · subst h; simp at hx
        · subst h; simp at hx
        · exact Or.inl ⟨h, rfl⟩
      · exact (odd_sq_no_solution hx h7 hodd heq).elim

private theorem sq_value {x y : ℤ} {n : ℕ} (hy : 1 < y) (h : x ^ n - 1 = (x - 1) * y ^ 2)
    (hc : (x = 3 ∧ n = 5) ∨ (x = 7 ∧ n = 4)) :
    (x = 3 ∧ n = 5 ∧ y = 11) ∨ (x = 7 ∧ n = 4 ∧ y = 20) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs : y ^ 2 = 11 ^ 2 := by linarith
    exact Or.inl ⟨rfl, rfl, (pow_left_inj₀ (by omega) (by norm_num) two_ne_zero).mp hs⟩
  · have hs : y ^ 2 = 20 ^ 2 := by linarith
    exact Or.inr ⟨rfl, rfl, (pow_left_inj₀ (by omega) (by norm_num) two_ne_zero).mp hs⟩

/-! ### Odd prime exponents when `3 ∣ n` -/

private theorem three_dvd_case {x y : ℤ} {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 1 < x.natAbs) (hy : 1 < y) (hn : 2 < n) (h3 : 3 ∣ n)
    (heq : x ^ n - 1 = (x - 1) * y ^ p) :
    (x, y, n, p) = (18, 7, 3, 3) ∨ (x, y, n, p) = (-19, 7, 3, 3) := by
  obtain ⟨s, rfl⟩ := h3
  have hs : 0 < s := by omega
  have hx1 := sub_one_ne_zero hx
  have hX : 1 < (x ^ s).natAbs := one_lt_natAbs_pow hx hs
  obtain ⟨B, hB⟩ := sub_one_dvd_pow_sub_one x s
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp35 : p = 3 ∨ 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  -- `x ^ s` is one of the listed values only for `s = 1`.
  have hs1 (N : ℕ) (hN : N = 2 ∨ N = 7 ∨ N = 11 ∨ N = 18 ∨ N = 19 ∨ N = 20)
      (h : (x ^ s).natAbs = N) : s = 1 :=
    pow_eq_small hx hs (by rw [← Int.natAbs_pow]; exact h) hN
  have hy8 : 8 ≤ y ^ p := by
    have h1 : (2 : ℤ) ^ p ≤ y ^ p := pow_le_pow_left₀ (by norm_num) (by omega) p
    have h2 : (2 : ℤ) ^ 3 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  set X := x ^ s with hXdef
  have hprod : (X ^ 2 + X + 1) * B = y ^ p := by
    apply mul_left_cancel₀ hx1
    rw [← heq, pow_mul', ← hXdef]
    linear_combination -(X ^ 2 + X + 1) * hB
  have hbez : B * (-((X + 2) * (x - 1))) + (X ^ 2 + X + 1) * 1 = 3 := by
    linear_combination (X + 2) * hB
  by_cases h3X : (3 : ℤ) ∣ X - 1
  · obtain ⟨t, ht⟩ := h3X
    have hau : X ^ 2 + X + 1 = 3 * (3 * t ^ 2 + 3 * t + 1) := by
      linear_combination (X + 2 + 3 * t) * ht
    set u := 3 * t ^ 2 + 3 * t + 1 with hu
    have hu3 : ¬ (3 : ℤ) ∣ u := by
      rintro ⟨k, hk⟩
      have h' : (1 : ℤ) = 3 * (k - t ^ 2 - t) := by linear_combination hk
      generalize k - t ^ 2 - t = w at h'
      omega
    have hcop3 : IsCoprime u 3 := (Int.prime_three.coprime_iff_not_dvd.mpr hu3).symm
    have hbez' : B * (-((X + 2) * (x - 1))) = 3 * (1 - u) := by linear_combination hbez - hau
    have hcB : IsCoprime u B := by
      have h1 : IsCoprime u (B * (-((X + 2) * (x - 1)))) := by
        rw [hbez']
        exact hcop3.mul_right ⟨1, 1, by ring⟩
      exact h1.of_mul_right_left
    obtain ⟨d, hd⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hcop3.mul_right hcB) hodd
      (by rw [← hprod, hau]; ring)
    have hXd : X ^ 2 + X + 1 = 3 * d ^ p := by rw [hau, hd]
    have hX12 : X = 1 ∨ X = -2 := by
      rcases hp35 with rfl | h5
      · have := (sq_add_add_one_eq_three_mul_cube_iff X d).1.mp hXd
        simp only [Prod.mk.injEq] at this
        omega
      · exact sq_add_add_one_eq_three_mul_pow_prime hp h5 hXd
    have hX2 : X = -2 := by
      rcases hX12 with h | h
      · rw [h] at hX; simp at hX
      · exact h
    have hs1' : s = 1 := hs1 2 (by norm_num) (by rw [hX2]; rfl)
    subst hs1'
    have hxX : x = X := by rw [hXdef, pow_one]
    have hB1 : B = 1 := by
      apply mul_left_cancel₀ hx1
      rw [← hB, ← hxX, mul_one]
    rw [hB1, mul_one, hX2] at hprod
    norm_num at hprod
    omega
  · have hnd : ¬ (3 : ℤ) ∣ X ^ 2 + X + 1 := by
      intro hd
      apply h3X
      apply Int.prime_three.dvd_of_dvd_pow (n := 2)
      have h' : (X - 1) ^ 2 = (X ^ 2 + X + 1) - 3 * X := by ring
      rw [h']
      exact dvd_sub hd (dvd_mul_right 3 X)
    have hcop : IsCoprime (X ^ 2 + X + 1) B := by
      have h1 : IsCoprime (X ^ 2 + X + 1) 3 := (Int.prime_three.coprime_iff_not_dvd.mpr hnd).symm
      rw [← hbez] at h1
      exact (IsCoprime.add_mul_left_right_iff.mp h1).of_mul_right_left
    obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hprod
    rcases hp35 with rfl | h5
    · have hX4 := sq_add_add_one_eq_cube hc
      have hX' : X = 18 ∨ X = -19 := by
        rcases hX4 with h | h | h | h
        · rw [h] at hX; simp at hX
        · rw [h] at hX; simp at hX
        · exact Or.inl h
        · exact Or.inr h
      have hs1' : s = 1 := by
        rcases hX' with h | h
        · exact hs1 18 (by norm_num) (by rw [h]; rfl)
        · exact hs1 19 (by norm_num) (by rw [h]; rfl)
      subst hs1'
      have hxX : x = X := by rw [hXdef, pow_one]
      have hB1 : B = 1 := by
        apply mul_left_cancel₀ hx1
        rw [← hB, ← hxX, mul_one]
      rw [hB1, mul_one] at hprod
      have hy7 : y = 7 := by
        have h343 : y ^ 3 = 7 ^ 3 := by
          rw [← hprod]
          rcases hX' with h | h <;> rw [h] <;> norm_num
        exact (pow_left_inj₀ (by omega) (by norm_num) (by norm_num)).mp h343
      subst hy7
      rcases hX' with h | h
      · left; rw [hxX, h]
      · right; rw [hxX, h]
    · rcases sq_add_add_one_eq_pow_prime hp h5 hc with h | h
      · rw [h] at hX; simp at hX
      · rw [h] at hX; simp at hX

/-! ### Odd prime exponents when `4 ∣ n` -/

private theorem four_dvd_case {x y : ℤ} {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 1 < x.natAbs) (hn : 2 < n) (h4 : 4 ∣ n)
    (heq : x ^ n - 1 = (x - 1) * y ^ p) : False := by
  obtain ⟨s, rfl⟩ := h4
  have hs : 0 < s := by omega
  have hx1 := sub_one_ne_zero hx
  have hZ : 1 < (x ^ s).natAbs := one_lt_natAbs_pow hx hs
  obtain ⟨B, hB⟩ := sub_one_dvd_pow_sub_one x s
  have hodd : Odd p := hp.odd_of_ne_two hp2
  set Z := x ^ s with hZdef
  have hprod : (Z ^ 2 + 1) * ((Z + 1) * B) = y ^ p := by
    apply mul_left_cancel₀ hx1
    rw [← heq, pow_mul', ← hZdef]
    linear_combination -((Z ^ 2 + 1) * (Z + 1)) * hB
  have hbez : ((Z + 1) * B) * (-(x - 1)) + (Z ^ 2 + 1) * 1 = 2 := by
    linear_combination (Z + 1) * hB
  rcases Int.even_or_odd Z with hZe | hZo
  · have hcop : IsCoprime (Z ^ 2 + 1) ((Z + 1) * B) := by
      have h1 : IsCoprime (Z ^ 2 + 1) 2 :=
        (Int.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_sq_add_one hZe)).symm
      rw [← hbez] at h1
      exact (IsCoprime.add_mul_left_right_iff.mp h1).of_mul_right_left
    obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hprod
    have := sq_add_one_eq_pow_prime hp hp2 hc
    rw [this] at hZ
    simp at hZ
  · obtain ⟨u, hu, hu2⟩ := sq_add_one_of_odd hZo
    have hcop2 : IsCoprime u 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hu2).symm
    have hbez' : ((Z + 1) * B) * (-(x - 1)) = 2 * (1 - u) := by linear_combination hbez - hu
    have hcW : IsCoprime u ((Z + 1) * B) := by
      have h1 : IsCoprime u (((Z + 1) * B) * (-(x - 1))) := by
        rw [hbez']
        exact hcop2.mul_right ⟨1, 1, by ring⟩
      exact h1.of_mul_right_left
    obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hcop2.mul_right hcW) hodd
      (by rw [← hprod, hu]; ring)
    have hZc : Z ^ 2 + 1 = 2 * c ^ p := by rw [hu, hc]
    rcases sq_add_one_eq_two_mul_pow_prime hp hp2 hZc with h | h
    · rw [h] at hZ; simp at hZ
    · rw [h] at hZ; simp at hZ

/-! ### Exponent three -/

private theorem cube_one_mod_three {x V : ℤ} {n : ℕ} (hx : 1 < x.natAbs) (hn : 2 < n)
    (hn3 : n % 3 = 1) (heq : x ^ n - 1 = (x - 1) * V ^ 3) : False := by
  apply mul_pow_cube_sub_ne_one (k := n / 3) (V := V) hx (by omega)
  have h : n = 3 * (n / 3) + 1 := by omega
  rw [h, pow_succ, pow_mul'] at heq
  linear_combination heq

private theorem cube_case {x y : ℤ} {n : ℕ} (hx : 1 < x.natAbs) (hn : 2 < n)
    (hn6 : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4)
    (heq : x ^ n - 1 = (x - 1) * y ^ 3) : False := by
  rcases hn6 with h | h | h
  · exact cube_one_mod_three hx hn (by omega) heq
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | hmo
    · exact four_dvd_case Nat.prime_three (by norm_num) hx hn ⟨r, by omega⟩ heq
    · have hx1 := sub_one_ne_zero hx
      set B := ∑ i ∈ Finset.range m, x ^ i with hBdef
      have hB : B * (x - 1) = x ^ m - 1 := geom_sum_mul x m
      have hprod : B * (x ^ m + 1) = y ^ 3 := by
        apply mul_left_cancel₀ hx1
        rw [← heq, pow_mul]
        linear_combination (x ^ m + 1) * hB
      have hbz : x ^ m + 1 = 2 + B * (x - 1) := by linear_combination -hB
      have hcop : IsCoprime B (x ^ m + 1) := by
        rcases Int.even_or_odd x with hxe | hxo
        · have h2 : ¬ (2 : ℤ) ∣ x ^ m + 1 := by
            rw [← even_iff_two_dvd, Int.not_even_iff_odd]
            exact (hxe.pow_of_ne_zero (by omega)).add_one
          exact (isCoprime_of_add_two h2 hbz).symm
        · apply isCoprime_of_two_add _ (x - 1) hbz
          intro hd
          have h1 : B % 2 = (m : ℤ) % 2 := geom_sum_emod_two hxo m
          obtain ⟨k, hk⟩ := hmo
          omega
      obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod
      have hm : x ^ m - 1 = (x - 1) * c ^ 3 := by rw [← hB, hc]; ring
      exact cube_one_mod_three (n := m) hx (by omega) (by omega) hm
  · exact cube_one_mod_three hx hn (by omega) heq

end nagell_ljunggren_solutions_of_conditions

open nagell_ljunggren_solutions_of_conditions in
/-- **Ljunggren's theorem on the Nagell–Ljunggren equation.** Let $x$ and $y$ be integers and
$n$ and $q$ natural numbers with $|x| > 1$, $y > 1$, $n > 2$ and $q \ge 2$, and suppose that
$x^n - 1 = (x - 1) y^q$, that is, $(x^n - 1)/(x - 1) = y^q$ (as $x \ne 1$). If $q = 2$, or
$3 \mid n$, or $4 \mid n$, or $q = 3$ and $n \not\equiv 5 \pmod 6$, then $(x, y, n, q)$ is one
of $(3, 11, 5, 2)$, $(7, 20, 4, 2)$, $(18, 7, 3, 3)$ and $(-19, 7, 3, 3)$.

Source: Tran Duc Son, *A Note on the Nagell–Ljunggren Equation (xⁿ - 1)/(x - 1) = y³*,
INTEGERS 26 (2026), Article A104, Theorem 1, quoting Ljunggren (`integers-2026-A104-thm-1`). -/
public theorem nagell_ljunggren_solutions_of_conditions (x y : ℤ) (n q : ℕ)
    (hx : 1 < x.natAbs) (hy : 1 < y) (hn : 2 < n) (hq : 2 ≤ q)
    (heq : x ^ n - 1 = (x - 1) * y ^ q)
    (hcond : q = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (q = 3 ∧ n % 6 ≠ 5)) :
    (x, y, n, q) = (3, 11, 5, 2) ∨ (x, y, n, q) = (7, 20, 4, 2) ∨ (x, y, n, q) = (18, 7, 3, 3) ∨
      (x, y, n, q) = (-19, 7, 3, 3) := by
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd q
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  have hyk : 1 < y ^ k := one_lt_pow₀ hy hk0.ne'
  have heq' : x ^ n - 1 = (x - 1) * (y ^ k) ^ q.minFac := by
    rw [← pow_mul, mul_comm k, ← hk]; exact heq
  -- The exponent `q` is `k` times its least prime factor; the prime cases give `k = 1`.
  have hq1 (hk1 : k = 1) : q = q.minFac := by
    conv_lhs => rw [hk, hk1, mul_one]
  have hk1 (N : ℕ) (hN : N = 2 ∨ N = 7 ∨ N = 11 ∨ N = 18 ∨ N = 19 ∨ N = 20)
      (h : y ^ k = N) : k = 1 := by
    apply pow_eq_small (a := y.natAbs) (N := N) (by omega) hk0 _ hN
    rw [← Int.natAbs_pow, h]
    rfl
  have three (h3 : 3 ∣ n) (hp2 : q.minFac ≠ 2) :
      (x, y, n, q) = (18, 7, 3, 3) ∨ (x, y, n, q) = (-19, 7, 3, 3) := by
    have h := three_dvd_case hp hp2 hx hyk hn h3 heq'
    simp only [Prod.mk.injEq] at h
    have hk1' : k = 1 := hk1 7 (by norm_num) (by tauto)
    subst hk1'
    simp only [pow_one] at h
    have := hq1 rfl
    simp only [Prod.mk.injEq]
    omega
  by_cases hp2 : q.minFac = 2
  · rw [hp2] at heq'
    have h := sq_value hyk heq' (sq_case n hx hn heq')
    have hk1' : k = 1 := by
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact hk1 11 (by norm_num) h
      · exact hk1 20 (by norm_num) h
    subst hk1'
    simp only [pow_one] at h
    have := hq1 rfl
    simp only [Prod.mk.injEq]
    omega
  · rcases hcond with hq2 | h3 | h4 | ⟨hq3, hn6⟩
    · exact absurd (by rw [hq2]; rfl) hp2
    · exact Or.inr (Or.inr (three h3 hp2))
    · exact (four_dvd_case hp hp2 hx hn h4 heq').elim
    · by_cases h3 : 3 ∣ n
      · exact Or.inr (Or.inr (three h3 hp2))
      · subst hq3
        exact (cube_case hx hn (by omega) heq).elim

end MetaMathlibExt
