/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Eisenstein
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Anatomy

/-!
# Cubics with a square discriminant

For integers `a, b, c` put `P = a² - 3b` and `Q = 2a³ - 9ab + 27c`, so that
`4P³ - Q² = 27 disc(x³ + a x² + b x + c)`. When the discriminant is a nonzero square `D²`,
the Eisenstein integer `((Q + 3D) / 2) + 3D ω` has norm `P³`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Eis

/-- The product of the distinct primes `> 3` dividing `gcd(P,Q)`, with value `1` if `P = Q = 0`. -/
def radPQ (P Q : ℤ) : ℕ := ∏ ℓ ∈ (Int.gcd P Q).primeFactors.filter (3 < ·), ℓ

/-- Integer triples `(a, b, c)` in `[-H, H]³` whose cubic has a nonzero square discriminant and
whose `radPQ` is at most `M`. -/
def cubicSet (H M : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | |t.1| ≤ H ∧ |t.2.1| ≤ H ∧ |t.2.2| ≤ H ∧
    (∃ δ : ℤ, δ ≠ 0 ∧ 4 * (t.1 ^ 2 - 3 * t.2.1) ^ 3 -
      (2 * t.1 ^ 3 - 9 * t.1 * t.2.1 + 27 * t.2.2) ^ 2 = 27 * δ ^ 2) ∧
    radPQ (t.1 ^ 2 - 3 * t.2.1) (2 * t.1 ^ 3 - 9 * t.1 * t.2.1 + 27 * t.2.2) ≤ M}

/-- The Eisenstein integer `⌊(Q + 3D) / 2⌋ + 3D ω`. -/
def gammaOf (Q D : ℤ) : Eis := ⟨(Q + 3 * D) / 2, 3 * D⟩

/-- If `4 P ^ 3 - Q ^ 2 = 27 D ^ 2`, then `Q + 3 D` is even. -/
lemma two_dvd_of_disc {P Q D : ℤ} (h : 4 * P ^ 3 - Q ^ 2 = 27 * D ^ 2) : 2 ∣ Q + 3 * D := by
  have h2 : Even ((Q + 3 * D) * (Q - 3 * D)) :=
    ⟨2 * (P ^ 3 - 9 * D ^ 2), by linear_combination (-1 : ℤ) * h⟩
  rcases Int.even_mul.mp h2 with he | he
  · exact even_iff_two_dvd.mp he
  · obtain ⟨r, hr⟩ := he; exact ⟨r + 3 * D, by omega⟩

/-- If `4 P ^ 3 - Q ^ 2 = 27 D ^ 2`, then `gammaOf Q D` has norm `P ^ 3`. -/
lemma gammaOf_norm {P Q D : ℤ} (h : 4 * P ^ 3 - Q ^ 2 = 27 * D ^ 2) :
    (gammaOf Q D).norm = P ^ 3 := by
  obtain ⟨r, hr⟩ := two_dvd_of_disc h
  have hx : (Q + 3 * D) / 2 = r := by omega
  simp only [gammaOf, Eis.norm_eq, hx]
  have hQ : Q = 2 * r - 3 * D := by omega
  subst hQ
  have h4 : 4 * (r ^ 2 - r * (3 * D) + (3 * D) ^ 2) = 4 * P ^ 3 := by
    linear_combination (-1 : ℤ) * h
  linarith

/-- If `Q + 3 D` is even, then `γ = gammaOf Q D` satisfies `2 γ.re - γ.im = Q`. -/
lemma gammaOf_trace (Q D : ℤ) (hpar : 2 ∣ Q + 3 * D) :
    2 * (gammaOf Q D).re - (gammaOf Q D).im = Q := by
  obtain ⟨r, hr⟩ := hpar
  simp only [gammaOf]
  omega

/-- If `D ≠ 0` and `4P³ - Q² = 27D²`, `gammaOf Q D = u N(μ) μ κ³` for a unit `u`, with
`N(μ) ≤ radPQ P Q`. -/
theorem gammaOf_decomp {P Q D : ℤ} (hD : D ≠ 0) (h : 4 * P ^ 3 - Q ^ 2 = 27 * D ^ 2) :
    ∃ u μ κ : Eis, IsUnit u ∧ gammaOf Q D = u * (μ.norm : Eis) * μ * κ ^ 3 ∧
      μ.norm ≤ radPQ P Q := by
  have hN := gammaOf_norm h
  have hγ : gammaOf Q D ≠ 0 := by
    intro h0; apply hD; have := congrArg QuadraticAlgebra.im h0; simp [gammaOf] at this; omega
  obtain ⟨u, μ, κ, hu, he, hsq, hl⟩ := cubeDecomp _ (gammaOf Q D) rfl hγ P hN
  refine ⟨u, μ, κ, hu, he, ?_⟩
  have hμ : μ ≠ 0 := by rintro rfl; exact hγ (by simpa using he)
  have hpos := norm_pos hμ
  have hP : P ≠ 0 := by
    rintro rfl; exact hγ (norm_eq_zero.mp (by simpa using hN))
  have hg0 : Int.gcd P Q ≠ 0 := by
    intro h0; exact hP (Int.gcd_eq_zero_iff.mp h0).1
  set n := μ.norm.natAbs with hn
  have hsqn : Squarefree n := by
    rw [hn]; exact Int.squarefree_natAbs.mpr hsq
  have hsub : n.primeFactors ⊆ (Int.gcd P Q).primeFactors.filter (3 < ·) := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓd : (ℓ : ℤ) ∣ μ.norm := by
      have := Nat.dvd_of_mem_primeFactors hℓ
      rw [hn] at this; exact Int.natCast_dvd.mpr this
    obtain ⟨h3, w, hw⟩ := hl ℓ hℓp hℓd
    have hx : (ℓ : ℤ) ∣ (gammaOf Q D).re := ⟨w.re, by rw [hw]; simp⟩
    have hy : (ℓ : ℤ) ∣ (gammaOf Q D).im := ⟨w.im, by rw [hw]; simp⟩
    simp only [gammaOf] at hx hy
    have hcop : IsCoprime (ℓ : ℤ) 3 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime ℓ 3 := (Nat.coprime_primes hℓp Nat.prime_three).mpr (by omega)
      exact_mod_cast this
    have hDl : (ℓ : ℤ) ∣ D := hcop.dvd_of_dvd_mul_left hy
    have hQl : (ℓ : ℤ) ∣ Q := by
      obtain ⟨r, hr⟩ := two_dvd_of_disc h
      have : (Q + 3 * D) / 2 = r := by omega
      rw [this] at hx
      have h2 : (ℓ : ℤ) ∣ Q + 3 * D := hr ▸ dvd_mul_of_dvd_right hx 2
      have := (Int.dvd_add_right (dvd_mul_of_dvd_right hDl 3)).mp (by simpa [add_comm] using h2)
      exact this
    have hPl : (ℓ : ℤ) ∣ P := by
      have h1 : (ℓ : ℤ) ^ 2 ∣ P ^ 3 := by
        rw [← hN, hw, Eis.norm_mul, show ((ℓ : ℕ) : Eis) = ((ℓ : ℤ) : Eis) from rfl, norm_intCast]
        exact dvd_mul_right _ _
      exact (Nat.prime_iff_prime_int.mp hℓp).dvd_of_dvd_pow ((dvd_pow_self _ two_ne_zero).trans h1)
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓp, ?_, hg0⟩, h3⟩
    exact Int.dvd_gcd hPl hQl
  have hdvd : n ∣ radPQ P Q := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hrad : 0 < radPQ P Q := Finset.prod_pos fun ℓ hℓ ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
  have := Nat.le_of_dvd hrad hdvd
  have hn' : (n : ℤ) = μ.norm := by rw [hn]; exact Int.natAbs_of_nonneg hpos.le
  rw [← hn']; exact_mod_cast this

/-- The key identity bounding the imaginary part of `γ`. -/
private lemma disc_identity (a P Q y : ℝ) (h : Q ^ 2 + 3 * y ^ 2 = 4 * P ^ 3) :
    3 * y ^ 2 = (Q + a ^ 3 - 3 * a * P) * (Q + a ^ 3 - 3 * a * P - 2 * Q) -
      (a ^ 2 - 4 * P) * (a ^ 2 - P) ^ 2 := by
  linear_combination h

private lemma y_sq_le {a P Q y H : ℝ} (hH : 0 ≤ H) (hP : 0 ≤ P) (h : Q ^ 2 + 3 * y ^ 2 = 4 * P ^ 3)
    (h2 : |a ^ 2 - P| ≤ 3 * H) (h3 : |Q + a ^ 3 - 3 * a * P| ≤ 27 * H) :
    3 * y ^ 2 ≤ 27 * H * (27 * H + 2 * |Q|) + (3 * H + 3 * P) * (3 * H) ^ 2 := by
  rw [disc_identity a P Q y h]
  set F := Q + a ^ 3 - 3 * a * P
  have e1 : F * (F - 2 * Q) ≤ 27 * H * (27 * H + 2 * |Q|) := by
    calc F * (F - 2 * Q) ≤ |F * (F - 2 * Q)| := le_abs_self _
      _ = |F| * |F - 2 * Q| := abs_mul _ _
      _ ≤ 27 * H * (27 * H + 2 * |Q|) := by
          apply mul_le_mul h3 _ (abs_nonneg _) (by positivity)
          calc |F - 2 * Q| ≤ |F| + |2 * Q| := abs_sub _ _
            _ ≤ 27 * H + 2 * |Q| := by rw [abs_mul]; norm_num; linarith
  have e2 : -((a ^ 2 - 4 * P) * (a ^ 2 - P) ^ 2) ≤ (3 * H + 3 * P) * (3 * H) ^ 2 := by
    have h4 : |a ^ 2 - 4 * P| ≤ 3 * H + 3 * P := by
      calc |a ^ 2 - 4 * P| = |(a ^ 2 - P) - 3 * P| := by ring_nf
        _ ≤ |a ^ 2 - P| + |3 * P| := abs_sub _ _
        _ ≤ 3 * H + 3 * P := by rw [abs_of_nonneg (by linarith : 0 ≤ 3 * P)]; linarith
    have h5 : (a ^ 2 - P) ^ 2 ≤ (3 * H) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc -((a ^ 2 - 4 * P) * (a ^ 2 - P) ^ 2) ≤ |(a ^ 2 - 4 * P) * (a ^ 2 - P) ^ 2| :=
          neg_le_abs _
      _ = |a ^ 2 - 4 * P| * (a ^ 2 - P) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (a ^ 2 - P))]
      _ ≤ (3 * H + 3 * P) * (3 * H) ^ 2 :=
          mul_le_mul h4 h5 (sq_nonneg _) (by positivity)
  linarith

/-- The coordinates `Im (z · e^{-ikπ/3})`, up to sign, for `k = 0, 1, 2`. -/
private noncomputable def lineForm (k : Fin 3) (z : ℂ) : ℝ :=
  match k with
  | 0 => z.im
  | 1 => (Real.sqrt 3 * z.re - z.im) / 2
  | 2 => (Real.sqrt 3 * z.re + z.im) / 2

/-- The three lines through `0` at angles `0`, `π / 3` and `2π / 3`: one of them is close to
`z` when `Im (z ^ 3)` is small. -/
private lemma exists_line_close (z : ℂ) : ∃ k : Fin 3,
    |lineForm k z| * ‖z‖ ^ 2 ≤ |(z ^ 3).im| := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set x := z.re
  set y := z.im
  have hr : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him : (z ^ 3).im = 4 * (y * ((Real.sqrt 3 * x - y) / 2) * ((Real.sqrt 3 * x + y) / 2)) := by
    have : (z ^ 3).im = 3 * x ^ 2 * y - y ^ 3 := by
      simp [pow_succ, Complex.mul_im, Complex.mul_re, x, y]; ring
    rw [this]; linear_combination (-(y : ℝ)) * h3 / 1 * (x ^ 2) * 1 / 1
  set L0 := y
  set L1 := (Real.sqrt 3 * x - y) / 2
  set L2 := (Real.sqrt 3 * x + y) / 2
  set r2 := ‖z‖ ^ 2
  have p01 : ¬ (4 * L0 ^ 2 < r2 ∧ 4 * L1 ^ 2 < r2) := by
    rintro ⟨ha, hb⟩
    have hx : 3 * x ^ 2 = (2 * L1 + L0) ^ 2 := by
      simp only [L0, L1]; linear_combination (-(x ^ 2)) * h3
    have huv : (2 * (2 * L1) * L0) ^ 2 < r2 ^ 2 := by nlinarith [sq_nonneg L0, sq_nonneg L1]
    have hr0 : 0 ≤ r2 := by positivity
    have : 2 * (2 * L1) * L0 < r2 := by nlinarith [abs_lt_of_sq_lt_sq' huv hr0]
    nlinarith
  have p02 : ¬ (4 * L0 ^ 2 < r2 ∧ 4 * L2 ^ 2 < r2) := by
    rintro ⟨ha, hb⟩
    have hx : 3 * x ^ 2 = (2 * L2 - L0) ^ 2 := by
      simp only [L0, L2]; linear_combination (-(x ^ 2)) * h3
    have huv : (2 * (2 * L2) * L0) ^ 2 < r2 ^ 2 := by nlinarith [sq_nonneg L0, sq_nonneg L2]
    have hr0 : 0 ≤ r2 := by positivity
    have : -(2 * (2 * L2) * L0) < r2 := by nlinarith [abs_lt_of_sq_lt_sq' huv hr0]
    nlinarith
  have p12 : ¬ (4 * L1 ^ 2 < r2 ∧ 4 * L2 ^ 2 < r2) := by
    rintro ⟨ha, hb⟩
    have hx : 3 * r2 = (2 * L1) ^ 2 - (2 * L1) * (2 * L2) + (2 * L2) ^ 2 := by
      rw [show r2 = x ^ 2 + y ^ 2 from hr]; simp only [L1, L2]
      linear_combination (-(x ^ 2)) * h3
    have huv : ((2 * L1) * (2 * L2)) ^ 2 < r2 ^ 2 := by nlinarith [sq_nonneg L1, sq_nonneg L2]
    have hr0 : 0 ≤ r2 := by positivity
    have : -((2 * L1) * (2 * L2)) < r2 := by nlinarith [abs_lt_of_sq_lt_sq' huv hr0]
    nlinarith
  have key : ∀ (a b c : ℝ), r2 ≤ 4 * b ^ 2 → r2 ≤ 4 * c ^ 2 →
      |a| * r2 ≤ |4 * (a * b * c)| := by
    intro a b c hb hc
    have hm : r2 / 4 ≤ |b| * |c| := by
      by_contra h
      rw [not_le] at h
      have h0 : 0 ≤ |b| * |c| := by positivity
      have h1 : (|b| * |c|) ^ 2 = b ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
      have hr0 : 0 ≤ r2 := by positivity
      nlinarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [abs_nonneg a]
  rw [him]
  by_cases h0 : 4 * L0 ^ 2 < r2
  · have h1 : r2 ≤ 4 * L1 ^ 2 := not_lt.mp fun h ↦ p01 ⟨h0, h⟩
    have h2 : r2 ≤ 4 * L2 ^ 2 := not_lt.mp fun h ↦ p02 ⟨h0, h⟩
    exact ⟨0, key L0 L1 L2 h1 h2⟩
  · by_cases h1 : 4 * L1 ^ 2 < r2
    · have h2 : r2 ≤ 4 * L2 ^ 2 := not_lt.mp fun h ↦ p12 ⟨h1, h⟩
      refine ⟨1, ?_⟩
      have := key L1 L0 L2 (not_lt.mp h0) h2
      calc |lineForm 1 z| * r2 = |L1| * r2 := rfl
        _ ≤ |4 * (L1 * L0 * L2)| := this
        _ = |4 * (L0 * L1 * L2)| := by ring_nf
    · refine ⟨2, ?_⟩
      have := key L2 L0 L1 (not_lt.mp h0) (not_lt.mp h1)
      calc |lineForm 2 z| * r2 = |L2| * r2 := rfl
        _ ≤ |4 * (L2 * L0 * L1)| := this
        _ = |4 * (L0 * L1 * L2)| := by ring_nf

/-- For `H ≥ 1` and `P ≥ 4H`, the integers `a ∈ [-H,H]` with `|a² - P| ≤ 3H` number at most
`2 (6H / √P + 1)`. -/
private lemma card_a_le {H : ℕ} {P : ℝ} (hP : 4 * (H : ℝ) ≤ P) (hH : 1 ≤ H) :
    (((Finset.Icc (-(H : ℤ)) H).filter fun a : ℤ ↦ |(a : ℝ) ^ 2 - P| ≤ 3 * H).card : ℝ) ≤
      2 * (6 * H / Real.sqrt P + 1) := by
  set S := (Finset.Icc (-(H : ℤ)) H).filter fun a : ℤ ↦ |(a : ℝ) ^ 2 - P| ≤ 3 * H
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hPpos : 0 < P := by linarith
  set α := Real.sqrt (P - 3 * H)
  set β := Real.sqrt (P + 3 * H)
  have hαβ : α ≤ β := Real.sqrt_le_sqrt (by linarith)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hsub : S ⊆ Finset.Icc ⌈α⌉ ⌊β⌋ ∪ Finset.Icc (-⌊β⌋) (-⌈α⌉) := by
    intro a ha
    obtain ⟨_, h⟩ := Finset.mem_filter.mp ha
    rw [abs_le] at h
    have hα : α ≤ |(a : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hβ : |(a : ℝ)| ≤ β := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    rcases le_or_gt 0 a with ha0 | ha0
    · have hab : |(a : ℝ)| = a := abs_of_nonneg (by exact_mod_cast ha0)
      rw [hab] at hα hβ
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hα, Int.le_floor.mpr hβ⟩)
    · have hab : |(a : ℝ)| = -a := abs_of_neg (by exact_mod_cast ha0)
      rw [hab] at hα hβ
      refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
      · have : -(a : ℝ) ≤ β := hβ
        have := Int.le_floor.mpr (show ((-a : ℤ) : ℝ) ≤ β by push_cast; linarith)
        omega
      · have := Int.ceil_le.mpr (show α ≤ ((-a : ℤ) : ℝ) by push_cast; linarith)
        omega
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Int.card_Icc, Int.card_Icc] at hcard
  have hlen : ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) ≤ β - α + 1 := by
    have h1 := Int.floor_le β
    have h2 := Int.le_ceil α
    rcases le_or_gt 0 (⌊β⌋ + 1 - ⌈α⌉) with h | h
    · rw [show ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) = ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg h]
      push_cast; linarith
    · rw [Int.toNat_eq_zero.mpr h.le]; simp; linarith
  have hlen' : ((-⌈α⌉ + 1 - -⌊β⌋).toNat : ℝ) ≤ β - α + 1 := by
    rw [show -⌈α⌉ + 1 - -⌊β⌋ = ⌊β⌋ + 1 - ⌈α⌉ by ring]; exact hlen
  have hdiff : β - α ≤ 6 * H / Real.sqrt P := by
    have hβP : Real.sqrt P ≤ β := Real.sqrt_le_sqrt (by linarith)
    have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
    have hsq : β ^ 2 - α ^ 2 = 6 * H := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    rw [le_div_iff₀ hsP]
    have : (β - α) * (β + α) = 6 * H := by linear_combination hsq
    nlinarith
  calc (S.card : ℝ) ≤ (((⌊β⌋ + 1 - ⌈α⌉).toNat + (-⌈α⌉ + 1 - -⌊β⌋).toNat : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ 2 * (6 * H / Real.sqrt P + 1) := by push_cast; linarith

/-- For fixed `c : Eis` and `s : ℕ`, pairs `(a, κ)` with `|a| ≤ H`, `κ ≠ 0`, `|a² - P| ≤ 3H` and
`|Q + a³ - 3aP| ≤ 27H`, where `P = s N(κ)`, `γ = c κ³` and `Q = 2 γ.re - γ.im`. -/
def pairsFor (H : ℕ) (c : Eis) (s : ℕ) : Set (ℤ × Eis) :=
  {q | |q.1| ≤ (H : ℤ) ∧ q.2 ≠ 0 ∧ |q.1 ^ 2 - (s : ℤ) * q.2.norm| ≤ 3 * (H : ℤ) ∧
    |(2 * (c * q.2 ^ 3).re - (c * q.2 ^ 3).im) + q.1 ^ 3 - 3 * q.1 * ((s : ℤ) * q.2.norm)| ≤
      27 * (H : ℤ)}

/-- The factor bounding the pair count up to an absolute constant for `H, s ≥ 1` and `N(c) = s³`. -/
noncomputable def bound1 (H s : ℝ) : ℝ :=
  H * (3 + Real.log (2 * H + 1)) / Real.sqrt s +
    H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / (s * Real.sqrt (Real.sqrt s)) +
    H ^ 2 / (s * Real.sqrt s) + (if s < 4 * H then H * Real.sqrt H / s + Real.sqrt H else 0) + 1

/-- For every `N`, the sum of `1 / max T 1` over `T ≤ N` is at most `2 + log (N + 1)`. -/
lemma sum_inv_max_le (N : ℕ) :
    ∑ T ∈ Finset.range (N + 1), (1 : ℝ) / max (T : ℝ) 1 ≤ 2 + Real.log (N + 1) := by
  have hsum : ∑ T ∈ Finset.range (N + 1), (1 : ℝ) / max (T : ℝ) 1 = 1 + (harmonic N : ℝ) := by
    rw [Finset.sum_range_succ', add_comm, harmonic, Rat.cast_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [max_eq_left (by norm_cast; omega)]
      push_cast
      ring
  have hmono : (harmonic N : ℝ) ≤ harmonic (N + 1) := by
    rw [harmonic_succ]
    push_cast
    have : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hlog := harmonic_le_one_add_log (N + 1)
  push_cast at hlog
  linarith

/-- For every `N`, the sum of `1 / (max T 1) ^ 2` over `T ≤ N` is at most `3`. -/
lemma sum_inv_sq_max_le (N : ℕ) :
    ∑ T ∈ Finset.range (N + 1), (1 : ℝ) / max (T : ℝ) 1 ^ 2 ≤ 3 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun T : ℕ ↦ (1 : ℝ) ≤ T)]
  have h1 : ∑ T ∈ (Finset.range (N + 1)).filter (fun T : ℕ ↦ (1 : ℝ) ≤ T),
      (1 : ℝ) / max (T : ℝ) 1 ^ 2 ≤ 2 := by
    calc _ = ∑ T ∈ (Finset.range (N + 1)).filter (fun T : ℕ ↦ (1 : ℝ) ≤ T), (1 : ℝ) / (T : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun T hT ↦ by rw [max_eq_left (Finset.mem_filter.mp hT).2]
      _ ≤ 2 / 1 := DuffinSchaeffer.SecondMoment.sum_inv_sq_le le_rfl _
      _ = 2 := by norm_num
  have h2 : ∑ T ∈ (Finset.range (N + 1)).filter (fun T : ℕ ↦ ¬ (1 : ℝ) ≤ T),
      (1 : ℝ) / max (T : ℝ) 1 ^ 2 ≤ 1 := by
    have h0 : (Finset.range (N + 1)).filter (fun T : ℕ ↦ ¬ (1 : ℝ) ≤ T) ⊆ {0} := by
      intro T hT
      have h := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_singleton]
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast not_le.mp h)
    refine (Finset.sum_le_sum_of_subset_of_nonneg h0 fun _ _ _ ↦ by positivity).trans ?_
    simp
  linarith

/-- The three unit directions `1, e^{iπ/3}, e^{2iπ/3}`. -/
private noncomputable def ε3 (k : Fin 3) : ℂ :=
  match k with
  | 0 => 1
  | 1 => ⟨1 / 2, Real.sqrt 3 / 2⟩
  | 2 => ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma norm_ε3 (k : Fin 3) : ‖ε3 k‖ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : ‖ε3 k‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    fin_cases k <;> simp [ε3, Complex.normSq_apply] <;> nlinarith [h3]
  have := norm_nonneg (ε3 k)
  nlinarith

private lemma abs_lineForm (k : Fin 3) (z : ℂ) :
    |lineForm k z| = |(z * (starRingEnd ℂ) (ε3 k)).im| := by
  fin_cases k <;> simp [lineForm, ε3, Complex.mul_im] <;>
    rw [← abs_neg] <;> congr 1 <;> ring

/-- The direction of the `k`-th line in the coordinates of `κ`, for the rotation `ζ`. -/
private noncomputable def lineDir (ζ : ℂ) (k : Fin 3) : ℂ := ε3 k * (starRingEnd ℂ) ζ / ‖ζ‖

private lemma norm_lineDir {ζ : ℂ} (hζ : ζ ≠ 0) (k : Fin 3) : ‖lineDir ζ k‖ = 1 := by
  have h := norm_pos_iff.mpr hζ
  rw [lineDir, _root_.norm_div, _root_.norm_mul, norm_ε3, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h]
  field_simp

private lemma lineForm_rot {ζ : ℂ} (hζ : ζ ≠ 0) (k : Fin 3) (w : ℂ) :
    |lineForm k (ζ * w)| = ‖ζ‖ * |(w * (starRingEnd ℂ) (lineDir ζ k)).im| := by
  have h := norm_pos_iff.mpr hζ
  rw [abs_lineForm]
  have e : ζ * w * (starRingEnd ℂ) (ε3 k) = (‖ζ‖ : ℂ) * (w * (starRingEnd ℂ) (lineDir ζ k)) := by
    have h' : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [lineDir, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
  rw [e, Complex.im_ofReal_mul, abs_mul, abs_of_pos h]

private lemma toC_pow (z : Eis) (n : ℕ) : toC (z ^ n) = toC z ^ n := by
  induction n with
  | zero => simp [toC, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih => rw [pow_succ, toC_mul, ih, pow_succ]

/-- For `s ≥ 1`, `N(c) = s³` and `ζ³ = toC c`, bound the distance of `toC κ` to one of the three
lines `lineDir ζ k` for `(a, κ) ∈ pairsFor H c s`. -/
private lemma pair_geom {H : ℕ} {c : Eis} {s : ℕ} (hs : 1 ≤ s) (hc : c.norm = (s : ℤ) ^ 3) {ζ : ℂ}
    (hζ : ζ ^ 3 = toC c) {a : ℤ} {κ : Eis} (hq : (a, κ) ∈ pairsFor H c s) :
    ∃ k : Fin 3, |(toC κ * (starRingEnd ℂ) (lineDir ζ k)).im| * ((s : ℝ) * κ.norm) *
      Real.sqrt s ≤ Real.sqrt 3 / 2 * Real.sqrt (243 * (H : ℝ) ^ 2 +
        36 * H * ((s : ℝ) * κ.norm) * Real.sqrt ((s : ℝ) * κ.norm) + 9 * (H : ℝ) ^ 3 +
        9 * ((s : ℝ) * κ.norm) * (H : ℝ) ^ 2) := by
  obtain ⟨ha, hκ0, h2, h3⟩ := hq
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : toC c ≠ 0 := by
    intro h0
    have := norm_toC_sq c
    rw [h0, norm_zero, hc] at this
    have : (0 : ℝ) < (s : ℝ) ^ 3 := by positivity
    push_cast at *; linarith
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ; exact hc0 hζ.symm
  have hζn : ‖ζ‖ ^ 2 = s := by
    have h1 : (‖ζ‖ ^ 2) ^ 3 = (s : ℝ) ^ 3 := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, ← _root_.norm_pow, hζ, norm_toC_sq c, hc]
      push_cast; ring
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hζs : ‖ζ‖ = Real.sqrt s := by
    rw [← hζn, Real.sqrt_sq (norm_nonneg _)]
  set z := ζ * toC κ
  have hz3 : z ^ 3 = toC (c * κ ^ 3) := by
    rw [toC_mul, toC_pow, ← hζ]; simp only [z]; ring
  have hzn : ‖z‖ ^ 2 = (s : ℝ) * κ.norm := by
    simp only [z]; rw [_root_.norm_mul, mul_pow, hζn, norm_toC_sq]
  obtain ⟨k, hk⟩ := exists_line_close z
  refine ⟨k, ?_⟩
  rw [lineForm_rot hζ0, hzn, hz3, toC_im, hζs] at hk
  set γ := c * κ ^ 3
  set P : ℝ := (s : ℝ) * κ.norm
  have hP0 : 0 ≤ P := by have := Eis.norm_nonneg κ; positivity
  have hγn : γ.norm = ((s : ℤ) * κ.norm) ^ 3 := by
    simp only [γ]; rw [Eis.norm_mul, Eis.norm_pow, hc]; ring
  set Q : ℝ := 2 * γ.re - γ.im
  have hQy : Q ^ 2 + 3 * (γ.im : ℝ) ^ 2 = 4 * P ^ 3 := by
    have : ((2 * γ.re - γ.im) ^ 2 + 3 * γ.im ^ 2 : ℤ) = 4 * ((s : ℤ) * κ.norm) ^ 3 := by
      rw [← hγn]; simp only [Eis.norm_eq]; ring
    simp only [Q, P]; exact_mod_cast this
  have h2' : |(a : ℝ) ^ 2 - P| ≤ 3 * (H : ℝ) := by
    simp only [P]; exact_mod_cast h2
  have h3' : |Q + (a : ℝ) ^ 3 - 3 * a * P| ≤ 27 * (H : ℝ) := by
    simp only [Q, P]; exact_mod_cast h3
  have hy := y_sq_le (by positivity) hP0 hQy h2' h3'
  have hQ : |Q| ≤ 2 * P * Real.sqrt P := by
    have : Q ^ 2 ≤ (2 * P * Real.sqrt P) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hP0]; nlinarith [sq_nonneg (γ.im : ℝ)]
    exact abs_le_of_sq_le_sq' this (by positivity) |> fun h ↦ abs_le.mpr h
  have hysq : (γ.im : ℝ) ^ 2 ≤ 243 * (H : ℝ) ^ 2 + 36 * H * P * Real.sqrt P + 9 * (H : ℝ) ^ 3 +
      9 * P * (H : ℝ) ^ 2 := by nlinarith [abs_nonneg Q]
  have hyabs : |(γ.im : ℝ)| ≤ Real.sqrt (243 * (H : ℝ) ^ 2 + 36 * H * P * Real.sqrt P +
      9 * (H : ℝ) ^ 3 + 9 * P * (H : ℝ) ^ 2) := Real.abs_le_sqrt hysq
  have h3pos : 0 ≤ Real.sqrt 3 / 2 := by positivity
  calc |(toC κ * (starRingEnd ℂ) (lineDir ζ k)).im| * P * Real.sqrt s
      = Real.sqrt s * |(toC κ * (starRingEnd ℂ) (lineDir ζ k)).im| * P := by ring
    _ ≤ |Real.sqrt 3 / 2 * (γ.im : ℝ)| := hk
    _ = Real.sqrt 3 / 2 * |(γ.im : ℝ)| := by rw [abs_mul, abs_of_nonneg h3pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left hyabs h3pos

private lemma slice_term {H s m : ℝ} (hH : 1 ≤ H) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    16 * (16 * H / (s * m ^ 2 * Real.sqrt s) +
        3 * H * Real.sqrt H / (s * m ^ 2 * Real.sqrt s)) * (2 * (3 * Real.sqrt H + 1)) +
      (16 * (6 * Real.sqrt H / (Real.sqrt (Real.sqrt s * m) * Real.sqrt s) + 3 * H / (s * m)) + 8) *
        (2 * (6 * H / (Real.sqrt s * m) + 1)) ≤
    (16 + 192 * Real.sqrt H / (Real.sqrt (Real.sqrt s) * Real.sqrt s)) +
      (96 * H / Real.sqrt s + 1152 * Real.sqrt H * H / (Real.sqrt (Real.sqrt s) * s) + 96 * H / s) /
        m +
      (2048 * H * Real.sqrt H / (s * Real.sqrt s) + 960 * H ^ 2 / (s * Real.sqrt s)) / m ^ 2 := by
  set r := Real.sqrt s with hr
  set q := Real.sqrt r with hq
  set h := Real.sqrt H with hh
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hs
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hr1
  have hh1 : 1 ≤ h := by rw [hh]; exact Real.one_le_sqrt.mpr hH
  have hrs : r ^ 2 = s := Real.sq_sqrt (by linarith)
  have hhH : h ^ 2 = H := Real.sq_sqrt (by linarith)
  have hqm : q ≤ Real.sqrt (r * m) := Real.sqrt_le_sqrt (by nlinarith)
  have hqm0 : 0 < q := by linarith
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hW : 2 * (3 * h + 1) ≤ 8 * h := by linarith
  have p1 : 16 * (16 * H / (s * m ^ 2 * r)) * (2 * (3 * h + 1)) ≤
      2048 * H * h / (s * r) / m ^ 2 := by
    have e : 16 * (16 * H / (s * m ^ 2 * r)) * (2 * (3 * h + 1)) =
        256 * H * (2 * (3 * h + 1)) / (s * r) / m ^ 2 := by field_simp; ring
    rw [e]
    have : 256 * H * (2 * (3 * h + 1)) ≤ 2048 * H * h := by nlinarith
    gcongr
  have p3 : 16 * (3 * H * h / (s * m ^ 2 * r)) * (2 * (3 * h + 1)) ≤
      384 * H ^ 2 / (s * r) / m ^ 2 := by
    have e : 16 * (3 * H * h / (s * m ^ 2 * r)) * (2 * (3 * h + 1)) =
        48 * H * h * (2 * (3 * h + 1)) / (s * r) / m ^ 2 := by field_simp; ring
    rw [e]
    have hhle : h ≤ H := by nlinarith
    have h1 : H * h ≤ H * H := mul_le_mul_of_nonneg_left hhle (by linarith)
    have h2 : H * h ^ 2 = H * H := by rw [hhH]
    have : 48 * H * h * (2 * (3 * h + 1)) ≤ 384 * H ^ 2 := by nlinarith
    gcongr
  have p2 : 16 * (6 * h / (Real.sqrt (r * m) * r)) * (2 * (6 * H / (r * m) + 1)) ≤
      1152 * h * H / (q * s) / m + 192 * h / (q * r) := by
    have hsq : 0 < Real.sqrt (r * m) := by linarith
    have e1 : 16 * (6 * h / (Real.sqrt (r * m) * r)) * (2 * (6 * H / (r * m) + 1)) =
        1152 * h * H / (Real.sqrt (r * m) * (r * r)) / m + 192 * h / (Real.sqrt (r * m) * r) := by
      field_simp; ring
    rw [e1, show r * r = s by rw [← hrs]; ring]
    gcongr
  have p4 : 16 * (3 * H / (s * m)) * (2 * (6 * H / (r * m) + 1)) ≤
      576 * H ^ 2 / (s * r) / m ^ 2 + 96 * H / s / m := by
    have e : 16 * (3 * H / (s * m)) * (2 * (6 * H / (r * m) + 1)) =
        576 * H ^ 2 / (s * r) / m ^ 2 + 96 * H / s / m := by
      rw [← hrs]; field_simp; ring
    rw [e]
  have p5 : 8 * (2 * (6 * H / (r * m) + 1)) = 96 * H / r / m + 16 := by field_simp; ring
  have e0 : (96 * H / r + 1152 * h * H / (q * s) + 96 * H / s) / m =
      96 * H / r / m + 1152 * h * H / (q * s) / m + 96 * H / s / m := by ring
  have e00 : (2048 * H * h / (s * r) + 960 * H ^ 2 / (s * r)) / m ^ 2 =
      2048 * H * h / (s * r) / m ^ 2 + 384 * H ^ 2 / (s * r) / m ^ 2 +
        576 * H ^ 2 / (s * r) / m ^ 2 := by ring
  rw [e0, e00]
  nlinarith [p1, p2, p3, p4, p5]

/-- The bound per slice, summed over the slices. -/
private lemma slice_total {H s : ℝ} (hH : 1 ≤ H) (hs : 1 ≤ s) (N : ℕ)
    (hN : (N : ℝ) ≤ 2 * H / Real.sqrt s) :
    ∑ T ∈ Finset.range (N + 1),
      (16 * (16 * H / (s * max (T : ℝ) 1 ^ 2 * Real.sqrt s) +
          3 * H * Real.sqrt H / (s * max (T : ℝ) 1 ^ 2 * Real.sqrt s)) *
            (2 * (3 * Real.sqrt H + 1)) +
        (16 * (6 * Real.sqrt H / (Real.sqrt (Real.sqrt s * max (T : ℝ) 1) * Real.sqrt s) +
            3 * H / (s * max (T : ℝ) 1)) + 8) *
          (2 * (6 * H / (Real.sqrt s * max (T : ℝ) 1) + 1))) ≤
      10000 * (H * (3 + Real.log (2 * H + 1)) / Real.sqrt s +
        H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / (s * Real.sqrt (Real.sqrt s)) +
        H ^ 2 / (s * Real.sqrt s) + 1) := by
  set r := Real.sqrt s with hr
  set q := Real.sqrt r with hq
  set h := Real.sqrt H with hh
  set L := Real.log (2 * H + 1) with hL
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hs
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hr1
  have hh1 : 1 ≤ h := by rw [hh]; exact Real.one_le_sqrt.mpr hH
  have hrs : r ^ 2 = s := Real.sq_sqrt (by linarith)
  have hhH : h ^ 2 = H := Real.sq_sqrt (by linarith)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set α := 16 + 192 * h / (q * r)
  set β := 96 * H / r + 1152 * h * H / (q * s) + 96 * H / s
  set γ := 2048 * H * h / (s * r) + 960 * H ^ 2 / (s * r)
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have step : ∀ T ∈ Finset.range (N + 1),
      (16 * (16 * H / (s * max (T : ℝ) 1 ^ 2 * r) +
          3 * H * h / (s * max (T : ℝ) 1 ^ 2 * r)) * (2 * (3 * h + 1)) +
        (16 * (6 * h / (Real.sqrt (r * max (T : ℝ) 1) * r) + 3 * H / (s * max (T : ℝ) 1)) + 8) *
          (2 * (6 * H / (r * max (T : ℝ) 1) + 1))) ≤
      α + β * (1 / max (T : ℝ) 1) + γ * (1 / max (T : ℝ) 1 ^ 2) := by
    intro T _
    have := slice_term hH hs (le_max_right (T : ℝ) 1)
    simp only [← hr, ← hq, ← hh] at this
    calc _ ≤ _ := this
      _ = α + β * (1 / max (T : ℝ) 1) + γ * (1 / max (T : ℝ) 1 ^ 2) := by
        simp only [α, β, γ]; ring
  have hsum := Finset.sum_le_sum step
  have hR : ∑ T ∈ Finset.range (N + 1),
      (α + β * (1 / max (T : ℝ) 1) + γ * (1 / max (T : ℝ) 1 ^ 2)) =
      (N + 1) • α + β * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 +
        γ * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Finset.mul_sum, Finset.mul_sum]
  rw [hR] at hsum
  have h1 := sum_inv_max_le N
  have h2 := sum_inv_sq_max_le N
  have hlogN : Real.log (N + 1) ≤ L := by
    apply Real.log_le_log (by positivity)
    have : 2 * H / r ≤ 2 * H := div_le_self (by linarith) hr1
    linarith
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * H / r + 1 := by push_cast; linarith
  have hb1 : (N + 1) • α ≤ (2 * H / r + 1) * α := by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN1 (by positivity)
  have hb2 : β * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 ≤ β * (3 + L) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ
  have hb3 : γ * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 ^ 2 ≤ γ * 3 :=
    mul_le_mul_of_nonneg_left h2 hγ
  refine hsum.trans ?_
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have hrs' : r ≤ s := by nlinarith
  have hhle : h ≤ H := by nlinarith
  have hL1 : (1 : ℝ) ≤ 3 + L := by linarith
  set u := H / r
  set v := h / (q * r)
  set w := h * H / (q * s)
  set z := H / s
  set y := H * h / (s * r)
  set x := H ^ 2 / (s * r)
  have hv : v ≤ u := by
    simp only [v, u]
    rw [div_le_div_iff₀ (by positivity) hr0]
    have e1 : h * r ≤ H * r := mul_le_mul_of_nonneg_right hhle hr0.le
    have e2 : H * r ≤ H * (q * r) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr0.le hq1) (by linarith)
    linarith
  have hz : z ≤ u := div_le_div_of_nonneg_left (by linarith) hr0 hrs'
  have hy : y ≤ x := by
    simp only [y, x]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hα : (2 * H / r + 1) * α = 32 * u + 16 + 384 * w + 192 * v := by
    simp only [α, u, w, v]
    rw [← hrs]
    field_simp
    ring
  have hβ' : β = 96 * u + 1152 * w + 96 * z := by simp only [β, u, w, z]; ring
  have hγ' : γ = 2048 * y + 960 * x := by simp only [γ, y, x]; ring
  have hu0 : 0 ≤ u := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hx0 : 0 ≤ x := by positivity
  have k1 : u ≤ u * (3 + L) := le_mul_of_one_le_right hu0 hL1
  have k2 : w ≤ w * (3 + L) := le_mul_of_one_le_right hw0 hL1
  have k3 : z * (3 + L) ≤ u * (3 + L) := mul_le_mul_of_nonneg_right hz (by linarith)
  have k4 : v ≤ u * (3 + L) := hv.trans k1
  have hb1' : (N + 1) • α ≤ 32 * u + 16 + 384 * w + 192 * v := hb1.trans (le_of_eq hα)
  have hb2' : β * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 ≤
      (96 * u + 1152 * w + 96 * z) * (3 + L) := hb2.trans (le_of_eq (by rw [hβ']))
  have hb3' : γ * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 ^ 2 ≤ (2048 * y + 960 * x) * 3 :=
    hb3.trans (le_of_eq (by rw [hγ']))
  have E : (96 * u + 1152 * w + 96 * z) * (3 + L) =
      96 * (u * (3 + L)) + 1152 * (w * (3 + L)) + 96 * (z * (3 + L)) := by ring
  have tot := add_le_add (add_le_add hb1' hb2') hb3'
  rw [E] at tot
  set U := u * (3 + L)
  set W := w * (3 + L)
  set Z := z * (3 + L)
  set S := (N + 1) • α + β * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 +
    γ * ∑ T ∈ Finset.range (N + 1), 1 / max (T : ℝ) 1 ^ 2
  have hA : H * (3 + L) / r = U := by simp only [U, u]; ring
  have hB : H * h * (3 + L) / (s * q) = W := by simp only [W, w]; ring
  rw [hA, hB]
  have hU0 : 0 ≤ U := hu0.trans k1
  have hW0 : 0 ≤ W := hw0.trans k2
  linarith only [tot, k1, k2, k3, k4, hy, hx0, hU0, hW0]

private lemma sqrt_add4_le (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb; have := Real.sq_sqrt hc; have := Real.sq_sqrt hd
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c, Real.sqrt_nonneg d,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), mul_nonneg (Real.sqrt_nonneg a)
      (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg d), mul_nonneg (Real.sqrt_nonneg b)
      (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg d), mul_nonneg (Real.sqrt_nonneg c)
      (Real.sqrt_nonneg d)]

/-- The width of a slice, from the bound of `pair_geom`. -/
private lemma width_bound {H s P m wv : ℝ} (hH : 1 ≤ H) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hP : s * m ^ 2 ≤ P)
    (hw : |wv| * P * Real.sqrt s ≤ Real.sqrt 3 / 2 * Real.sqrt (243 * H ^ 2 +
      36 * H * P * Real.sqrt P + 9 * H ^ 3 + 9 * P * H ^ 2)) :
    |wv| ≤ 16 * H / (s * m ^ 2 * Real.sqrt s) +
      6 * Real.sqrt H / (Real.sqrt (Real.sqrt s * m) * Real.sqrt s) +
      3 * H * Real.sqrt H / (s * m ^ 2 * Real.sqrt s) + 3 * H / (s * m) := by
  have hs0 : 0 < s := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hrs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hH0 : 0 ≤ H := by linarith
  have h3 : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hY := sqrt_add4_le (243 * H ^ 2) (36 * H * P * Real.sqrt P) (9 * H ^ 3) (9 * P * H ^ 2)
    (by positivity) (by positivity) (by positivity) (by positivity)
  have e1 : Real.sqrt (243 * H ^ 2) ≤ 16 * H := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have e2 : Real.sqrt (36 * H * P * Real.sqrt P) = 6 * Real.sqrt H * Real.sqrt
    (P * Real.sqrt P) := by
    rw [show 36 * H * P * Real.sqrt P = 6 ^ 2 * H * (P * Real.sqrt P) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have e3 : Real.sqrt (9 * H ^ 3) = 3 * H * Real.sqrt H := by
    rw [show 9 * H ^ 3 = (3 * H) ^ 2 * H by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have e4 : Real.sqrt (9 * P * H ^ 2) = 3 * H * Real.sqrt P := by
    rw [show 9 * P * H ^ 2 = (3 * H) ^ 2 * P by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [e2, e3, e4] at hY
  have hw' : |wv| * (P * Real.sqrt s) ≤ 16 * H + 6 * Real.sqrt H * Real.sqrt (P * Real.sqrt P) +
      3 * H * Real.sqrt H + 3 * H * Real.sqrt P := by
    have hsq0 : 0 ≤ Real.sqrt (243 * H ^ 2 + 36 * H * P * Real.sqrt P + 9 * H ^ 3 +
        9 * P * H ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have hPs : 0 < P * Real.sqrt s := by positivity
  have hwle : |wv| ≤ (16 * H + 6 * Real.sqrt H * Real.sqrt (P * Real.sqrt P) +
      3 * H * Real.sqrt H + 3 * H * Real.sqrt P) / (P * Real.sqrt s) := by
    rw [le_div_iff₀ hPs]; exact hw'
  refine hwle.trans ?_
  have hm0 : 0 < m := by linarith
  have hsm : 0 < s * m ^ 2 := by positivity
  -- the four pieces
  have q1 : 16 * H / (P * Real.sqrt s) ≤ 16 * H / (s * m ^ 2 * Real.sqrt s) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hP hrs.le
  have hsqrtP : Real.sqrt s * m ≤ Real.sqrt P := by
    rw [show Real.sqrt s * m = Real.sqrt (s * m ^ 2) by
      rw [Real.sqrt_mul hs0.le, Real.sqrt_sq hm0.le]]
    exact Real.sqrt_le_sqrt hP
  have q2 : 6 * Real.sqrt H * Real.sqrt (P * Real.sqrt P) / (P * Real.sqrt s) ≤
      6 * Real.sqrt H / (Real.sqrt (Real.sqrt s * m) * Real.sqrt s) := by
    have hPP : Real.sqrt (P * Real.sqrt P) = P / Real.sqrt (Real.sqrt P) := by
      have h4 : 0 < Real.sqrt (Real.sqrt P) := Real.sqrt_pos.mpr hsP
      rw [eq_div_iff h4.ne', ← Real.sqrt_mul (by positivity)]
      rw [show P * Real.sqrt P * Real.sqrt P =
        P ^ 2 by rw [mul_assoc, Real.mul_self_sqrt hP0.le]; ring]
      exact Real.sqrt_sq hP0.le
    rw [hPP]
    have h4 : 0 < Real.sqrt (Real.sqrt P) := Real.sqrt_pos.mpr hsP
    have h5 : 0 < Real.sqrt (Real.sqrt s * m) := Real.sqrt_pos.mpr (by positivity)
    rw [show 6 * Real.sqrt H * (P / Real.sqrt (Real.sqrt P)) / (P * Real.sqrt s) =
      6 * Real.sqrt H / (Real.sqrt (Real.sqrt P) * Real.sqrt s) by field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsqrtP) hrs.le
  have q3 : 3 * H * Real.sqrt H / (P * Real.sqrt s) ≤
      3 * H * Real.sqrt H / (s * m ^ 2 * Real.sqrt s) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hP hrs.le
  have q4 : 3 * H * Real.sqrt P / (P * Real.sqrt s) ≤ 3 * H / (s * m) := by
    rw [show 3 * H * Real.sqrt P / (P * Real.sqrt s) = 3 * H / (Real.sqrt P * Real.sqrt s) by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (3 * H * Real.sqrt s) * Real.mul_self_sqrt hP0.le]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc s * m = Real.sqrt s * m * Real.sqrt s := by
          rw [mul_comm (Real.sqrt s * m), ← mul_assoc, Real.mul_self_sqrt hs0.le]
      _ ≤ Real.sqrt P * Real.sqrt s := mul_le_mul_of_nonneg_right hsqrtP hrs.le
  rw [add_div, add_div, add_div]
  linarith

/-- If an Eisenstein integer `z` has norm at most `X`, then `z.re ^ 2 ≤ 2 X` and `z.im ^ 2 ≤ 2 X`.
-/
lemma abs_le_of_norm_le {z : Eis} {X : ℤ}
    (h : z.norm ≤ X) : z.re ^ 2 ≤ 2 * X ∧ z.im ^ 2 ≤ 2 * X := by
  rw [Eis.norm_eq] at h
  constructor <;> nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

/-- For `s ≥ 1`, the set `pairsFor H c s` is finite. -/
lemma pairsFor_finite (H : ℕ) (c : Eis) {s : ℕ} (hs : 1 ≤ s) : (pairsFor H c s).Finite := by
  set R : ℤ := 2 * (H : ℤ) ^ 2 + 6 * H + 1
  refine ((Set.finite_Icc (-(H : ℤ)) H).prod (((Set.finite_Icc (-R) R).prod
    (Set.finite_Icc (-R) R)).image fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : Eis))).subset ?_
  rintro ⟨a, κ⟩ ⟨ha, hκ, h2, _⟩
  have ha' := abs_le.mp ha
  have hN : κ.norm ≤ (H : ℤ) ^ 2 + 3 * H := by
    have h0 := Eis.norm_nonneg κ
    have h2' := abs_le.mp h2
    have : (s : ℤ) * κ.norm ≤ (H : ℤ) ^ 2 + 3 * H := by nlinarith
    have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
    nlinarith
  obtain ⟨hx, hy⟩ := abs_le_of_norm_le hN
  have bx : |κ.re| ≤ R := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (κ.re + R), sq_nonneg (κ.re - R)]
  have by' : |κ.im| ≤ R := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (κ.im + R), sq_nonneg (κ.im - R)]
  refine ⟨Set.mem_Icc.mpr ha', ⟨κ.re, κ.im⟩, ?_, rfl⟩
  exact ⟨Set.mem_Icc.mpr (abs_le.mp bx), Set.mem_Icc.mpr (abs_le.mp by')⟩

private lemma norm_toC_eq (κ : Eis) : ‖toC κ‖ = Real.sqrt κ.norm := by
  rw [← norm_toC_sq κ, Real.sqrt_sq (norm_nonneg _)]

/-- A nonzero Eisenstein integer has norm at least `1`. -/
lemma one_le_norm {κ : Eis} (h : κ ≠ 0) : (1 : ℝ) ≤ κ.norm := by
  have := Eis.norm_pos h; exact_mod_cast this

/-- The pairs with a small `P`. -/
private lemma partA_card {H : ℕ} {c : Eis} {s : ℕ} (hH : 1 ≤ H) (hs : 1 ≤ s) (V : Finset (ℤ × Eis))
    (hV : ∀ q ∈ V, q ∈ pairsFor H c s) :
    ((V.filter fun q : ℤ × Eis ↦ (s : ℝ) * q.2.norm < 4 * H).card : ℝ) ≤
      900 * (if (s : ℝ) < 4 * H then H * Real.sqrt H / s + Real.sqrt H else 0) := by
  classical
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  split_ifs with hsH
  · set ρ := Real.sqrt (4 * H / s)
    set A0 := ⌊Real.sqrt (7 * H)⌋₊
    set Kset := (V.image Prod.snd).filter fun κ : Eis ↦ (κ.norm : ℝ) < 4 * H / s
    have hsub : V.filter (fun q : ℤ × Eis ↦ (s : ℝ) * q.2.norm < 4 * H) ⊆
        (Finset.Icc (-(A0 : ℤ)) A0) ×ˢ Kset := by
      intro q hq
      obtain ⟨hqV, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha, hκ, h2, _⟩ := hV q hqV
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · have h2' := abs_le.mp h2
        have hsq : ((q.1 : ℝ)) ^ 2 < 7 * H := by
          have : ((q.1 ^ 2 : ℤ) : ℝ) ≤ (s : ℝ) * q.2.norm + 3 * H := by
            have := h2'.2; exact_mod_cast (by linarith : q.1 ^ 2 ≤ (s : ℤ) * q.2.norm + 3 * H)
          push_cast at this; linarith
        have habs : |(q.1 : ℝ)| ≤ Real.sqrt (7 * H) := Real.abs_le_sqrt hsq.le
        have hnat : (q.1.natAbs : ℝ) ≤ Real.sqrt (7 * H) := by
          rw [Nat.cast_natAbs, Int.cast_abs]; exact habs
        have : q.1.natAbs ≤ A0 := Nat.le_floor hnat
        rw [Finset.mem_Icc]; omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqV, ?_⟩
        rw [lt_div_iff₀ (by linarith)]; linarith
    have hK : (Kset.card : ℝ) ≤ (2 * (2 * ρ) + 2) * (4 * ρ + 2) := by
      have := card_le_of_box 1 (by simp) (-ρ) (2 * ρ) ρ (by positivity) (by positivity) Kset ?_
      · simpa using this
      intro κ hκ
      obtain ⟨_, hN⟩ := Finset.mem_filter.mp hκ
      have hnorm : ‖toC κ‖ ≤ ρ := by
        rw [norm_toC_eq]; exact Real.sqrt_le_sqrt hN.le
      simp only [map_one, mul_one]
      have h1 := Complex.abs_re_le_norm (toC κ)
      have h2 := Complex.abs_im_le_norm (toC κ)
      refine ⟨?_, ?_, ?_⟩
      · linarith [neg_abs_le (toC κ).re]
      · linarith [le_abs_self (toC κ).re]
      · linarith
    have hρ2 : ρ ^ 2 = 4 * H / s := Real.sq_sqrt (by positivity)
    have hA0 : (A0 : ℝ) ≤ 3 * Real.sqrt H := by
      have h1 : (A0 : ℝ) ≤ Real.sqrt (7 * H) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (7 * H) ≤ 3 * Real.sqrt H := by
        rw [show (7 : ℝ) * H = 7 * H from rfl, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 7 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      linarith
    have hsqH : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr hH1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Int.card_Icc] at hcard
    have hIcc : (((A0 : ℤ) + 1 - -(A0 : ℤ)).toNat : ℝ) ≤ 7 * Real.sqrt H := by
      rw [show ((A0 : ℤ) + 1 - -(A0 : ℤ)) = ((2 * A0 + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
      push_cast; linarith
    calc ((V.filter fun q : ℤ × Eis ↦ (s : ℝ) * q.2.norm < 4 * H).card : ℝ)
        ≤ (((A0 : ℤ) + 1 - -(A0 : ℤ)).toNat : ℝ) * Kset.card := by exact_mod_cast hcard
      _ ≤ 7 * Real.sqrt H * ((2 * (2 * ρ) + 2) * (4 * ρ + 2)) :=
          mul_le_mul hIcc hK (by positivity) (by positivity)
      _ ≤ 7 * Real.sqrt H * (128 * H / s + 8) := by
          gcongr
          have : (2 * (2 * ρ) + 2) * (4 * ρ + 2) = (4 * ρ + 2) ^ 2 := by ring
          rw [this]
          have e : (4 * ρ + 2) ^ 2 = 32 * ρ ^ 2 + 8 - (4 * ρ - 2) ^ 2 := by ring
          rw [e, hρ2]
          have := sq_nonneg (4 * ρ - 2)
          have e2 : 32 * (4 * (H : ℝ) / s) = 128 * H / s := by ring
          linarith
      _ ≤ 900 * (H * Real.sqrt H / s + Real.sqrt H) := by
          have e : 7 * Real.sqrt H * (128 * H / s + 8) = 896 * (H * Real.sqrt H / s) +
            56 * Real.sqrt H := by ring
          rw [e]
          have : 0 ≤ H * Real.sqrt H / s := by positivity
          nlinarith
  · have : V.filter (fun q : ℤ × Eis ↦ (s : ℝ) * q.2.norm < 4 * H) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq hlt
      obtain ⟨_, hκ, _, _⟩ := hV q hq
      have := one_le_norm hκ
      push Not at hsH
      nlinarith
    rw [this]; simp

/-- The half-width of the `T`-th slice. -/
private noncomputable def sliceW (H s : ℝ) (T : ℕ) : ℝ :=
  16 * H / (s * max (T : ℝ) 1 ^ 2 * Real.sqrt s) +
    6 * Real.sqrt H / (Real.sqrt (Real.sqrt s * max (T : ℝ) 1) * Real.sqrt s) +
    3 * H * Real.sqrt H / (s * max (T : ℝ) 1 ^ 2 * Real.sqrt s) + 3 * H / (s * max (T : ℝ) 1)

/-- The pairs with a large `P`, counted slice by slice. -/
private lemma partB_card {H : ℕ} {c : Eis} {s : ℕ} (hH : 1 ≤ H) (hs : 1 ≤ s)
    (hc : c.norm = (s : ℤ) ^ 3)
    {ζ : ℂ} (hζ : ζ ^ 3 = toC c) (hζ0 : ζ ≠ 0) (V : Finset (ℤ × Eis))
    (hV : ∀ q ∈ V, q ∈ pairsFor H c s) :
    ((V.filter fun q : ℤ × Eis ↦ ¬ ((s : ℝ) * q.2.norm < 4 * H)).card : ℝ) ≤
      60000 * (H * (3 + Real.log (2 * H + 1)) / Real.sqrt s +
        H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / (s * Real.sqrt (Real.sqrt s)) +
        H ^ 2 / (s * Real.sqrt s) + 1) := by
  classical
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hrs : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by linarith)
  set VB := V.filter fun q : ℤ × Eis ↦ ¬ ((s : ℝ) * q.2.norm < 4 * H)
  set Tm := ⌊2 * (H : ℝ) / Real.sqrt s⌋₊
  let e : Fin 3 → Bool → ℂ := fun k σ ↦ if σ then lineDir ζ k else -lineDir ζ k
  have he : ∀ k σ, ‖e k σ‖ = 1 := by
    intro k σ; cases σ <;> simp [e, norm_lineDir hζ0]
  let slice : Fin 3 → Bool → ℕ → Finset Eis := fun k σ T ↦ (V.image Prod.snd).filter fun κ ↦
    (T : ℝ) ≤ (toC κ * (starRingEnd ℂ) (e k σ)).re ∧ (toC κ * (starRingEnd ℂ) (e k σ)).re ≤ T + 1 ∧
      |(toC κ * (starRingEnd ℂ) (e k σ)).im| ≤ sliceW H s T ∧ 4 * (H : ℝ) ≤ s * κ.norm
  -- each pair of `VB` lies in a slice
  have hcover : VB ⊆ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (Tm + 1)).biUnion
      fun x ↦ VB.filter fun q ↦ q.2 ∈ slice x.1 x.2.1 x.2.2 := by
    intro q hq
    obtain ⟨hqV, hbig⟩ := Finset.mem_filter.mp hq
    push Not at hbig
    have hpf := hV q hqV
    obtain ⟨k, hk⟩ := pair_geom hs hc hζ hpf
    obtain ⟨ha, hκ0, h2, _⟩ := hpf
    set κ := q.2
    set t := (toC κ * (starRingEnd ℂ) (lineDir ζ k)).re
    set σ := decide (0 ≤ t)
    have hre : (toC κ * (starRingEnd ℂ) (e k σ)).re = |t| := by
      by_cases ht : 0 ≤ t
      · have hσ : σ = true := by simp only [σ, decide_eq_true_eq]; exact ht
        rw [hσ, abs_of_nonneg ht]
        rfl
      · have hσ : σ = false := by simp only [σ, decide_eq_false_iff_not]; exact ht
        rw [hσ, abs_of_neg (not_le.mp ht)]
        change (toC κ * (starRingEnd ℂ) (-lineDir ζ k)).re = -t
        rw [map_neg, mul_neg, Complex.neg_re]
    have him : |(toC κ * (starRingEnd ℂ) (e k σ)).im| =
        |(toC κ * (starRingEnd ℂ) (lineDir ζ k)).im| := by
      by_cases ht : 0 ≤ t
      · have hσ : σ = true := by simp only [σ, decide_eq_true_eq]; exact ht
        rw [hσ]
        rfl
      · have hσ : σ = false := by simp only [σ, decide_eq_false_iff_not]; exact ht
        rw [hσ]
        change |(toC κ * (starRingEnd ℂ) (-lineDir ζ k)).im| = _
        rw [map_neg, mul_neg, Complex.neg_im, abs_neg]
    set T := ⌊|t|⌋₊
    have hN1 := one_le_norm hκ0
    have htN : |t| ≤ Real.sqrt κ.norm := by
      rw [← norm_toC_eq]
      calc |t| ≤ ‖toC κ * (starRingEnd ℂ) (lineDir ζ k)‖ := Complex.abs_re_le_norm _
        _ = ‖toC κ‖ := by rw [_root_.norm_mul, Complex.norm_conj, norm_lineDir hζ0, mul_one]
    have hNbound : (κ.norm : ℝ) ≤ 4 * (H : ℝ) ^ 2 / s := by
      rw [le_div_iff₀ (by linarith)]
      have h2' := (abs_le.mp h2).1
      have ha' := abs_le.mp ha
      have : ((s : ℤ) * κ.norm : ℝ) ≤ (q.1 : ℝ) ^ 2 + 3 * H := by
        have : (s : ℤ) * κ.norm ≤ q.1 ^ 2 + 3 * H := by linarith
        exact_mod_cast this
      have hsq : (q.1 : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by
        have : |(q.1 : ℝ)| ≤ H := by exact_mod_cast ha
        nlinarith [abs_nonneg (q.1 : ℝ), sq_abs (q.1 : ℝ)]
      push_cast at this
      nlinarith
    have hTm : T ≤ Tm := by
      apply Nat.floor_le_floor
      calc |t| ≤ Real.sqrt κ.norm := htN
        _ ≤ Real.sqrt (4 * (H : ℝ) ^ 2 / s) := Real.sqrt_le_sqrt hNbound
        _ = 2 * H / Real.sqrt s := by
            rw [Real.sqrt_div (by positivity), show 4 * (H : ℝ) ^ 2 = (2 * H) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    have hT1 : (T : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg _)
    have hT2 : |t| ≤ T + 1 := (Nat.lt_floor_add_one _).le
    -- the norm is at least `max T 1` squared
    have hNT : max (T : ℝ) 1 ^ 2 ≤ κ.norm := by
      rcases le_total (T : ℝ) 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]
        have : |t| ^ 2 ≤ κ.norm := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ κ.norm by linarith)
          nlinarith [abs_nonneg t, Real.sqrt_nonneg (κ.norm : ℝ)]
        nlinarith
    have hw := width_bound hH1 hs1 (le_max_right (T : ℝ) 1)
      (show (s : ℝ) * max (T : ℝ) 1 ^ 2 ≤ s * κ.norm by nlinarith) hk
    refine Finset.mem_biUnion.mpr ⟨(k, σ, T), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]; omega
    · refine Finset.mem_filter.mpr ⟨hq, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqV, ?_⟩⟩
      refine ⟨by rw [hre]; exact hT1, by rw [hre]; exact hT2, ?_, hbig⟩
      rw [him]; exact hw
  -- the weight of a slice
  set W : ℕ → ℝ := fun T ↦ min (2 * (6 * H / (Real.sqrt s * max (T : ℝ) 1) + 1))
    (2 * (3 * Real.sqrt H + 1))
  have hslice : ∀ k σ T, ((slice k σ T).card : ℝ) ≤ (2 * 1 + 2) * (4 * sliceW H s T + 2) := by
    intro k σ T
    refine card_le_of_box (e k σ) (he k σ) T 1 (sliceW H s T) (by norm_num) ?_ _ ?_
    · unfold sliceW; positivity
    · intro κ hκ
      obtain ⟨_, h1, h2, h3, _⟩ := Finset.mem_filter.mp hκ
      exact ⟨h1, h2, h3⟩
  have hfib : ∀ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (Tm + 1) :
      Finset (Fin 3 × Bool × ℕ)), ((VB.filter fun q ↦ q.2 ∈ slice x.1 x.2.1 x.2.2).card : ℝ) ≤
        (2 * 1 + 2) * (4 * sliceW H s x.2.2 + 2) * W x.2.2 := by
    rintro ⟨k, σ, T⟩ _
    set Afin : Eis → Finset ℤ := fun κ ↦ (Finset.Icc (-(H : ℤ)) H).filter
      fun a : ℤ ↦ |(a : ℝ) ^ 2 - (s : ℝ) * κ.norm| ≤ 3 * H
    have hsub : VB.filter (fun q ↦ q.2 ∈ slice k σ T) ⊆
        (slice k σ T).biUnion fun κ ↦ (Afin κ).image fun a ↦ (a, κ) := by
      intro q hq
      obtain ⟨hqB, hqs⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqV, _⟩ := Finset.mem_filter.mp hqB
      obtain ⟨ha, _, h2, _⟩ := hV q hqV
      refine Finset.mem_biUnion.mpr ⟨q.2, hqs, Finset.mem_image.mpr ⟨q.1, ?_, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp ha), ?_⟩
      have : |((q.1 ^ 2 - (s : ℤ) * q.2.norm : ℤ) : ℝ)| ≤ ((3 * (H : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast h2
      push_cast at this; exact this
    have hA : ∀ κ ∈ slice k σ T, ((Afin κ).card : ℝ) ≤ W T := by
      intro κ hκ
      obtain ⟨hκV, h1, _, _, hbig⟩ := Finset.mem_filter.mp hκ
      obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hκV
      obtain ⟨_, hκ0, _, _⟩ := hV q hqV
      have hcard := card_a_le hbig hH
      have hN1 := one_le_norm hκ0
      have hNT : (s : ℝ) * max (T : ℝ) 1 ^ 2 ≤ s * q.2.norm := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rcases le_total (T : ℝ) 1 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]
          have hre : |(toC q.2 * (starRingEnd ℂ) (e k σ)).re| ≤ Real.sqrt q.2.norm := by
            rw [← norm_toC_eq]
            calc _ ≤ ‖toC q.2 * (starRingEnd ℂ) (e k σ)‖ := Complex.abs_re_le_norm _
              _ = ‖toC q.2‖ := by rw [_root_.norm_mul, Complex.norm_conj, he, mul_one]
          have h0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
          have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ q.2.norm by linarith)
          have : (T : ℝ) ≤ Real.sqrt q.2.norm := h1.trans ((le_abs_self _).trans hre)
          nlinarith [Real.sqrt_nonneg (q.2.norm : ℝ)]
      have hP0 : 0 < (s : ℝ) * q.2.norm := by
        have : (0 : ℝ) < 4 * H := by linarith
        linarith
      have hsP : Real.sqrt s * max (T : ℝ) 1 ≤ Real.sqrt ((s : ℝ) * q.2.norm) := by
        rw [show Real.sqrt s * max (T : ℝ) 1 = Real.sqrt (s * max (T : ℝ) 1 ^ 2) by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt hNT
      have hsH : 2 * Real.sqrt H ≤ Real.sqrt ((s : ℝ) * q.2.norm) := by
        rw [show 2 * Real.sqrt H = Real.sqrt (4 * H) by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt hbig
      have hsqH : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by linarith)
      refine le_min (hcard.trans ?_) (hcard.trans ?_)
      · gcongr
      · have : 6 * (H : ℝ) / Real.sqrt (s * q.2.norm) ≤ 3 * Real.sqrt H := by
          rw [div_le_iff₀ (by positivity)]
          have := Real.mul_self_sqrt (show (0 : ℝ) ≤ H by linarith)
          nlinarith
        linarith
    have hW0 : 0 ≤ W T := le_min (by positivity) (by positivity)
    calc ((VB.filter fun q ↦ q.2 ∈ slice k σ T).card : ℝ)
        ≤ ((slice k σ T).biUnion fun κ ↦ (Afin κ).image fun a ↦ (a, κ)).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ κ ∈ slice k σ T, (((Afin κ).image fun a ↦ (a, κ)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ κ ∈ slice k σ T, W T := by
          refine Finset.sum_le_sum fun κ hκ ↦ ?_
          exact (Nat.cast_le.mpr Finset.card_image_le).trans (hA κ hκ)
      _ = (slice k σ T).card * W T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * 1 + 2) * (4 * sliceW H s T + 2) * W T :=
          mul_le_mul_of_nonneg_right (hslice k σ T) hW0
  have hterm : ∀ T ∈ Finset.range (Tm + 1), (2 * 1 + 2) * (4 * sliceW H s T + 2) * W T ≤
      16 * (16 * H / (s * max (T : ℝ) 1 ^ 2 * Real.sqrt s) +
          3 * H * Real.sqrt H / (s * max (T : ℝ) 1 ^ 2 * Real.sqrt s)) *
            (2 * (3 * Real.sqrt H + 1)) +
        (16 * (6 * Real.sqrt H / (Real.sqrt (Real.sqrt s * max (T : ℝ) 1) * Real.sqrt s) +
            3 * H / (s * max (T : ℝ) 1)) + 8) *
          (2 * (6 * H / (Real.sqrt s * max (T : ℝ) 1) + 1)) := by
    intro T _
    set m := max (T : ℝ) 1
    set D1 := 16 * (H : ℝ) / (s * m ^ 2 * Real.sqrt s)
    set D2 := 6 * Real.sqrt (H : ℝ) / (Real.sqrt (Real.sqrt s * m) * Real.sqrt s)
    set D3 := 3 * (H : ℝ) * Real.sqrt H / (s * m ^ 2 * Real.sqrt s)
    set D4 := 3 * (H : ℝ) / (s * m)
    set W1 := 2 * (6 * (H : ℝ) / (Real.sqrt s * m) + 1)
    set W2 := 2 * (3 * Real.sqrt (H : ℝ) + 1)
    have hsW : sliceW H s T = D1 + D2 + D3 + D4 := rfl
    have hW : W T = min W1 W2 := rfl
    rw [hsW, hW]
    have hm : 1 ≤ m := le_max_right _ _
    have h1 : 0 ≤ D1 := by positivity
    have h2 : 0 ≤ D2 := by positivity
    have h3 : 0 ≤ D3 := by positivity
    have h4 : 0 ≤ D4 := by positivity
    have hw1 := min_le_left W1 W2
    have hw2 := min_le_right W1 W2
    have hw0 : 0 ≤ min W1 W2 := le_min (by positivity) (by positivity)
    have a1 : 16 * (D1 + D3) * min W1 W2 ≤ 16 * (D1 + D3) * W2 :=
      mul_le_mul_of_nonneg_left hw2 (by positivity)
    have a2 : (16 * (D2 + D4) + 8) * min W1 W2 ≤ (16 * (D2 + D4) + 8) * W1 :=
      mul_le_mul_of_nonneg_left hw1 (by positivity)
    have e : (2 * 1 + 2) * (4 * (D1 + D2 + D3 + D4) + 2) * min W1 W2 =
        16 * (D1 + D3) * min W1 W2 + (16 * (D2 + D4) + 8) * min W1 W2 := by ring
    rw [e]
    linarith
  have hTm : (Tm : ℝ) ≤ 2 * H / Real.sqrt s := Nat.floor_le (by positivity)
  have htot := slice_total hH1 hs1 Tm hTm
  calc (VB.card : ℝ)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (Tm + 1) : Finset (Fin 3 × Bool × ℕ)),
          ((VB.filter fun q ↦ q.2 ∈ slice x.1 x.2.1 x.2.2).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (Tm + 1) : Finset (Fin 3 × Bool × ℕ)),
          (2 * 1 + 2) * (4 * sliceW H s x.2.2 + 2) * W x.2.2 := Finset.sum_le_sum hfib
    _ = 6 * ∑ T ∈ Finset.range (Tm + 1), (2 * 1 + 2) * (4 * sliceW H s T + 2) * W T := by
        simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 6 * (10000 * (H * (3 + Real.log (2 * H + 1)) / Real.sqrt s +
          H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / (s * Real.sqrt (Real.sqrt s)) +
          H ^ 2 / (s * Real.sqrt s) + 1)) := by
        gcongr
        exact (Finset.sum_le_sum hterm).trans htot
    _ = _ := by ring

/-- There is a constant `K` such that `pairsFor H c s` has at most `K * bound1 H s` elements for all
`H ≥ 1`, `s ≥ 1` and Eisenstein integers `c` of norm `s ^ 3`. -/
theorem pairsFor_card : ∃ K : ℝ, ∀ (H : ℕ) (c : Eis) (s : ℕ), 1 ≤ H → 1 ≤ s →
    c.norm = (s : ℤ) ^ 3 → ((pairsFor H c s).ncard : ℝ) ≤ K * bound1 H s := by
  refine ⟨61000, fun H c s hH hs hc ↦ ?_⟩
  classical
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (toC c) (by norm_num : 0 < 3)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have h1 := norm_toC_sq c
    rw [← hζ, hc] at h1
    simp at h1
    have : (0 : ℝ) < (s : ℝ) ^ 3 := by positivity
    linarith
  set Vf := (pairsFor_finite H c hs).toFinset
  have hVf : ∀ q ∈ Vf, q ∈ pairsFor H c s := fun q hq ↦ (Set.Finite.mem_toFinset _).mp hq
  rw [Set.ncard_eq_toFinset_card _ (pairsFor_finite H c hs)]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Vf) (fun q : ℤ × Eis ↦ (s : ℝ) * q.2.norm < 4 * H)
  have hA := partA_card hH hs Vf hVf
  have hB := partB_card hH hs hc hζ hζ0 Vf hVf
  have hif : 0 ≤ (if (s : ℝ) < 4 * H then H * Real.sqrt H / s + Real.sqrt H else 0) := by
    split_ifs <;> positivity
  have hl : 0 ≤ 3 + Real.log (2 * (H : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * H + 1 by linarith); linarith
  have p1 : 0 ≤ (H : ℝ) * (3 + Real.log (2 * H + 1)) / Real.sqrt s := by positivity
  have p2 : 0 ≤ (H : ℝ) * Real.sqrt H * (3 + Real.log (2 * H + 1)) / (s * Real.sqrt
    (Real.sqrt s)) := by
    positivity
  have p3 : 0 ≤ (H : ℝ) ^ 2 / (s * Real.sqrt s) := by positivity
  rw [← hsplit]
  push_cast
  unfold bound1
  linarith

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
