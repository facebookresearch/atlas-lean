/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.LehmerConstant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smyth's lower bound for nonreciprocal polynomials

A nonreciprocal integer polynomial with nonzero constant term has Mahler measure at least that
of $X^3-X-1$.

## References

* [J. McKee and C. Smyth, *Around the Unit Circle* (§§12.1–12.2.3)][mckeeSmyth2021unitCircle].
* [C. J. Smyth, *On the Product of the Conjugates Outside the Unit Circle of an Algebraic Integer*
  (pp. 169–175)][smyth1971conjugates] (not read; unverified).
-/

open Polynomial

namespace MathlibExt.NumberTheory.LehmerConstant

noncomputable section

private abbrev PS := PowerSeries ℂ
private abbrev cf := @PowerSeries.coeff ℂ _

-- Squared norm of the first n coefficients; multiplication by X drops the last coefficient.
private noncomputable def energy (n : ℕ) (s : PS) :=
  ∑ i ∈ Finset.range n, Complex.normSq (cf i s)

private def dominates (p q : PS) : Prop := ∀ n r, energy n (p * r) ≤ energy n (q * r)

private theorem dominates_mul {a b c d : PS} (hab : dominates a b) (hcd : dominates c d) :
    dominates (a * c) (b * d) := by
  intro n r
  calc
    _ = energy n (a * (c * r)) := by rw [mul_assoc]
    _ ≤ energy n (b * (c * r)) := hab _ _
    _ = energy n (c * (b * r)) := by rw [mul_left_comm]
    _ ≤ energy n (d * (b * r)) := hcd _ _
    _ = _ := by rw [mul_left_comm, mul_assoc]

private theorem energy_scalar (n : ℕ) (a : ℂ) (s : PS) :
    energy n (PowerSeries.C a * s) = Complex.normSq a * energy n s := by
  simp [energy, Finset.mul_sum, PowerSeries.coeff_C_mul]

private theorem energy_shift (n : ℕ) (s : PS) :
    energy n (PowerSeries.X * s) ≤ energy n s := by
  cases n with
  | zero => simp [energy]
  | succ n =>
    unfold energy
    rw [Finset.sum_range_succ' (fun i => Complex.normSq (cf i (PowerSeries.X * s))),
      Finset.sum_range_succ]
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, map_zero, add_zero]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

-- Reflecting a linear factor changes the prefix energy only by a boundary term.
private theorem reflection_energy (a : ℂ) (s : PS) (n : ℕ) :
    energy n ((1 - PowerSeries.C (star a) * PowerSeries.X) * s) -
        energy n ((PowerSeries.X - PowerSeries.C a) * s) =
      (1 - Complex.normSq a) * (energy n s - energy n (PowerSeries.X * s)) := by
  simp only [sub_mul, one_mul, mul_assoc, energy, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sub, PowerSeries.coeff_C_mul]
  generalize cf i s = u
  generalize cf i (PowerSeries.X * s) = v
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private def dual (p : ℂ[X]) := p.reverse.map (starRingEnd ℂ)

-- One denominator dominates both p and its conjugate reverse, including unit-circle factors.
private def HasOuter (p : ℂ[X]) : Prop := ∃ q : PS,
  ‖PowerSeries.constantCoeff q‖ = p.mahlerMeasure ∧ dominates p q ∧ dominates (dual p) q

private theorem outer_const (a : ℂ) : HasOuter (C a) := by
  refine ⟨PowerSeries.C a, by simp, ?_, ?_⟩
  · rw [Polynomial.coe_C]
    exact fun _ _ => le_rfl
  · intro n r
    simp [dual, energy_scalar]

private theorem outer_mul {p q : ℂ[X]} (hp : HasOuter p) (hq : HasOuter q) : HasOuter (p * q) := by
  obtain ⟨b, hb, hb₁, hb₂⟩ := hp
  obtain ⟨d, hd, hd₁, hd₂⟩ := hq
  exact ⟨b * d, by simp [hb, hd, mahlerMeasure_mul], by simpa using dominates_mul hb₁ hd₁,
    by simpa [dual] using dominates_mul hb₂ hd₂⟩

private theorem outer_linear (a : ℂ) : HasOuter (X - C a) := by
  have hd : dual (X - C a) = 1 - C (star a) * X := by
    rw [sub_eq_add_neg, ← map_neg, dual, reverse_add_C]
    simp [reverse, sub_eq_add_neg]
  rw [HasOuter, hd, mahlerMeasure_X_sub_C, Polynomial.coe_sub, Polynomial.coe_X,
    Polynomial.coe_C, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_one]
  by_cases ha : ‖a‖ ≤ 1
  · refine ⟨1 - PowerSeries.C (star a) * PowerSeries.X, by simp [max_eq_left ha], ?_,
      fun _ _ => le_rfl⟩
    intro n s
    have h := reflection_energy a s n
    have ha' : Complex.normSq a ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg a]
    linarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (energy_shift n s))]
  · refine ⟨PowerSeries.X - PowerSeries.C a, by simp [max_eq_right (le_of_not_ge ha)],
      fun _ _ => le_rfl, ?_⟩
    intro n s
    have h := reflection_energy a s n
    have ha' : 1 ≤ Complex.normSq a := by rw [← Complex.sq_norm]; nlinarith
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha')
      (sub_nonneg.mpr (energy_shift n s))]

private theorem outer_exists (p : ℂ[X]) : HasOuter p := by
  nth_rw 1 [(IsAlgClosed.splits p).eq_prod_roots]
  apply outer_mul (outer_const _)
  induction p.roots using Multiset.induction_on with
  | empty => simpa using outer_const 1
  | cons a s ih => simpa using outer_mul (outer_linear a) ih

private def Bounded (p : PS) (M : ℝ) :=
  ∀ n r, energy n (p * r) ≤ M ^ 2 * energy n r

-- Compress multiplication to any finite set of coefficient indices, taking real parts.
private def contract (u : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ {m : ℕ} (t : Fin m → ℕ), Function.Injective t → ∀ x : Fin m → ℝ,
    ∑ i, (∑ j, if t j ≤ t i then u (t i - t j) * x j else 0) ^ 2 ≤ M ^ 2 * ∑ j, x j ^ 2

private lemma bounded_contract {f : PS} {M : ℝ} (h : Bounded f M) :
    contract (fun n => (cf n f).re) M := by
  intro m t ht x
  classical
  let r : PS := ∑ j, PowerSeries.C (x j : ℂ) * PowerSeries.X ^ t j
  let n := Finset.univ.sup t + 1
  have hn (j) : t j < n := Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_univ j))
  have hr i : cf i r = ∑ j, if i = t j then (x j : ℂ) else 0 := by
    simp [r]
  have he : energy n r = ∑ j, x j ^ 2 := by
    unfold energy
    trans ∑ i ∈ Finset.range n, ∑ j, if i = t j then x j ^ 2 else 0
    · apply Finset.sum_congr rfl
      intro i _
      rw [hr]
      by_cases hi : ∃ j, i = t j
      · obtain ⟨j, rfl⟩ := hi
        simp [ht.eq_iff, Complex.normSq_apply, sq]
      · push Not at hi
        simp [hi]
    · rw [Finset.sum_comm]
      simp [Finset.mem_range, hn]
  have hf i : (cf i (f * r)).re =
      ∑ j, if t j ≤ i then (cf (i - t j) f).re * x j else 0 := by
    simp only [r, Finset.mul_sum, ← mul_assoc, map_sum, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_C, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  calc
    _ = ∑ i, (cf (t i) (f * r)).re ^ 2 := by simp_rw [hf]
    _ ≤ ∑ i, Complex.normSq (cf (t i) (f * r)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [sq] using Complex.re_sq_le_normSq (cf (t i) (f * r))
    _ ≤ energy n (f * r) := by
      rw [← Finset.sum_image (f := fun i => Complex.normSq (cf i (f * r))) ht.injOn]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · simpa [Finset.subset_iff, Finset.mem_range] using hn
      · exact fun _ _ _ => Complex.normSq_nonneg _
    _ ≤ _ := (h n r).trans_eq (by rw [he])

private lemma normalized_bounded {p o : PS} (h : dominates p o) (u : ℂ) (hu : ‖u‖ = 1)
    (ho : PowerSeries.constantCoeff o ≠ 0) :
    Bounded ((PowerSeries.C (PowerSeries.constantCoeff o) * o⁻¹) * (PowerSeries.C u * p))
      ‖PowerSeries.constantCoeff o‖ := by
  intro n r
  let v := PowerSeries.C (PowerSeries.constantCoeff o * u) * (o⁻¹ * r)
  calc
    _ = energy n (p * v) := by dsimp [v]; rw [map_mul]; ring_nf
    _ ≤ energy n (o * v) := h n v
    _ = energy n (PowerSeries.C (PowerSeries.constantCoeff o * u) * r) := by
      congr 1
      dsimp [v]
      rw [mul_left_comm, ← mul_assoc o, PowerSeries.mul_inv_cancel o ho, one_mul]
    _ = _ := by rw [energy_scalar, ← Complex.sq_norm, norm_mul, hu, mul_one]

private abbrev ic := Int.castRingHom ℂ

private lemma dual_map_int (p : ℤ[X]) : dual (p.map ic) = p.reverse.map ic := by
  ext n
  have hd := natDegree_map_eq_of_injective (f := ic) Complex.isometry_intCast.injective p
  simp [dual, Polynomial.coeff_reverse, hd, ic]

-- Normalize both constant terms to one. Only the quotient must have integer coefficients.
private lemma series_data (p : ℤ[X]) (hp : ¬ IsReciprocal p)
    (hu : p.coeff 0 = 1 ∨ p.coeff 0 = -1) (hv : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1) :
    ∃ (f g : ℕ → ℝ) (a : ℕ → ℤ), contract f (intMahlerMeasure p) ∧
      contract g (intMahlerMeasure p) ∧ f 0 = 1 ∧ g 0 = 1 ∧ a 0 = 1 ∧
      (∃ k, 0 < k ∧ a k ≠ 0) ∧
      ∀ n, f n = ∑ j ∈ Finset.range (n + 1), (a j : ℝ) * g (n - j) := by
  let P : PowerSeries ℤ := (C (p.coeff 0) * p : ℤ[X])
  let Q : PowerSeries ℤ := (C p.leadingCoeff * p.reverse : ℤ[X])
  have hP : PowerSeries.constantCoeff P = 1 := by rcases hu with h | h <;> simp [P, h]
  have hQ : PowerSeries.constantCoeff Q = 1 := by rcases hv with h | h <;> simp [Q, h]
  let A := P * Q.invOfUnit 1
  have hAQ : A * Q = P := by simp [A, mul_assoc, PowerSeries.invOfUnit_mul Q 1 hQ]
  have hA : PowerSeries.constantCoeff A = 1 := by simp [A, hP, PowerSeries.constantCoeff_invOfUnit]
  have hn : A ≠ 1 := by
    intro h
    rw [h, one_mul] at hAQ
    have he := Polynomial.coe_injective ℤ hAQ
    change C p.leadingCoeff * p.reverse = C (p.coeff 0) * p at he
    rcases hu with hu | hu <;> rcases hv with hv | hv <;>
      simp only [hu, hv, map_neg, map_one, neg_mul, one_mul, neg_inj] at he <;> apply hp
    exacts [Or.inl he, Or.inr (neg_eq_iff_eq_neg.mp he), Or.inr he, Or.inl he]
  obtain ⟨o, ho, h₁, h₂⟩ := outer_exists (p.map ic)
  have hpos := one_le_intMahlerMeasure (f := p) (by rintro rfl; simp at hv)
  change ‖PowerSeries.constantCoeff o‖ = intMahlerMeasure p at ho
  have ho₀ : PowerSeries.constantCoeff o ≠ 0 := norm_pos_iff.mp (by linarith)
  let T := PowerSeries.C (PowerSeries.constantCoeff o) * o⁻¹
  let F := T * PowerSeries.map ic P
  let G := T * PowerSeries.map ic Q
  have hT : PowerSeries.constantCoeff T = 1 := by simp [T, PowerSeries.constantCoeff_inv, ho₀]
  have hcmap (S : PowerSeries ℤ) : PowerSeries.constantCoeff (PowerSeries.map ic S) =
      ic (PowerSeries.constantCoeff S) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hGc : PowerSeries.constantCoeff G = 1 := by simp [G, hT, hcmap, hQ]
  have hFc : PowerSeries.constantCoeff F = 1 := by simp [F, hT, hcmap, hP]
  have hmap (a : ℤ) (r : ℤ[X]) : PowerSeries.map ic (↑(C a * r) : PowerSeries ℤ) =
      PowerSeries.C (ic a) * (↑(r.map ic) : PS) := by
    rw [← Polynomial.polynomial_map_coe, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.coe_mul, Polynomial.coe_C]
  have hRel : PowerSeries.map ic A * G = F := by dsimp [G, F]; rw [mul_left_comm, ← map_mul, hAQ]
  refine ⟨fun n => (cf n F).re, fun n => (cf n G).re, fun n => PowerSeries.coeff n A,
    bounded_contract ?_, bounded_contract ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have H := normalized_bounded h₁ (ic (p.coeff 0)) (by rcases hu with h | h <;> simp [h]) ho₀
    simpa only [F, T, P, hmap, ho] using H
  · rw [dual_map_int] at h₂
    have H := normalized_bounded h₂ (ic p.leadingCoeff) (by rcases hv with h | h <;> simp [h]) ho₀
    simpa only [G, T, Q, hmap, ho] using H
  · simp [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply, hFc]
  · simp [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply, hGc]
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hA
  · by_contra! h
    apply hn
    ext n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hA]
    | succ n => simp [h _ (Nat.succ_pos n)]
  · intro n
    dsimp only [cf]
    rw [← hRel, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [PowerSeries.coeff_map, Complex.mul_re, ic]

private lemma bilinear {f : ℕ → ℝ} {M : ℝ} (hf : contract f M) (hM : 0 < M)
    {m : ℕ} (t : Fin m → ℕ) (ht : Function.Injective t) (x y : Fin m → ℝ) :
    2 * ∑ i, (∑ j, if t j ≤ t i then f (t i - t j) * x j else 0) * y i ≤
      M * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
  let v (i : Fin m) := ∑ j, if t j ≤ t i then f (t i - t j) * x j else 0
  have h₁ : ∑ i, v i ^ 2 ≤ M ^ 2 * ∑ i, x i ^ 2 := hf t ht x
  have h₂ : 0 ≤ ∑ i, (v i - M * y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he i : (v i - M * y i) ^ 2 =
      v i ^ 2 - (2 * M) * (v i * y i) + M ^ 2 * y i ^ 2 := by ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h₂
  apply le_of_mul_le_mul_left (a := M) _ hM
  change M * (2 * ∑ i, v i * y i) ≤ _
  nlinarith only [h₁, h₂]

-- Test the two-by-two compression at indices 0 and k against reversed vectors.
private lemma first_bound {f : ℕ → ℝ} {M : ℝ} (hf : contract f M) (hM : 0 < M)
    (h₀ : f 0 = 1) {k : ℕ} (hk : 0 < k) : |f k| ≤ M - 1 / M := by
  have inj : Function.Injective ![0, k] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have two (s e : ℝ) : 2 * e * (2 * s + f k) ≤
      M * (1 + s ^ 2 + (e * s) ^ 2 + e ^ 2) := by
    have h := bilinear hf hM ![0, k] inj ![1, s] ![e * s, e]
    simp [Fin.sum_univ_succ, h₀, hk.ne'] at h
    linarith only [h]
  apply abs_le.mpr
  constructor
  · have h := two (-1 / M) (-1)
    field_simp at h ⊢
    nlinarith
  · have h := two (1 / M) 1
    field_simp at h ⊢
    nlinarith

-- The three-by-three compression at 0, k, 2k bounds the next coefficient from both sides.
private lemma second_bounds {f : ℕ → ℝ} {M : ℝ} (hf : contract f M) (hM : 1 < M)
    (h₀ : f 0 = 1) {k : ℕ} (hk : 0 < k) :
    -(M - 1 / M) + f k ^ 2 / (M + 1) ≤ f (2 * k) ∧
    f (2 * k) ≤ M - 1 / M - f k ^ 2 / (M - 1) := by
  have hM₀ : 0 < M := by linarith
  have hkk : k < 2 * k := by omega
  have inj : Function.Injective ![0, k, 2 * k] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  have test (u v e : ℝ) : 2 * e * (2 * v + u ^ 2 + 2 * u * f k + f (2 * k)) ≤
      M * (1 + u ^ 2 + v ^ 2 + (e * v) ^ 2 + (e * u) ^ 2 + e ^ 2) := by
    have h := bilinear hf hM₀ ![0, k, 2 * k] inj ![1, u, v] ![e * v, e * u, e]
    simp [Fin.sum_univ_succ, h₀, hk.ne', (hk.trans hkk).ne', not_le.mpr hkk, hkk.le,
      show 2 * k - k = k by omega] at h
    linarith only [h]
  constructor
  · have h := test (-(f k) / (M + 1)) (-1 / M) (-1)
    field_simp at h ⊢
    nlinarith
  · have h := test (f k / (M - 1)) (1 / M) 1
    field_simp at h ⊢
    nlinarith

-- The four retained rows correspond to powers 0, l-k, k and l.
private lemma four_rows {f : ℕ → ℝ} {M : ℝ} (hf : contract f M) (h₀ : f 0 = 1)
    {k l : ℕ} (hk : k < l) (hl : l < 2 * k) (A B C D : ℝ) :
    A ^ 2 + (A * f (l - k) + B) ^ 2 + (A * f k + B * f (2 * k - l) + C) ^ 2 +
      (A * f l + B * f k + C * f (l - k) + D) ^ 2 ≤ M ^ 2 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) := by
  have h₁ : 0 < l - k := by omega
  have h₂ : l - k < k := by omega
  have inj : Function.Injective ![0, l - k, k, l] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  have h := hf ![0, l - k, k, l] inj ![A, B, C, D]
  simp [Fin.sum_univ_succ, h₀, (h₁.trans h₂).ne', (h₁.trans (h₂.trans hk)).ne',
    not_le.mpr h₂, not_le.mpr hk, not_le.mpr (h₂.trans hk), hk.le, show l ≤ k + k by omega,
    show k - (l - k) = 2 * k - l by omega, show l - (l - k) = k by omega] at h
  linarith only [h]

-- Use the four-row tests with opposite signs and a fixed rational weight for the second gap.
private lemma short_gap {f g : ℕ → ℝ} {M : ℝ} (hf : contract f M) (hg : contract g M)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) {k l : ℕ} (hk : k < l) (hl : l < 2 * k)
    (he : ∀ i < k, f i = g i) (h₁ : f k = g k + 1) {b : ℝ} (hb : 1 ≤ b ^ 2)
    (h₂ : f l = g l + g (l - k) + b) (hm : 0 < M) (hM : M < 132472 / 100000) : False := by
  have e := he (l - k) (by omega)
  have e' := he (2 * k - l) (by omega)
  let t := 5 * b / 2
  have hF := four_rows hf hf₀ hk hl 1 t (-1) t
  have hG := four_rows hg hg₀ hk hl (-1) (-t) (-1) t
  rw [h₁, h₂, e, e'] at hF
  have hsq : M ^ 2 ≤ (132472 / 100000 : ℝ) ^ 2 := by gcongr
  have hUpper := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2 + t ^ 2 + t ^ 2 by positivity)
  -- After completing squares the two row bounds give
  -- 5/4 + 121*b²/5 ≤ M²*(2 + 25*b²/2). For b² ≥ 1 this forces M² ≥ 509/290.
  have hA := sq_nonneg (2 * g k + 1 + 2 * t * g (2 * k - l))
  have hB := sq_nonneg (2 * g l + g (l - k) + b + t * (2 * g k + 1))
  have hC := sq_nonneg (5 * g (l - k) + t - b)
  dsimp [t] at *
  nlinarith only [hF, hG, hA, hB, hC, hUpper, hb]

private lemma long_arithmetic {M x : ℝ} (hm : 1 < M) (hM : M < 4 / 3)
    (hx : x ≤ M - 1 / M)
    (h : x ^ 2 / (M + 1) + (x - 1) ^ 2 / (M - 1) ≤ 2 * (M - 1 / M) + x - 1) :
    M + 1 ≤ M ^ 3 := by
  let D := M - 1 / M
  have hd : M * D = M ^ 2 - 1 := by dsimp [D]; field_simp
  have h' : (M - 1) * x ^ 2 + (M + 1) * (x - 1) ^ 2 ≤ (2 * D + x - 1) * ((M + 1) * (M - 1)) := by
    calc
      _ = (x ^ 2 / (M + 1) + (x - 1) ^ 2 / (M - 1)) * ((M + 1) * (M - 1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hprod := mul_nonneg (sub_nonneg.mpr hx)
    (mul_nonneg (show 0 ≤ M + 1 by linarith) (show 0 ≤ 5 - 3 * M by linarith))
  change 0 ≤ (D - x) * _ at hprod
  -- Subtract the right side of h' from its left. On x ≤ D the resulting quadratic
  -- is minimized at D, where its value is (M + 1) * (M - (M + 1) * D).
  have hD : M ≤ (M + 1) * D := by
    apply le_of_mul_le_mul_left (a := M + 1) _ (by linarith)
    nlinarith only [h', hprod, mul_nonneg (show 0 ≤ 2 * M by linarith) (sq_nonneg (x - D)),
      congrArg (fun u : ℝ => (2 * D + 4 * x) * u) hd, congrArg (fun u : ℝ => 4 * D * u) hd]
  nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ M by linarith),
    congrArg (fun u : ℝ => (M + 1) * u) hd]

-- Apply opposite sides of the second coefficient bound to the numerator and denominator.
private lemma long_gap_one {f g : ℕ → ℝ} {M : ℝ} (hf : contract f M) (hg : contract g M)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (h₁ : f k = g k + a) (h₂ : f (2 * k) ≤ g (2 * k) + a * g k)
    (hm : 1 < M) (hM : M < 4 / 3) : M + 1 ≤ M ^ 3 := by
  have hf₂ := (second_bounds hf hm hf₀ hk).1
  have hg₂ := (second_bounds hg hm hg₀ hk).2
  have hf₁ := abs_le.mp (first_bound hf (by linarith) hf₀ hk)
  rcases ha with rfl | rfl
  · apply long_arithmetic hm hM hf₁.2
    rw [show f k - 1 = g k by linarith]
    linarith
  · apply long_arithmetic (x := -(f k)) hm hM (by linarith [hf₁.1])
    rw [neg_sq, show -f k - 1 = -g k by linarith, neg_sq]
    linarith

-- Interchanging numerator and denominator replaces the integer b by 1 - b.
private lemma long_gap {f g : ℕ → ℝ} {M : ℝ} (hf : contract f M) (hg : contract g M)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (h₁ : f k = g k + a) (b : ℤ) (h₂ : f (2 * k) = g (2 * k) + a * g k + b)
    (hm : 1 < M) (hM : M < 4 / 3) : M + 1 ≤ M ^ 3 := by
  by_cases hb : b ≤ 0
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    exact long_gap_one hf hg hf₀ hg₀ hk ha h₁ (by linarith) hm hM
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    apply long_gap_one hg hf hg₀ hf₀ hk (a := -a) (by rcases ha with rfl | rfl <;> norm_num)
      (by linarith) _ hm hM
    rcases ha with rfl | rfl <;> linarith

-- Before the second nonzero term, convolution only sees the endpoints and index k.
private lemma sparse_row {f g : ℕ → ℝ} {a : ℕ → ℤ} (h₀ : a 0 = 1) (hg : g 0 = 1)
    (h : ∀ n, f n = ∑ j ∈ Finset.range (n + 1), (a j : ℝ) * g (n - j))
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hz : ∀ j, 0 < j → j < n → j ≠ k → a j = 0) :
    f n = g n + (if k < n then (a k : ℝ) * g (n - k) else 0) + a n := by
  rw [h]
  trans ∑ j ∈ Finset.range (n + 1), ((if j = 0 then g n else 0) +
    (if j = k ∧ k < n then (a k : ℝ) * g (n - k) else 0) + (if j = n then (a n : ℝ) else 0))
  · apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by simpa using hj
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hk.ne, hn.ne, h₀]
    rcases eq_or_ne j n with rfl | hjn'
    · simp [hn.ne', hg, show ¬ (j = k ∧ k < j) by omega]
    rcases eq_or_ne j k with rfl | hjk
    · simp [hj, hjn', lt_of_le_of_ne hjn hjn']
    · simp [hj, hjk, hjn', hz j (Nat.pos_of_ne_zero hj) (lt_of_le_of_ne hjn hjn') hjk]
  · by_cases hkn : k < n <;> simp [hkn, Finset.sum_add_distrib,
      show k < n + 1 ↔ k ≤ n by omega, show k < n → k ≤ n by omega]

private lemma sequence_bound {f g : ℕ → ℝ} {a : ℕ → ℤ} {M : ℝ} (hm : 1 ≤ M)
    (hM : M < 132472 / 100000) (hf : contract f M) (hg : contract g M)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) (ha₀ : a 0 = 1) (ha : ∃ k, 0 < k ∧ a k ≠ 0)
    (h : ∀ n, f n = ∑ j ∈ Finset.range (n + 1), (a j : ℝ) * g (n - j)) : M + 1 ≤ M ^ 3 := by
  classical
  let k := Nat.find ha
  obtain ⟨hk, hak⟩ := Nat.find_spec ha
  change 0 < k at hk
  change a k ≠ 0 at hak
  have hz {j} (hj : 0 < j) (hjk : j < k) : a j = 0 := by
    by_contra h'
    exact (Nat.find_min ha hjk) ⟨hj, h'⟩
  have he (i) (hi : i < k) : f i = g i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [hf₀, hg₀]
    · simpa [not_lt.mpr hi.le, hz hi₀ hi] using sparse_row ha₀ hg₀ h hk hi₀
        (fun j hj hj' _ => hz hj (hj'.trans hi))
  have h₁ : f k = g k + a k := by
    simpa using sparse_row ha₀ hg₀ h hk hk (fun _ hj hj' _ => hz hj hj')
  have hm₀ : 0 < M := by linarith
  have hfk := abs_le.mp (first_bound hf hm₀ hf₀ hk)
  have hgk := abs_le.mp (first_bound hg hm₀ hg₀ hk)
  have hrec : 1 / 2 < 1 / M := by apply (lt_div_iff₀ hm₀).mpr; linarith
  have hal : (-2 : ℝ) < a k := by linarith [hfk.1, hgk.2]
  have hau : (a k : ℝ) < 2 := by linarith [hfk.2, hgk.1]
  have hai : a k = 1 ∨ a k = -1 := by
    have h₁ : -2 < a k := by exact_mod_cast hal
    have h₂ : a k < 2 := by exact_mod_cast hau
    omega
  have has : (a k : ℝ) = 1 ∨ (a k : ℝ) = -1 := by exact_mod_cast hai
  have hm' : 1 < M := by
    rcases hm.eq_or_lt with rfl | hlt
    · norm_num at hfk hgk
      rcases has with h'|h' <;> linarith [hfk.1, hfk.2, hgk.1, hgk.2]
    · exact hlt
  by_cases H : ∃ l, k < l ∧ l < 2 * k ∧ a l ≠ 0
  · let l := Nat.find H
    obtain ⟨hkl, hl, hbl⟩ := Nat.find_spec H
    change k < l at hkl
    change l < 2 * k at hl
    change a l ≠ 0 at hbl
    have h₂ : f l = g l + (a k : ℝ) * g (l - k) + a l := by
      exact (sparse_row ha₀ hg₀ h hk (hk.trans hkl) (by
        intro j hj hjl hjk
        rcases lt_or_gt_of_ne hjk with hj'|hj'
        · exact hz hj hj'
        · by_contra hn
          exact (Nat.find_min H hjl) ⟨hj', hjl.trans hl, hn⟩)).trans (by simp [hkl])
    have hbZ : (1 : ℤ) ≤ (a l) ^ 2 := by
      rcases lt_or_gt_of_ne hbl with hneg | hpos <;> nlinarith
    have hb : (1 : ℝ) ≤ (a l : ℝ) ^ 2 := by exact_mod_cast hbZ
    exfalso
    rcases has with h'|h'
    · apply short_gap hf hg hf₀ hg₀ hkl hl he (by linarith) hb _ hm₀ hM
      rw [h'] at h₂; linarith
    · apply short_gap hg hf hg₀ hf₀ hkl hl (fun i hi => (he i hi).symm) (by linarith)
        (b := -(a l : ℝ)) (by simpa using hb) _ hm₀ hM
      rw [h'] at h₂
      rw [he (l - k) (by omega)]
      linarith
  · apply long_gap hf hg hf₀ hg₀ hk has h₁ (a (2 * k)) _ hm' (by linarith)
    have hr := sparse_row ha₀ hg₀ h hk (show 0 < 2 * k by omega) (by
      intro j hj hj₂ hjk
      rcases lt_or_gt_of_ne hjk with hj'|hj'
      · exact hz hj hj'
      · by_contra hn
        exact H ⟨j, hj', hj₂, hn⟩)
    simpa [show k < 2 * k by omega, show 2 * k - k = k by omega] using hr

-- The two nonreal roots are conjugate and lie inside the unit circle.
private lemma smyth_measure : ∃ r : ℝ, 13 / 10 < r ∧ r < 132472 / 100000 ∧ r ^ 3 = r + 1 ∧
    intMahlerMeasure smythPolynomial = r := by
  let p := smythPolynomial.map (Int.castRingHom ℝ)
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo (f := p.eval) (a := 13 / 10) (b := 132472 / 100000)
    (by norm_num) p.continuous.continuousOn
    (show 0 ∈ Set.Ioo _ _ by dsimp [p, smythPolynomial]; constructor <;> norm_num)
  have h : r ^ 3 = r + 1 := by simpa [p, smythPolynomial, sub_eq_zero, sub_eq_iff_eq_add,
    add_comm] using he
  refine ⟨r, hr.1, hr.2, h, ?_⟩
  have hr' : 0 ≤ 3 * r ^ 2 - 4 := by nlinarith [hr.1, sq_nonneg (r - 13 / 10)]
  let z : ℂ := ⟨-r / 2, √(3 * r ^ 2 - 4) / 2⟩
  have hsq : Complex.normSq z = r ^ 2 - 1 := by
    simp only [Complex.normSq_apply, z]; nlinarith [Real.sq_sqrt hr']
  have hz : ‖z‖ ≤ 1 := by
    have hr₂ := mul_nonneg (sub_nonneg.mpr hr.2.le)
      (show 0 ≤ r + 132472 / 100000 by linarith [hr.1])
    nlinarith [Complex.sq_norm z, sq_nonneg (‖z‖-1)]
  have hs : z + star z = -(r : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]; norm_cast; dsimp [z]; ring
  have hp : z * star z = ((r ^ 2 - 1 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj, hsq]
  have hc : (r : ℂ) ^ 3 = r + 1 := by exact_mod_cast h
  have hpoly : smythPolynomial.map (Int.castRingHom ℂ) =
      (X - C (r : ℂ)) * ((X - C z) * (X - C (star z))) := by
    rw [show (X - C z) * (X - C (star z)) = X ^ 2 - C (z + star z) * X + C (z * star z) by
      rw [map_add, map_mul]; ring, hs, hp]
    simp [smythPolynomial]
    have hC := congrArg (C (R := ℂ)) hc
    simp only [map_pow, map_add, map_one] at hC
    linear_combination hC
  rw [intMahlerMeasure, mapMahlerMeasure, hpoly, mahlerMeasure_mul, mahlerMeasure_mul]
  simp [max_eq_left hz, abs_of_nonneg (show 0 ≤ r by linarith [hr.1]),
    max_eq_right (show 1 ≤ r by linarith [hr.1])]

private lemma sign_of_small_norm {a : ℤ} (ha : a ≠ 0) (h : ‖a‖ < 2) : a = 1 ∨ a = -1 := by
  rw [Int.norm_eq_abs] at h
  have ht : |a| < 2 := by exact_mod_cast h
  obtain ⟨_, _⟩ := abs_lt.mp ht
  omega

end

public section

/-- **Smyth's theorem for nonreciprocal polynomials.** Let $f \in \mathbb{Z}[X]$ be an integer
polynomial that is not reciprocal and whose constant term $f(0)$ is nonzero. Then the Mahler
measure of $f$ is at least the Mahler measure of Smyth's polynomial $X^3 - X - 1$.

Source: Smyth (1971), as quoted in the catalogue: a nonreciprocal
integer polynomial with nonzero constant term has Mahler measure at
least that of `X^3 - X - 1` (the plastic number `1.324717...`). -/
theorem smyth1971Nonreciprocal_wanted (f : Polynomial ℤ)
    (hf : ¬ IsReciprocal f) (hf0 : Polynomial.eval 0 f ≠ 0) :
    intMahlerMeasure smythPolynomial ≤ intMahlerMeasure f := by
  obtain ⟨r, hr₁, hr₂, hr, hm⟩ := smyth_measure
  rw [hm]
  by_contra! hsmall
  have hne : f ≠ 0 := by rintro rfl; simp at hf0
  have h₀ : ‖f.coeff 0‖ ≤ intMahlerMeasure f := by
    simpa [intMahlerMeasure] using
      norm_coeff_le_choose_mul_mapMahlerMeasure ic Complex.isometry_intCast 0 f
  have h₁ : ‖f.leadingCoeff‖ ≤ intMahlerMeasure f :=
    leadingCoeff_le_mapMahlerMeasure f ic Complex.isometry_intCast
  have hu := sign_of_small_norm (a := f.coeff 0)
    (by simpa only [coeff_zero_eq_eval_zero] using hf0) (by linarith)
  have hv := sign_of_small_norm (leadingCoeff_ne_zero.mpr hne) (by linarith)
  obtain ⟨u, v, a, hU, hV, hu₀, hv₀, ha₀, ha, huv⟩ := series_data f hf hu hv
  have hM := one_le_intMahlerMeasure hne
  have H := sequence_bound hM (hsmall.trans hr₂) hU hV hu₀ hv₀ ha₀ ha huv
  have hpos : 0 < r ^ 2 + r * intMahlerMeasure f + (intMahlerMeasure f) ^ 2 - 1 := by
    nlinarith [sq_nonneg (r - 1), mul_pos (show 0 < r by linarith)
      (show 0 < intMahlerMeasure f by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hsmall) hpos]

end

end MathlibExt.NumberTheory.LehmerConstant
