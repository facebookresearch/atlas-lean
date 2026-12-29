/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SumFreeFinset
public import MathlibExt.Combinatorics.GreenProblem1LargeSumFree.DualFunction
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Exponential sums of sets without large sum-free subsets

Let `a` be a nonempty finite set of positive integers and `k` a natural number such that
$3|B| < |a| + k$ for every sum-free subset `B` of `a`. This module proves two inequalities that
involve products of $1 + 1/p$ over sets of primes `p` up to $8|a|^2$.

* `integral_norm_expSum_signedSet_le`: an upper bound for the integral of the absolute value of the
  exponential sum of the integers `b` and `-b` for `b` in `a`.
* `exists_subset_primesLE_div_five_le`: let any two of the integers `b` and `-b` differ by at most
  $2^D$ for a natural number `D`, let `R` and `t` be natural numbers with $64^t R \le 2|a|$, and let
  $u > 0$ with $2u^2 \le R$. Then $t/5$ is bounded above in terms of `k`, $t/u$, the product over
  all these primes and the product over some set of at most $2tu^2D$ of them.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LargeSumFreeSubsets

open AddCircle MeasureTheory Complex Finset
open scoped ComplexConjugate

noncomputable section

local notation "𝕋" => AddCircle (2 * Real.pi)

attribute [local instance] factTwoPiPos

/-! ### Multiplication by integers on the circle -/

/-- For `p > 0`, the multiple `p • gridPoint p j` is zero. -/
private lemma nsmul_gridPoint (p j : ℕ) (hp : 0 < p) : p • gridPoint p j = 0 := by
  rw [gridPoint, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
  refine ⟨(j : ℤ), ?_⟩
  rw [zsmul_eq_mul]; push_cast; field_simp

/-- Let `p > 0`, let `f` be integrable and invariant under translation by every `gridPoint p j`, let
`F` be continuous, let `u > 0`, and let the sum of `‖F‖` over the points $x + 2\pi j/p$,
$0 \le j < p$, be at most `p * v / u` for every `x`. Then `u * ‖∫ f * F‖ ≤ v * ∫ ‖f‖`. -/
private lemma norm_integral_mul_le (F : C(𝕋, ℂ)) (f : 𝕋 → ℂ) (hf : Integrable f haarAddCircle)
    (p : ℕ) (hp : 0 < p) (hshift : ∀ x j, f (x + gridPoint p j) = f x) {u v : ℝ}
    (hu : 0 < u) (hF : ∀ x, u * ∑ j ∈ range p, ‖F (x + gridPoint p j)‖ ≤ p * v) :
    u * ‖∫ x, f x * F x ∂haarAddCircle‖ ≤ v * ∫ x, ‖f x‖ ∂haarAddCircle := by
  let g (j : ℕ) (x : 𝕋) := ‖f x‖ * ‖F (x + gridPoint p j)‖
  have hi (j : ℕ) : Integrable (g j) haarAddCircle :=
    hf.norm.mul_bdd (by fun_prop) (Filter.Eventually.of_forall (fun x => by
      rw [norm_norm]; exact F.norm_coe_le_norm _))
  have he (j : ℕ) : ‖∫ x, f x * F x ∂haarAddCircle‖ ≤ ∫ x, g j x ∂haarAddCircle := by
    rw [← integral_add_right_eq_self (fun x => f x * F x) (gridPoint p j)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, hshift, g]
  have hall (x : 𝕋) : u * (∑ j ∈ range p, g j x) ≤ (p * v) * ‖f x‖ := by
    unfold g; rw [← Finset.mul_sum, mul_left_comm, mul_comm (p * v)]
    exact mul_le_mul_of_nonneg_left (hF x) (norm_nonneg _)
  have ha := integral_mono ((integrable_finsetSum _ (fun j _ => hi j)).const_mul u)
    (hf.norm.const_mul ((p : ℝ) * v)) hall
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j), integral_const_mul] at ha
  have hb := sum_le_sum (s := range p) (fun j _ => he j)
  rw [sum_const, card_range, nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < p by positivity)
  rw [mul_left_comm, ← mul_assoc (p : ℝ) v]
  exact (mul_le_mul_of_nonneg_left hb hu.le).trans ha

/-- Multiplication by a positive integer preserves the normalized Haar measure of the circle. -/
private lemma measurePreserving_nsmul {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun x : 𝕋 => d • x) haarAddCircle haarAddCircle := by
  simpa only [natCast_zsmul] using
    Measure.measurePreserving_zsmul (haarAddCircle (T := 2 * Real.pi))
      (Int.natCast_ne_zero.mpr hd.ne')

/-- If `f` is integrable and `d > 0`, then the functions $f(dx)$ and $f(x)$ have the same integral
over the circle. -/
private lemma integral_comp_nsmul {d : ℕ} (hd : 0 < d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : 𝕋 → E} (hf : Integrable f haarAddCircle) :
    (∫ x, f (d • x) ∂haarAddCircle) = ∫ x, f x ∂haarAddCircle := by
  have h := measurePreserving_nsmul hd
  exact (integral_map h.measurable.aemeasurable (f := f)
    (by rw [h.map_eq]; exact hf.aestronglyMeasurable)).symm.trans (by rw [h.map_eq])

/-- Let `f` be integrable and `F` continuous, let the positive integer `p` divide the positive
integer `d`, let `u > 0`, and let the sum of `‖F‖` over the points $x + 2\pi j/p$, $0 \le j < p$, be
at most `p * v / u` for every `x`. Then `u` times the absolute value of $\int f(dx) F(x)$ is at most
`v * ∫ ‖f‖`. -/
private lemma norm_integral_comp_nsmul_mul_le {d : ℕ} (hd : 0 < d) {p : ℕ} (hp : 0 < p)
    (hpd : p ∣ d) {F : C(𝕋, ℂ)} {f : 𝕋 → ℂ} (hf : Integrable f haarAddCircle) {u v : ℝ} (hu : 0 < u)
    (hF : ∀ x, u * ∑ j ∈ range p, ‖F (x + gridPoint p j)‖ ≤ p * v) :
    u * ‖∫ x, f (d • x) * F x ∂haarAddCircle‖ ≤ v * ∫ x, ‖f x‖ ∂haarAddCircle := by
  have ht : ∀ (x : 𝕋) (j : ℕ), f (d • (x + gridPoint p j)) = f (d • x) := by
    intro x j
    obtain ⟨k, rfl⟩ := hpd
    rw [smul_add, mul_comm p k, mul_smul k p (gridPoint p j), nsmul_gridPoint p j hp, smul_zero,
      add_zero]
  have hh := norm_integral_mul_le F (fun x => f (d • x))
    ((measurePreserving_nsmul hd).integrable_comp_of_integrable hf) p hp ht hu hF
  have h := integral_comp_nsmul hd hf.norm
  exact hh.trans_eq (congrArg (v * ·) h)

/-! ### Sums over subsets of a set of primes -/

/-- The function $x \mapsto \sum_{S \subseteq P} c_S f(d_S x)$, where $c_S$ is the product of the
numbers $c_p$ and $d_S$ the product of the numbers $p$ for $p \in S$. -/
private def sieveSum (P : Finset ℕ) (c : ℕ → ℂ) (f : 𝕋 → ℂ) (x : 𝕋) : ℂ :=
  ∑ S ∈ P.powerset, (∏ p ∈ S, c p) * f ((∏ p ∈ S, p) • x)

/-- Let `P` be a finite set of primes, let `‖c p‖ ≤ 1 / p` for every `p` in `P`, let `f` be
integrable, let `t` be a natural number, and let `F` be continuous with `‖F‖ ≤ 1` at every point.
Let `u > 0`, and let the mean of `‖F‖` over the points $x + 2\pi j/p$, $0 \le j < p$, be at most
`t / u` for every `x` and every `p` in `P` but not in `T`. Then the integral of `sieveSum P c f * F`
has absolute value at most `(∏ p ∈ P ∩ T, (1 + 1 / p) + (∏ p ∈ P, (1 + 1 / p)) * (t / u)) * ∫ ‖f‖`.
-/
private lemma norm_integral_sieveSum_mul_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {c : ℕ → ℂ} (hc : ∀ p ∈ P, ‖c p‖ ≤ (p : ℝ)⁻¹)
    {f : 𝕋 → ℂ} (hf : Integrable f haarAddCircle) (T : Finset ℕ) {F : C(𝕋, ℂ)} (hF : ∀ x, ‖F x‖ ≤ 1)
    {u : ℝ} (hu : 0 < u) {t : ℕ}
    (ht : ∀ p ∈ P \ T, ∀ x, u * ∑ j ∈ range p, ‖F (x + gridPoint p j)‖ ≤ p * t) :
    ‖∫ x, sieveSum P c f x * F x ∂haarAddCircle‖ ≤
      ((∏ p ∈ P ∩ T, (1 + (p : ℝ)⁻¹)) + (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) * (t / u)) *
        ∫ x, ‖f x‖ ∂haarAddCircle := by
  let M := ∫ x, ‖f x‖ ∂haarAddCircle
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hpos (S : Finset ℕ) (hS : S ∈ P.powerset) : 0 < ∏ p ∈ S, p :=
    prod_pos fun p h => (hp p (mem_powerset.mp hS h)).pos
  let g (S : Finset ℕ) (x : 𝕋) := f ((∏ p ∈ S, p) • x) * F x
  have hi (S : Finset ℕ) (hS : S ∈ P.powerset) : Integrable (g S) haarAddCircle :=
    ((measurePreserving_nsmul (hpos S hS)).integrable_comp_of_integrable hf).mul_bdd
      F.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hF)
  have hall (S : Finset ℕ) (hS : S ∈ P.powerset) :
      ‖∫ x, g S x ∂haarAddCircle‖ ≤ (if S ⊆ T then M else 0) + t / u * M := by
    split
    · have hv (x : 𝕋) : (1 : ℝ) * ∑ j ∈ range 1, ‖F (x + gridPoint 1 j)‖ ≤ (↑(1 : ℕ) : ℝ) * 1 := by
        simp only [sum_range_one, one_mul, Nat.cast_one]; exact hF _
      have hh :=
        norm_integral_comp_nsmul_mul_le (hpos S hS) zero_lt_one (one_dvd _) hf zero_lt_one hv
      rw [one_mul, one_mul] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · rename_i hnot
      obtain ⟨p, hpS, hpT⟩ := not_subset.mp hnot
      have hpP := mem_powerset.mp hS hpS
      have hb := norm_integral_comp_nsmul_mul_le (hpos S hS) (hp p hpP).pos
        (dvd_prod_of_mem _ hpS) hf hu (ht p (mem_sdiff.mpr ⟨hpP, hpT⟩))
      rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm]
      exact hb
  let w (S : Finset ℕ) := ∏ p ∈ S, (p : ℝ)⁻¹
  have hsum (S : Finset ℕ) (hS : S ∈ P.powerset) :
      ‖∫ x, (∏ p ∈ S, c p) * g S x ∂haarAddCircle‖ ≤
        (if S ⊆ T then w S * M else 0) + w S * (t / u * M) := by
    rw [integral_const_mul, norm_mul, norm_prod]
    have hle : ∏ p ∈ S, ‖c p‖ ≤ w S := by
      unfold w; gcongr with p h; exact hc p (mem_powerset.mp hS h)
    refine (mul_le_mul hle (hall S hS) (norm_nonneg _) (by unfold w; positivity)).trans_eq ?_
    split <;> ring
  have ht' : P.powerset.filter (fun S => S ⊆ T) = (P ∩ T).powerset := by
    ext S; simp [subset_inter_iff]
  have he (x : 𝕋) : sieveSum P c f x * F x =
      ∑ S ∈ P.powerset, (∏ p ∈ S, c p) * g S x := by simp [sieveSum, g, Finset.sum_mul, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun S hS => (hi S hS).const_mul _)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hsum).trans_eq ?_)
  rw [sum_add_distrib, ← sum_filter, ht', ← Finset.sum_mul, ← Finset.sum_mul]
  unfold w M
  rw [prod_one_add, prod_one_add]; ring

/-- Let `s`, `P`, `D`, `u`, `R` and `t` be as in `exists_dual_small_on_grids`, let `‖c p‖ ≤ 1 / p`
for every `p` in `P`, let `f` be integrable, and suppose that
$\int \operatorname{Re}(\overline{S} F) \le E + |\int g F|$ for every continuous `F` with `‖F‖ ≤ 1`,
where `S` is the exponential sum of `s` and `g` is `sieveSum P c f`. Then some subset `T` of `P`
with at most `t * (2 * u ^ 2 * D)` elements satisfies
`t / 5 ≤ E + (∏ p ∈ T, (1 + 1 / p) + (∏ p ∈ P, (1 + 1 / p)) * (t / u)) * ∫ ‖f‖`. -/
private lemma exists_subset_div_five_le (s : Finset ℤ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (D : ℕ) (hd : ∀ i ∈ s, ∀ j ∈ s, (j - i).natAbs ≤ 2 ^ D)
    {u : ℝ} (hu : 0 < u) (R : ℕ) (hR : 2 * u ^ 2 ≤ (R : ℝ)) (t : ℕ) (hN : 64 ^ t * R ≤ s.card)
    {c : ℕ → ℂ} (hc : ∀ p ∈ P, ‖c p‖ ≤ (p : ℝ)⁻¹)
    {f : 𝕋 → ℂ} (hf : Integrable f haarAddCircle) {E : ℝ}
    (herr : ∀ F : C(𝕋, ℂ), (∀ x, ‖F x‖ ≤ 1) →
      ∫ x, (conj (expSum s x) * F x).re ∂haarAddCircle ≤
        E + ‖∫ x, sieveSum P c f x * F x ∂haarAddCircle‖) :
    ∃ T ⊆ P, (T.card : ℝ) ≤ t * (2 * u ^ 2 * D) ∧
      (t : ℝ) / 5 ≤ E + ((∏ p ∈ T, (1 + (p : ℝ)⁻¹)) + (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) * (t / u)) *
        ∫ x, ‖f x‖ ∂haarAddCircle := by
  obtain ⟨T, F, hT, ht, hF, hpair⟩ := exists_dual_small_on_grids s P hp D hd hu R hR t hN
  exact ⟨P ∩ T, inter_subset_left,
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hT,
    hpair.trans ((herr F hF).trans
      (add_le_add le_rfl (norm_integral_sieveSum_mul_le P hp hc hf T hF hu ht)))⟩

/-! ### The middle third of the circle -/

/-- The length $2\pi$ of the circle. -/
private abbrev period : ℝ := 2 * Real.pi

/-- The representative of a point of the circle in the interval $(0, 2\pi]$. -/
private def angle (x : 𝕋) : ℝ := (AddCircle.measurableEquivIoc period 0 x).val

/-- The arc of the points of the circle whose representative lies in $(2\pi/3, 4\pi/3]$. -/
private def middleThird : Set 𝕋 := angle ⁻¹' Set.Ioc (period / 3) (2 * period / 3)

/-- The indicator function of `middleThird`, with complex values. -/
private def middleThirdInd : 𝕋 → ℂ := middleThird.indicator (fun _ => 1)

/-- The function equal to $-2$ on `middleThird` and to $1$ elsewhere. -/
private def discrepancy (x : 𝕋) : ℂ := 1 + (-3 : ℂ) * middleThirdInd x

private lemma measurableSet_middleThird : MeasurableSet middleThird := by
  have h : Measurable angle :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc period 0).measurable
  exact h measurableSet_Ioc

private lemma integrable_middleThirdInd : Integrable middleThirdInd haarAddCircle :=
  (integrable_const _).indicator measurableSet_middleThird

private lemma integrable_discrepancy : Integrable discrepancy haarAddCircle :=
  (integrable_const _).add (integrable_middleThirdInd.const_mul _)

/-- A number in $(0, 2\pi]$ is the representative of its class. -/
private lemma angle_coe (y : ℝ) (hy : y ∈ Set.Ioc 0 (0 + period)) : angle (y : 𝕋) = y := by
  change (AddCircle.equivIoc period 0 (y : 𝕋)).val = _
  rw [AddCircle.equivIoc_coe_eq hy]

private lemma coe_angle (x : 𝕋) : (angle x : 𝕋) = x := by
  exact (AddCircle.equivIoc period 0).symm_apply_apply x

/-- The sum of two points of `middleThird` is not in `middleThird`. -/
private lemma add_notMem_middleThird {x y : 𝕋} (hx : x ∈ middleThird) (hy : y ∈ middleThird) :
    x + y ∉ middleThird := by
  intro hz
  change period / 3 < angle x ∧ angle x ≤ 2 * period / 3 at hx
  change period / 3 < angle y ∧ angle y ≤ 2 * period / 3 at hy
  change period / 3 < angle (x + y) ∧ angle (x + y) ≤ 2 * period / 3 at hz
  have he : ((angle x + angle y - angle (x + y) : ℝ) : 𝕋) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, coe_angle, coe_angle, coe_angle, sub_self]
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff period).mp he
  rw [zsmul_eq_mul] at hi
  have hp : 0 < period := by unfold period; positivity
  by_cases hn : i ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg (show (i : ℝ) ≤ 0 by exact_mod_cast hn) hp.le]
  · linarith [mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ i by exact_mod_cast (show 1 ≤ i by omega)) hp.le]

/-- The `n`-th Fourier coefficient of `middleThirdInd` is
$\frac{1}{2\pi} \int_{2\pi/3}^{4\pi/3} e^{-iny}\,dy$. -/
private lemma fourierCoeff_middleThirdInd (n : ℤ) :
    fourierCoeff middleThirdInd n = (1 / period : ℝ) •
      ∫ y : ℝ in period / 3..2 * period / 3, Complex.exp ((-(n : ℂ) * I) * y) := by
  have hp : 0 < period := by unfold period; positivity
  rw [fourierCoeff_eq_intervalIntegral middleThirdInd n 0,
    intervalIntegral.integral_of_le (show 0 ≤ 0 + 2 * Real.pi by positivity),
    intervalIntegral.integral_of_le (show period / 3 ≤ 2 * period / 3 by linarith)]
  let B := Set.Ioc (period / 3) (2 * period / 3)
  let f (y : ℝ) := Complex.exp ((-(n : ℂ) * I) * y)
  have hsub : B ⊆ Set.Ioc 0 (0 + period) := Set.Ioc_subset_Ioc (by linarith) (by linarith)
  have hh : (∫ y in Set.Ioc 0 (0 + period), B.indicator f y) = ∫ y in B, f y := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  change _ = (1 / period : ℝ) • ∫ y in B, f y
  rw [← hh]; congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have he : (y : 𝕋) ∈ middleThird ↔ y ∈ B := by
    simp only [middleThird, Set.mem_preimage, angle_coe y hy, B]
  change fourier (-n) (y : 𝕋) • middleThirdInd (y : 𝕋) = B.indicator f y
  by_cases hb : y ∈ B
  · rw [middleThirdInd, Set.indicator_of_mem (he.mpr hb), Set.indicator_of_mem hb, smul_eq_mul,
      mul_one, fourier_coe_apply]
    unfold f; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  · rw [middleThirdInd, Set.indicator_of_notMem (mt he.mp hb), Set.indicator_of_notMem hb,
      smul_zero]

/-! ### Fourier coefficients of the discrepancy -/

/-- The cube root of unity $\omega = e^{2\pi i/3}$. -/
private def cubeRoot : ℂ := Complex.exp (2 * Real.pi * I / 3)

/-- The constant $3(\omega - \omega^2)/(2\pi i)$, where $\omega = e^{2\pi i/3}$. -/
private def amplitude : ℂ := (3 * (cubeRoot - cubeRoot ^ 2)) / ((period : ℂ) * I)

/-- The function of `n` with the values $1$, $-1$ and $0$ for `n` congruent to $1$, $2$ and $0$
modulo $3$. -/
private def signModThree (n : ℤ) : ℂ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The number `signModThree n / n`; it is zero for `n = 0`. -/
private def signDiv (n : ℤ) : ℂ := signModThree n / (n : ℂ)

/-- The function `signModThree` is multiplicative on all pairs of integers. -/
private lemma signModThree_mul (m n : ℤ) :
    signModThree (m * n) = signModThree m * signModThree n := by
  unfold signModThree; rw [Int.mul_emod]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h <;> rcases hn with g | g | g <;> norm_num [h, g]

/-- The function `signDiv` is multiplicative on all pairs of integers. -/
private lemma signDiv_mul (m n : ℤ) : signDiv (m * n) = signDiv m * signDiv n := by
  rw [signDiv, signDiv, signDiv, signModThree_mul, Int.cast_mul, div_mul_div_comm]

/-- The absolute value of `signDiv n` is at most the inverse of `|n|`, where the inverse of zero is
zero. -/
private lemma norm_signDiv_le (n : ℤ) : ‖signDiv n‖ ≤ (n.natAbs : ℝ)⁻¹ := by
  rw [signDiv, norm_div, Complex.norm_intCast, ← one_div, ← Int.cast_natCast, Int.natCast_natAbs,
    Int.cast_abs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold signModThree; split_ifs <;> simp

/-- The number $\omega = e^{2\pi i/3}$ is a primitive cube root of unity. -/
private lemma isPrimitiveRoot_cubeRoot : IsPrimitiveRoot cubeRoot 3 := by
  simpa [cubeRoot] using Complex.isPrimitiveRoot_exp 3 (by decide)

/-- The number $\omega = e^{2\pi i/3}$ satisfies $(\omega - \omega^2)^2 = -3$. -/
private lemma cubeRoot_sub_sq_sq : (cubeRoot - cubeRoot ^ 2) ^ 2 = -3 := by
  have h := isPrimitiveRoot_cubeRoot.geom_sum_eq_zero (by decide)
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add] at h
  linear_combination (cubeRoot ^ 2 - 3 * cubeRoot + 3) * h

private lemma amplitude_ne_zero : amplitude ≠ 0 := by
  have h : cubeRoot - cubeRoot ^ 2 ≠ 0 := by
    intro h
    have := cubeRoot_sub_sq_sq
    rw [h] at this
    norm_num at this
  unfold amplitude period
  exact div_ne_zero (mul_ne_zero (by norm_num) h)
    (mul_ne_zero (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)) I_ne_zero)

/-- The inverse of `amplitude` has absolute value at most two. -/
private lemma norm_amplitude_inv_le : ‖amplitude⁻¹‖ ≤ 2 := by
  have h : ‖cubeRoot - cubeRoot ^ 2‖ ^ 2 = 3 := by rw [← norm_pow, cubeRoot_sub_sq_sq]; norm_num
  have hr : 3 / 2 ≤ ‖cubeRoot - cubeRoot ^ 2‖ := by
    nlinarith [norm_nonneg (cubeRoot - cubeRoot ^ 2)]
  have hp : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [amplitude, inv_div, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, hp, h3]
  rw [div_le_iff₀ (by linarith)]
  linarith [Real.pi_le_four]

/-- If `i` and `j` are congruent modulo three, then $\omega^i = \omega^j$ for
$\omega = e^{2\pi i/3}$. -/
private lemma cubeRoot_zpow_congr (i j : ℤ) (h : 3 ∣ i - j) : cubeRoot ^ i = cubeRoot ^ j := by
  have h1 := (isPrimitiveRoot_cubeRoot.zpow_eq_one_iff_dvd (i - j)).mpr (by exact_mod_cast h)
  rw [zpow_sub₀ (isPrimitiveRoot_cubeRoot.ne_zero (by decide)), div_eq_one_iff_eq
    (zpow_ne_zero _ (isPrimitiveRoot_cubeRoot.ne_zero (by decide)))] at h1
  exact h1

/-- For $\omega = e^{2\pi i/3}$, the number $\omega^{-2n} - \omega^{-n}$ is $\omega - \omega^2$
times `signModThree n`. -/
private lemma cubeRoot_zpow_sub (n : ℤ) :
    cubeRoot ^ (-2 * n) - cubeRoot ^ (-n) = (cubeRoot - cubeRoot ^ 2) * signModThree n := by
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h
  · rw [cubeRoot_zpow_congr _ 0 (by omega), cubeRoot_zpow_congr (-n) 0 (by omega)]
    norm_num [signModThree, h]
  · rw [cubeRoot_zpow_congr _ 1 (by omega), cubeRoot_zpow_congr (-n) 2 (by omega)]
    norm_num [signModThree, h]
  · rw [cubeRoot_zpow_congr _ 2 (by omega), cubeRoot_zpow_congr (-n) 1 (by omega)]
    norm_num [signModThree, h]

/-- The `n`-th Fourier coefficient of `discrepancy` is `amplitude * signDiv n`. -/
private lemma fourierCoeff_discrepancy (n : ℤ) :
    fourierCoeff discrepancy n = amplitude * signDiv n := by
  change fourierCoeff ((fun _ : 𝕋 => (1 : ℂ)) + (-3 : ℂ) • middleThirdInd) n = _
  have hi : Integrable ((-3 : ℂ) • middleThirdInd) haarAddCircle :=
    integrable_middleThirdInd.const_mul _
  rw [fourierCoeff.add (integrable_const _) hi, Pi.add_apply, fourierCoeff_const,
    fourierCoeff.const_smul, fourierCoeff_middleThirdInd, Pi.single_apply]
  by_cases hn : n = 0
  · subst n
    simp only [signDiv, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, period, div_zero, mul_zero, smul_eq_mul]
    push_cast
    field_simp [Real.pi_ne_zero]; ring
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [ite_eq_right hn, zero_add,
    integral_exp_mul_complex (mul_ne_zero (neg_ne_zero.mpr h0) I_ne_zero), smul_eq_mul,
    Complex.real_smul]
  have h1 : Complex.exp (-↑n * I * ↑(2 * period / 3)) = cubeRoot ^ (-2 * n) := by
    rw [cubeRoot, ← Complex.exp_int_mul]; congr 1; unfold period; push_cast; ring
  have h2 : Complex.exp (-↑n * I * ↑(period / 3)) = cubeRoot ^ (-n) := by
    rw [cubeRoot, ← Complex.exp_int_mul]; congr 1; unfold period; push_cast; ring
  rw [h1, h2, cubeRoot_zpow_sub, amplitude, signDiv]
  push_cast; ring

/-- If `f` is integrable and `p > 0`, then the `n`-th Fourier coefficient of $f(px)$ is the
`n / p`-th coefficient of `f` if `p` divides `n`, and zero otherwise. -/
private lemma fourierCoeff_comp_nsmul {f : 𝕋 → ℂ} (hf : Integrable f haarAddCircle) (n : ℤ)
    {p : ℕ} (hp : 0 < p) :
    fourierCoeff (fun x : 𝕋 => f (p • x)) n =
      if (p : ℤ) ∣ n then fourierCoeff f (n / (p : ℤ)) else 0 := by
  split
  · rename_i h
    obtain ⟨k, rfl⟩ := h
    rw [Int.mul_ediv_cancel_left _ (by positivity)]
    refine Eq.trans ?_ (integral_comp_nsmul hp (hf.fourier_smul (-k)))
    unfold fourierCoeff; congr 1; funext x
    rw [fourier_apply, fourier_apply, ← mul_neg, mul_comm (p : ℤ) (-k), mul_smul, natCast_zsmul]
  · rename_i h
    let g (x : 𝕋) := fourier (-n) x * f (p • x)
    have hg : Integrable g haarAddCircle :=
      ((measurePreserving_nsmul hp).integrable_comp_of_integrable hf).fourier_smul (-n)
    have he (x : 𝕋) : ∑ j ∈ range p, g (x + gridPoint p j) = 0 := by
      simp only [g, smul_add, nsmul_gridPoint p _ hp, add_zero, ← Finset.sum_mul,
        sum_fourier_add_gridPoint x (-n) hp (by simpa using h : ¬(p : ℤ) ∣ -n), zero_mul]
    have hh : (∑ j ∈ range p, ∫ x, g (x + gridPoint p j) ∂haarAddCircle) = 0 := by
      rw [← integral_finsetSum (range p) (f := fun j x => g (x + gridPoint p j)) (fun j _ =>
        (measurePreserving_add_right haarAddCircle
          (gridPoint p j)).integrable_comp_of_integrable hg)]
      simp [he]
    simp_rw [integral_add_right_eq_self g] at hh
    rw [sum_const, card_range, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hp.ne')

/-! ### The sieved discrepancy -/

/-- The number `-signDiv p`. -/
private def sieveWeight (p : ℕ) : ℂ := -signDiv p

/-- The absolute value of `sieveWeight p` is at most the inverse of `p`, where the inverse of zero
is zero. -/
private lemma norm_sieveWeight_le (p : ℕ) : ‖sieveWeight p‖ ≤ (p : ℝ)⁻¹ := by
  simpa [sieveWeight] using norm_signDiv_le (p : ℤ)

/-- If `p` is not in `P`, then the value of `sieveSum (insert p P) c f` at `x` is
$g(x) + c_p g(px)$, where `g` is `sieveSum P c f`. -/
private lemma sieveSum_insert (f : 𝕋 → ℂ) (P : Finset ℕ) (c : ℕ → ℂ) (p : ℕ) (hp : p ∉ P) :
    sieveSum (insert p P) c f = sieveSum P c f + c p • (fun x => sieveSum P c f (p • x)) := by
  ext x
  simp only [sieveSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_powerset_insert hp,
    Finset.mul_sum]
  congr 1
  apply sum_congr rfl; intro S hS
  have hn : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  rw [prod_insert hn, prod_insert hn, mul_comm p, mul_smul, mul_assoc]

/-- If `f` is integrable and `P` is a finite set of primes, then `sieveSum P c f` is integrable. -/
private lemma integrable_sieveSum {f : 𝕋 → ℂ} (hf : Integrable f haarAddCircle) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (c : ℕ → ℂ) : Integrable (sieveSum P c f) haarAddCircle := by
  apply integrable_finsetSum
  intro S hS
  have hs : 0 < ∏ p ∈ S, p := prod_pos fun p h => (hp p (mem_powerset.mp hS h)).pos
  exact ((measurePreserving_nsmul hs).integrable_comp_of_integrable hf).const_mul _

/-- For a finite set `P` of primes, the `n`-th Fourier coefficient of
`sieveSum P sieveWeight discrepancy` is `amplitude * signDiv n` if no member of `P` divides `n`, and
zero otherwise. -/
private lemma fourierCoeff_sieveSum (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℤ) :
    fourierCoeff (sieveSum P sieveWeight discrepancy) n =
      if ∀ p ∈ P, ¬(p : ℤ) ∣ n then amplitude * signDiv n else 0 := by
  induction P using Finset.induction_on generalizing n with
  | empty =>
    have he : sieveSum ∅ sieveWeight discrepancy = discrepancy := by ext x; simp [sieveSum]
    simp [he, fourierCoeff_discrepancy]
  | @insert p P hn ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hP : ∀ q ∈ P, q.Prime := fun q h => hp _ (mem_insert_of_mem h)
    have hi := integrable_sieveSum integrable_discrepancy P hP sieveWeight
    have hd : Integrable
        (sieveWeight p • (fun x : 𝕋 => sieveSum P sieveWeight discrepancy (p • x))) haarAddCircle :=
      ((measurePreserving_nsmul hp'.pos).integrable_comp_of_integrable hi).const_mul _
    rw [sieveSum_insert _ _ _ _ hn, fourierCoeff.add hi hd, Pi.add_apply,
      fourierCoeff.const_smul, fourierCoeff_comp_nsmul hi _ hp'.pos, smul_eq_mul, ih hP]
    simp only [forall_mem_insert]
    by_cases hdiv : (p : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have hiff : (∀ q ∈ P, ¬ (q : ℤ) ∣ (p : ℤ) * m) ↔ (∀ q ∈ P, ¬ (q : ℤ) ∣ m) := by
        constructor
        · exact fun h q hq e => h q hq (dvd_mul_of_dvd_right e _)
        · intro h q hq e
          have hq' : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hP _ hq)
          rcases hq'.dvd_or_dvd e with h1 | h2
          · have he : q ∣ p := by exact_mod_cast h1
            exact hn (((Nat.prime_dvd_prime_iff_eq (hP _ hq) hp').mp he) ▸ hq)
          · exact h q hq h2
      simp only [hiff, dvd_mul_right, not_true_eq_false, false_and, ite_false, ite_true,
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hp'.ne_zero : (p : ℤ) ≠ 0), ih hP,
        signDiv_mul, sieveWeight]
      split <;> ring
    · simp [hdiv]

/-- The integral of `discrepancy` is zero. -/
private lemma integral_discrepancy : (∫ x, discrepancy x ∂haarAddCircle) = 0 := by
  simpa [fourierCoeff, signDiv] using fourierCoeff_discrepancy 0

/-! ### The residual function -/

/-- The function `amplitude⁻¹ * sieveSum P sieveWeight discrepancy` minus $e^{ix} + e^{-ix}$. -/
private def residual (P : Finset ℕ) : 𝕋 → ℂ := fun x =>
  amplitude⁻¹ * sieveSum P sieveWeight discrepancy x - (fourier 1 x + fourier (-1) x)

/-- For a finite set `P` of primes, the function `residual P` is integrable. -/
private lemma integrable_residual (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Integrable (residual P) haarAddCircle :=
  ((integrable_sieveSum integrable_discrepancy P hp sieveWeight).const_mul amplitude⁻¹).sub
    (integrable_of_cont (by fun_prop))

/-- For a finite set `P` of primes, the `n`-th Fourier coefficient of `residual P` is `a - b`, where
`a` is `signDiv n` if no member of `P` divides `n` and zero otherwise, and `b` is one if `n` is `1`
or `-1` and zero otherwise. -/
private lemma fourierCoeff_residual (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℤ) :
    fourierCoeff (residual P) n =
      (if ∀ p ∈ P, ¬ (p : ℤ) ∣ n then signDiv n else 0) -
      ((if n = 1 then 1 else 0) + (if n = -1 then 1 else 0)) := by
  let g := sieveSum P sieveWeight discrepancy
  have hg : Integrable g haarAddCircle :=
    integrable_sieveSum integrable_discrepancy P hp sieveWeight
  have h : residual P = amplitude⁻¹ • g + (-1 : ℂ) • (⇑(fourier 1) + ⇑(fourier (-1))) := by
    funext x; simp [residual, g, sub_eq_add_neg, add_comm]
  have h1 := integrable_of_cont (fourier 1).continuous
  have h2 := integrable_of_cont (fourier (-1)).continuous
  have h3 : Integrable ((-1 : ℂ) • (⇑(fourier 1) + ⇑(fourier (-1)))) haarAddCircle :=
    (h1.add h2).const_mul _
  have h4 : Integrable (amplitude⁻¹ • g) haarAddCircle := hg.const_mul _
  rw [h, fourierCoeff.add h4 h3, Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul,
    fourierCoeff.add h1 h2, Pi.add_apply, smul_eq_mul, smul_eq_mul]
  rw [show fourierCoeff g n = _ from fourierCoeff_sieveSum P hp n, fourierCoeff_fourier,
    fourierCoeff_fourier, Pi.single_apply, Pi.single_apply, neg_one_mul, sub_eq_add_neg]
  split <;> simp [amplitude_ne_zero]

/-- If the finite set `P` of primes contains every prime up to `L`, then the `n`-th Fourier
coefficient of `residual P` is zero for `|n| ≤ L`, and has absolute value at most `1 / |n|` for
`|n| > L`. -/
private lemma norm_fourierCoeff_residual_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (L : ℕ)
    (hL : ∀ p ≤ L, p.Prime → p ∈ P) (n : ℤ) :
    ‖fourierCoeff (residual P) n‖ ≤ if n.natAbs ≤ L then 0 else (n.natAbs : ℝ)⁻¹ := by
  rw [fourierCoeff_residual P hp]
  have hone : ∀ p ∈ P, ¬ (p : ℤ) ∣ 1 := fun p h hh =>
    (hp p h).not_dvd_one (by exact_mod_cast hh)
  by_cases h : n = 1
  · subst n; norm_num [signDiv, signModThree]; split_ifs <;> norm_num
  by_cases h' : n = -1
  · subst n; norm_num [signDiv, signModThree]; split_ifs <;> norm_num
  simp only [ite_eq_right h, ite_eq_right h', add_zero, sub_zero]
  by_cases ht : n.natAbs ≤ L
  · rw [ite_eq_left ht]
    have hne : n.natAbs ≠ 1 := by omega
    by_cases hz : n = 0
    · subst n; simp [signDiv]
    let p := n.natAbs.minFac
    have hd : p ∣ n.natAbs := Nat.minFac_dvd _
    have hmem := hL p ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd).trans ht) (Nat.minFac_prime hne)
    have hh : (p : ℤ) ∣ n := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    rw [ite_eq_right (fun h => h p hmem hh), norm_zero]
  · rw [ite_eq_right ht]; split
    · exact norm_signDiv_le n
    · rw [norm_zero]; positivity

/-- For a finite set `P` of primes, the function `residual P` is square integrable. -/
private lemma memLp_residual (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    MemLp (residual P) 2 haarAddCircle := by
  have hw (x : 𝕋) : ‖discrepancy x‖ ≤ 4 := by
    unfold discrepancy middleThirdInd; by_cases hx : x ∈ middleThird
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]; norm_num
  have hs : MemLp (sieveSum P sieveWeight discrepancy) 2 haarAddCircle := by
    refine MemLp.of_bound
      (integrable_sieveSum integrable_discrepancy P hp sieveWeight).aestronglyMeasurable
      (∑ S ∈ P.powerset, ‖∏ p ∈ S, sieveWeight p‖ * 4) (Filter.Eventually.of_forall fun x => ?_)
    unfold sieveSum
    refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)
  have hc : MemLp (fun x => fourier 1 x + fourier (-1) x) 2 haarAddCircle :=
    (show Continuous (fun x : 𝕋 => fourier 1 x + fourier (-1) x) by
      fun_prop).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (hs.const_mul amplitude⁻¹).sub hc

/-- If `L > 0` and the finite set `P` of primes contains every prime up to `L`, then
`∫ ‖residual P‖ ^ 2 ≤ 8 / L`. -/
private lemma integral_sq_norm_residual_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (L : ℕ)
    (hpos : 0 < L) (hL : ∀ p ≤ L, p.Prime → p ∈ P) :
    (∫ x, ‖residual P x‖ ^ 2 ∂haarAddCircle) ≤ 8 / (L : ℝ) := by
  let f := residual P
  have hmem := memLp_residual P hp
  have hsum : HasSum (fun i : ℤ => ‖fourierCoeff f i‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) := by
    convert hasSum_sq_fourierCoeff (hmem.toLp f) using 1
    · funext i; unfold fourierCoeff
      congr 2; apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with x hx using by rw [hx]
    · apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with x hx using by rw [hx]
  let w (n : ℕ) := ((L : ℝ) + n)⁻¹
  have hbound (n : ℕ) (i : ℤ) (hi : n ≤ i.natAbs) :
      ‖fourierCoeff f i‖ ^ 2 ≤ 4 * (w n - w (n + 1)) := by
    let a : ℝ := L + (n : ℝ)
    have ha : 0 < a := by unfold a; positivity
    have he : w n - w (n + 1) = 1 / (a * (a + 1)) := by
      change a⁻¹ - ((L : ℝ) + ((n + 1 : ℕ) : ℝ))⁻¹ = _
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      change a⁻¹ - (a + 1)⁻¹ = _
      field_simp; ring
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_residual_le P hp L hL i) 2).trans ?_
    split
    · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
    · rename_i h
      have hu : 0 < (i.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < i.natAbs)
      have hv : a + 1 ≤ 2 * i.natAbs := by
        unfold a; exact_mod_cast (by omega : L + n + 1 ≤ 2 * i.natAbs)
      field_simp; nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ a + 1) hv]
  apply le_of_tendsto hsum.nat_add_neg_add_one.tendsto_sum_nat
  filter_upwards with N
  calc
    _ ≤ ∑ n ∈ range N, 8 * (w n - w (n + 1)) := by
      apply sum_le_sum; intro n _
      linarith only [hbound n n (by omega), hbound n (-(n + 1 : ℤ)) (by omega)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_range_sub', div_eq_mul_inv]
      have h : 0 ≤ w N := by unfold w; positivity
      rw [show w 0 = (L : ℝ)⁻¹ by simp [w]]; linarith

/-- If `n > 0`, `8 * n ^ 2 ≤ L` and the finite set `P` of primes contains every prime up to `L`,
then `n * ∫ ‖residual P‖ ≤ 1`. -/
private lemma nat_mul_integral_norm_residual_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (L : ℕ)
    (hL : ∀ p ≤ L, p.Prime → p ∈ P) (n : ℕ) (hn : 0 < n) (hl : 8 * n ^ 2 ≤ L) :
    (n : ℝ) * (∫ x, ‖residual P x‖ ∂haarAddCircle) ≤ 1 := by
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hh := integral_sq_norm_residual_le P hp L hpos hL
  have hi := integrable_residual P hp
  have hh' := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp (memLp_residual P hp)
  have hle (x : 𝕋) : 2 * (n : ℝ) * ‖residual P x‖ ≤
      n ^ 2 * ‖residual P x‖ ^ 2 + 1 := by nlinarith [sq_nonneg ((n : ℝ) * ‖residual P x‖ - 1)]
  have h := integral_mono (hi.norm.const_mul _) ((hh'.const_mul _).add (integrable_const _)) hle
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (hh'.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have hb : (n : ℝ) ^ 2 * (8 / L) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, mul_comm]
    exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (n : ℝ))]

/-! ### Sums over a set of positive integers -/

/-- The set of the integers $b$ and $-b$ for $b \in a$, where $a$ is a finite set of natural
numbers. -/
def signedSet (a : Finset ℕ) : Finset ℤ := (a.image Nat.cast) ∪ (a.image fun b : ℕ => -(b : ℤ))

/-- The function $x \mapsto \sum_{b \in a} f(bx)$, where `f` is `discrepancy`. -/
private def discrepancySum (a : Finset ℕ) (x : 𝕋) := ∑ b ∈ a, discrepancy (b • x)

/-- The function `discrepancySum a` divided by `amplitude`. -/
private def normalizedSum (a : Finset ℕ) (x : 𝕋) := amplitude⁻¹ * discrepancySum a x

private lemma integrable_comp_nsmul {f : 𝕋 → ℂ} (hf : Integrable f haarAddCircle) {b : ℕ}
    (hb : 0 < b) : Integrable (fun x : 𝕋 => f (b • x)) haarAddCircle := by
  simpa only [Function.comp_def] using (measurePreserving_nsmul hb).integrable_comp_of_integrable hf

private lemma integrable_discrepancySum (a : Finset ℕ) (ha : ∀ b ∈ a, 0 < b) :
    Integrable (discrepancySum a) haarAddCircle :=
  integrable_finsetSum a (f := fun b (x : 𝕋) => discrepancy (b • x))
    fun b h => integrable_comp_nsmul integrable_discrepancy (ha b h)

private lemma integrable_normalizedSum (a : Finset ℕ) (ha : ∀ b ∈ a, 0 < b) :
    Integrable (normalizedSum a) haarAddCircle :=
  (integrable_discrepancySum a ha).const_mul _

/-- If the elements of `a` are positive, then the integral of `discrepancySum a` is zero. -/
private lemma integral_discrepancySum (a : Finset ℕ) (ha : ∀ b ∈ a, 0 < b) :
    (∫ x, discrepancySum a x ∂haarAddCircle) = 0 := by
  have hi (b : ℕ) (h : b ∈ a) : Integrable (fun x : 𝕋 => discrepancy (b • x)) haarAddCircle :=
    integrable_comp_nsmul integrable_discrepancy (ha b h)
  unfold discrepancySum; rw [integral_finsetSum _ hi]
  exact sum_eq_zero fun b h =>
    (integral_comp_nsmul (ha b h) integrable_discrepancy).trans integral_discrepancy

private lemma neg_cast_injective : Function.Injective fun b : ℕ => -(b : ℤ) :=
  fun a b h => by simpa using h

private lemma disjoint_image_neg {a : Finset ℕ} (ha : ∀ b ∈ a, 0 < b) :
    Disjoint (a.image (Nat.cast : ℕ → ℤ)) (a.image fun b : ℕ => -(b : ℤ)) := by
  rw [Finset.disjoint_left]; intro z hz hw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  obtain ⟨j, hj, he⟩ := mem_image.mp hw
  have := ha i hi; omega

/-- If $a$ is a finite set of positive integers, then the set of the integers $b$ and $-b$ for
$b \in a$ has $2|a|$ elements. -/
theorem card_signedSet {a : Finset ℕ} (ha : ∀ b ∈ a, 0 < b) :
    (signedSet a).card = 2 * a.card := by
  rw [signedSet, card_union_of_disjoint (disjoint_image_neg ha),
    card_image_of_injective _ Nat.cast_injective, card_image_of_injective _ neg_cast_injective]
  omega

/-- If the elements of `a` are positive, then the complex conjugate of `expSum (signedSet a) x` is
$\sum_{b \in a} (e^{ibx} + e^{-ibx})$. -/
private lemma conj_expSum_signedSet {a : Finset ℕ} (ha : ∀ b ∈ a, 0 < b) (x : 𝕋) :
    conj (expSum (signedSet a) x) = ∑ b ∈ a, (fourier 1 (b • x) + fourier (-1) (b • x)) := by
  rw [expSum, signedSet, sum_union (disjoint_image_neg ha), sum_image Nat.cast_injective.injOn,
    sum_image neg_cast_injective.injOn, ← sum_add_distrib, ContinuousMap.sum_apply, map_sum]
  apply sum_congr rfl; intro b _
  have he : fourier (b : ℤ) x = fourier 1 (b • x) := by simp
  have he' : fourier (-(b : ℤ)) x = conj (fourier (b : ℤ) x) := fourier_neg
  have he'' : fourier (-1) (b • x) = conj (fourier 1 (b • x)) := fourier_neg
  change conj (fourier (b : ℤ) x + fourier (-(b : ℤ)) x) = _
  rw [he', he, he'', map_add, starRingEnd_self_apply, add_comm]

/-- The value of `sieveSum P sieveWeight (normalizedSum a)` at `x` is $\sum_{b \in a} g(bx)$, where
`g` is `amplitude⁻¹ * sieveSum P sieveWeight discrepancy`. -/
private lemma sieveSum_normalizedSum (a : Finset ℕ) (P : Finset ℕ) (x : 𝕋) :
    sieveSum P sieveWeight (normalizedSum a) x =
      ∑ b ∈ a, amplitude⁻¹ * sieveSum P sieveWeight discrepancy (b • x) := by
  simp only [sieveSum, normalizedSum, discrepancySum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro S _
  rw [smul_comm b (∏ p ∈ S, p) x, mul_left_comm]

/-- Let `a` be a nonempty finite set of positive integers, let the finite set `P` of primes contain
every prime up to `8 * |a| ^ 2`, and let `F` be continuous with `‖F‖ ≤ 1` at every point. Then
$\int \operatorname{Re}(\overline{S} F) \le 1 + |\int g F|$, where `S` is the exponential sum of
`signedSet a` and `g` is `sieveSum P sieveWeight (normalizedSum a)`. -/
private lemma integral_conj_expSum_mul_le (a : Finset ℕ) (ha : ∀ b ∈ a, 0 < b) (hn : 0 < a.card)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hL : ∀ p ≤ 8 * a.card ^ 2, p.Prime → p ∈ P)
    (F : C(𝕋, ℂ)) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ∫ x, (conj (expSum (signedSet a) x) * F x).re ∂haarAddCircle ≤
      1 + ‖∫ x, sieveSum P sieveWeight (normalizedSum a) x * F x ∂haarAddCircle‖ := by
  let g := sieveSum P sieveWeight (normalizedSum a)
  let H := expSum (signedSet a)
  let r (b : ℕ) (x : 𝕋) := residual P (b • x)
  have hr (b : ℕ) (h : b ∈ a) : Integrable (r b) haarAddCircle :=
    integrable_comp_nsmul (integrable_residual P hp) (ha b h)
  have herr (x : 𝕋) : g x - star (H x) = ∑ b ∈ a, r b x := by
    rw [show g x = _ from sieveSum_normalizedSum a P x,
      show star (H x) = _ from conj_expSum_signedSet ha x, ← sum_sub_distrib]
    rfl
  have hg : Integrable (fun x => g x * F x) haarAddCircle :=
    (integrable_sieveSum (integrable_normalizedSum a ha) P hp sieveWeight).mul_bdd
      F.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hF)
  have hH : Integrable (fun x => conj (H x) * F x) haarAddCircle := integrable_of_cont (by fun_prop)
  have hb : ‖(∫ x, g x * F x ∂haarAddCircle) - (∫ x, conj (H x) * F x ∂haarAddCircle)‖ ≤ 1 := by
    rw [← integral_sub hg hH]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hhi : Integrable (fun x => ∑ b ∈ a, ‖r b x‖) haarAddCircle :=
      integrable_finsetSum a (f := fun b x => ‖r b x‖) (fun b h => (hr b h).norm)
    refine (integral_mono (hg.sub hH).norm hhi (fun x => ?_)).trans ?_
    · change ‖g x * F x - star (H x) * F x‖ ≤ ∑ b ∈ a, ‖r b x‖
      rw [← sub_mul, herr, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hF x)).trans (norm_sum_le _ _)
    · rw [integral_finsetSum a (f := fun b x => ‖r b x‖) (fun b h => (hr b h).norm)]
      have he (b : ℕ) (h : b ∈ a) :
          (∫ x, ‖r b x‖ ∂haarAddCircle) = ∫ x, ‖residual P x‖ ∂haarAddCircle :=
        integral_comp_nsmul (ha b h) (integrable_residual P hp).norm
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
      exact nat_mul_integral_norm_residual_le P hp _ hL _ hn le_rfl
  have he := integral_re (𝕜 := ℂ) hH
  simp only [RCLike.re_to_complex] at he
  refine le_trans (le_of_eq he) ((Complex.re_le_norm _).trans ?_)
  rw [norm_sub_rev] at hb
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hb le_rfl)

/-- If `P` is a finite set of primes and `f` is integrable, then
`∫ ‖sieveSum P sieveWeight f‖ ≤ (∏ p ∈ P, (1 + 1 / p)) * ∫ ‖f‖`. -/
private lemma integral_norm_sieveSum_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (f : 𝕋 → ℂ)
    (hf : Integrable f haarAddCircle) :
    (∫ x, ‖sieveSum P sieveWeight f x‖ ∂haarAddCircle) ≤
      (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) * ∫ x, ‖f x‖ ∂haarAddCircle := by
  have hpos (S : Finset ℕ) (hs : S ∈ P.powerset) : 0 < ∏ p ∈ S, p :=
    prod_pos fun p h => (hp p (mem_powerset.mp hs h)).pos
  let h (S : Finset ℕ) (x : 𝕋) := ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ * ‖f ((∏ p ∈ S, p) • x)‖
  have hi (S : Finset ℕ) (hs : S ∈ P.powerset) : Integrable (h S) haarAddCircle :=
    (integrable_comp_nsmul hf (hpos S hs)).norm.const_mul _
  have hle (x : 𝕋) : ‖sieveSum P sieveWeight f x‖ ≤ ∑ S ∈ P.powerset, h S x := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun S hs => ?_)
    rw [norm_mul, norm_prod]
    dsimp only [h]; rw [Nat.cast_prod, ← prod_inv_distrib]
    gcongr with p _; exact norm_sieveWeight_le p
  refine (integral_mono (integrable_sieveSum hf P hp sieveWeight).norm
    (integrable_finsetSum _ hi) hle).trans_eq ?_
  rw [integral_finsetSum _ hi, prod_one_add, Finset.sum_mul]
  apply sum_congr rfl; intro S hs
  unfold h
  rw [integral_const_mul, integral_comp_nsmul (hpos S hs) hf.norm, Nat.cast_prod, prod_inv_distrib]

/-- Let `a` be a nonempty finite set of positive integers, and let the finite set `P` of primes
contain every prime up to `8 * |a| ^ 2`. Then
`∫ ‖S‖ ≤ 1 + (∏ p ∈ P, (1 + 1 / p)) * ∫ ‖normalizedSum a‖`, where `S` is the exponential sum of
`signedSet a`. -/
private lemma integral_norm_expSum_le (a : Finset ℕ) (ha : ∀ b ∈ a, 0 < b) (hn : 0 < a.card)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hL : ∀ p ≤ 8 * a.card ^ 2, p.Prime → p ∈ P) :
    (∫ x, ‖expSum (signedSet a) x‖ ∂haarAddCircle) ≤
      1 + (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) * ∫ x, ‖normalizedSum a x‖ ∂haarAddCircle := by
  let r (b : ℕ) (x : 𝕋) := ‖residual P (b • x)‖
  have hi (b : ℕ) (h : b ∈ a) : Integrable (r b) haarAddCircle :=
    (integrable_comp_nsmul (integrable_residual P hp) (ha b h)).norm
  let g := sieveSum P sieveWeight (normalizedSum a)
  have hg : Integrable g haarAddCircle :=
    integrable_sieveSum (integrable_normalizedSum a ha) P hp sieveWeight
  have hle (x : 𝕋) : ‖expSum (signedSet a) x‖ ≤ (∑ b ∈ a, r b x) + ‖g x‖ := by
    rw [← norm_star]
    refine (norm_le_norm_sub_add _ (g x)).trans (add_le_add ?_ le_rfl)
    rw [norm_sub_rev, show star (expSum (signedSet a) x) = _ from conj_expSum_signedSet ha x,
      show g x = _ from sieveSum_normalizedSum a P x, ← sum_sub_distrib]
    exact norm_sum_le _ _
  have hm := integral_mono (integrable_of_cont (by fun_prop))
    ((integrable_finsetSum a hi).add hg.norm) hle
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_finsetSum a hi) hg.norm, integral_finsetSum a hi] at hm
  refine hm.trans (add_le_add ?_ (integral_norm_sieveSum_le P hp _ (integrable_normalizedSum a ha)))
  have he (b : ℕ) (h : b ∈ a) : (∫ x, r b x ∂haarAddCircle) = ∫ x, ‖residual P x‖ ∂haarAddCircle :=
    integral_comp_nsmul (ha b h) (integrable_residual P hp).norm
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  exact nat_mul_integral_norm_residual_le P hp _ hL _ hn le_rfl

/-! ### Sets without large sum-free subsets -/

/-- If `a` is a finite set of positive integers and `3 * |B| < |a| + k` for every sum-free subset
`B` of `a`, then `∫ ‖normalizedSum a‖ ≤ 4 * k`. -/
private lemma integral_norm_normalizedSum_le {a : Finset ℕ} (ha : ∀ b ∈ a, 0 < b) {k : ℕ}
    (hk : ∀ B ⊆ a, MetaMathlibExt.IsSumFree B → 3 * B.card < a.card + k) :
    (∫ x, ‖normalizedSum a x‖ ∂haarAddCircle) ≤ 4 * k := by
  classical
  have hpoint (x : 𝕋) : ‖discrepancySum a x‖ ≤ (discrepancySum a x).re + 2 * (k : ℝ) := by
    let B := a.filter fun b => b • x ∈ middleThird
    have hf : MetaMathlibExt.IsSumFree B := by
      intro i hi j hj h
      have h1 : (i + j) • x ∈ middleThird := (mem_filter.mp h).2
      rw [add_smul] at h1
      exact add_notMem_middleThird (mem_filter.mp hi).2 (mem_filter.mp hj).2 h1
    have hc : 3 * B.card < a.card + k := hk B (filter_subset _ _) hf
    have he : discrepancySum a x = ((a.card : ℝ) - 3 * (B.card : ℝ) : ℝ) := by
      have hw (b : ℕ) :
          discrepancy (b • x) = 1 + (-3 : ℂ) * if b • x ∈ middleThird then 1 else 0 := by
        simp [discrepancy, middleThirdInd, Set.indicator]
      unfold discrepancySum; simp_rw [hw]
      rw [sum_add_distrib, ← Finset.mul_sum, ← sum_filter]
      simp [B]; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    have h : (3 : ℝ) * B.card ≤ (a.card : ℝ) + k := by exact_mod_cast hc.le
    exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hi := integrable_discrepancySum a ha
  have hb : (∫ x, ‖discrepancySum a x‖ ∂haarAddCircle) ≤ 2 * (k : ℝ) := by
    have h := integral_mono hi.norm (hi.re.add (integrable_const _)) hpoint
    simp only [Pi.add_apply] at h
    have he := integral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_to_complex, integral_discrepancySum a ha, Complex.zero_re] at he
    rw [integral_add hi.re (integrable_const _)] at h
    simp only [RCLike.re_to_complex, he, integral_const, probReal_univ, one_smul, zero_add] at h
    exact h
  simp only [normalizedSum, norm_mul, integral_const_mul]
  exact (mul_le_mul norm_amplitude_inv_le hb (integral_nonneg fun _ => norm_nonneg _)
    zero_le_two).trans_eq (by ring)

/-- Let $a$ be a nonempty finite set of positive integers and $k$ a natural number with
$3|B| < |a| + k$ for every sum-free subset $B$ of $a$. Then the exponential sum
$S(x) = \sum_{b \in a} (e^{ibx} + e^{-ibx})$ satisfies $\int |S| \le 1 + 4k \prod_p (1 + 1/p)$ for
the normalized Haar measure of the circle, where $p$ runs through the primes up to $8|a|^2$. -/
theorem integral_norm_expSum_signedSet_le {a : Finset ℕ} (ha : ∀ b ∈ a, 0 < b) (hn : a.Nonempty)
    {k : ℕ} (hk : ∀ B ⊆ a, MetaMathlibExt.IsSumFree B → 3 * B.card < a.card + k) :
    (∫ x, ‖expSum (signedSet a) x‖ ∂haarAddCircle) ≤
      1 + (∏ p ∈ Nat.primesLE (8 * a.card ^ 2), (1 + (p : ℝ)⁻¹)) * (4 * k) :=
  (integral_norm_expSum_le a ha hn.card_pos _ (fun _ h => Nat.prime_of_mem_primesLE h)
    fun _ h h' => Nat.mem_primesLE.mpr ⟨h, h'⟩).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_norm_normalizedSum_le ha hk)
      (by positivity)))

/-- Let $a$ be a nonempty finite set of positive integers and $k$ a natural number with
$3|B| < |a| + k$ for every sum-free subset $B$ of $a$. Let any two of the integers $b$ and $-b$ for
$b \in a$ differ by at most $2^D$ for a natural number $D$, let $u > 0$, and let $R$ and $t$ be
natural numbers with $2u^2 \le R$ and $64^t R \le 2|a|$. Then some set $T$ of at most $2tu^2D$
primes up to $8|a|^2$ satisfies $t/5 \le 1 + 4k (\Pi_T + \Pi t/u)$, where $\Pi_T$ and $\Pi$ are the
products of $1 + 1/p$ over $T$ and over all primes up to $8|a|^2$. -/
theorem exists_subset_primesLE_div_five_le {a : Finset ℕ} (ha : ∀ b ∈ a, 0 < b) (hn : a.Nonempty)
    {k : ℕ} (hk : ∀ B ⊆ a, MetaMathlibExt.IsSumFree B → 3 * B.card < a.card + k) (D : ℕ)
    (hd : ∀ i ∈ signedSet a, ∀ j ∈ signedSet a, (j - i).natAbs ≤ 2 ^ D) {u : ℝ} (hu : 0 < u)
    (R : ℕ) (hR : 2 * u ^ 2 ≤ (R : ℝ)) (t : ℕ) (hN : 64 ^ t * R ≤ 2 * a.card) :
    ∃ T ⊆ Nat.primesLE (8 * a.card ^ 2), (T.card : ℝ) ≤ t * (2 * u ^ 2 * D) ∧
      (t : ℝ) / 5 ≤ 1 + (∏ p ∈ T, (1 + (p : ℝ)⁻¹) +
        (∏ p ∈ Nat.primesLE (8 * a.card ^ 2), (1 + (p : ℝ)⁻¹)) * (t / u)) * (4 * k) := by
  have hp : ∀ p ∈ Nat.primesLE (8 * a.card ^ 2), p.Prime := fun _ h => Nat.prime_of_mem_primesLE h
  rw [← card_signedSet ha] at hN
  obtain ⟨T, ht, hct, h⟩ := exists_subset_div_five_le _ _ hp D hd hu R hR t hN
    (fun p _ => norm_sieveWeight_le p) (integrable_normalizedSum a ha)
    (integral_conj_expSum_mul_le a ha hn.card_pos _ hp
      fun _ h h' => Nat.mem_primesLE.mpr ⟨h, h'⟩)
  exact ⟨T, ht, hct, h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (integral_norm_normalizedSum_le ha hk) (by positivity)))⟩

end

end MathlibExt.Combinatorics.LargeSumFreeSubsets
