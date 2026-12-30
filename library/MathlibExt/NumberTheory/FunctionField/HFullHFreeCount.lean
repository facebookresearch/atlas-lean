/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
public import MathlibExt.NumberTheory.FunctionFieldMultiplicityCardHFullHFreeCoprimeAsymptotic
public import MathlibExt.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFull
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

/-!
# Counting power-full, power-free polynomials over a finite field

This module proves `MetaMathlibExt.card_hFull_hFree_asymptotic`, an asymptotic formula for the
number of monic polynomials of degree `n` over a finite field that are `h`-full and `ℓ`-free. It
holds for all `0 < h < ℓ`, the case `h = 1` of `ℓ`-free polynomials included.
-/

open Filter Polynomial

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

/--
**The polynomial $1$ is $h$-full.** For every field $F$ and every natural number $h$, the
constant polynomial $1 \in F[X]$ is $h$-full: it is monic, and whenever a monic irreducible
polynomial $P$ divides it, so does $P^h$.

The divisibility condition holds vacuously, since no irreducible polynomial divides $1$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem one_mem_hFull (F : Type*) [Field F] (h : ℕ) :
    (1 : Polynomial F) ∈ hFull F h := by
  refine ⟨monic_one, ?_⟩
  intro P hP hdiv
  exact False.elim (hP.2.not_isUnit (isUnit_iff_dvd_one.mpr hdiv))

namespace HFullHFreeCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h ℓ n : ℕ}

/-! ### The count and the finite Euler products -/

/-- The generating series, by degree, of the sums of `w` over the monic polynomials. -/
private noncomputable def gen (w : F[X] → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ f ∈ fixedDegreeMonic F n, w f

/-- The multiples of a monic polynomial `a`, for a weight that multiplication by `a` preserves. -/
private theorem gen_dvd {a : F[X]} (ha : a.Monic) {w : F[X] → ℂ} (hw : ∀ f, w (a * f) = w f) :
    gen (fun f => if a ∣ f then w f else 0) = PowerSeries.X ^ a.natDegree * gen w := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', gen, gen, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Finset.sum_filter]
  split_ifs with hn
  · symm
    refine Finset.sum_bij (fun f _ => a * f) (fun f hf => ?_)
      (fun _ _ _ _ e => mul_left_cancel₀ ha.ne_zero e) (fun f hf => ?_) fun f _ => (hw f).symm
    · obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hf
      exact Finset.mem_filter.mpr ⟨mem_fixedDegreeMonic.mpr ⟨ha.mul hm, by
        rw [ha.natDegree_mul hm, hd, Nat.add_sub_cancel' hn]⟩, dvd_mul_right _ _⟩
    · obtain ⟨hf, g, rfl⟩ := Finset.mem_filter.mp hf
      obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hf
      have hg := ha.of_mul_monic_left hm
      rw [ha.natDegree_mul hg] at hd
      exact ⟨g, mem_fixedDegreeMonic.mpr ⟨hg, by omega⟩, rfl⟩
  · refine Finset.sum_eq_zero fun f hf => (hn ?_).elim
    obtain ⟨hf, hd⟩ := Finset.mem_filter.mp hf
    obtain ⟨hm, rfl⟩ := mem_fixedDegreeMonic.mp hf
    exact natDegree_le_of_dvd hd hm.ne_zero

/-- For `0 < h ≤ ℓ`, the indicator of the `f` with `P ∤ f`, or with `P ^ h ∣ f` and
`P ^ ℓ ∤ f`. -/
private noncomputable def loc (h ℓ : ℕ) (P f : F[X]) : ℂ :=
  1 - (if P ∣ f then 1 else 0) + (if P ^ h ∣ f then 1 else 0) - (if P ^ ℓ ∣ f then 1 else 0)

omit [Fintype F] [DecidableEq F] in
private theorem loc_mul {P Q : monicIrreducible F} (hne : P ≠ Q) (j : ℕ) (f : F[X]) :
    loc h ℓ Q.1 (P.1 ^ j * f) = loc h ℓ Q.1 f := by
  have hc : IsCoprime Q.1 P.1 := Q.2.2.coprime_iff_not_dvd.mpr fun hd => hne <| Subtype.ext
    (eq_of_monic_of_associated Q.2.1 P.2.1 (Q.2.2.associated_of_dvd P.2.2 hd)).symm
  have e (i : ℕ) : Q.1 ^ i ∣ P.1 ^ j * f ↔ Q.1 ^ i ∣ f := hc.pow.dvd_mul_left_iff
  have e1 := e 1
  rw [pow_one] at e1
  simp only [loc, e, e1]

private theorem gen_prod (S : Finset (monicIrreducible F)) :
    gen (fun f => ∏ P ∈ S, loc h ℓ P.1 f) =
      (∏ P ∈ S, (1 - PowerSeries.X ^ P.1.natDegree + (PowerSeries.X ^ P.1.natDegree) ^ h -
        (PowerSeries.X ^ P.1.natDegree) ^ ℓ)) * gen fun _ : F[X] => 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert P S hP ih =>
    let w (f : F[X]) := ∏ Q ∈ S, loc h ℓ Q.1 f
    have hw (j : ℕ) : gen (fun f => if P.1 ^ j ∣ f then w f else 0) =
        (PowerSeries.X ^ P.1.natDegree) ^ j * gen w := by
      rw [gen_dvd (P.2.1.pow j) fun f => Finset.prod_congr rfl fun Q hQ =>
        loc_mul (fun e => hP (by rwa [e])) j f, natDegree_pow, pow_mul']
    calc
      _ = gen w - gen (fun f => if P.1 ^ 1 ∣ f then w f else 0) +
          gen (fun f => if P.1 ^ h ∣ f then w f else 0) -
          gen (fun f => if P.1 ^ ℓ ∣ f then w f else 0) := by
        ext n
        simp only [gen, PowerSeries.coeff_mk, map_add, map_sub, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.prod_insert hP, pow_one, loc, w]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
      _ = _ := by
        rw [hw, hw, hw, Finset.prod_insert hP, mul_assoc, ← ih]
        ring

omit [Fintype F] [DecidableEq F] in
private theorem prod_loc (hh : 0 < h) (hℓ : h ≤ ℓ) {S : Finset (monicIrreducible F)}
    (hS : ∀ P : monicIrreducible F, P.1.natDegree ≤ n → P ∈ S) {f : F[X]} (hf : f.Monic)
    (hd : f.natDegree ≤ n) :
    ∏ P ∈ S, loc h ℓ P.1 f = if f ∈ hFull F h ∧ f ∈ hFree F ℓ then 1 else 0 := by
  have h1 (P : F[X]) : P ^ h ∣ f → P ∣ f := (dvd_pow_self P hh.ne').trans
  have h2 (P : F[X]) : P ^ ℓ ∣ f → P ^ h ∣ f := (pow_dvd_pow P hℓ).trans
  have e (P : F[X]) : loc h ℓ P f = if P ∣ f → P ^ h ∣ f ∧ ¬ P ^ ℓ ∣ f then 1 else 0 := by
    have := h1 P
    have := h2 P
    unfold loc
    split_ifs <;> first | (exfalso; tauto) | norm_num
  rw [Finset.prod_congr rfl fun P _ => e P.1, Finset.prod_boole]
  refine if_congr ⟨fun hP => ?_, fun hP P _ hdvd => ⟨hP.1.2 P.1 P.2 hdvd, hP.2.2 P.1 P.2⟩⟩ rfl rfl
  have key (P : F[X]) (hPm : P ∈ monicIrreducible F) (hdvd : P ∣ f) : P ^ h ∣ f ∧ ¬ P ^ ℓ ∣ f :=
    hP ⟨P, hPm⟩ (hS _ ((natDegree_le_of_dvd hdvd hf.ne_zero).trans hd)) hdvd
  exact ⟨⟨hf, fun P hPm hdvd => (key P hPm hdvd).1⟩, hf, fun P hPm hdvd =>
    (key P hPm (h1 P (h2 P hdvd))).2 hdvd⟩

private theorem coeff_count (hh : 0 < h) (hℓ : h ≤ ℓ) {S : Finset (monicIrreducible F)}
    (hS : ∀ P : monicIrreducible F, P.1.natDegree ≤ n → P ∈ S) {m : ℕ} (hm : m ≤ n) :
    PowerSeries.coeff m ((∏ P ∈ S, (1 - PowerSeries.X ^ P.1.natDegree +
      (PowerSeries.X ^ P.1.natDegree) ^ h - (PowerSeries.X ^ P.1.natDegree) ^ ℓ)) *
        gen fun _ : F[X] => 1) =
      (((fixedDegreeMonic F m).filter fun f => f ∈ hFull F h ∧ f ∈ hFree F ℓ).card : ℂ) := by
  rw [← gen_prod, gen, PowerSeries.coeff_mk, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨hfm, rfl⟩ := mem_fixedDegreeMonic.mp hf
  exact prod_loc hh hℓ hS hfm hm

/-- The polynomial `1` is the only one that is both `1`-full and `1`-free. -/
private theorem count_one (m : ℕ) :
    (((fixedDegreeMonic F m).filter fun f => f ∈ hFull F 1 ∧ f ∈ hFree F 1).card : ℂ) =
      PowerSeries.coeff m 1 := by
  rw [PowerSeries.coeff_one]
  split_ifs with hm
  · subst hm
    rw [fixedDegreeMonic_zero, Finset.filter_singleton, ite_eq_left
      ⟨one_mem_hFull F 1, one_mem_hFree F 1 one_pos⟩, Finset.card_singleton, Nat.cast_one]
  · rw [Finset.card_eq_zero.mpr, Nat.cast_zero]
    refine Finset.filter_eq_empty_iff.mpr fun f hf hf' => ?_
    obtain ⟨P, hP, hi, hd⟩ := exists_monic_irreducible_factor f (not_isUnit_of_natDegree_pos f
      ((mem_fixedDegreeMonic.mp hf).2 ▸ Nat.pos_of_ne_zero hm))
    exact hf'.2.2 P ⟨hP, hi⟩ (by rwa [pow_one])

/-- A local factor of the Euler product, minus one, as a polynomial in `x`. -/
private def corr {A : Type*} [CommRing A] (h ℓ : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.Ico (h + 1) ℓ, x ^ k - ∑ k ∈ Finset.Ico h ℓ, x ^ (k + h)

private theorem corr_eq {A : Type*} [CommRing A] (hℓ : h < ℓ) (x : A) :
    1 + corr h ℓ x = (1 - x ^ h) * (1 + ∑ k ∈ Finset.Ico h ℓ, x ^ k) := by
  simp only [corr, pow_add, ← Finset.sum_mul]
  linear_combination -Finset.sum_eq_sum_Ico_succ_bot hℓ (x ^ ·)

private theorem corr_eq_div (hℓ : h < ℓ) {x : ℂ} (hx : x ≠ 1) :
    corr h ℓ x = (x ^ (h + 1) - x ^ ℓ - x ^ (2 * h) + x ^ (h + ℓ)) / (1 - x) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx.symm), corr]
  simp only [pow_add, ← Finset.sum_mul]
  linear_combination geom_sum_Ico_mul_neg x (show h + 1 ≤ ℓ from hℓ) -
    x ^ h * geom_sum_Ico_mul_neg x hℓ.le

/-- The Euler product over a finite set of primes, as a polynomial. -/
private noncomputable def euler (h ℓ : ℕ) (S : Finset (monicIrreducible F)) : ℂ[X] :=
  ∏ P ∈ S, (1 + corr h ℓ (X ^ P.1.natDegree))

omit [Fintype F] [DecidableEq F] in
private theorem map_euler {A : Type*} [CommRing A] (φ : ℂ[X] →+* A)
    (S : Finset (monicIrreducible F)) :
    φ (euler h ℓ S) = ∏ P ∈ S, (1 + corr h ℓ (φ X ^ P.1.natDegree)) := by
  simp [euler, corr, map_prod]

/-- The number of `h`-full, `ℓ`-free monic polynomials of degree `n` in terms of the Euler product
over any finite set containing the primes of degree at most `n`. -/
private theorem count_eq (hh : 0 < h) (hℓ : h < ℓ) {S : Finset (monicIrreducible F)}
    (hS : ∀ P : monicIrreducible F, P.1.natDegree ≤ n → P ∈ S) :
    (((fixedDegreeMonic F n).filter fun f => f ∈ hFull F h ∧ f ∈ hFree F ℓ).card : ℂ) =
      ∑ a ∈ Finset.range (n + 1), (euler h ℓ S).coeff a *
        (if h ∣ n - a then (Fintype.card F : ℂ) ^ ((n - a) / h) else 0) := by
  let G := gen fun _ : F[X] => 1
  have h1 : PowerSeries.X ^ (n + 1) ∣
      (∏ P ∈ S, (1 - PowerSeries.X ^ P.1.natDegree)) * G - 1 := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
    rw [map_sub, sub_eq_zero, ← count_one (F := F),
      ← coeff_count one_pos le_rfl hS (Nat.lt_succ_iff.mp hm)]
    simp only [pow_one, add_sub_cancel_right, G]
  have h2 : PowerSeries.X ^ (n + 1) ∣ (∏ P ∈ S, (1 - (PowerSeries.X ^ P.1.natDegree) ^ h)) *
      PowerSeries.expand h hh.ne' G - 1 := by
    have e := map_dvd (PowerSeries.expand h hh.ne') h1
    simp only [map_pow, map_sub, map_mul, map_prod, map_one, PowerSeries.expand_X,
      pow_right_comm _ h] at e
    exact (dvd_pow_self _ hh.ne').trans e
  have h3 : ∑ a ∈ Finset.range (n + 1), (euler h ℓ S).coeff a *
      (if h ∣ n - a then (Fintype.card F : ℂ) ^ ((n - a) / h) else 0) =
      PowerSeries.coeff n (coeToPowerSeries.ringHom (euler h ℓ S) *
        PowerSeries.expand h hh.ne' G) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [PowerSeries.coeff_expand, G, gen, card_fixedDegreeMonic]
  rw [h3, ← coeff_count hh hℓ.le hS le_rfl, eq_comm, ← sub_eq_zero, ← map_sub, map_euler,
    coeToPowerSeries.ringHom_apply, coe_X]
  refine PowerSeries.X_pow_dvd_iff.mp ((dvd_mul_of_dvd_right (dvd_sub h2 h1)
    (∏ P ∈ S, (1 + ∑ k ∈ Finset.Ico h ℓ, (PowerSeries.X ^ P.1.natDegree) ^ k))).trans
    (dvd_of_eq ?_)) n n.lt_succ_self
  have e (x : PowerSeries ℂ) : 1 - x + x ^ h - x ^ ℓ =
      (1 - x) * (1 + ∑ k ∈ Finset.Ico h ℓ, x ^ k) := by
    linear_combination -geom_sum_Ico_mul_neg x hℓ.le
  simp only [corr_eq hℓ, e, Finset.prod_mul_distrib]
  ring

/-! ### The coefficients of the finite Euler products -/

/-- The polynomial `corr` with all signs positive. -/
private def corrAbs {A : Type*} [CommSemiring A] (h ℓ : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.Ico (h + 1) ℓ, x ^ k + ∑ k ∈ Finset.Ico h ℓ, x ^ (k + h)

private theorem corrAbs_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ corrAbs h ℓ x := by
  unfold corrAbs
  positivity

private theorem corrAbs_le (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    corrAbs h ℓ x ≤ ((Finset.Ico (h + 1) ℓ).card + (Finset.Ico h ℓ).card : ℕ) * x ^ (h + 1) := by
  rw [Nat.cast_add, add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine add_le_add (Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_)
    (Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_) <;>
  · refine pow_le_pow_of_le_one hx hx' ?_
    have := Finset.mem_Ico.mp hk
    omega

private theorem norm_corr_le {x : ℂ} {y : ℝ} (hxy : ‖x‖ ≤ y) : ‖corr h ℓ x‖ ≤ corrAbs h ℓ y := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_pow]
    gcongr

/-- The polynomial `euler` with all signs positive. -/
private noncomputable def eulerAbs (h ℓ : ℕ) (S : Finset (monicIrreducible F)) : ℝ[X] :=
  ∏ P ∈ S, (1 + corrAbs h ℓ (X ^ P.1.natDegree))

omit [Fintype F] [DecidableEq F] in
private theorem norm_coeff_euler_le (S : Finset (monicIrreducible F)) (a : ℕ) :
    ‖(euler h ℓ S).coeff a‖ ≤ (eulerAbs h ℓ S).coeff a := by
  have h1 (a : ℕ) : ‖(1 : ℂ[X]).coeff a‖ ≤ (1 : ℝ[X]).coeff a := by
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  have hs (s : Finset ℕ) (e : ℕ → ℕ) (d a : ℕ) : ‖(∑ k ∈ s, (X ^ d) ^ e k : ℂ[X]).coeff a‖ ≤
      (∑ k ∈ s, (X ^ d) ^ e k : ℝ[X]).coeff a := by
    rw [finsetSum_coeff, finsetSum_coeff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← pow_mul, ← pow_mul, coeff_X_pow, coeff_X_pow]
    split_ifs <;> simp
  have hf (d a : ℕ) : ‖(1 + corr h ℓ (X ^ d) : ℂ[X]).coeff a‖ ≤
      (1 + corrAbs h ℓ (X ^ d) : ℝ[X]).coeff a := by
    rw [corr, corrAbs, coeff_add, coeff_sub, coeff_add, coeff_add]
    exact (norm_add_le _ _).trans (add_le_add (h1 a) ((norm_sub_le _ _).trans
      (add_le_add (hs _ (fun k => k) d a) (hs _ (· + h) d a))))
  revert a
  refine Finset.prod_hom_rel (r := fun p Q => ∀ a, ‖(p : ℂ[X]).coeff a‖ ≤ (Q : ℝ[X]).coeff a) h1
    fun P p Q hp a => ?_
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hf _ _) (hp _) (norm_nonneg _) ((norm_nonneg _).trans (hf _ _))

omit [Fintype F] [DecidableEq F] in
private theorem eval_eulerAbs_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : Summable fun P : monicIrreducible F => corrAbs h ℓ (ρ ^ P.1.natDegree))
    (S : Finset (monicIrreducible F)) : (eulerAbs h ℓ S).eval ρ ≤
      Real.exp (∑' P : monicIrreducible F, corrAbs h ℓ (ρ ^ P.1.natDegree)) := by
  have h0 (P : monicIrreducible F) : 0 ≤ corrAbs h ℓ (ρ ^ P.1.natDegree) :=
    corrAbs_nonneg (by positivity)
  have e : (eulerAbs h ℓ S).eval ρ = ∏ P ∈ S, (1 + corrAbs h ℓ (ρ ^ P.1.natDegree)) := by
    simp [eulerAbs, corrAbs, eval_prod, eval_finsetSum]
  rw [e]
  exact (Real.prod_one_add_le_exp_sum S h0).trans
    (Real.exp_le_exp.mpr (hs.sum_le_tsum S fun P _ => h0 P))

/-! ### The main term -/

/-- The average of the `m`-th powers of the `h`-th roots `b * ξ ^ j` of `b ^ h`. -/
private theorem average_pow (hh : 0 < h) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) (b : ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range h, (b * ξ ^ j) ^ m) / h = if h ∣ m then (b ^ h) ^ (m / h) else 0 := by
  have e (j : ℕ) : (b * ξ ^ j) ^ m = b ^ m * (ξ ^ m) ^ j := by rw [mul_pow, pow_right_comm]
  simp only [e, ← Finset.mul_sum]
  split_ifs with hm
  · have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    rw [(hξ.pow_eq_one_iff_dvd m).mpr hm, ← pow_mul, Nat.mul_div_cancel' hm]
    simp [hh']
  · have h1 := mul_neg_geom_sum (ξ ^ m) h
    rw [pow_right_comm, hξ.pow_eq_one, one_pow, sub_self] at h1
    rw [(mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr fun e =>
      hm ((hξ.pow_eq_one_iff_dvd m).mp e.symm)), mul_zero, zero_div]

/-- If the coefficients of `Q` bound those of `p` and `b⁻¹ ≤ ρ`, then the average of
`r ^ n * p r⁻¹` over the `h`-th roots `r` of `b ^ h` is the sum of `b ^ (n - a) * p.coeff a` over
the `a ≤ n` with `h ∣ n - a`, up to an error of at most `Q ρ * ρ⁻¹ ^ n`. -/
private theorem norm_sub_average_le {p : ℂ[X]} {Q : ℝ[X]} (hp : ∀ a, ‖p.coeff a‖ ≤ Q.coeff a)
    (hh : 0 < h) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) {b ρ : ℝ} (hb : 0 < b) (hρ : b⁻¹ ≤ ρ) (n : ℕ) :
    ‖∑ a ∈ Finset.range (n + 1),
        p.coeff a * (if h ∣ n - a then ((b : ℂ) ^ h) ^ ((n - a) / h) else 0) -
      (∑ j ∈ Finset.range h, ((b : ℂ) * ξ ^ j) ^ n * p.eval ((b : ℂ) * ξ ^ j)⁻¹) / h‖ ≤
      Q.eval ρ * ρ⁻¹ ^ n := by
  have hρ0 : 0 < ρ := (inv_pos.mpr hb).trans_le hρ
  let T (a : ℕ) : ℂ := (∑ j ∈ Finset.range h, ((b : ℂ) * ξ ^ j) ^ n * ((b : ℂ) * ξ ^ j)⁻¹ ^ a) / h
  have hT (a : ℕ) (ha : a ∈ Finset.range (n + 1)) :
      (if h ∣ n - a then ((b : ℂ) ^ h) ^ ((n - a) / h) else 0) = T a := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    rw [Nat.add_sub_cancel_left, ← average_pow hh hξ]
    refine congrArg (· / _) (Finset.sum_congr rfl fun j _ => ?_)
    have hr : (b : ℂ) * ξ ^ j ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
      (pow_ne_zero _ (hξ.ne_zero hh.ne'))
    rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]
  have hT' (a : ℕ) : ‖T a‖ ≤ b ^ n * b⁻¹ ^ a := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀' (Nat.cast_pos.mpr hh)]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [hξ.norm'_eq_one hh.ne', abs_of_pos hb]
  let M := n + 1 + p.natDegree + Q.natDegree
  have e : (∑ j ∈ Finset.range h, ((b : ℂ) * ξ ^ j) ^ n * p.eval ((b : ℂ) * ξ ^ j)⁻¹) / h =
      ∑ a ∈ Finset.range M, p.coeff a * T a := by
    simp only [eval_eq_sum_range' (show p.natDegree < M by omega), T, Finset.mul_sum,
      Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← Finset.sum_range_add_sum_Ico _ (show n + 1 ≤ M by omega),
    Finset.sum_congr rfl fun a ha => by rw [hT a ha], sub_add_cancel_left, norm_neg,
    eval_eq_sum_range' (show Q.natDegree < M by omega), Finset.sum_mul]
  have hQ (a : ℕ) : 0 ≤ Q.coeff a := (norm_nonneg _).trans (hp a)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => Finset.mem_range.mpr (Finset.mem_Ico.mp ha).2) fun a _ _ =>
      mul_nonneg (mul_nonneg (hQ a) (by positivity)) (by positivity)))
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_succ n).trans (Finset.mem_Ico.mp ha).1)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hp _) ((hT' _).trans ?_) (norm_nonneg _) (hQ _)
  calc
    _ = b⁻¹ ^ c := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb.ne', one_pow, one_mul]
    _ ≤ ρ ^ c := by gcongr
    _ = _ := by
      rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow, one_mul]

omit [DecidableEq F] in
/-- The finite Euler products converge to the infinite one. -/
private theorem tendsto_euler (hℓ : h < ℓ) {u : ℂ} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ < 1)
    (hs : Summable fun P : monicIrreducible F => corrAbs h ℓ (ρ ^ P.1.natDegree)) :
    Tendsto (fun S : Finset (monicIrreducible F) => (euler h ℓ S).eval u) atTop
      (nhds (hFullFreeEulerH F h ℓ u)) := by
  have hm := multipliable_one_add_of_summable
    (f := fun P : monicIrreducible F => corr h ℓ (u ^ P.1.natDegree))
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun P => norm_corr_le (by
      rw [norm_pow]
      gcongr))
  have e : hFullFreeEulerH F h ℓ u = ∏' P : monicIrreducible F,
      (1 + corr h ℓ (u ^ P.1.natDegree)) := tprod_congr fun P => by
    rw [corr_eq_div hℓ fun e => (pow_lt_one₀ (norm_nonneg u) (hu.trans_lt hρ)
      P.2.2.natDegree_pos.ne').ne (by rw [← norm_pow, e, norm_one])]
  simp only [e, ← coe_evalRingHom, map_euler]
  simp only [coe_evalRingHom, eval_X]
  exact hm.hasProd

/-- The count with an error `O(ρ⁻¹ ^ n)`, for each `ρ` at which the Euler product converges
absolutely; here `b` is the `h`-th root of the size of the field. -/
private theorem count_bound (hh : 0 < h) (hℓ : h < ℓ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) {b ρ : ℝ}
    (hb : 0 < b) (hbq : b ^ h = Fintype.card F) (hρ : b⁻¹ ≤ ρ) (hρ1 : ρ < 1)
    (hs : Summable fun P : monicIrreducible F => (ρ ^ P.1.natDegree) ^ (h + 1)) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(((fixedDegreeMonic F n).filter fun f => f ∈ hFull F h ∧ f ∈ hFree F ℓ).card : ℂ) -
          (∑ j ∈ Finset.range h, ((b : ℂ) * ξ ^ j) ^ n *
            hFullFreeEulerH F h ℓ ((b : ℂ) * ξ ^ j)⁻¹) / h‖ ≤ C * ρ⁻¹ ^ n := by
  have hρ0 : 0 < ρ := (inv_pos.mpr hb).trans_le hρ
  have hc : Summable fun P : monicIrreducible F => corrAbs h ℓ (ρ ^ P.1.natDegree) :=
    (hs.mul_left _).of_nonneg_of_le (fun P => corrAbs_nonneg (by positivity)) fun P =>
      corrAbs_le hh (by positivity) (pow_le_one₀ hρ0.le hρ1.le)
  refine ⟨Real.exp (∑' P : monicIrreducible F, corrAbs h ℓ (ρ ^ P.1.natDegree)), fun n => ?_⟩
  have hu (j : ℕ) : ‖((b : ℂ) * ξ ^ j)⁻¹‖ ≤ ρ := by
    simpa [hξ.norm'_eq_one hh.ne', abs_of_pos hb] using hρ
  refine le_of_tendsto (((tendsto_finsetSum _ fun j _ =>
    (tendsto_euler hℓ (hu j) hρ1 hc).const_mul _).div_const _).const_sub _).norm ?_
  let S₀ : Finset (monicIrreducible F) :=
    ((Finset.range (n + 1)).biUnion (fixedDegreeMonic F)).subtype (· ∈ monicIrreducible F)
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have hq : (Fintype.card F : ℂ) = (b : ℂ) ^ h := by exact_mod_cast hbq.symm
  rw [count_eq hh hℓ fun P hP => hS (Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr
    ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hP), mem_fixedDegreeMonic.mpr ⟨P.2.1, rfl⟩⟩)), hq]
  exact (norm_sub_average_le (norm_coeff_euler_le S) hh hξ hb hρ n).trans
    (mul_le_mul_of_nonneg_right (eval_eulerAbs_le hρ0.le hc S) (by positivity))

end HFullHFreeCount

open HFullHFreeCount

/-- **Counting $h$-full, $\ell$-free polynomials.** Let $F$ be a finite field with $q$ elements,
let $h$ and $\ell$ be natural numbers with $0 < h < \ell$, let $\xi \in \mathbb{C}$ be a primitive
$h$-th root of unity and let $\varepsilon > 0$. A monic polynomial $f$ over $F$ is $h$-full if
$P^h \mid f$ for every monic irreducible $P$ dividing $f$, and $\ell$-free if $P^\ell \nmid f$ for
every monic irreducible $P$. Write $r_j = q^{1/h} \xi^j$ with $q^{1/h}$ the positive real root,
and let $H(u)$ be the product over all monic irreducible $P$ over $F$ of
$1 + (x^{h+1} - x^\ell - x^{2h} + x^{h+\ell})/(1 - x)$, where $x = u^{\deg P}$. Then there is a
constant $C$ such that for every $n \ge \ell$ the number $N$ of monic polynomials of degree $n$
over $F$ that are $h$-full and $\ell$-free satisfies
$$\Bigl| N - \frac{q^{n/h}}{h} \sum_{j=0}^{h-1} \xi^{jn} H(r_j^{-1}) \Bigr|
\le C q^{n/(h+1) + \varepsilon n}.$$

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Lemma 5, Equation (51) (`integers-2025-A9-lem-5`). -/
public theorem card_hFull_hFree_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h ℓ : ℕ) (hh : 0 < h) (hhℓ : h < ℓ)
    (ξ : ℂ) (hξ : IsPrimitiveRoot ξ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ℓ ≤ n →
      ‖((((fixedDegreeMonic F n).filter fun f => f ∈ hFull F h ∧ f ∈ hFree F ℓ).card : ℂ)) -
          (((Fintype.card F : ℝ) ^ ((n : ℝ) / h) / h : ℝ) : ℂ) *
            ∑ j ∈ Finset.range h, ξ ^ (j * n) * hFullFreeEulerH F h ℓ (hFullRoot F h ξ j)⁻¹‖ ≤
        C * (Fintype.card F : ℝ) ^ ((n : ℝ) / (h + 1) + ε * n) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < (Fintype.card F : ℝ) := by linarith
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  let σ : ℝ := min (1 / ((h : ℝ) + 1) + ε) (1 / h)
  have hσ : 1 / ((h : ℝ) + 1) < σ :=
    lt_min (by linarith) (one_div_lt_one_div_of_lt hh' (by linarith))
  have hσ0 : 0 < σ := lt_trans (by positivity) hσ
  let ρ : ℝ := (Fintype.card F : ℝ) ^ (-σ)
  let b : ℝ := (Fintype.card F : ℝ) ^ ((1 : ℝ) / h)
  have hs : Summable fun P : monicIrreducible F => (ρ ^ P.1.natDegree) ^ (h + 1) := by
    have hk : kappaMin (fun _ : F[X] => h + 1) = h + 1 := by
      have : Nonempty {P : F[X] // P.Monic ∧ Irreducible P} := ⟨⟨X, monic_X, irreducible_X⟩⟩
      exact ciInf_const
    refine (summable_primeWeight (F := F) (fun _ => h + 1) hσ0 ?_).congr fun P => ?_
    · rw [hk]
      push_cast
      rwa [← div_lt_iff₀ (by positivity)]
    · rw [primeWeight, Real.rpow_mul_natCast hq0.le, mul_comm, pow_mul]
  obtain ⟨C, hC⟩ := count_bound hh hhℓ hξ (b := b) (ρ := ρ) (by positivity)
    (by rw [← Real.rpow_mul_natCast hq0.le, one_div_mul_cancel hh'.ne', Real.rpow_one])
    (by
      rw [← Real.rpow_neg hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg (min_le_right _ _)))
    (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hσ0)) hs
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun n _ => ?_⟩
  have e : (((Fintype.card F : ℝ) ^ ((n : ℝ) / h) / h : ℝ) : ℂ) *
      ∑ j ∈ Finset.range h, ξ ^ (j * n) * hFullFreeEulerH F h ℓ (hFullRoot F h ξ j)⁻¹ =
      (∑ j ∈ Finset.range h, ((b : ℂ) * ξ ^ j) ^ n *
        hFullFreeEulerH F h ℓ ((b : ℂ) * ξ ^ j)⁻¹) / h := by
    have e' : (Fintype.card F : ℝ) ^ ((n : ℝ) / h) = b ^ n := by
      rw [← Real.rpow_mul_natCast hq0.le, one_div_mul_eq_div]
    rw [e', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hFullRoot]
    push_cast
    ring
  rw [e]
  refine (hC n).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← Real.rpow_neg hq0.le, neg_neg, ← Real.rpow_mul_natCast hq0.le]
  refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
  calc
    σ * n ≤ (1 / ((h : ℝ) + 1) + ε) * n := by gcongr; exact min_le_left _ _
    _ = _ := by ring

end MetaMathlibExt
