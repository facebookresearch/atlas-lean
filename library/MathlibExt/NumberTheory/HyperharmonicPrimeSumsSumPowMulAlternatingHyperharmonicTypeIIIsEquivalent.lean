/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The proof of `sum_finset_littleO` is adapted from `Asymptotics.IsLittleO.sum_range` in
leanprover-community/mathlib4, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/Analysis/Asymptotics/SpecificAsymptotics.lean.
Copyright (c) 2021 Anatole Dedecker. Released under the Apache 2.0 license.
Authors: Anatole Dedecker.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.AlternatingHyperharmonic
import Mathlib.Analysis.PSeries
import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc


/-!
# Prime- and squarefree-weighted power sums of type II alternating hyperharmonic numbers

For natural parameters `α`, `m`, `q`, `k`, and `r` at least one, this module proves the four
weighted power-sum asymptotics of type II alternating hyperharmonic numbers. The proof transfers
the public type III weighted sums through termwise equivalence and identifies the squarefree
numbers with one prime factor with the primes.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 14 (`jis-2024-24.4.1-thm-14`).
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset
open scoped Topology

private theorem sum_finset_littleO (s : ℕ → Finset ℕ) {f g : ℕ → ℝ}
    (h : f =o[atTop] g) (hg : ∀ i, 0 ≤ g i)
    (hdiv : Tendsto (fun x => ∑ i ∈ s x, g i) atTop atTop) :
    (fun x => ∑ i ∈ s x, f i) =o[atTop] fun x => ∑ i ∈ s x, g i := by
  classical
  apply isLittleO_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.bound (half_pos hε))
  let C := ∑ i ∈ range N, ‖f i‖
  have hC : (fun _ : ℕ => C) =o[atTop] fun x => ∑ i ∈ s x, g i :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hdiv))
  filter_upwards [hC.bound (half_pos hε)] with x hx
  have hprefix : ∑ i ∈ (s x).filter (fun i => i < N), ‖f i‖ ≤ C := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.2 (mem_filter.1 hi).2
    · intro i _ _
      exact norm_nonneg _
  have htail : ∑ i ∈ (s x).filter (fun i => ¬i < N), ‖f i‖ ≤
      ε / 2 * ∑ i ∈ s x, g i := by
    calc
      _ ≤ ∑ i ∈ (s x).filter (fun i => ¬i < N), ε / 2 * g i := by
        apply sum_le_sum
        intro i hi
        simpa only [Real.norm_of_nonneg (hg i)] using hN i (Nat.le_of_not_gt (mem_filter.1 hi).2)
      _ ≤ ∑ i ∈ s x, ε / 2 * g i := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        exact mul_nonneg (half_pos hε).le (hg i)
      _ = _ := by rw [mul_sum]
  have hsum : ‖∑ i ∈ s x, g i‖ = ∑ i ∈ s x, g i :=
    Real.norm_of_nonneg (sum_nonneg fun i _ => hg i)
  calc
    ‖∑ i ∈ s x, f i‖ ≤ ∑ i ∈ s x, ‖f i‖ := norm_sum_le _ _
    _ = (∑ i ∈ (s x).filter (fun i => i < N), ‖f i‖) +
        ∑ i ∈ (s x).filter (fun i => ¬i < N), ‖f i‖ :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ C + ε / 2 * ∑ i ∈ s x, g i := add_le_add hprefix htail
    _ ≤ ε * ‖∑ i ∈ s x, g i‖ := by
      rw [hsum] at hx ⊢
      have := le_trans (le_abs_self C) (by simpa only [Real.norm_eq_abs] using hx)
      linarith

private theorem sum_finset_equivalent (s : ℕ → Finset ℕ) {a b : ℕ → ℝ}
    (hab : a ~[atTop] b) (hb : ∀ᶠ i in atTop, 0 ≤ b i)
    (hdiv : Tendsto (fun x => ∑ i ∈ s x, b i) atTop atTop) :
    (fun x => ∑ i ∈ s x, a i) ~[atTop] fun x => ∑ i ∈ s x, b i := by
  have hnorm : Tendsto (fun x => ∑ i ∈ s x, ‖b i‖) atTop atTop :=
    tendsto_atTop_mono (fun x => sum_le_sum fun i _ => by
      simpa only [Real.norm_eq_abs] using le_abs_self (b i)) hdiv
  have hbn : b ~[atTop] fun i => ‖b i‖ := by
    refine IsEquivalent.refl.congr_left ?_
    filter_upwards [hb] with i hi
    exact Real.norm_of_nonneg hi
  have h₁ := sum_finset_littleO s (hab.trans hbn).isLittleO (fun i => norm_nonneg (b i)) hnorm
  have h₂ := sum_finset_littleO s hbn.isLittleO (fun i => norm_nonneg (b i)) hnorm
  have ha : (fun x => ∑ i ∈ s x, a i) ~[atTop] fun x => ∑ i ∈ s x, ‖b i‖ := by
    simpa only [IsEquivalent, Pi.sub_def, sum_sub_distrib] using h₁
  have hb' : (fun x => ∑ i ∈ s x, b i) ~[atTop] fun x => ∑ i ∈ s x, ‖b i‖ := by
    simpa only [IsEquivalent, Pi.sub_def, sum_sub_distrib] using h₂
  exact ha.trans hb'.symm

private theorem prime_predicate (n : ℕ) :
    (Squarefree n ∧ n.primeFactors.card = 1) ↔ Nat.Prime n := by
  rw [← isPrimePow_iff_card_primeFactors_eq_one, Nat.squarefree_and_prime_pow_iff_prime]

private theorem growth (a b c d e : ℕ) (ha : 1 ≤ a) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℕ => C * (x : ℝ) ^ a * Real.log x ^ b *
      Real.log (Real.log x) ^ c / (Real.log x ^ d * Real.log (Real.log x) ^ e)) atTop atTop := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hlog
  have hsmall : Tendsto (fun x : ℕ => Real.log x ^ (d + e) / x) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [one_mul, add_zero, Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (d + e) one_ne_zero).comp
          tendsto_natCast_atTop_atTop
    · filter_upwards [hlog.eventually_gt_atTop 1, eventually_ge_atTop 1] with x hx hx'
      change 0 < Real.log (x : ℝ) ^ (d + e) / (x : ℝ)
      have hx0 : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
      exact div_pos (pow_pos (zero_lt_one.trans hx) _) hx0
  have hlarge := (tendsto_inv_nhdsGT_zero.comp hsmall).const_mul_atTop hC
  refine tendsto_atTop_mono' atTop ?_ hlarge
  filter_upwards [hlog.eventually_ge_atTop 1, hll.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x hl hll' hx
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hl0 : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hl
  have hll0 : 0 < Real.log (Real.log (x : ℝ)) := zero_lt_one.trans_le hll'
  have hxl : (x : ℝ) ≤ (x : ℝ) ^ a := by simpa using pow_le_pow_right₀ hx' ha
  have hb : (1 : ℝ) ≤ Real.log x ^ b := one_le_pow₀ hl
  have hc : (1 : ℝ) ≤ Real.log (Real.log x) ^ c := one_le_pow₀ hll'
  have he : Real.log (Real.log x) ^ e ≤ Real.log x ^ e := by
    exact pow_le_pow_left₀ hll0.le (Real.log_le_self hl0.le) e
  have hden : Real.log x ^ d * Real.log (Real.log x) ^ e ≤ Real.log x ^ (d + e) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  change C * (Real.log x ^ (d + e) / (x : ℝ))⁻¹ ≤ _
  rw [inv_div]
  calc
    C * ((x : ℝ) / Real.log x ^ (d + e)) = C * (x : ℝ) / Real.log x ^ (d + e) := by ring
    _ ≤ C * (x : ℝ) ^ a * Real.log x ^ b * Real.log (Real.log x) ^ c /
        (Real.log x ^ d * Real.log (Real.log x) ^ e) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hden
      calc
        C * (x : ℝ) ≤ C * (x : ℝ) ^ a := mul_le_mul_of_nonneg_left hxl hC.le
        _ ≤ C * (x : ℝ) ^ a * Real.log x ^ b := le_mul_of_one_le_right (by positivity) hb
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hc

private theorem squarefree_sums {α m q k r : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let pk : ℕ → ℕ := fun l =>
      Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = k) (l - 1)
    let HII := fun n => signedIteratedPartialSum false (alternatingGeneralizedHarmonic q) r n
    ((fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ α * HII l ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * alternatingZeta q ^ m *
        (x : ℝ) ^ (α + m * (r - 1) + 1) * Real.log x ^ α /
        (((r - 1).factorial : ℝ) ^ m * ((α + m * (r - 1) + 1 : ℕ) : ℝ) *
          Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * HII l ^ m) ~[atTop]
      fun x : ℕ => alternatingZeta q ^ m * (x : ℝ) ^ (α + m * (r - 1) + 1) *
        Real.log (Real.log x) ^ ((m * (r - 1) + 1) * (k - 1)) /
        (((r - 1).factorial : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * (r - 1) + 1) *
          ((α + m * (r - 1) + 1 : ℕ) : ℝ) * Real.log x ^ (m * (r - 1) + 1))) := by
  intro pk HII
  let Z : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ 2
  have hZ : 0 < Z := (Real.summable_one_div_nat_pow.mpr (by norm_num : 2 ≤ 2)).tsum_pos
    (fun i => by positivity) 1 (by norm_num)
  have hη : 0 < alternatingZeta q := by
    by_cases hq1 : q = 1
    · subst q
      rw [alternatingZeta_one]
      exact Real.log_pos (by norm_num)
    · have hq2 : 2 ≤ q := by omega
      have hseries := (Real.summable_one_div_nat_pow.mpr hq2).tsum_pos
        (fun i => by positivity) 1 (by norm_num)
      have hexp : 1 - (q : ℝ) < 0 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        linarith
      have hfactor := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hexp)
      simpa only [alternatingZeta, ite_eq_right hq1] using mul_pos hfactor hseries
  have hη2 : 0 < alternatingZeta 2 := by
    simp only [alternatingZeta, show ¬(2 : ℕ) = 1 by omega, ↓reduceIte]
    norm_num
    simpa only [Z, one_div] using hZ
  let D := Z + alternatingZeta 2
  have hD : 0 < D := add_pos hZ hη2
  let c := 2 * alternatingZeta q / D
  have hc : 0 < c := by dsimp [c]; positivity
  let F := fun l => signedIteratedPartialSum true (alternatingGeneralizedHarmonic 2)
    (2 * r) (2 * l - 1)
  let K : ℝ := (k - 1).factorial
  let A := α + m * (r - 1) + 1
  let E := m * (r - 1) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : (0 : ℝ) < A := by dsimp [A]; positivity
  have hfac : (0 : ℝ) < (r - 1).factorial := by positivity
  have hF : F ~[atTop] fun l : ℕ => (l : ℝ) ^ (r - 1) * D /
      ((2 * (r - 1).factorial : ℕ) : ℝ) :=
    (alternatingHyperharmonic_typeIII_isEquivalent hr (by norm_num : 1 ≤ 2)).2.2.2 (by norm_num)
  have hFpos : ∀ᶠ l in atTop, 0 < F l := hF.eventually_pos (by
    filter_upwards [eventually_ge_atTop 1] with l hl
    have : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
    positivity)
  have hscaled : (fun l => c * F l) ~[atTop] fun l : ℕ =>
      (l : ℝ) ^ (r - 1) * alternatingZeta q / (r - 1).factorial := by
    refine (IsEquivalent.refl.mul hF).congr_right (Eventually.of_forall fun l => ?_)
    dsimp [c]
    push_cast
    field_simp
  have hterms : (fun l => (pk l : ℝ) ^ α * HII l ^ m) ~[atTop]
      fun l => c ^ m * ((pk l : ℝ) ^ α * F l ^ m) := by
    have h := (IsEquivalent.refl (u := fun l => (pk l : ℝ) ^ α)).mul
      (((alternatingHyperharmonic_typeII_isEquivalent hr hq).trans hscaled.symm).pow m)
    refine h.congr_right (Eventually.of_forall fun l => ?_)
    simp only [Pi.mul_apply, Pi.pow_apply, mul_pow]
    ring
  have hnonneg : ∀ᶠ l in atTop, 0 ≤ c ^ m * ((pk l : ℝ) ^ α * F l ^ m) := by
    filter_upwards [hFpos] with l hl
    positivity
  rcases sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := α) (m := m) (k := k) (p := 1) (q := 2) (y := r)
    hk (by norm_num) hr (by norm_num) with ⟨_, _, _, _, hS, hT, _, _⟩
  change (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ α * F l ^ m) ~[atTop]
    (fun x : ℕ => K ^ α * D ^ m * (x : ℝ) ^ A * Real.log x ^ α /
      (((2 * (r - 1).factorial : ℕ) : ℝ) ^ m * (A : ℝ) *
        Real.log (Real.log x) ^ (α * (k - 1)))) at hS
  change (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
    (pk l : ℝ) ^ α * F l ^ m) ~[atTop]
    (fun x : ℕ => D ^ m * (x : ℝ) ^ A * Real.log (Real.log x) ^ (E * (k - 1)) /
      (((2 * (r - 1).factorial : ℕ) : ℝ) ^ m * K ^ E * (A : ℝ) *
        Real.log x ^ E)) at hT
  have hSdiv : Tendsto (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ α * F l ^ m) atTop atTop := by
    apply hS.symm.tendsto_atTop
    have h := growth A α 0 0 (α * (k - 1)) (by dsimp [A]; omega)
      (C := K ^ α * D ^ m / (((2 * (r - 1).factorial : ℕ) : ℝ) ^ m * (A : ℝ))) (by positivity)
    refine h.congr fun x => ?_
    simp only [pow_zero, mul_one, one_mul, div_eq_mul_inv, mul_inv]
    ring
  have hTdiv : Tendsto (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ α * F l ^ m) atTop atTop := by
    apply hT.symm.tendsto_atTop
    have h := growth A 0 (E * (k - 1)) E 0 (by dsimp [A]; omega)
      (C := D ^ m / (((2 * (r - 1).factorial : ℕ) : ℝ) ^ m * K ^ E * (A : ℝ))) (by positivity)
    refine h.congr fun x => ?_
    simp only [pow_zero, mul_one, div_eq_mul_inv, mul_inv]
    ring
  have hS' := sum_finset_equivalent (fun x => Icc 1 x) hterms hnonneg
    (by simpa only [← mul_sum] using hSdiv.const_mul_atTop (pow_pos hc m))
  have hT' := sum_finset_equivalent (fun x => (Icc 1 x).filter (fun l => pk l ≤ x))
    hterms hnonneg
    (by simpa only [← mul_sum] using hTdiv.const_mul_atTop (pow_pos hc m))
  have hSscaled := (IsEquivalent.refl (u := fun _ : ℕ => c ^ m)).mul hS
  have hTscaled := (IsEquivalent.refl (u := fun _ : ℕ => c ^ m)).mul hT
  have hlog : ∀ᶠ x : ℕ in atTop, Real.log x ≠ 0 :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ne_atTop 0
  have hll : ∀ᶠ x : ℕ in atTop, Real.log (Real.log x) ≠ 0 :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ne_atTop 0
  constructor
  · refine (hS'.trans (hSscaled.congr_left
      (Eventually.of_forall fun x => mul_sum _ _ _))).congr_right ?_
    filter_upwards [hlog, hll] with x hx hxx
    dsimp [c, K, A, E]
    push_cast
    simp only [div_pow, mul_pow]
    field_simp [hD.ne']
  · refine (hT'.trans (hTscaled.congr_left
      (Eventually.of_forall fun x => mul_sum _ _ _))).congr_right ?_
    filter_upwards [hlog, hll] with x hx hxx
    dsimp [c, K, A, E]
    push_cast
    simp only [div_pow, mul_pow]
    field_simp [hD.ne']

@[expose] public section

/-- **Prime- and squarefree-weighted power sums of type II alternating hyperharmonic numbers.**
Let $\alpha, m \ge 0$ and $q, k, r \ge 1$ be integers (Li assumes $\alpha, m \ge 1$; extending to
$\alpha, m \in \mathbb{N}$ is derived here). Let $p_\ell$ be the $\ell$-th prime ($p_1 = 2$) and
$p_{\ell,k}$ the $\ell$-th squarefree number with exactly $k$ prime factors. Let
$H_n^{(q,r,2)}$ be the signed iterated partial sum of order $r$, with constant signs, of the
alternating generalized harmonic numbers $\bar H_n^{(q)} = \sum_{j=1}^{n} (-1)^{j-1} j^{-q}$, and
let $\bar\zeta$ be the alternating zeta function ($\bar\zeta(1) = \log 2$). Put
$E = m(r-1) + 1$ and $A = \alpha + E$. Then, as the natural number $x$ tends to infinity,
$$\sum_{\ell=1}^{x} p_\ell^\alpha \bigl(H_\ell^{(q,r,2)}\bigr)^m \sim
\frac{\bar\zeta(q)^m x^A (\log x)^\alpha}{((r-1)!)^m A},$$
$$\sum_{\substack{1 \le \ell \le x \\ p_\ell \le x}} p_\ell^\alpha \bigl(H_\ell^{(q,r,2)}\bigr)^m
\sim \frac{\bar\zeta(q)^m x^A}{((r-1)!)^m A (\log x)^E},$$
$$\sum_{\ell=1}^{x} p_{\ell,k}^\alpha \bigl(H_\ell^{(q,r,2)}\bigr)^m \sim
\frac{((k-1)!)^\alpha \bar\zeta(q)^m x^A (\log x)^\alpha}
{((r-1)!)^m A (\log \log x)^{\alpha(k-1)}},$$
$$\sum_{\substack{1 \le \ell \le x \\ p_{\ell,k} \le x}} p_{\ell,k}^\alpha
\bigl(H_\ell^{(q,r,2)}\bigr)^m \sim
\frac{\bar\zeta(q)^m x^A (\log \log x)^{E(k-1)}}{((r-1)!)^m ((k-1)!)^E A (\log x)^E}.$$

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 14 (`jis-2024-24.4.1-thm-14`). -/
public theorem sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent
    {α m q k r : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let pr : ℕ → ℕ := fun l => Nat.nth Nat.Prime (l - 1)
    let pk : ℕ → ℕ := fun l =>
      Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = k) (l - 1)
    let HII := fun (s : ℝ) (r n : ℕ) =>
      signedIteratedPartialSum false (alternatingGeneralizedHarmonic s) r n
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pr l : ℝ) ^ α * (HII q (r) l) ^ m) ~[atTop]
      fun x : ℕ => alternatingZeta q ^ m * (x : ℝ) ^ (α + m * (r - 1) + 1) * Real.log x ^ (α) /
        (((r - 1).factorial : ℝ) ^ m * ((α + m * (r - 1) + 1 : ℕ) : ℝ))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pr l ≤ x),
        (pr l : ℝ) ^ α * (HII q (r) l) ^ m) ~[atTop]
      fun x : ℕ => alternatingZeta q ^ m * (x : ℝ) ^ (α + m * (r - 1) + 1) /
        (((r - 1).factorial : ℝ) ^ m * ((α + m * (r - 1) + 1 : ℕ) : ℝ) *
          Real.log x ^ (m * (r - 1) + 1))) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (pk l : ℝ) ^ α * (HII q (r) l) ^ m) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * alternatingZeta q ^ m *
        (x : ℝ) ^ (α + m * (r - 1) + 1) * Real.log x ^ (α) /
        (((r - 1).factorial : ℝ) ^ m * ((α + m * (r - 1) + 1 : ℕ) : ℝ) *
          Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
        (pk l : ℝ) ^ α * (HII q (r) l) ^ m) ~[atTop]
      fun x : ℕ => alternatingZeta q ^ m *
        (x : ℝ) ^ (α + m * (r - 1) + 1) * Real.log (Real.log x) ^ ((m * (r - 1) + 1) * (k - 1)) /
        (((r - 1).factorial : ℝ) ^ m * ((k - 1).factorial : ℝ) ^ (m * (r - 1) + 1) *
          ((α + m * (r - 1) + 1 : ℕ) : ℝ) * Real.log x ^ (m * (r - 1) + 1)))
     := by
  intro pr pk HII
  obtain ⟨hS, hT⟩ := squarefree_sums hq hk hr
  obtain ⟨hP, hPT⟩ := squarefree_sums hq (by norm_num : 1 ≤ 1) hr
  have hp : (fun t : ℕ => Squarefree t ∧ t.primeFactors.card = 1) = Nat.Prime :=
    funext fun t => propext (prime_predicate t)
  refine ⟨?_, ?_, hS, hT⟩
  · simpa only [hp, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_pow,
      mul_zero, pow_zero, mul_one, one_mul] using hP
  · simpa only [hp, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_pow,
      mul_zero, pow_zero, mul_one, one_mul] using hPT


end

end MetaMathlibExt
