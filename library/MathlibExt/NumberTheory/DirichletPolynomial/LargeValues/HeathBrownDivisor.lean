/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownMajorant
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Double sums over difference sets: dilation and squaring

Write $S(L) = \sum_{t_1, t_2 \in \mathcal T} |\sum_{L \le n \le 2L} n^{i(t_1 - t_2)}|^2$. Two
arithmetic operations relate the blocks of different lengths, at the cost of the maximal number
of divisors $\tau$ of the integers involved
([Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
(not read; unverified)):

* dilation: the pairs $(dn, dm)$ with $D \le d \le 2D$ and $n, m \in [L, 2L]$ give
  $(D + 1) S(L) \le \tau \sum_{t_1, t_2} |\sum_{DL \le n \le 4DL} n^{i(t_1 - t_2)}|^2$, since
  $R_{\mathcal T}(dn/dm) = R_{\mathcal T}(n/m)$;
* squaring: by Cauchy–Schwarz over the $|\mathcal T|^2$ pairs and the majorant principle for
  the square of the block, whose coefficients are at most $\tau$,
  $S(L)^2 \le |\mathcal T|^2 \tau^2 \sum_{t_1, t_2} |\sum_{L^2 \le n \le 4L^2}
  n^{i(t_1 - t_2)}|^2$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (Theorem 1.6)][guth2024largevalues], who credit the theorem to Heath-Brown
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset

private lemma diffSum_one_eq (𝒯 : Finset ℝ) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) :
    diffSum 𝒯 s (fun _ => 1) = ∑ n ∈ s, ∑ m ∈ s, ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
  have h := diffSum_ofReal_eq 𝒯 s hs (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul] at h
  exact h

/-- **Splitting a block of ratio four.** For natural $K \ge 1$, the double sum of
$\sum_{K \le n \le 4K} n^{i(t_1 - t_2)}$ is at most $2 S(K) + 2 S(2K)$. -/
public theorem diffSum_Icc_four_le (𝒯 : Finset ℝ) (K : ℕ) (hK : 1 ≤ K) :
    diffSum 𝒯 (Icc K (4 * K)) (fun _ => 1) ≤
      2 * diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) +
        2 * diffSum 𝒯 (Icc (2 * K) (2 * (2 * K))) (fun _ => 1) := by
  have he : Icc K (4 * K) = Icc K (2 * K) ∪ Ioc (2 * K) (4 * K) := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc K (2 * K)) (Ioc (2 * K) (4 * K)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2
    omega
  rw [he]
  refine (diffSum_union_le 𝒯 hd _).trans ?_
  have hm : diffSum 𝒯 (Ioc (2 * K) (4 * K)) (fun _ => 1) ≤
      diffSum 𝒯 (Icc (2 * K) (2 * (2 * K))) (fun _ => 1) := by
    simpa using diffSum_le_of_norm_le_const (𝒯 := 𝒯) (s := Ioc (2 * K) (4 * K))
      (s' := Icc (2 * K) (2 * (2 * K))) (a := fun _ => 1)
      (fun n hn => by simp only [mem_Icc, mem_Ioc] at hn ⊢; omega)
      (fun n hn => by simp only [mem_Icc] at hn; omega) zero_le_one (fun _ _ => by simp)
  linarith

/-- **Dilation of a block.** Let $L, D \ge 1$ be natural numbers and let $\tau$ bound the
number of divisors of every integer in $[DL, 4DL]$. Then
$(D + 1) S(L) \le \tau \sum_{t_1, t_2} |\sum_{DL \le n \le 4DL} n^{i(t_1 - t_2)}|^2$. -/
public theorem diffSum_block_dilate_le (𝒯 : Finset ℝ) (L D : ℕ) (hL : 1 ≤ L) (hD : 1 ≤ D)
    {τ : ℝ} (hτ : ∀ k ∈ Icc (D * L) (4 * (D * L)), (k.divisors.card : ℝ) ≤ τ) :
    (D + 1) * diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) ≤
      τ * diffSum 𝒯 (Icc (D * L) (4 * (D * L))) (fun _ => 1) := by
  set s := Icc L (2 * L) with hs_def
  set t := Icc (D * L) (4 * (D * L)) with ht_def
  have hs : ∀ n ∈ s, 0 < n := fun n hn => by
    rw [hs_def, mem_Icc] at hn
    omega
  have hDL : 1 ≤ D * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht : ∀ n ∈ t, 0 < n := fun n hn => by
    rw [ht_def, mem_Icc] at hn
    omega
  rw [diffSum_one_eq 𝒯 s hs, diffSum_one_eq 𝒯 t ht]
  set r : ℕ × ℕ → ℝ := fun y => ‖expSum 𝒯 ((y.1 : ℝ) / y.2)‖ ^ 2 with hr
  set P := Icc D (2 * D) ×ˢ (s ×ˢ s) with hP
  set g : ℕ × ℕ × ℕ → ℕ × ℕ := fun x => (x.1 * x.2.1, x.1 * x.2.2) with hg_def
  have hg : ∀ x ∈ P, g x ∈ t ×ˢ t := by
    intro x hx
    rw [hP, mem_product, mem_product, mem_Icc, hs_def, mem_Icc, mem_Icc] at hx
    rw [mem_product, ht_def, mem_Icc, mem_Icc]
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hx
    simp only [g]
    refine ⟨⟨Nat.mul_le_mul h1 h3, ?_⟩, ⟨Nat.mul_le_mul h1 h5, ?_⟩⟩
    · calc x.1 * x.2.1 ≤ (2 * D) * (2 * L) := Nat.mul_le_mul h2 h4
        _ = 4 * (D * L) := by ring
    · calc x.1 * x.2.2 ≤ (2 * D) * (2 * L) := Nat.mul_le_mul h2 h6
        _ = 4 * (D * L) := by ring
  have h1 : ((D : ℝ) + 1) * ∑ n ∈ s, ∑ m ∈ s, ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 =
      ∑ x ∈ P, r (g x) := by
    rw [hP, sum_product]
    have hc : ∀ d ∈ Icc D (2 * D), ∑ y ∈ s ×ˢ s, r (g (d, y)) =
        ∑ n ∈ s, ∑ m ∈ s, ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := by
        have := (mem_Icc.mp hd).1
        exact_mod_cast (show d ≠ 0 by omega)
      rw [sum_product]
      refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      simp only [r, g]
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hd0]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, Nat.card_Icc]
    congr 1
    rw [show 2 * D + 1 - D = D + 1 by omega]
    push_cast
    ring
  have h2 : ∑ x ∈ P, r (g x) =
      ∑ y ∈ t ×ˢ t, ((P.filter fun x => g x = y).card : ℝ) * r y := by
    rw [← sum_fiberwise_of_maps_to' hg]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_const, nsmul_eq_mul]
  have h3 : ∀ y ∈ t ×ˢ t, ((P.filter fun x => g x = y).card : ℝ) ≤ τ := by
    intro y hy
    have hy1 : y.1 ∈ t := (mem_product.mp hy).1
    refine le_trans ?_ (hτ y.1 hy1)
    have hy0 : y.1 ≠ 0 := by have := ht y.1 hy1; omega
    exact_mod_cast card_le_card_of_injOn (fun x : ℕ × ℕ × ℕ => x.1)
      (fun x hx => by
        rw [coe_filter] at hx
        obtain ⟨_, hxy⟩ := hx
        simp only [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨⟨x.2.1, ?_⟩, hy0⟩
        rw [← hxy])
      (fun x hx x' hx' hxx' => by
        rw [coe_filter] at hx hx'
        obtain ⟨hxP, hxy⟩ := hx
        obtain ⟨hxP', hxy'⟩ := hx'
        have hx10 : x.1 ≠ 0 := by
          rw [hP, mem_product, mem_Icc] at hxP
          omega
        simp only at hxx'
        have e1 : x.1 * x.2.1 = x'.1 * x'.2.1 := by
          have := congrArg Prod.fst (hxy.trans hxy'.symm)
          simpa [g] using this
        have e2 : x.1 * x.2.2 = x'.1 * x'.2.2 := by
          have := congrArg Prod.snd (hxy.trans hxy'.symm)
          simpa [g] using this
        rw [← hxx'] at e1 e2
        have f1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx10) e1
        have f2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx10) e2
        exact Prod.ext hxx' (Prod.ext f1 f2))
  calc ((D : ℕ) + 1 : ℝ) * ∑ n ∈ s, ∑ m ∈ s, ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2
      = ∑ y ∈ t ×ˢ t, ((P.filter fun x => g x = y).card : ℝ) * r y := by rw [h1, h2]
    _ ≤ ∑ y ∈ t ×ˢ t, τ * r y :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (h3 y hy) (sq_nonneg _)
    _ = τ * ∑ n ∈ t, ∑ m ∈ t, ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
        rw [← mul_sum, sum_product]

/-- **Squaring a block.** Let $L \ge 1$ be natural and let $\tau$ bound the number of divisors
of every integer in $[L^2, 4L^2]$. Then
$S(L)^2 \le |\mathcal T|^2 \tau^2 \sum_{t_1, t_2} |\sum_{L^2 \le n \le 4L^2}
n^{i(t_1 - t_2)}|^2$. -/
public theorem sq_diffSum_block_le (𝒯 : Finset ℝ) (L : ℕ) (hL : 1 ≤ L) {τ : ℝ}
    (hτ : ∀ k ∈ Icc (L * L) (4 * (L * L)), (k.divisors.card : ℝ) ≤ τ) :
    diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) ^ 2 ≤
      (𝒯.card : ℝ) ^ 2 * τ ^ 2 * diffSum 𝒯 (Icc (L * L) (4 * (L * L))) (fun _ => 1) := by
  set s := Icc L (2 * L) with hs_def
  set t := Icc (L * L) (4 * (L * L)) with ht_def
  have hLL : 1 ≤ L * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht : ∀ n ∈ t, 0 < n := fun n hn => by
    rw [ht_def, mem_Icc] at hn
    omega
  set c : ℕ → ℂ := fun k => (((s ×ˢ s).filter fun x => x.1 * x.2 = k).card : ℂ) with hc_def
  have hmaps : ∀ x ∈ s ×ˢ s, x.1 * x.2 ∈ t := by
    intro x hx
    rw [mem_product, hs_def, mem_Icc, mem_Icc] at hx
    rw [ht_def, mem_Icc]
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
    refine ⟨Nat.mul_le_mul h1 h3, ?_⟩
    calc x.1 * x.2 ≤ (2 * L) * (2 * L) := Nat.mul_le_mul h2 h4
      _ = 4 * (L * L) := by ring
  have hsq : ∀ z : ℂ, (∑ n ∈ s, 1 * (n : ℂ) ^ z) ^ 2 = ∑ k ∈ t, c k * (k : ℂ) ^ z := by
    intro z
    rw [sq, sum_mul_sum, ← sum_product']
    have e : ∀ x ∈ s ×ˢ s, 1 * (x.1 : ℂ) ^ z * (1 * (x.2 : ℂ) ^ z) =
        (((x.1 * x.2 : ℕ) : ℂ)) ^ z := by
      intro x _
      rw [Nat.cast_mul, natCast_mul_natCast_cpow]
      ring
    rw [sum_congr rfl e]
    have hf := sum_fiberwise_of_maps_to' (g := fun x : ℕ × ℕ => x.1 * x.2) hmaps
      (fun k : ℕ => (k : ℂ) ^ z)
    rw [← hf]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_const, nsmul_eq_mul]
  have hτ0 : 0 ≤ τ := le_trans (Nat.cast_nonneg _) (hτ (L * L) (by
    rw [ht_def, mem_Icc]
    omega))
  have hc : ∀ k ∈ t, ‖c k‖ ≤ τ := by
    intro k hk
    have hk0 : k ≠ 0 := by have := ht k hk; omega
    rw [hc_def]
    simp only [Complex.norm_natCast]
    refine le_trans ?_ (hτ k hk)
    exact_mod_cast card_le_card_of_injOn (fun x : ℕ × ℕ => x.1)
      (fun x hx => by
        rw [coe_filter] at hx
        obtain ⟨_, hxy⟩ := hx
        simp only [Finset.mem_coe, Nat.mem_divisors]
        exact ⟨⟨x.2, hxy.symm⟩, hk0⟩)
      (fun x hx x' hx' hxx' => by
        rw [coe_filter] at hx hx'
        obtain ⟨hxP, hxy⟩ := hx
        obtain ⟨_, hxy'⟩ := hx'
        have hx10 : x.1 ≠ 0 := by
          rw [mem_product, hs_def, mem_Icc] at hxP
          omega
        simp only at hxx'
        have e1 : x.1 * x.2 = x'.1 * x'.2 := hxy.trans hxy'.symm
        rw [← hxx'] at e1
        exact Prod.ext hxx' (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx10) e1))
  have hD : diffSum 𝒯 t c ≤ τ ^ 2 * diffSum 𝒯 t (fun _ => 1) :=
    diffSum_le_of_norm_le_const subset_rfl ht hτ0 hc
  have hcs : diffSum 𝒯 s (fun _ => 1) ^ 2 ≤ (𝒯.card : ℝ) ^ 2 * diffSum 𝒯 t c := by
    simp only [diffSum]
    rw [← sum_product' (f := fun t₁ t₂ : ℝ =>
      ‖∑ n ∈ s, 1 * (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂))‖ ^ 2)]
    rw [← sum_product' (f := fun t₁ t₂ : ℝ =>
      ‖∑ n ∈ t, c n * (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂))‖ ^ 2)]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    rw [card_product]
    push_cast
    congr 1
    · ring
    · refine sum_congr rfl fun p _ => ?_
      rw [← pow_mul, show 2 * 2 = 2 * 2 from rfl, pow_mul, ← norm_pow, hsq]
  calc diffSum 𝒯 s (fun _ => 1) ^ 2 ≤ (𝒯.card : ℝ) ^ 2 * diffSum 𝒯 t c := hcs
    _ ≤ (𝒯.card : ℝ) ^ 2 * (τ ^ 2 * diffSum 𝒯 t (fun _ => 1)) := by gcongr
    _ = _ := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
