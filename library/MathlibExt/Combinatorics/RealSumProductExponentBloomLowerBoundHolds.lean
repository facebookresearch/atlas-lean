/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RealSumProductExponent
import MathlibExt.Combinatorics.RealSumProductExponentRudnevStevensLowerBoundHolds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bloom's lower bound for the real sum-product exponent

Split a positive set at the median of its product weights. The slope estimate on the
lower half gives a weight that works throughout the upper half. Applying the incidence
bound to the latter and eliminating the weight gives the exponent `1270 / 951`.
-/

namespace MathlibExt.Combinatorics.RealSumProductExponentWanted

open Finset Filter
open scoped Pointwise

private lemma exists_lower_half (A : Finset ℝ) (w : ℝ → ℕ) :
    ∃ V ⊆ A, V.card = A.card / 2 ∧ ∀ b ∈ V, ∀ a ∈ A \ V, w b ≤ w a := by
  obtain ⟨Q, hQ⟩ := exists_subset_card_eq (Nat.div_le_self A.card 2)
  have hne : (A.powersetCard (A.card / 2)).Nonempty := ⟨Q, mem_powersetCard.mpr hQ⟩
  obtain ⟨V, hV, hmin⟩ := exists_min_image _ (fun S : Finset ℝ => ∑ z ∈ S, w z) hne
  obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hV
  refine ⟨V, hsub, hsize, ?_⟩
  intro b hb a ha
  obtain ⟨ha, hout⟩ := mem_sdiff.mp ha
  have hnot : a ∉ V.erase b := fun h => hout (mem_of_mem_erase h)
  have hs : insert a (V.erase b) ∈ A.powersetCard (A.card / 2) := by
    refine mem_powersetCard.mpr ⟨insert_subset ha ((erase_subset _ _).trans hsub), ?_⟩
    rw [card_insert_of_notMem hnot, card_erase_add_one hb, hsize]
  have h := hmin _ hs
  rw [sum_insert hnot, ← add_sum_erase _ _ hb] at h
  exact Nat.le_of_add_le_add_right h

private lemma eliminate_weight {n w h c l p s : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hl : 0 ≤ l) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hlo : n ^ 38 ≤ h * l ^ 15 * p ^ 9 * s ^ 16 * w ^ 2)
    (hhi : n ^ 41 * w ^ 33 ≤ c * l ^ 20 * n ^ 33 * p ^ 44 * s ^ 19) :
    n ^ 1270 ≤ h ^ 33 * c ^ 2 * l ^ 535 * p ^ 385 * s ^ 566 := by
  apply le_of_mul_le_mul_left _ (show 0 < n ^ 66 * w ^ 66 by positivity)
  calc
    _ = (n ^ 38) ^ 33 * (n ^ 41 * w ^ 33) ^ 2 := by ring
    _ ≤ (h * l ^ 15 * p ^ 9 * s ^ 16 * w ^ 2) ^ 33 *
        (c * l ^ 20 * n ^ 33 * p ^ 44 * s ^ 19) ^ 2 := by gcongr
    _ = _ := by ring

private lemma bloom_finite_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset ℝ, 12 ≤ S.card →
      (S.card : ℝ) ^ 1270 ≤ K * (Nat.log 2 S.card + 1 : ℝ) ^ 535 *
        (sumProductMaxCard S : ℝ) ^ 951 := by
  obtain ⟨D, hD, hlower⟩ := exists_productWeight_lower_bound
  obtain ⟨C, hC, hupper⟩ := exists_productWeight_upper_bound
  let q : ℝ := 9
  have hq : 0 < q := by norm_num [q]
  let K₁ := (q ^ 6 * D) ^ 212
  let K₂ := (q ^ 38 * D) ^ 33 * (q ^ 41 * C) ^ 2
  have hK₁ : 0 < K₁ := by unfold K₁; positivity
  have hK₂ : 0 < K₂ := by unfold K₂; positivity
  refine ⟨max K₁ K₂, by positivity, ?_⟩
  intro S hS
  obtain ⟨A, hpos, hsize, hAS, hmax, hsub⟩ := hlower S (by omega)
  let w := productWeight A (A * A)
  obtain ⟨V, hVA, hhalf, horder⟩ := exists_lower_half A w
  let H := A \ V
  have hHA : H ⊆ A := sdiff_subset
  have hpart : H.card + V.card = A.card := card_sdiff_add_card_eq_card hVA
  have hV : 2 ≤ V.card := by omega
  have hH : H.Nonempty := card_pos.mp (by omega)
  let n : ℝ := S.card
  let l : ℝ := Nat.log 2 S.card + 1
  let p : ℝ := (A * A).card
  let s : ℝ := (A + A).card
  let M : ℝ := sumProductMaxCard S
  have hn : 1 ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 1 ≤ S.card)
  have hl : 1 ≤ l := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hM : 1 ≤ M := by
    have hne : S.Nonempty := card_pos.mp (by omega)
    have hm : S.card ≤ sumProductMaxCard S := by
      rw [sumProductMaxCard_eq]
      exact (card_le_card_add_left hne).trans (le_max_left _ _)
    exact hn.trans (Nat.cast_le.mpr hm)
  rw [sumProductMaxCard_eq A] at hmax
  have hpM : p ≤ M := Nat.cast_le.mpr ((le_max_right _ _).trans hmax)
  have hsM : s ≤ M := Nat.cast_le.mpr ((le_max_left _ _).trans hmax)
  have hnV : n ≤ q * V.card := by
    dsimp only [n, q]; exact_mod_cast (by omega : S.card ≤ 9 * V.card)
  have hpV : ((V * V).card : ℝ) ≤ p := Nat.cast_le.mpr (card_le_card (mul_subset_mul hVA hVA))
  have hsV : ((V + V).card : ℝ) ≤ s := Nat.cast_le.mpr (card_le_card (add_subset_add hVA hVA))
  have hlog {U : Finset ℝ} (hUA : U ⊆ A) : (Nat.log 2 U.card + 1 : ℝ) ≤ l :=
    add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right ((card_le_card hUA).trans hAS))) _
  have hlV := hlog hVA
  change n ^ 1270 ≤ max K₁ K₂ * l ^ 535 * M ^ 951
  rcases hsub V hVA hV with hsmall | ⟨b, hb, hlarge⟩
  · have h : n ^ 6 ≤ q ^ 6 * D * l ^ 2 * M ^ 4 := by
      calc
        _ ≤ (q * V.card) ^ 6 := pow_le_pow_left₀ (by positivity) hnV _
        _ ≤ q ^ 6 * (D * p ^ 2 * l ^ 2 * s ^ 2) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hsmall.trans (by gcongr)) (by positivity)
        _ ≤ q ^ 6 * (D * M ^ 2 * l ^ 2 * M ^ 2) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ n ^ 1272 := pow_le_pow_right₀ hn (by decide)
      _ = (n ^ 6) ^ 212 := by ring
      _ ≤ (q ^ 6 * D * l ^ 2 * M ^ 4) ^ 212 := pow_le_pow_left₀ (by positivity) h _
      _ = K₁ * l ^ 424 * M ^ 848 := by simp only [K₁, mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ _ := by gcongr <;> first | exact le_max_left _ _ | decide
  · let T : ℝ := w b
    have hlo : n ^ 38 ≤ q ^ 38 * D * l ^ 15 * p ^ 9 * s ^ 16 * T ^ 2 := by
      calc
        _ ≤ (q * V.card) ^ 38 := pow_le_pow_left₀ (by positivity) hnV _
        _ ≤ q ^ 38 * (D * l ^ 15 * p ^ 9 * s ^ 16 * T ^ 2) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hlarge.trans (by gcongr)) (by positivity)
        _ = _ := by ring
    have hn' := zero_lt_one.trans_le hn
    have hT : 0 < T := by
      refine lt_of_le_of_ne (Nat.cast_nonneg _) ?_
      intro hz
      rw [← hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hlo
      exact (pow_pos hn' 38).not_ge hlo
    have hu := hupper A H hpos hHA hH T hT (fun a ha => Nat.cast_le.mpr (horder b hb a ha))
    have hnH : n ≤ q * H.card := by
      dsimp only [n, q]; exact_mod_cast (by omega : S.card ≤ 9 * H.card)
    have hlH := hlog hHA
    have hsH : ((H + H).card : ℝ) ≤ s := Nat.cast_le.mpr (card_le_card (add_subset_add hHA hHA))
    have hnA : (A.card : ℝ) ≤ n := Nat.cast_le.mpr hAS
    have hhi : n ^ 41 * T ^ 33 ≤ q ^ 41 * C * l ^ 20 * n ^ 33 * p ^ 44 * s ^ 19 := by
      calc
        _ ≤ (q * H.card) ^ 41 * T ^ 33 := by gcongr
        _ = q ^ 41 * ((H.card : ℝ) ^ 41 * T ^ 33) := by rw [mul_pow, mul_assoc]
        _ ≤ q ^ 41 * (C * l ^ 20 * n ^ 33 * p ^ 44 * s ^ 19) :=
          mul_le_mul_of_nonneg_left (hu.trans (by gcongr)) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ K₂ * l ^ 535 * p ^ 385 * s ^ 566 :=
        eliminate_weight hn' hT (zero_le_one.trans hl) hp (by positivity) hlo hhi
      _ ≤ max K₁ K₂ * l ^ 535 * M ^ 385 * M ^ 566 := by gcongr; exact le_max_right _ _
      _ = _ := by rw [mul_assoc, ← pow_add]

private lemma bloom_of_finite_bound {K : ℝ} (hK : 0 < K)
    (hbound : ∀ S : Finset ℝ, 12 ≤ S.card →
      (S.card : ℝ) ^ 1270 ≤ K * (Nat.log 2 S.card + 1 : ℝ) ^ 535 *
        (sumProductMaxCard S : ℝ) ^ 951) : bloomLowerBound := by
  change (1270 : ℝ) / 951 ≤ sumProductExponent
  rw [sumProductExponent_eq_liminf_add_two, liminf_nat_add sumProductLevelMinimum 2]
  apply (le_liminf_iff' sumProductLevelMinimum_isBoundedUnder_le.isCoboundedUnder_ge
    sumProductLevelMinimum_isBoundedUnder_ge).2
  intro t ht
  have hδ : 0 < 1270 - 951 * t := by linarith
  let c := 2 / Real.log 2
  have hc : 0 < c := by unfold c; positivity
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (535 : ℕ) hδ).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < (K * c ^ 535)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop 12, hsmall] with n hn hlog
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn₁ : (1 : ℝ) < n := one_lt_two.trans_le hn'
  have hn₀ := zero_lt_one.trans hn₁
  have hln := Real.log_pos hn₁
  let l : ℝ := Nat.log 2 n + 1
  have hl : 0 < l := by dsimp [l]; positivity
  have hbin : l ≤ c * Real.log n := by
    have hb := Real.natLog_le_logb n 2
    have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
    norm_num only [Real.logb, Nat.cast_ofNat] at hb
    unfold l c
    apply (add_le_add_left hb 1).trans
    field_simp
    linarith
  have hloss : K * l ^ 535 ≤ (n : ℝ) ^ (1270 - 951 * t) := by
    calc
      _ ≤ K * (c * Real.log n) ^ 535 := by gcongr
      _ = K * c ^ 535 * Real.log n ^ 535 := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        rw [← le_inv_mul_iff₀ (by positivity : 0 < K * c ^ 535)]
        simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hln.le _), abs_of_nonneg (Real.rpow_nonneg hn₀.le _)] using hlog
  obtain ⟨A, hA, hmin⟩ := (sumProductLevelMinimum_isLeast n).1
  have hb := hbound A (by omega)
  rw [hA] at hb
  have hM : 0 < (sumProductMaxCard A : ℝ) := by
    have ha : A.Nonempty := card_pos.mp (by omega)
    rw [sumProductMaxCard_eq]
    exact_mod_cast ha.card_pos.trans_le ((card_le_card_add_left ha).trans (le_max_left _ _))
  have h := Real.log_le_log (pow_pos hn₀ 1270) (hb.trans
    (mul_le_mul_of_nonneg_right hloss (pow_nonneg hM.le _)))
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow hn₀,
    Real.log_pow] at h
  rw [hmin, sumProductRatio_eq, hA, le_div_iff₀ hln]
  push_cast at h
  linarith only [h]

/--
**Bloom's lower bound for the real sum-product exponent.** The real sum-product exponent $C$ is
at least $1270/951$. Here, for a finite set $A \subset \mathbb{R}$, $A + A$ and $A \cdot A$ are
the sets of sums $a + b$ and products $ab$ with $a, b \in A$, and
$M(A) = \max(|A + A|, |A \cdot A|)$; for $n \ge 2$, $m(n)$ is the minimum of
$\log M(A) / \log |A|$ over all $A \subset \mathbb{R}$ with $|A| = n$; and
$C = \liminf_{n \to \infty} m(n)$.

Optimization Problems 84b lists this lower bound as Bloom 2025; Bloom's history of the
sum-product problem attributes it to Bloom, Control and its applications in additive
combinatorics. It also follows from Cushman's larger lower bound $4/3 + 10/4407$.

Source: Paul Erdős and Endre Szemerédi, On sums and products of integers, Studies in Pure
Mathematics (1983), 213-218, https://doi.org/10.1007/978-3-0348-5438-2_19; György Elekes, On the
number of sums and products, Acta Arithmetica 81 (1997), no. 4, 365-367,
https://doi.org/10.4064/aa-81-4-365-367; József Solymosi, On the number of sums and products,
Bulletin of the London Mathematical Society 37 (2005), no. 4, 491-494,
https://doi.org/10.1112/S0024609305004261; József Solymosi, Bounding multiplicative energy by
the sumset, Advances in Mathematics 222 (2009), no. 2, 402-408,
https://doi.org/10.1016/j.aim.2009.04.006; Misha Rudnev and Sophie Stevens, An update on the
sum-product problem, Mathematical Proceedings of the Cambridge Philosophical Society 173 (2022),
no. 2, 411-430, https://arxiv.org/abs/2005.11145; Thomas F. Bloom, A history of the sum-product
problem, https://thomasbloom.org/notes/sumproduct.html; Adam Cushman, A note on the sum-product
problem and the convex sumset problem, arXiv:2512.13849 (2025),
https://arxiv.org/abs/2512.13849; Thomas F. Bloom, Will Sawin, Carl Schildkraut, and Dmitrii
Zhelezov, The sum-product conjecture is false for real numbers, arXiv:2605.28781 (2026),
https://arxiv.org/abs/2605.28781; Optimization Problems, record 84b, Sum-product exponent for
the reals, tables of known upper and lower bounds (source commit
2c1968cd520b60f1cf3cf50749f7285e800e4e15),
https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/84b.md.
Moved from `OpenConjectures/Combinatorics/RealSumProductExponent`.
-/
public theorem bloomLowerBound_holds : bloomLowerBound := by
  obtain ⟨K, hK, hbound⟩ := bloom_finite_bound
  exact bloom_of_finite_bound hK hbound

end MathlibExt.Combinatorics.RealSumProductExponentWanted
