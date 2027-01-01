/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.FiniteGibbs
public import MathlibExt.Combinatorics.Erdos625.GaussianSelection
import Mathlib.Tactic

namespace DiscreteGaussian

open Finset Real

private noncomputable abbrev prob (a j : ℕ) (u : ℝ) (i : ℕ) := finiteProbability a j u (j+i)
private noncomputable abbrev tilt (j : ℕ) (u : ℝ) := exp (u - log 2 / 2 * (2 * j + 1 : ℝ))
private noncomputable abbrev c := log 2 / 2

private theorem nonneg_p (a j : ℕ) (u : ℝ) (i : ℕ) : 0 ≤ prob a j u i := by
  have h : 0 ≤ finitePartition a j u := sum_nonneg (fun _ _ => by positivity)
  dsimp only [prob, finiteProbability]; split_ifs <;> positivity

private theorem first_pos {a j : ℕ} (ha : j < a) (u : ℝ) : 0 < prob a j u 0 := by
  obtain ⟨_, _, h⟩ := finiteProbability_log_lower j (show 0 < |u| + 1 by positivity)
  exact (h a j u ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    (mem_Ico.mpr ⟨le_rfl, ha⟩)).1

private theorem adjacent {a j i : ℕ} (u : ℝ) (hi : j + i + 1 < a) :
    prob a j u (i + 1) = prob a j u i * ((a - (j + i) : ℕ) / (a : ℝ)) * (tilt j u / 2 ^ i) := by
  let h := j+i
  have h₀ : j+i ∈ Ico j a := mem_Ico.mpr ⟨by omega, by omega⟩
  have h₁ : j+(i+1) ∈ Ico j a := mem_Ico.mpr ⟨by omega, by omega⟩
  have hx : exp (u * ((h+1 : ℕ) : ℝ) - c * ((h+1 : ℕ) : ℝ)^2) =
      exp (u*h - c*(h : ℝ)^2) * tilt j u / (2 : ℝ)^i := by
    unfold tilt
    rw [← exp_log (by positivity : (0 : ℝ) < (2 : ℝ)^i), log_pow, ← exp_add, ← exp_sub]
    apply congrArg exp; dsimp only [h, c]; push_cast; ring
  simp only [prob, finiteProbability, ite_eq_left h₀, ite_eq_left h₁]
  rw [← Nat.add_assoc]
  change (a.descFactorial (h+1) / (a : ℝ)^(h+1) * exp (u * ((h+1 : ℕ) : ℝ) - c * _) /
    finitePartition a j u) = _
  rw [hx, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]; dsimp only [h]; ring

private noncomputable def weight : ℕ → ℝ
  | 0 => 421/5000 | 1 => 2901/5000 | 2 => 2401/2500 | 3 => 14289/10000 | 4 => 10071/5000
  | 5 => 13559/5000 | 6 => 35039/10000 | 7 => 546/125 | 8 => 26413/5000 | 9 => 15577/2500
  | 10 => 72001/10000 | 11 => 204/25 | _ + 12 => 0

private theorem lower_steps (i : ℕ) : 0 ≤ weight i ∧
    weight i ≤ (i : ℝ) - 71/25 + (126/25) / 2^i * weight (i+1) := by
  by_cases h : i < 12
  · interval_cases i <;> norm_num [weight]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_comm 12 t, show t+12+1=(t+1)+12 by omega]
    simp only [weight, mul_zero, add_zero, Nat.cast_add, Nat.cast_ofNat]; constructor <;> linarith

/-- **Initial ratio bound from the corrected Gibbs mean.** Suppose $a\ge10000$, $j\le2$, and
the normalized factorially corrected Gaussian weights on $j\le i<a$ have mean at most
$j+71/25$. After shifting the indices down by $j$, consecutive weights satisfy
$p_{i+1}\le (101/20)2^{-i}p_i$ for all $i\ge0$, with weights beyond the interval zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The explicit ratio and selection bounds for the factorially corrected law are derived here. -/
public theorem finiteProbability_ratio_bound {a j : ℕ} (ha : 10000 ≤ a) (hj : j ≤ 2) (u : ℝ)
    (hm : (∑ i ∈ range (a - j), ((i : ℝ) - 71 / 25) * finiteProbability a j u (j + i)) ≤ 0) :
    ∀ i : ℕ, finiteProbability a j u (j + (i + 1)) ≤
      ((101 / 20 : ℝ) / 2 ^ i) * finiteProbability a j u (j + i) := by
  let p := prob a j u
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have htilt : tilt j u ≤ 101/20 := by
    by_contra! ht
    have step (i : ℕ) : weight i * p i ≤ ((i : ℝ) - 71/25) * p i + weight (i+1) * p (i+1) := by
      by_cases h : i < 11
      · have hi : j+i+1 < a := by omega
        have hfac : 126/25 ≤ ((a-(j+i) : ℕ) / (a : ℝ)) * tilt j u := by
          have hh : (126/25 : ℝ)*a ≤ ((a-(j+i) : ℕ) : ℝ)*(101/20) := by
            rw [Nat.cast_sub (by omega : j+i ≤ a), Nat.cast_add]
            linarith only [show (10000 : ℝ) ≤ a by exact_mod_cast ha,
              show (j : ℝ) ≤ 2 by exact_mod_cast hj,
              show (i : ℝ) ≤ 10 by exact_mod_cast (by omega : i ≤ 10)]
          rw [div_mul_eq_mul_div, le_div_iff₀ ha']
          exact hh.trans (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _))
        have he : (126/25 : ℝ) / 2^i * p i ≤ p (i+1) := by
          rw [show p (i+1) = _ from adjacent u hi]
          apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac (by positivity))
            (nonneg_p a j u i)).trans_eq; ring
        nlinarith only [mul_le_mul_of_nonneg_right (lower_steps i).2 (nonneg_p a j u i),
          mul_le_mul_of_nonneg_left he (lower_steps (i+1)).1]
      · have hz : weight (i+1) = 0 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 11 ≤ i)
          rw [show 11+k+1=k+12 by omega]; rfl
        have hh := (lower_steps i).2; rw [hz, mul_zero, add_zero] at hh
        rw [hz, zero_mul, add_zero]; exact mul_le_mul_of_nonneg_right hh (nonneg_p a j u i)
    have hs := sum_le_sum (s := range (a-j)) (fun i _ => (sub_le_iff_le_add).mpr (step i))
    have htel := sum_range_sub (fun i => weight i * p i) (a-j)
    simp only [sum_sub_distrib] at hs htel
    have hz : weight (a-j) = 0 := by
      obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le (by omega : 12 ≤ a-j)
      rw [he, Nat.add_comm]; rfl
    rw [hz, zero_mul, zero_sub] at htel
    have hfirst : 0 < weight 0 * p 0 := mul_pos (by norm_num [weight]) (first_pos (by omega) u)
    linarith only [hs, htel, hm, hfirst]
  intro i
  by_cases hi : j+i+1 < a
  · have hfrac : (a-(j+i) : ℕ) / (a : ℝ) ≤ 1 :=
      (div_le_one ha').mpr (Nat.cast_le.mpr (Nat.sub_le ..))
    rw [show finiteProbability a j u (j+(i+1)) = _ from adjacent u hi]
    have h2 : 0 < (2 : ℝ)^i := by positivity
    have hh := mul_le_mul hfrac (div_le_div_of_nonneg_right htilt h2.le)
      (div_nonneg (exp_pos _).le h2.le) zero_le_one
    rw [one_mul] at hh
    simpa only [mul_assoc, mul_comm ((101/20 : ℝ) / 2^i)] using
      mul_le_mul_of_nonneg_left hh (nonneg_p a j u i)
  · have hz : j+(i+1) ∉ Ico j a := fun h => hi (mem_Ico.mp h).2
    rw [finiteProbability, ite_eq_right hz]
    exact mul_nonneg (by positivity) (nonneg_p a j u i)

/-- **Entropy of selections from a corrected Gibbs law.** For $a\ge10000$ and $j\le2$,
let the corrected Gibbs probabilities on $j\le i<a$ have sum one and mean $T\le j+71/25$.
For every fractional selection $0\le f_i\le p_i$, with mass $x=\sum f_i$,
$(347/1000)\sum(i-T)f_i\le -x\log x$, with value zero on the right for an empty selection.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The explicit ratio and selection bounds for the factorially corrected law are derived here. -/
public theorem finiteProbability_selection {a j : ℕ} (ha : 10000 ≤ a) (hj : j ≤ 2) (u T : ℝ)
    (hs : ∑ i ∈ Ico j a, finiteProbability a j u i = 1)
    (hm : ∑ i ∈ Ico j a, (i : ℝ) * finiteProbability a j u i = T)
    (ht : T ≤ j + 71 / 25) (f : ℕ → ℝ) (hf : ∀ i ∈ Ico j a,
      0 ≤ f i ∧ f i ≤ finiteProbability a j u i) :
    347 / 1000 * ∑ i ∈ Ico j a, ((i : ℝ) - T) * f i ≤ negMulLog (∑ i ∈ Ico j a, f i) := by
  let N := a - j
  let p := prob a j u
  let g (i : ℕ) := f (j+i)
  rw [sum_Ico_eq_sum_range] at hs hm
  change ∑ i ∈ range N, p i = 1 at hs
  simp only [Nat.cast_add, add_mul, sum_add_distrib, ← mul_sum] at hm
  change (j : ℝ) * (∑ i ∈ range N, p i) + (∑ i ∈ range N, (i : ℝ)*p i) = T at hm
  rw [hs, mul_one] at hm
  have hz : (∑ i ∈ range N, ((i : ℝ)-71/25)*p i) ≤ 0 := by
    simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum, hs, mul_one]; linarith only [ht, hm]
  have hg (i : ℕ) (hi : i < N) := hf (j+i) (mem_Ico.mpr ⟨by omega, by dsimp [N] at hi; omega⟩)
  have h := selection_entropy_bound N p g (nonneg_p a j u)
    (finiteProbability_ratio_bound ha hj u hz) hs hg
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  simp only [Nat.cast_add, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change 347/1000 * ((j : ℝ) * (∑ i ∈ range N, g i) + (∑ i ∈ range N, (i : ℝ)*g i) -
    T * (∑ i ∈ range N, g i)) ≤ _
  apply le_trans _ h
  nlinarith only [congrArg (fun t => t * ∑ i ∈ range N, g i) hm]

end DiscreteGaussian
