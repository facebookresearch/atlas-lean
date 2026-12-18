/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace InformationTheory

open Finset

private theorem shell_card {n : ℕ} (x : Fin n → Bool) (r : ℕ) :
    (univ.filter fun y => hammingDist x y = r+1).card = n.choose (r+1) := by
  classical
  have he : (univ.filter fun y => hammingDist x y = r+1) =
      Hamming.ball x (r+1) \ Hamming.ball x r := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, Hamming.mem_ball]; omega
  rw [he, card_sdiff_of_subset (fun y hy => Hamming.mem_ball.mpr
    ((Hamming.mem_ball.mp hy).trans r.le_succ)), Hamming.card_ball, Hamming.card_ball]
  simp only [Fintype.card_fin, Fintype.card_bool, Nat.reduceSub, one_pow, mul_one, sum_range_succ]
  omega

/-- **Assouad's bit-error bound on a Hamming shell.** For two binary words of length $n>0$
with arbitrary input law and decoding channel, the expected fraction of disagreeing bits is
at least $\binom{n-1}{s-1}$ times the smallest conditional confusion probability among
ordered pairs at Hamming distance $s$, for $1\le s\le n$. At $s=1$ this is the minimum
neighbor-confusion bound. No uniformity or independence assumption is made on either word.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of 16 August 2024, §19.6, Theorems 19.19–19.20, p. 390, (19.34)–(19.35).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hamming_shell_bitError_lower (k r : ℕ) (hr : r ≤ k)
    (p : PMF (Fin (k+1) → Bool)) (W : (Fin (k+1) → Bool) → PMF (Fin (k+1) → Bool)) :
    let m := sInf {z : ℝ | ∃ x y, hammingDist x y = r+1 ∧ z = (W x y).toReal}
    (∃ x y, hammingDist x y = r+1 ∧ m = (W x y).toReal) ∧
    (k.choose r : ℝ) * m ≤
      (∑ x, (p x).toReal * ∑ y, (W x y).toReal * hammingDist x y) / (k+1) := by
  classical
  let m := sInf {z : ℝ | ∃ x y, hammingDist x y = r+1 ∧ z = (W x y).toReal}
  constructor
  · let S := univ.filter fun t : (Fin (k+1) → Bool) × (Fin (k+1) → Bool) =>
      hammingDist t.1 t.2 = r+1
    let vals := S.image fun t => (W t.1 t.2).toReal
    have hset : {z : ℝ | ∃ x y, hammingDist x y = r+1 ∧ z = (W x y).toReal} = ↑vals := by
      ext z
      simp [vals, S, Prod.exists, eq_comm]
    let x : Fin (k+1) → Bool := fun _ => false
    have hc := shell_card x r
    have hs := Finset.card_pos.mp (hc.symm ▸ Nat.choose_pos (Nat.succ_le_succ hr))
    obtain ⟨y,hy⟩ := hs
    have hv : vals.Nonempty := ⟨_, mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩⟩
    change m ∈ {z : ℝ | ∃ x y, hammingDist x y = r+1 ∧ z = (W x y).toReal}
    rw [hset]
    dsimp only [m]; rw [hset, (Finset.isLeast_min' vals hv).csInf_eq]
    exact Finset.min'_mem _ _
  · have hrow (x : Fin (k+1) → Bool) : (((k+1).choose (r+1) : ℕ) : ℝ) * (m * (r+1)) ≤
        ∑ y, (W x y).toReal * hammingDist x y := by
      let s := univ.filter fun y => hammingDist x y = r+1
      calc _ = ∑ _y ∈ s, m * (r+1) := by simp [s, shell_card, nsmul_eq_mul]
           _ ≤ ∑ y ∈ s, (W x y).toReal * hammingDist x y := by
             refine sum_le_sum fun y hy => ?_
             have he := (mem_filter.mp hy).2
             rw [he, Nat.cast_add, Nat.cast_one]
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact csInf_le ⟨0, fun z ⟨a,b,_,h⟩ => h ▸ ENNReal.toReal_nonneg⟩ ⟨x,y,he,rfl⟩
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity)
    have hm : ∑ x, (p x).toReal = 1 := by
      have h : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
      rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), h]; simp
    have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (hrow x)
      (ENNReal.toReal_nonneg (a := p x))
    rw [← sum_mul, hm, one_mul] at h
    have hc : (k+1 : ℝ) * k.choose r = ((k+1).choose (r+1) : ℕ) * (r+1 : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k r
    apply (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
    change k.choose r * m * (k+1) ≤ _
    linarith only [h, congrArg (· * m) hc]

end InformationTheory
