/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.RamseyTuranK4.Cloud
public import MathlibExt.GraphTheory.RamseyTuranK4.Densified
import MathlibExt.GraphTheory.RamseyTuranK4.Retention
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reaching the critical edge count

Cross edges suffice for densification: keeping a fraction of each side retains at least the
square of that fraction of its cross edges. The surplus absorbs a possible odd vertex.
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem boost {m k d b δ retained e : ℝ} (hm : 1 ≤ m) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hkm : k + d = m) (hδ : 0 ≤ δ) (hδm : 1 ≤ δ * m)
    (hreserve : 6 * δ * m ≤ d) (hkeep : (1 / 2 - 2 * δ) * k ^ 2 ≤ retained)
    (he : m ^ 2 + retained ≤ e + k ^ 2) : (2 * m + b) ^ 2 / 8 ≤ e := by
  have hsq : k ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hk (by linarith) 2
  have hgain : m * d / 2 ≤ m ^ 2 / 2 - k ^ 2 / 2 := by
    rw [← hkm]; nlinarith only [mul_nonneg hk hd]
  have hs : m ^ 2 / 2 + m ≤ e := by
    nlinarith only [hkeep, he, hgain, mul_le_mul_of_nonneg_left hsq hδ,
      mul_le_mul_of_nonneg_right hreserve (by linarith : 0 ≤ m),
      mul_le_mul_of_nonneg_right hδm (by linarith : 0 ≤ m)]
  have hodd : (2 * m + b) ^ 2 ≤ (2 * m + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith only [hodd, hs, hm]

open Classical in
/-- **Finite critical-density construction.** Let $m,h$ be positive integers, $b\in\{0,1\}$,
$4/h\le\mu\le1/4$, and $0<\delta\le1/40$. Suppose $4\mu\sqrt h\le\delta$,
$\exp(-\mu h/4)\le\delta$, and $(2h^2+1)^h\le\delta m$. There is a four-clique-free graph
on $n=2m+b$ vertices with at least $n^2/8$ edges and independence number at most $12\delta m$. -/
public theorem finite_lower {m b h : ℕ} (hm : 0 < m) (hb : b ≤ 1) (hh : 0 < h) {μ δ : ℝ}
    (hlo : 4 / h ≤ μ) (hhi : μ ≤ 1 / 4) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 40)
    (hcap : 4 * μ * √h ≤ δ) (hind : Real.exp (-μ * h / 4) ≤ δ)
    (hM : ((2 * h ^ 2 + 1) ^ h : ℕ) ≤ δ * m) :
    ∃ G : SimpleGraph (Fin (2 * m + b)), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ 12 * δ * m ∧ ((2 * m + b : ℕ) : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card := by
  classical
  let M := (2 * h ^ 2 + 1) ^ h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMpos : 0 < M := by dsimp [M]; positivity
  have h₁ : 1 ≤ δ * m := (show (1 : ℝ) ≤ M by exact_mod_cast hMpos).trans hM
  have hNm : M ≤ m := by
    exact_mod_cast hM.trans (mul_le_of_le_one_left hm'.le (by linarith))
  obtain ⟨p, hdeg, hdiam⟩ := exists_spherical_sample hh hlo hhi hNm
  let d := ⌈6 * δ * m⌉₊
  have hdlo : 6 * δ * m ≤ d := Nat.le_ceil _
  have hdhi : (d : ℝ) ≤ 6 * δ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hdm : d ≤ m := by
    exact_mod_cast (show (d : ℝ) ≤ m by
      nlinarith only [hdhi, h₁, mul_le_mul_of_nonneg_right hδ₁ hm'.le])
  let k := m - d
  have hk : k ≤ m := Nat.sub_le ..
  let R (i j : Fin m) := dist (p i) (p j) < √2 - μ
  have he₀ : (1 / 2 - 2 * δ) * (m : ℝ) ^ 2 ≤ #(Rel.interedges R univ univ) := by
    have hl (i : Fin m) : (1 / 2 - 2 * δ) * m ≤ (#{j | R i j} : ℝ) := by
      have hd := hdeg (p i)
      change _ ≤ (#{j | R i j} : ℝ) at hd
      linarith only [hd, hM, mul_le_mul_of_nonneg_right hcap hm'.le]
    have hs := sum_le_sum (s := (univ : Finset (Fin m))) fun i _ ↦ hl i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    simp only [Rel.interedges, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] at hs ⊢
    linarith only [hs]
  obtain ⟨s, t, hs, ht, hret⟩ := exists_dense_subpair hm hk R
  have hμ : 0 < μ := (div_pos (by norm_num : (0 : ℝ) < 4) (Nat.cast_pos.mpr hh)).trans_le hlo
  obtain ⟨G, hg, hi, he⟩ := exists_densified_graph (b := b) p μ s t hs ht hμ hhi hdiam
  refine ⟨G, hg, ?_, ?_⟩
  · rw [show m - k = d by dsimp [k]; omega] at hi
    have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    nlinarith only [hi, hdhi, h₁, hb', mul_le_mul_of_nonneg_left hind hm'.le]
  · have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have hkm : (k : ℝ) + d = m := by exact_mod_cast Nat.sub_add_cancel hdm
    have hret' : (k : ℝ) ^ 2 * #(Rel.interedges R univ univ) ≤
        (m : ℝ) ^ 2 * #(Rel.interedges R s t) := by exact_mod_cast hret
    have hkeep : (1 / 2 - 2 * δ) * (k : ℝ) ^ 2 ≤ #(Rel.interedges R s t) := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm')
      linarith only [hret', mul_le_mul_of_nonneg_left he₀ (sq_nonneg (k : ℝ))]
    have he' : (m : ℝ) ^ 2 + #(Rel.interedges R s t) ≤ #G.edgeFinset + (k : ℝ) ^ 2 := by
      exact_mod_cast he
    push_cast
    exact boost (by exact_mod_cast hm) (Nat.cast_nonneg _) hb' (Nat.cast_nonneg k)
      (Nat.cast_nonneg d) hkm hδ.le h₁ hdlo hkeep he'

end MathlibExt.GraphTheory.RamseyTuranK4
