/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Fintype.Lattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The Gilbert–Varshamov bound for binary linear codes

A binary linear code of length `n` and minimum weight at least `D` whose dimension is maximal is
covering: every word lies within distance `D - 1` of a codeword, since otherwise the span of the
code and that word would be a larger such code. Counting gives `2 ^ n ≤ 2 ^ k · Vol(n, D - 1)`,
where `k` is the dimension. With the entropy bound on the volume of a Hamming ball this gives,
for every `ε > 0`, a `δ₀ > 0` and binary linear codes of every length `n` with dimension at least
`(1 - ε) n` and minimum weight at least `δ₀ n`.

* `exists_submodule_covering`: a binary linear code of minimum weight at least `D` covering
  `𝔽₂^n` with balls of radius `D - 1`.
* `two_pow_le_two_pow_finrank_mul`: the counting form `2 ^ n ≤ 2 ^ k ∑_{i < D} C(n, i)`.
* `exists_linear_code_rate_dist`: the rate form.

The covering argument is the one of `GilbertVarshamov.biUnion_ball_eq_univ_of_maximal` and
`GilbertVarshamov.exists_code_pow_le_card_mul_sum` in `GilbertVarshamov.lean`, which are stated
for codes given as finsets of words, not for linear codes. The linear form is
`Cslib.CodingTheory.GilbertVarshamov.exists_linearCode_finrank_eq` in `CSLibExt`, which a
`MathlibExt` module cannot import; it is therefore proved again here, for binary submodules.

## References

* R. R. Varshamov, *Estimate of the number of signals in error correcting codes*, Dokl. Akad.
  Nauk SSSR 117 (1957), 739–741 (not read; unverified).
* V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*, draft of August 26, 2025,
  Section 4.2 (Gilbert–Varshamov bound) and Proposition 3.3.3 (volume of a Hamming ball).
-/

namespace MathlibExt.Combinatorics.Coding.LinearGilbertVarshamov

open Finset

/-- **Covering by a binary linear code of given minimum weight.** Let $n, D \in \mathbb{N}$ with
$D \ge 1$. There is a linear code $C \subseteq \mathbb{F}_2^n$ whose nonzero codewords all have
Hamming weight at least $D$ such that every $x \in \mathbb{F}_2^n$ has a codeword $c \in C$ with
$\operatorname{wt}(x - c) < D$, where the Hamming weight $\operatorname{wt}$ of a word is its
number of nonzero entries. -/
theorem exists_submodule_covering (n D : ℕ) (hD : 1 ≤ D) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2), (∀ c ∈ C, c ≠ 0 → D ≤ hammingNorm c) ∧
      ∀ x : Fin n → ZMod 2, ∃ c ∈ C, hammingNorm (x - c) < D := by
  classical
  let Good := {C : Submodule (ZMod 2) (Fin n → ZMod 2) // ∀ c ∈ C, c ≠ 0 → D ≤ hammingNorm c}
  have : Nonempty Good := ⟨⟨⊥, fun c hc hne => absurd ((Submodule.mem_bot _).mp hc) hne⟩⟩
  obtain ⟨⟨C, hC⟩, hmax⟩ := Finite.exists_max fun C : Good => Module.finrank (ZMod 2) C.1
  refine ⟨C, hC, fun x => ?_⟩
  by_contra hx
  push Not at hx
  have hxC : x ∉ C := fun h => by
    have := hx x h
    simp at this
    omega
  set C' := C ⊔ Submodule.span (ZMod 2) {x} with hC'
  have hC'good : ∀ c ∈ C', c ≠ 0 → D ≤ hammingNorm c := by
    intro y hy hne
    obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have ha : a = 0 ∨ a = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a
    rcases ha with rfl | rfl
    · rw [zero_smul, add_zero] at hne ⊢
      exact hC c hc hne
    · have := hx (-c) (C.neg_mem hc)
      rwa [one_smul, add_comm, ← sub_neg_eq_add]
  have hlt : C < C' := lt_of_le_of_ne le_sup_left fun h => hxC (by
    rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := hmax ⟨C', hC'good⟩
  simp only at h2
  omega

/-- **Gilbert–Varshamov bound for binary linear codes, counting form.** Let $n, D \in \mathbb{N}$
with $D \ge 1$. There is a linear code $C \subseteq \mathbb{F}_2^n$ whose nonzero codewords all
have Hamming weight (number of nonzero entries) at least $D$ and whose dimension $k$ over
$\mathbb{F}_2$ satisfies

$$2^n \le 2^k \sum_{i = 0}^{D - 1} \binom{n}{i}.$$

This is the binary case, in counting form, of the Gilbert–Varshamov bound for linear codes over a
finite field with $q$ elements, which gives a linear code of length $n$, dimension $k + 1$ and
minimum distance at least $D$ whenever $q^k \sum_{i = 0}^{D - 1} \binom{n}{i} (q - 1)^i < q^n$. -/
theorem two_pow_le_two_pow_finrank_mul (n D : ℕ) (hD : 1 ≤ D) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2), (∀ c ∈ C, c ≠ 0 → D ≤ hammingNorm c) ∧
      2 ^ n ≤ 2 ^ Module.finrank (ZMod 2) C * ∑ k ∈ range D, n.choose k := by
  classical
  obtain ⟨C, hC, hcov⟩ := exists_submodule_covering n D hD
  refine ⟨C, hC, ?_⟩
  set S := univ.filter fun c : Fin n → ZMod 2 => c ∈ C with hS
  have hball : (Hamming.ball (0 : Fin n → ZMod 2) (D - 1)).card =
      ∑ k ∈ range D, n.choose k := by
    rw [Hamming.card_ball, Fintype.card_fin, ZMod.card, Nat.sub_add_cancel hD]
    simp
  have hSC : S.card = 2 ^ Module.finrank (ZMod 2) C := by
    rw [hS, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hsub : (univ : Finset (Fin n → ZMod 2)) ⊆
      (S ×ˢ Hamming.ball (0 : Fin n → ZMod 2) (D - 1)).image fun p => p.1 + p.2 := by
    intro x _
    obtain ⟨c, hc, hxc⟩ := hcov x
    refine mem_image.mpr ⟨(c, x - c), mem_product.mpr ⟨by simp [hS, hc], ?_⟩, by simp⟩
    rw [Hamming.mem_ball, hammingDist_comm, hammingDist_zero_right]
    change hammingNorm (x - c) ≤ D - 1
    omega
  calc 2 ^ n = (univ : Finset (Fin n → ZMod 2)).card := by simp
    _ ≤ _ := (card_le_card hsub).trans card_image_le
    _ = _ := by rw [card_product, hSC, hball]

/-- **Gilbert–Varshamov bound for binary linear codes, rate form.** For every $\varepsilon > 0$
there is $\delta_0$ with $0 < \delta_0 \le 1/2$ such that for every $n \in \mathbb{N}$ there is a
linear code $C \subseteq \mathbb{F}_2^n$ with $\dim C \ge (1 - \varepsilon) n$ whose nonzero
codewords all have Hamming weight (number of nonzero entries) at least $\delta_0 n$.

Source: after the Gilbert–Varshamov bound of Section 4.2 of V. Guruswami, A. Rudra and M. Sudan,
*Essential Coding Theory*, draft of August 26, 2025. -/
theorem exists_linear_code_rate_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ n : ℕ, ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      (1 - ε) * n ≤ Module.finrank (ZMod 2) C ∧ ∀ c ∈ C, c ≠ 0 → δ₀ * n ≤ hammingNorm c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨η, hη, hηH⟩ := Metric.continuous_iff.mp Real.binEntropy_continuous 0
    (ε * Real.log 2) (by positivity)
  set δ₀ := min (η / 2) (1 / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀half : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hH : Real.binEntropy δ₀ < ε * Real.log 2 := by
    have := hηH δ₀ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀pos]
      exact (min_le_left _ _).trans_lt (by linarith))
    rw [Real.dist_eq, Real.binEntropy_zero, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  refine ⟨δ₀, hδ₀pos, hδ₀half, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, by simp, fun c hc hne => absurd ((Submodule.mem_bot _).mp hc) hne⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set D := ⌈δ₀ * n⌉₊ with hD
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by
    rw [hD]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  obtain ⟨C, hCd, hCcard⟩ := two_pow_le_two_pow_finrank_mul n D hD1
  refine ⟨C, ?_, fun c hc hne => (Nat.le_ceil _).trans (by exact_mod_cast hCd c hc hne)⟩
  set k := Module.finrank (ZMod 2) C
  have he : ((D - 1 : ℕ) : ℝ) ≤ δ₀ * n := by
    rw [Nat.cast_sub hD1, Nat.cast_one, sub_le_iff_le_add]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hvol := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
    (q := 2) (n := n) (e := D - 1) le_rfl hδ₀pos.le (by norm_num; linarith) he
  rw [Nat.sub_add_cancel hD1] at hvol
  have hq : Real.qaryEntropy 2 δ₀ = Real.binEntropy δ₀ := congrFun Real.qaryEntropy_two δ₀
  rw [hq] at hvol
  have hvol' : ((∑ i ∈ range D, n.choose i : ℕ) : ℝ) ≤ Real.exp (n * Real.binEntropy δ₀) := by
    simpa using hvol
  have hcard : (2 : ℝ) ^ n ≤ 2 ^ k * ((∑ i ∈ range D, n.choose i : ℕ) : ℝ) := by
    exact_mod_cast hCcard
  have hmain : Real.exp (n * Real.log 2) ≤
      Real.exp (k * Real.log 2 + n * Real.binEntropy δ₀) := by
    rw [Real.exp_add, ← Real.rpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos] at *
    calc Real.exp (n * Real.log 2) = Real.exp (Real.log 2 * n) := by rw [mul_comm]
      _ ≤ Real.exp (Real.log 2 * k) * ((∑ i ∈ range D, n.choose i : ℕ) : ℝ) := hcard
      _ ≤ Real.exp (Real.log 2 * k) * Real.exp (n * Real.binEntropy δ₀) := by gcongr
      _ = _ := by rw [mul_comm (Real.log 2)]
  rw [Real.exp_le_exp] at hmain
  have : (n : ℝ) * Real.binEntropy δ₀ ≤ n * (ε * Real.log 2) := by gcongr
  nlinarith

end MathlibExt.Combinatorics.Coding.LinearGilbertVarshamov

end
