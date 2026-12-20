/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dispersal from vertex expansion and spectral expansion

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Lemma 11.5.4(1)–(2), pp. 219–220.
-/

public section

namespace MathlibExt.Combinatorics.Coding.Disperser

open Finset MathlibExt.Combinatorics.SpectralExpander

/-- **Large-set dispersal from small-set expansion.** Suppose every left set $T$ with
$|T|\le k$ has at least $a|T|$ right neighbors. Every left set of size at least $k$ has
at least $ak$ right neighbors, so its missing fraction among $m>0$ right vertices is at
most $1-ak/m$. The threshold $k$ is an integer; when $k=\gamma n$ this is the corresponding
relative-size bound without a rounding loss.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Lemma 11.5.4(1), pp. 219–220, for a bipartite expander at a
threshold of $\gamma n$ vertices. The statement here uses an integer threshold and does not
require regularity. -/
theorem large_set_of_small_expansion {L R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (A : L → Finset R) {k : ℕ} {a : ℝ}
    (hA : ∀ T : Finset L, T.card ≤ k → a * T.card ≤ (T.biUnion A).card)
    {S : Finset L} (hS : k ≤ S.card) :
    a * k ≤ (S.biUnion A).card ∧
      (((S.biUnion A)ᶜ.card : ℝ) / Fintype.card R) ≤ 1 - a * k / Fintype.card R := by
  obtain ⟨T, hTS, hTk⟩ := exists_subset_card_eq hS
  have hN : a * k ≤ (S.biUnion A).card := by
    have hsub : T.biUnion A ⊆ S.biUnion A := by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨x, hTS hx, hyx⟩
    rw [← hTk]; exact (hA T hTk.le).trans (by exact_mod_cast card_le_card hsub)
  refine ⟨hN, ?_⟩
  rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div,
    div_self (by positivity : (Fintype.card R : ℝ) ≠ 0)]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hN (by positivity)) _

/-- **Spectral dispersal in the bipartite double cover.** Let a $d$-regular graph on $n>0$
vertices have normalized spectral parameter $\rho$, with $d>0$. A left set of size at least
$\gamma n$, for $\gamma>0$, misses at most a $\rho^2/\gamma$ fraction of the right side.
Here $\rho=\lambda/d$ for the unnormalized parameter $\lambda$ of the adjacency matrix.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Lemma 11.5.4(2), pp. 219–220; the normalized parameter used
here is the adjacency-matrix eigenvalue bound divided by the degree. -/
theorem missing_fraction_of_spectral_expansion {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {ρ γ : ℝ}
    (hG : IsSpectralExpander G d ρ) (hd : 0 < d) (hγ : 0 < γ)
    {S : Finset V} (hS : γ * Fintype.card V ≤ S.card) :
    (((S.biUnion (fun v ↦ G.neighborFinset v))ᶜ.card : ℝ) / Fintype.card V) ≤ ρ ^ 2 / γ := by
  let T := (S.biUnion (fun v ↦ G.neighborFinset v))ᶜ
  have hE : G.interedges S T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨s,t⟩ h
    obtain ⟨hs, ht, hadj⟩ := G.mem_interedges_iff.mp h
    exact (mem_compl.mp ht) (mem_biUnion.mpr ⟨s, hs, (G.mem_neighborFinset s t).mpr hadj⟩)
  let n : ℝ := Fintype.card V
  let a := S.card / n
  let b := T.card / n
  have hn : 0 < n := by dsimp [n]; positivity
  have ha : γ ≤ a := (le_div_iff₀ hn).mpr hS
  have ha₀ : 0 ≤ a := hγ.le.trans ha
  have hb₀ : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hn.le
  have ha₁ : a ≤ 1 := (div_le_one hn).mpr (by dsimp [n]; exact_mod_cast card_le_univ S)
  have hb₁ : b ≤ 1 := (div_le_one hn).mpr (by dsimp [n]; exact_mod_cast card_le_univ T)
  have hm := expander_mixing_lemma hG hd S T
  rw [hE, card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg ha₀ hb₀)] at hm
  have hrad : a * (1-a) * (b * (1-b)) ≤ a * b := by
    apply mul_le_mul <;> nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg hb₀ (sub_nonneg.mpr hb₁)]
  have hab : a * b ≤ ρ * √(a * b) :=
    hm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hG.2.1)
  change b ≤ ρ^2 / γ
  apply (le_div_iff₀ hγ).mpr
  apply (mul_le_mul_of_nonneg_left ha hb₀).trans
  by_cases h : a*b = 0
  · rw [mul_comm, h]; positivity
  have hsqrt : 0 < √(a*b) := Real.sqrt_pos.mpr (lt_of_le_of_ne (mul_nonneg ha₀ hb₀) (Ne.symm h))
  have hroot : √(a * b) ≤ ρ :=
    le_of_mul_le_mul_right (by rwa [Real.mul_self_sqrt (mul_nonneg ha₀ hb₀)]) hsqrt
  rw [mul_comm, ← Real.sq_sqrt (mul_nonneg ha₀ hb₀)]
  exact pow_le_pow_left₀ hsqrt.le hroot 2

end MathlibExt.Combinatorics.Coding.Disperser
