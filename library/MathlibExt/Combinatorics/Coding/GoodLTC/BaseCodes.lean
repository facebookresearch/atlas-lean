/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.BaseCodes.Smoothness
public import MathlibExt.Combinatorics.Coding.LinearGilbertVarshamov
public import MathlibExt.Combinatorics.SimpleGraph.OneSidedMixing
public import MathlibExt.Combinatorics.SimpleGraph.RamanujanGraphs

@[expose] public section

/-!
# Good base codes

This file proves `exists_good_base_codes`, the existence of the base codes of the construction of
good locally testable codes of Dinur, Evra, Livne, Lubotzky and Mozes: for every `ε > 0` there are
`δ₁, σ₁ > 0` and binary codes of arbitrarily large even length `r` with dimension at least
`(1 - ε) r`, relative distance at least `δ₁` and agreement testability constant `σ₁` in the
sense of `AgreementTestable` (their Proposition 3.8).

As in the source, the codes are expander (Tanner) codes (Sipser–Spielman), shown to be smooth
(a variant of Lemma 3.11, `isSmooth_code`) and hence agreement testable (a variant of Lemma 3.10,
`agreementTestable_of_isSmooth`). Explicitness is not needed here, so the
construction differs in its two ingredients:

* the graphs are `d`-regular bipartite Ramanujan graphs (Marcus, Spielman and Srivastava,
  `MathlibExt.GraphTheory.RamanujanGraphsWanted.exists_bipartite_ramanujan`), whose second
  adjacency eigenvalue is at most `2 √(d - 1)`, in place of the explicit expanders of the source;
* the inner code is a binary linear code of length `d` meeting the Gilbert–Varshamov bound
  (`LinearGilbertVarshamov.exists_linear_code_rate_dist`), with rate at least `1 - ε / 2` and
  relative distance `δ₀` independent of `d`, in place of a BCH code.

The degree `d` is a multiple of `4` with `2 √(d - 1) ≤ δ₀ d / 4`; the code length is the number
`|V| d / 2` of edges, which is then even, and the constants are `δ₁ = δ₀² / 8` and
`σ₁ = agreementConst d δ₁ (δ₀ / (16 d)) (4 d) δ₁`.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Proposition 3.8 and its proof (Lemmas 3.10 and 3.11).
* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inform. Theory 42 (1996),
  1710–1722 (not read; unverified).
* A. W. Marcus, D. A. Spielman and N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325 (not read; unverified).
-/

namespace MathlibExt.Combinatorics.GoodLTC

open Finset BaseCodes MathlibExt.Combinatorics.Coding TannerCode
open MathlibExt.Combinatorics.SpectralExpander

/-- **Good base codes.** For every $\varepsilon > 0$ there are $\delta_1 > 0$ and $\sigma_1 > 0$
such that for every $R \in \mathbb{N}$ there are an even $r \ge R$ and a linear code
$C \subseteq \mathbb{F}_2^r$ with $\dim C \ge (1 - \varepsilon) r$ whose nonzero codewords all have
Hamming weight at least $\delta_1 r$ and which is agreement testable with constant $\sigma_1$.

Source: after Proposition 3.8 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good
locally testable codes*, arXiv:2207.11929v1, without explicitness. -/
theorem exists_good_base_codes :
    ∀ ε : ℝ, 0 < ε → ∃ δ₁ σ₁ : ℝ, 0 < δ₁ ∧ 0 < σ₁ ∧ ∀ R : ℕ, ∃ r ≥ R, Even r ∧
      ∃ C : Submodule (ZMod 2) (Fin r → ZMod 2),
        (1 - ε) * r ≤ Module.finrank (ZMod 2) C ∧ RelDistAtLeast C δ₁ ∧
          AgreementTestable C σ₁ := by
  classical
  intro ε hε
  obtain ⟨δ₀, hδ₀, -, hGV⟩ := LinearGilbertVarshamov.exists_linear_code_rate_dist (half_pos hε)
  -- the degree `d = 4 m`, large enough that `2 √(d - 1) ≤ δ₀ d / 4`
  set m := ⌈64 / δ₀ ^ 2⌉₊ + 1 with hm
  set d := 4 * m with hd
  have hd3 : 3 ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hδd : 64 ≤ δ₀ ^ 2 * d := by
    have h1 : 64 / δ₀ ^ 2 ≤ m := by
      rw [hm]; push_cast; linarith [Nat.le_ceil (64 / δ₀ ^ 2)]
    have h2 : 64 ≤ δ₀ ^ 2 * m := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    have : (d : ℝ) = 4 * m := by rw [hd]; push_cast; ring
    rw [this]
    nlinarith [sq_nonneg δ₀, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set μ : ℝ := 2 * Real.sqrt ((d : ℝ) - 1) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμδ : μ ≤ δ₀ * d / 4 := by
    have : Real.sqrt ((d : ℝ) - 1) ≤ δ₀ * d / 8 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    linarith
  obtain ⟨C₀, hC₀r, hC₀d⟩ := hGV d
  set α : ℝ := δ₀ / (16 * d)
  set δ₁ : ℝ := δ₀ ^ 2 / 8
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  refine ⟨δ₁, agreementConst d δ₁ α (4 * d) δ₁, by positivity,
    agreementConst_pos hdpos (by positivity) (by positivity) (by positivity) (by positivity),
    fun R => ?_⟩
  obtain ⟨n, hn, G, hreg, -, hev⟩ :=
    MathlibExt.GraphTheory.RamanujanGraphsWanted.exists_bipartite_ramanujan d hd3 (max R 3)
  set r := G.edgeFinset.card with hr
  obtain ⟨T, hT⟩ : ∃ T : RegularIncidence (Fin r) (Fin n) d,
      T = RegularIncidence.ofSimpleGraph G hreg := ⟨_, rfl⟩
  have hrn : 2 * r = d * n := by
    have := T.two_mul_card
    simpa using this
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  -- the expander mixing bound for the Ramanujan graph
  have hev1 : (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀ ⟨1, by simp; omega⟩ ≤ μ :=
    (le_abs_self _).trans (hev ⟨1, by simp; omega⟩ (by simp) (by simp; omega))
  have hE : T.Expands μ := by
    rw [hT]
    refine RegularIncidence.expands_ofSimpleGraph G hreg (μ := μ) fun U => ?_
    have := card_interedges_le_of_eigenvalues₀ G hreg hμ0 (by omega) hev1 U
    simpa using this
  have hsm := isSmooth_code T hE hδ₀ hdpos hμδ
    (fun c hc hne => by simpa using hC₀d c hc hne)
  have hdist : RelDistAtLeast (T.code C₀) δ₁ := fun c hc hne => by
    have := hsm.le_hammingNorm (by positivity) hc hne
    simpa using this
  refine ⟨r, ?_, ⟨m * n, by rw [hd] at hrn; linarith⟩, T.code C₀, ?_, hdist,
    agreementTestable_of_isSmooth hdpos (by positivity) (by positivity) (by positivity)
      (by positivity) hdist hsm⟩
  · have : n ≤ r := by nlinarith
    exact (le_of_max_le_left hn).trans this
  · have h1 := T.finrank_code C₀
    simp only [Fintype.card_fin] at h1
    have hrn' : 2 * (r : ℝ) = d * n := by exact_mod_cast hrn
    have h2 : (n : ℝ) * (d - Module.finrank (ZMod 2) C₀) ≤ n * (ε / 2 * d) := by
      gcongr
      linarith
    nlinarith

end MathlibExt.Combinatorics.GoodLTC

end
