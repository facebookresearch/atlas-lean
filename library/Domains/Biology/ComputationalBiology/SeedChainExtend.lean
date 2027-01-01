/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Set.Finite.List

/-!
# Random-string model of k-mer seed-chain-extend

Shaw and Yu analyze seed-chain-extend alignment on random strings. A uniformly random string `S`
of `n + k - 1` i.i.d. letters over an alphabet of size `σ` is compared with `S′`, a copy of its
substring of `m + k - 1` letters starting at position `p` in which each letter independently
mutates with probability `θ` to a uniformly chosen different letter; there are no indels. The
`k`-mers of `S` and `S′` serve as seeds. An anchor `(i, j)` is a pair of equal `k`-mers, a chain
is a sequence of anchors increasing strictly in both coordinates (consecutive anchors may
overlap) with the linear-gap score `u - ζ [(i_u - i₁) + (j_u - j₁)]`, and extension fills the
rectangles between consecutive chained anchors. The recoverability of a chain is the fraction of
the homologous diagonal that its anchors and rectangles cover.

Positions are counted from `0`, and positions on `S′` are its own indices, so the anchor `(i, j)`
is homologous when `i = p + j` (the source writes `S′ = y_{p+1} ⋯` and indexes `S′` by its
homologous positions on `S`).

## Main definitions

* `IsAnchor`, `IsChain`, `span`, `score`, `IsOptimalChain`: anchors, chains, the linear-gap
  score and optimal chains, on `kmers`.
* `anchorCells`, `gapCells`, `alignCells`, `recoverableCount`, `recoverability`: the set
  `Align(C)` and the recoverability `R(C)`.
* `extensionCost`, `numAnchors`, `numHomologous`, `numSpurious`, `chainingCost`: the cost models
  `∑ G_ℓ G′_ℓ` and `N log N`, and the anchor counts `N`, `N_H`, `N_S`.
* `mutationProb`, `Sample`, `sampleProb`, `law`: the random-string point-substitution law.
* `mutationExponent`, `seedLength`, `gapBound`, `gapParameter`: `α = -log₄ (1 - θ)`,
  `k = ⌈C log₄ n⌉`, `g(n)` and `ζ = 1 / (6 g(n))`.

## Main results

* `finite_setOf_isChain`, `exists_isOptimalChain`: there are finitely many chains, and optimal
  chains exist.
* `recoverability_nonneg`, `recoverability_le_one`: `0 ≤ R(C) ≤ 1`.
* `isProbabilityMeasure_law`, `integral_law`: for `σ ≥ 2` and `0 ≤ θ ≤ 1`, the law is a
  probability measure, and expectations are finite weighted sums.
* `law_real_isAnchor_homologous`, `law_real_isAnchor_of_ne`: if moreover `p + m ≤ n`, a homologous
  anchor `(p + j, j)` with `j < m` is present with probability `(1 - θ)^k` and any other anchor
  `(i, j)` with `i < n` and `j < m` with probability `σ^{-k}`.
* `integral_numHomologous`, `integral_numSpurious`, `integral_numAnchors`: if moreover `p + m ≤ n`
  and `k ≥ 1`, `E[N_H] = m (1 - θ)^k`, `E[N_S] = m (n - 1) σ^{-k}` and `E[N] = E[N_H] + E[N_S]`.
* `one_sub_rpow_eq`, `four_rpow_eq`: for `n > 0` and `θ < 1`, at `k = C log₄ n`,
  `(1 - θ)^k = n^{-C α}` and `4^k = n^C`.
* `mutationExponent_lt`, `exists_seedConstant_iff`: `θ < 0.206` gives `α < 1/6`, and for
  `0 < α < 1/2` some `C` satisfies `C > 2 / (1 - 2 α)` and `C α < 1/2` exactly when `α < 1/6`.

## References

* J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
  time through an average-case analysis of the seed-chain-extend heuristic", Genome Research
  33(7) (2023), doi:10.1101/gr.277637.122: Results ("Mutation model", "Modeling
  seed-chain-extend", "Theoretical results"), Methods (Definitions 1 and 3, Corollary 1,
  Theorem 4, proof of Theorem 1) and Supplemental Material, Section B.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.SeedChainExtend

open Cslib.Bioinformatics.Assembly.DeBruijn
open MeasureTheory

section Chains

variable {α : Type*}

/-- **k-mer anchor between two strings.** `IsAnchor k s t i j` holds when the `k`-mers of `s` and
`t` (`kmers`) starting at positions `i` and `j`, counted from `0`, both exist and are equal.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Modeling seed-chain-extend", and Methods, Definition 3. -/
def IsAnchor (k : ℕ) (s t : List α) (i j : ℕ) : Prop :=
  (kmers k s)[i]? ≠ none ∧ (kmers k s)[i]? = (kmers k t)[j]?

instance [DecidableEq α] (k : ℕ) (s t : List α) (i j : ℕ) : Decidable (IsAnchor k s t i j) := by
  unfold IsAnchor; infer_instance

/-- **Chain of k-mer anchors.** `IsChain k s t c` holds when every entry `(i, j)` of `c` is an
anchor of `s` and `t` and consecutive entries increase strictly in both coordinates; consecutive
anchors may overlap.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining". -/
def IsChain (k : ℕ) (s t : List α) (c : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ c, IsAnchor k s t a.1 a.2) ∧ c.IsChain fun a b => a.1 < b.1 ∧ a.2 < b.2

instance [DecidableEq α] (k : ℕ) (s t : List α) (c : List (ℕ × ℕ)) :
    Decidable (IsChain k s t c) := by
  unfold IsChain; infer_instance

/-- **Coordinate span of a chain.** For a chain `((i₁, j₁), …, (i_u, j_u))`, `span` is
`(i_u - i₁) + (j_u - j₁)`; it is `0` for the empty chain.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining". -/
def span : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: c => ((a :: c).getLast (List.cons_ne_nil a c)).1 - a.1 +
      (((a :: c).getLast (List.cons_ne_nil a c)).2 - a.2)

/-- **Linear-gap chain score.** `score ζ c = u - ζ [(i_u - i₁) + (j_u - j₁)]` for a chain `c` of `u`
anchors, the number of anchors minus `ζ` times the `span`; the empty chain scores `0`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining". -/
noncomputable def score (ζ : ℝ) (c : List (ℕ × ℕ)) : ℝ := c.length - ζ * span c

/-- **Optimal chain of anchors.** `IsOptimalChain k s t ζ c` holds when `c` is a chain of anchors of
`s` and `t` whose linear-gap score with gap parameter `ζ` is at least that of every chain, the empty
chain included.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining", and Theorem 1. -/
def IsOptimalChain (k : ℕ) (s t : List α) (ζ : ℝ) (c : List (ℕ × ℕ)) : Prop :=
  IsChain k s t c ∧ ∀ c', IsChain k s t c' → score ζ c' ≤ score ζ c

/-- **Alignment-matrix cells of an anchor.** The `k` matched cells `(i + t, j + t)`,
`0 ≤ t ≤ k - 1`, of the anchor `(i, j)`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Supplemental Material, Section B.1. -/
def anchorCells (k : ℕ) (a : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).image fun t => (a.1 + t, a.2 + t)

/-- **Extension rectangle between two anchors.** For consecutive anchors `(i, j)` and `(i', j')`,
the cells `[i + k .. i' - 1] × [j + k .. j' - 1]` that extension fills; it is empty when the anchors
overlap.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Supplemental Material, Section B.1. -/
def gapCells (k : ℕ) (a b : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (a.1 + k) b.1 ×ˢ Finset.Ico (a.2 + k) b.2

/-- **Cells a chain can align.** `Align(C)`: the cells of every anchor of the chain together with
the extension rectangles between consecutive anchors; extension does not go past the ends of the
chain.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Supplemental Material, Section B.1. -/
def alignCells (k : ℕ) (c : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  c.toFinset.biUnion (anchorCells k) ∪
    (c.zip c.tail).toFinset.biUnion fun ab => gapCells k ab.1 ab.2

/-- **Number of recoverable homologous bases.** For a string `S′` of length `L` copied from position
`p` of `S`, the number of homologous cells `(p + t, t)`, `t < L`, of the diagonal `D_H` that lie in
`alignCells k c`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Homology and recoverability", Definition 1. -/
def recoverableCount (k p L : ℕ) (c : List (ℕ × ℕ)) : ℕ :=
  ((Finset.range L).filter fun t => (p + t, t) ∈ alignCells k c).card

/-- **Recoverability of a chain.** `R(C) = |Align(C) ∩ D_H| / L`, the fraction of the homologous
diagonal of a string `S′` of length `L` that the chain can align; it is `0` when `L = 0`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Homology and recoverability", Definition 1. -/
noncomputable def recoverability (k p L : ℕ) (c : List (ℕ × ℕ)) : ℝ :=
  recoverableCount k p L c / L

/-- **Extension cost of a chain.** `∑ G_ℓ G′_ℓ` over consecutive anchors `(i_ℓ, j_ℓ)`,
`(i_{ℓ+1}, j_{ℓ+1})`, with gap lengths `G_ℓ = i_{ℓ+1} - (i_ℓ + k)` and `G′_ℓ = j_{ℓ+1} - (j_ℓ + k)`
(truncated at `0`): the number of cells quadratic-time dynamic programming fills between the
anchors.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Extension and chaining runtimes". -/
def extensionCost (k : ℕ) (c : List (ℕ × ℕ)) : ℕ :=
  ((c.zip c.tail).map fun ab => (ab.2.1 - (ab.1.1 + k)) * (ab.2.2 - (ab.1.2 + k))).sum

/-- **Number of k-mer anchors.** `N`: the number of pairs `(i, j)` of `k`-mer positions of `s` and
`t` that are anchors.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Extension and chaining runtimes". -/
def numAnchors [DecidableEq α] (k : ℕ) (s t : List α) : ℕ :=
  ((Finset.range (s.length + 1 - k) ×ˢ Finset.range (t.length + 1 - k)).filter
    fun a => IsAnchor k s t a.1 a.2).card

/-- **Number of homologous anchors.** `N_H`: the number of `k`-mer positions `j` of `t` such that
`(p + j, j)` is an anchor, when `t` is copied from position `p` of `s`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds". -/
def numHomologous [DecidableEq α] (k p : ℕ) (s t : List α) : ℕ :=
  ((Finset.range (t.length + 1 - k)).filter fun j => IsAnchor k s t (p + j) j).card

/-- **Number of spurious anchors.** `N_S`: the number of anchors `(i, j)` with `i ≠ p + j`, when `t`
is copied from position `p` of `s`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds". -/
def numSpurious [DecidableEq α] (k p : ℕ) (s t : List α) : ℕ :=
  ((Finset.range (s.length + 1 - k) ×ˢ Finset.range (t.length + 1 - k)).filter
    fun a => a.1 ≠ p + a.2 ∧ IsAnchor k s t a.1 a.2).card

/-- **Chaining cost model.** `N log N` for `N` anchors (natural logarithm, `0` when `N = 0`): the
`O(N log N)` cost of sorting the anchors and of optimal linear-gap chaining.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Extension and chaining runtimes". -/
noncomputable def chainingCost (N : ℕ) : ℝ := N * Real.log N

end Chains

section Model

/-- **Point-substitution probability.** Over the alphabet `Fin σ`, the letter `a` becomes `b` with
probability `1 - θ` when `b = a` and with probability `θ / (σ - 1)` otherwise: it mutates with
probability `θ`, to a uniformly chosen different letter.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
noncomputable def mutationProb (σ : ℕ) (θ : ℝ) (a b : Fin σ) : ℝ :=
  if b = a then 1 - θ else θ / (σ - 1)

/-- **Pairs of strings of the seed-chain-extend model.** A string `S` of `n + k - 1` letters and a
string `S′` of `m + k - 1` letters over `Fin σ`, so that for `k ≥ 1` the strings `S` and `S′` have
`n` and `m` `k`-mers.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
abbrev Sample (σ n m k : ℕ) : Type := (Fin (n + k - 1) → Fin σ) × (Fin (m + k - 1) → Fin σ)

/-- **Probability of a pair of strings.** `σ^{-(n+k-1)} ∏_t P(S′_t | S_{p+t})`: `S` has i.i.d.
uniform letters and each letter `S′_t` is an independent point substitution (`mutationProb`) of
`S_{p+t}`. The letter `0` stands in for positions past the end of `S`, which do not occur when
`p + m ≤ n`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
noncomputable def sampleProb (σ : ℕ) [NeZero σ] (θ : ℝ) {n m k : ℕ} (p : ℕ)
    (ω : Sample σ n m k) : ℝ :=
  ((σ : ℝ)⁻¹) ^ (n + k - 1) *
    ∏ t : Fin (m + k - 1), mutationProb σ θ ((List.ofFn ω.1).getD (p + t) 0) (ω.2 t)

/-- **Random-string point-substitution law.** The measure `∑ ω, P(ω) δ_ω` on pairs `(S, S′)` with
the weights `sampleProb`; it is a probability measure for `σ ≥ 2` and `0 ≤ θ ≤ 1`
(`isProbabilityMeasure_law`).

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
noncomputable def law (σ : ℕ) [NeZero σ] (θ : ℝ) (n m k p : ℕ) : Measure (Sample σ n m k) :=
  ∑ ω, ENNReal.ofReal (sampleProb σ θ p ω) • Measure.dirac ω

end Model

section ChainLemmas

variable {α : Type*}

private theorem isAnchor_lt {k : ℕ} {s t : List α} {i j : ℕ} (h : IsAnchor k s t i j) :
    i < (kmers k s).length ∧ j < (kmers k t).length := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · by_contra hc
    exact h1 (List.getElem?_eq_none (by omega))
  · by_contra hc
    rw [List.getElem?_eq_none (by omega : (kmers k t).length ≤ j)] at h2
    exact h1 h2

private theorem finite_lists (F : Finset (ℕ × ℕ)) (N : ℕ) :
    {c : List (ℕ × ℕ) | (∀ a ∈ c, a ∈ F) ∧ c.length ≤ N}.Finite := by
  refine ((List.finite_length_le F N).image fun l => l.map Subtype.val).subset ?_
  rintro c ⟨hc, hlen⟩
  exact ⟨c.pmap Subtype.mk hc, by simpa using hlen, by simp [List.map_pmap]⟩

private theorem IsChain.length_le {k : ℕ} {s t : List α} {c : List (ℕ × ℕ)}
    (hc : IsChain k s t c) :
    c.length ≤ (Finset.range (kmers k s).length ×ˢ Finset.range (kmers k t).length).card := by
  have : IsTrans (ℕ × ℕ) fun a b => a.1 < b.1 ∧ a.2 < b.2 :=
    ⟨fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
  have hp : c.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2 := List.isChain_iff_pairwise.1 hc.2
  have hnd : c.Nodup := hp.imp fun h e => by subst e; exact lt_irrefl _ h.1
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro a ha
  rw [List.mem_toFinset] at ha
  have := isAnchor_lt (hc.1 a ha)
  simp [Finset.mem_product, this]

/-- **There are finitely many chains.** For every `k` and strings `s`, `t`, the set of chains of
anchors of `s` and `t` is finite: the entries of a chain are distinct anchor positions.

Source: derived here from the chaining model of J. Shaw and Y. W. Yu, "Proving sequence aligners
can guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Results, "Chaining". -/
theorem finite_setOf_isChain (k : ℕ) (s t : List α) : {c | IsChain k s t c}.Finite := by
  set F := Finset.range (kmers k s).length ×ˢ Finset.range (kmers k t).length
  exact (finite_lists F F.card).subset fun c hc =>
    ⟨fun a ha => by have := isAnchor_lt (hc.1 a ha); simp [F, this], hc.length_le⟩

/-- **Optimal chains exist.** For every `k`, strings `s`, `t` and gap parameter `ζ`, some chain of
anchors of `s` and `t` is optimal: there are finitely many chains, and the empty chain is one.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining". -/
theorem exists_isOptimalChain (k : ℕ) (s t : List α) (ζ : ℝ) :
    ∃ c, IsOptimalChain k s t ζ c := by
  obtain ⟨c, hc, hmax⟩ :=
    Set.exists_max_image _ (score ζ) (finite_setOf_isChain k s t) ⟨[], by simp [IsChain]⟩
  exact ⟨c, hc, hmax⟩

/-- **Recoverability is nonnegative.** `0 ≤ recoverability k p L c` for every chain `c`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Homology and recoverability", Definition 1. -/
theorem recoverability_nonneg (k p L : ℕ) (c : List (ℕ × ℕ)) : 0 ≤ recoverability k p L c := by
  unfold recoverability
  positivity

/-- **Recoverability is at most one.** `recoverability k p L c ≤ 1` for every chain `c`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Homology and recoverability", Definition 1. -/
theorem recoverability_le_one (k p L : ℕ) (c : List (ℕ × ℕ)) : recoverability k p L c ≤ 1 := by
  unfold recoverability
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [div_le_one (by exact_mod_cast hL)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

end ChainLemmas

section ModelLemmas

variable {σ : ℕ} {θ : ℝ}

/-- **Point substitution is symmetric.** `mutationProb σ θ a b = mutationProb σ θ b a`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem mutationProb_comm (σ : ℕ) (θ : ℝ) (a b : Fin σ) :
    mutationProb σ θ a b = mutationProb σ θ b a := by
  simp only [mutationProb, eq_comm]

/-- **Point-substitution probabilities are nonnegative.** For `σ ≥ 2` and `0 ≤ θ ≤ 1`,
`0 ≤ mutationProb σ θ a b`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem mutationProb_nonneg (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (a b : Fin σ) :
    0 ≤ mutationProb σ θ a b := by
  have : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  unfold mutationProb
  split_ifs
  · linarith
  · exact div_nonneg hθ₀ (by linarith)

/-- **Point-substitution probabilities sum to one.** For `σ ≥ 2`, `∑ b, mutationProb σ θ a b = 1`
for every letter `a`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem sum_mutationProb (hσ : 2 ≤ σ) (θ : ℝ) (a : Fin σ) : ∑ b, mutationProb σ θ a b = 1 := by
  have h1 : (1 : ℝ) < σ := by exact_mod_cast hσ
  have hcard : (Finset.univ.filter fun b : Fin σ => ¬ b = a).card = σ - 1 := by
    rw [Finset.filter_ne' Finset.univ a, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  unfold mutationProb
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, Finset.filter_eq']
  simp only [Finset.mem_univ, ite_true, Finset.card_singleton, one_smul, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

end ModelLemmas

section LawLemmas

variable {σ : ℕ} [NeZero σ] {θ : ℝ} {n m k p : ℕ}

/-- **Pair probabilities are nonnegative.** For `σ ≥ 2` and `0 ≤ θ ≤ 1`, `0 ≤ sampleProb σ θ p ω`
for every pair `ω`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem sampleProb_nonneg (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ω : Sample σ n m k) :
    0 ≤ sampleProb σ θ p ω :=
  mul_nonneg (pow_nonneg (by positivity) _)
    (Finset.prod_nonneg fun _ _ => mutationProb_nonneg hσ hθ₀ hθ₁ _ _)

omit [NeZero σ] in
private theorem sum_prod_mutationProb (hσ : 2 ≤ σ) (θ : ℝ) (L : ℕ) (u : Fin L → Fin σ) :
    ∑ y : Fin L → Fin σ, ∏ t, mutationProb σ θ (u t) (y t) = 1 := by
  rw [← Fintype.prod_sum (fun t b => mutationProb σ θ (u t) b)]
  simp [sum_mutationProb hσ]

omit [NeZero σ] in
private theorem sum_const_fun (N : ℕ) (c : ℝ) :
    ∑ _x : Fin N → Fin σ, c = (σ : ℝ) ^ N * c := by
  simp

/-- **Pair probabilities sum to one.** For `σ ≥ 2`, `∑ ω, sampleProb σ θ p ω = 1`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem sum_sampleProb (hσ : 2 ≤ σ) (θ : ℝ) (n m k p : ℕ) :
    ∑ ω : Sample σ n m k, sampleProb σ θ p ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sampleProb, ← Finset.mul_sum, sum_prod_mutationProb hσ, mul_one, sum_const_fun]
  have : (σ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne σ)
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ this)]

private theorem law_apply_singleton (σ : ℕ) [NeZero σ] (θ : ℝ) (n m k p : ℕ)
    (ω : Sample σ n m k) : law σ θ n m k p {ω} = ENNReal.ofReal (sampleProb σ θ p ω) := by
  simp [law, Set.indicator_apply]

private theorem law_apply_univ (σ : ℕ) [NeZero σ] (θ : ℝ) (n m k p : ℕ) :
    law σ θ n m k p Set.univ = ∑ ω : Sample σ n m k, ENNReal.ofReal (sampleProb σ θ p ω) := by
  simp [law]

instance (σ : ℕ) [NeZero σ] (θ : ℝ) (n m k p : ℕ) : IsFiniteMeasure (law σ θ n m k p) := by
  refine ⟨?_⟩
  rw [law_apply_univ]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

/-- **The random-string law is a probability measure.** For `σ ≥ 2` and `0 ≤ θ ≤ 1`,
`law σ θ n m k p` is a probability measure.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem isProbabilityMeasure_law (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsProbabilityMeasure (law σ θ n m k p) := by
  refine ⟨?_⟩
  rw [law_apply_univ, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ => sampleProb_nonneg hσ hθ₀ hθ₁ ω),
    sum_sampleProb hσ, ENNReal.ofReal_one]

/-- **Expectations under the random-string law.** For `σ ≥ 2` and `0 ≤ θ ≤ 1`, the expectation of
`f` under `law σ θ n m k p` is `∑ ω, sampleProb σ θ p ω * f ω`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem integral_law (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (f : Sample σ n m k → ℝ) :
    ∫ ω, f ω ∂law σ θ n m k p = ∑ ω, sampleProb σ θ p ω * f ω := by
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_eq_mul, measureReal_def, law_apply_singleton,
    ENNReal.toReal_ofReal (sampleProb_nonneg hσ hθ₀ hθ₁ ω)]

/-- **Probabilities under the random-string law.** For `σ ≥ 2` and `0 ≤ θ ≤ 1`, the probability of a
set `s` of pairs is the total weight `sampleProb` of its elements.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Mutation model". -/
theorem law_real_eq_sum (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (s : Set (Sample σ n m k))
    [DecidablePred (· ∈ s)] :
    (law σ θ n m k p).real s = ∑ ω, sampleProb σ θ p ω * if ω ∈ s then 1 else 0 := by
  rw [← integral_indicator_one (s.toFinite.measurableSet), integral_law hσ hθ₀ hθ₁]
  simp [Set.indicator_apply]

end LawLemmas

section AnchorProbability

variable {σ : ℕ} [NeZero σ] {θ : ℝ} {n m k p : ℕ}

private theorem getElem?_kmers {α : Type*} (k : ℕ) (s : List α) (i : ℕ) :
    (kmers k s)[i]? = if i < s.length + 1 - k then some ((s.drop i).take k) else none := by
  unfold kmers
  by_cases h : i < s.length + 1 - k <;> simp [h]

omit [NeZero σ] in
private theorem getD_ofFn {N : ℕ} (x : Fin N → Fin σ) (d : Fin σ) (i : ℕ) (hi : i < N) :
    (List.ofFn x).getD i d = x ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

omit [NeZero σ] in
private theorem getElem?_ofFn_of_lt {N : ℕ} (x : Fin N → Fin σ) (i : ℕ) (hi : i < N) :
    (List.ofFn x)[i]? = some (x ⟨i, hi⟩) := by
  simp [hi]

/-- **Anchors of random strings, letter by letter.** For `i < n` and `j < m`, `(i, j)` is an anchor
of `S` and `S′` exactly when `S_{i+l} = S′_{j+l}` for `0 ≤ l < k`, written with the positions
`t = j + l` of `S′`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, Definition 3. -/
theorem isAnchor_ofFn_iff {i j : ℕ} (x : Fin (n + k - 1) → Fin σ) (y : Fin (m + k - 1) → Fin σ)
    (hi : i < n) (hj : j < m) :
    IsAnchor k (List.ofFn x) (List.ofFn y) i j ↔
      ∀ t : Fin (m + k - 1), j ≤ t.val → t.val < j + k →
        (List.ofFn x).getD (i + t - j) 0 = y t := by
  have hi' : i < (List.ofFn x).length + 1 - k := by simp only [List.length_ofFn]; omega
  have hj' : j < (List.ofFn y).length + 1 - k := by simp only [List.length_ofFn]; omega
  simp only [IsAnchor, getElem?_kmers, hi', hj', ite_true, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and, Option.some.injEq]
  constructor
  · intro h t h1 h2
    have h3 := congrArg (fun l => l[t.val - j]?) h
    have c1 : t.val - j < k := by omega
    simp only [List.getElem?_take, List.getElem?_drop, c1, ite_true] at h3
    rw [getElem?_ofFn_of_lt x _ (by omega),
      getElem?_ofFn_of_lt y _ (by omega), Option.some.injEq] at h3
    rw [getD_ofFn x _ _ (by omega)]
    convert h3 using 2
    · ext; simp only; omega
    · ext; simp only; omega
  · intro h
    apply List.ext_getElem?
    intro l
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hl
    · have ht := h ⟨j + l, by omega⟩ (by simp) (by simp only; omega)
      rw [getD_ofFn x _ _ (by simp only; omega)] at ht
      rw [getElem?_ofFn_of_lt x _ (by omega), getElem?_ofFn_of_lt y _ (by omega),
        Option.some.injEq]
      convert ht using 2
      ext; simp only; omega
    · rfl


private theorem indicator_isAnchor {i j : ℕ} (x : Fin (n + k - 1) → Fin σ)
    (y : Fin (m + k - 1) → Fin σ) (hi : i < n) (hj : j < m) :
    (if IsAnchor k (List.ofFn x) (List.ofFn y) i j then (1 : ℝ) else 0) =
      ∏ t : Fin (m + k - 1), if j ≤ t.val ∧ t.val < j + k then
        (if (List.ofFn x).getD (i + t - j) 0 = y t then 1 else 0) else 1 := by
  classical
  rw [if_congr (isAnchor_ofFn_iff x y hi hj) rfl rfl]
  split_ifs with h
  · symm
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with h1 h2
    · rfl
    · exact absurd (h t h1.1 h1.2) h2
    · rfl
  · simp only [not_forall] at h
    obtain ⟨t, h1, h2, h3⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ t)
      (by simp only [h1, h2, and_self, ite_true, h3, ite_false])

private theorem sum_y_anchor (hσ : 2 ≤ σ) {i j : ℕ} (x : Fin (n + k - 1) → Fin σ) (hi : i < n)
    (hj : j < m) :
    ∑ y : Fin (m + k - 1) → Fin σ,
        (∏ t : Fin (m + k - 1), mutationProb σ θ ((List.ofFn x).getD (p + t) 0) (y t)) *
          (if IsAnchor k (List.ofFn x) (List.ofFn y) i j then (1 : ℝ) else 0) =
      ∏ t : Fin (m + k - 1), if j ≤ t.val ∧ t.val < j + k then
        mutationProb σ θ ((List.ofFn x).getD (p + t) 0) ((List.ofFn x).getD (i + t - j) 0)
        else 1 := by
  classical
  simp_rw [indicator_isAnchor x _ hi hj, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (t : Fin (m + k - 1)) (b : Fin σ) =>
    mutationProb σ θ ((List.ofFn x).getD (p + t) 0) b * if j ≤ t.val ∧ t.val < j + k then
      (if (List.ofFn x).getD (i + t - j) 0 = b then 1 else 0) else 1)]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs with h
  · simp
  · simp [sum_mutationProb hσ]

omit [NeZero σ] in
private theorem prod_window_succ {L : ℕ} (j K : ℕ) (hK : j + K < L) (f : Fin L → ℝ) :
    (∏ t : Fin L, if j ≤ t.val ∧ t.val < j + (K + 1) then f t else 1) =
      (∏ t : Fin L, if j ≤ t.val ∧ t.val < j + K then f t else 1) * f ⟨j + K, hK⟩ := by
  classical
  have h : ∀ t : Fin L, (if j ≤ t.val ∧ t.val < j + (K + 1) then f t else 1) =
      (if j ≤ t.val ∧ t.val < j + K then f t else 1) * (if t = ⟨j + K, hK⟩ then f t else 1) := by
    intro t
    by_cases ht : t = ⟨j + K, hK⟩
    · subst ht
      simp
    · have : t.val ≠ j + K := fun e => ht (Fin.ext e)
      by_cases h1 : j ≤ t.val ∧ t.val < j + K
      · simp [h1, ht, show j ≤ t.val ∧ t.val < j + (K + 1) by omega]
      · simp [h1, ht, show ¬ (j ≤ t.val ∧ t.val < j + (K + 1)) by omega]
  rw [Finset.prod_congr rfl fun t _ => h t, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

omit [NeZero σ] in
private theorem prod_window_const {L : ℕ} (j K : ℕ) (hK : j + K ≤ L) (c : ℝ) :
    (∏ t : Fin L, if j ≤ t.val ∧ t.val < j + K then c else 1) = c ^ K := by
  induction K with
  | zero =>
    exact (Finset.prod_eq_one fun t _ => ite_eq_right_iff.2 fun h => by omega).trans
      (pow_zero c).symm
  | succ K ih => rw [prod_window_succ j K (by omega), ih (by omega), pow_succ]

omit [NeZero σ] in
private theorem const_sum_mul (g h : Fin σ → ℝ) (hg : ∀ a b, g a = g b) (hh : ∑ a, h a = 1) :
    (σ : ℝ) * ∑ a, g a * h a = ∑ a, g a := by
  have : ∀ b, ∑ a, g a * h a = g b := fun b => by
    simp_rw [hg _ b, ← Finset.mul_sum, hh, mul_one]
  calc (σ : ℝ) * ∑ a, g a * h a = ∑ _b : Fin σ, ∑ a, g a * h a := by simp
    _ = ∑ b, g b := Finset.sum_congr rfl fun b _ => this b

omit [NeZero σ] in
private theorem sum_mul_apply {N : ℕ} (F : (Fin N → Fin σ) → ℝ) (h : Fin σ → Fin σ → ℝ)
    (hh : ∀ b, ∑ a, h a b = 1) (q r : Fin N) (hqr : q ≠ r)
    (hF : ∀ x a, F (Function.update x q a) = F x) :
    (σ : ℝ) * ∑ x, F x * h (x q) (x r) = ∑ x, F x := by
  classical
  set e := Equiv.funSplitAt q (Fin σ)
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hq : ∀ a, e.symm (a, f) q = a := fun a => by simp [e, Equiv.funSplitAt_symm_apply]
  have hr : ∀ a, e.symm (a, f) r = f ⟨r, hqr.symm⟩ := fun a => by
    simp [e, Equiv.funSplitAt_symm_apply, hqr.symm]
  simp_rw [hq, hr]
  refine const_sum_mul _ _ (fun a b => ?_) (hh _)
  have : e.symm (a, f) = Function.update (e.symm (b, f)) q a := by
    funext j
    by_cases hj : j = q
    · subst hj
      simp [e, Equiv.funSplitAt_symm_apply]
    · simp [e, Equiv.funSplitAt_symm_apply, hj]
  rw [this, hF]

omit [NeZero σ] in
private theorem getD_ofFn_update {N : ℕ} (x : Fin N → Fin σ) (q : Fin N) (a d : Fin σ) (i : ℕ)
    (hi : i ≠ q.val) :
    (List.ofFn (Function.update x q a)).getD i d = (List.ofFn x).getD i d := by
  by_cases h : i < N
  · rw [getD_ofFn _ _ _ h, getD_ofFn _ _ _ h,
      Function.update_of_ne (fun e => hi (congrArg Fin.val e))]
  · simp [List.getD_eq_getElem?_getD, h]

private theorem sum_x_window (hσ : 2 ≤ σ) {i j : ℕ} (hij : i ≠ p + j) (K : ℕ) :
    j + K ≤ m + k - 1 → p + j + K ≤ n + k - 1 → i + K ≤ n + k - 1 →
    ∑ x : Fin (n + k - 1) → Fin σ, (∏ t : Fin (m + k - 1), if j ≤ t.val ∧ t.val < j + K then
        mutationProb σ θ ((List.ofFn x).getD (p + t) 0) ((List.ofFn x).getD (i + t - j) 0)
        else 1) = (σ : ℝ) ^ (n + k - 1) * ((σ : ℝ)⁻¹) ^ K := by
  have hσ0 : (σ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne σ
  have hcol : ∀ b : Fin σ, ∑ a, mutationProb σ θ a b = 1 := fun b => by
    simp_rw [mutationProb_comm σ θ _ b]
    exact sum_mutationProb hσ θ b
  induction K with
  | zero =>
    intro _ _ _
    simp only [add_zero, pow_zero, mul_one]
    rw [Finset.sum_congr rfl fun x _ =>
      Finset.prod_eq_one fun t _ => ite_eq_right_iff.2 fun h => by omega]
    simp
  | succ K ih =>
    intro h1 h2 h3
    simp_rw [prod_window_succ j K (by omega : j + K < m + k - 1)]
    set F : (Fin (n + k - 1) → Fin σ) → ℝ := fun x => ∏ t : Fin (m + k - 1),
      if j ≤ t.val ∧ t.val < j + K then
        mutationProb σ θ ((List.ofFn x).getD (p + t) 0) ((List.ofFn x).getD (i + t - j) 0)
        else 1 with hFdef
    have e1 : ∀ x : Fin (n + k - 1) → Fin σ,
        (List.ofFn x).getD (p + (j + K)) 0 = x ⟨p + j + K, by omega⟩ := fun x => by
      rw [getD_ofFn x _ _ (by omega)]
      congr 1
      ext
      simp only
      omega
    have e2 : ∀ x : Fin (n + k - 1) → Fin σ,
        (List.ofFn x).getD (i + (j + K) - j) 0 = x ⟨i + K, by omega⟩ := fun x => by
      rw [getD_ofFn x _ _ (by omega)]
      congr 1
      ext
      simp only
      omega
    simp only [e1, e2]
    have hF : ∀ (q : Fin (n + k - 1)), (∀ t : ℕ, j ≤ t → t < j + K → p + t ≠ q.val ∧
        i + t - j ≠ q.val) → ∀ x a, F (Function.update x q a) = F x := by
      intro q hq x a
      refine Finset.prod_congr rfl fun t _ => ?_
      split_ifs with ht
      · rw [getD_ofFn_update _ _ _ _ _ (hq t ht.1 ht.2).1,
          getD_ofFn_update _ _ _ _ _ (hq t ht.1 ht.2).2]
      · rfl
    have IH := ih (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have key := sum_mul_apply F (mutationProb σ θ) hcol ⟨p + j + K, by omega⟩ ⟨i + K, by omega⟩
        (fun e => by simp only [Fin.mk.injEq] at e; omega)
        (hF _ fun t ht1 ht2 => ⟨by simp only; omega, by simp only; omega⟩)
      rw [IH] at key
      calc ∑ x, F x * mutationProb σ θ (x ⟨p + j + K, _⟩) (x ⟨i + K, _⟩)
          = (σ : ℝ)⁻¹ * ((σ : ℝ) * ∑ x, F x *
              mutationProb σ θ (x ⟨p + j + K, by omega⟩) (x ⟨i + K, by omega⟩)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hσ0, one_mul]
        _ = (σ : ℝ) ^ (n + k - 1) * ((σ : ℝ)⁻¹) ^ (K + 1) := by rw [key]; ring
    · have key := sum_mul_apply F (mutationProb σ θ) hcol ⟨i + K, by omega⟩ ⟨p + j + K, by omega⟩
        (fun e => by simp only [Fin.mk.injEq] at e; omega)
        (hF _ fun t ht1 ht2 => ⟨by simp only; omega, by simp only; omega⟩)
      rw [IH] at key
      have hc : ∀ x : Fin (n + k - 1) → Fin σ,
          mutationProb σ θ (x ⟨p + j + K, by omega⟩) (x ⟨i + K, by omega⟩) =
            mutationProb σ θ (x ⟨i + K, by omega⟩) (x ⟨p + j + K, by omega⟩) :=
        fun x => mutationProb_comm σ θ _ _
      simp_rw [hc]
      calc ∑ x, F x * mutationProb σ θ (x ⟨i + K, _⟩) (x ⟨p + j + K, _⟩)
          = (σ : ℝ)⁻¹ * ((σ : ℝ) * ∑ x, F x *
              mutationProb σ θ (x ⟨i + K, by omega⟩) (x ⟨p + j + K, by omega⟩)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hσ0, one_mul]
        _ = (σ : ℝ) ^ (n + k - 1) * ((σ : ℝ)⁻¹) ^ (K + 1) := by rw [key]; ring

/-- **Probability of a homologous anchor.** For `σ ≥ 2`, `0 ≤ θ ≤ 1`, `p + m ≤ n` and `j < m`, the
homologous anchor `(p + j, j)` is present with probability `(1 - θ)^k`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds", Corollary 1. -/
theorem law_real_isAnchor_homologous (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {j : ℕ}
    (hj : j < m) (hp : p + m ≤ n) :
    (law σ θ n m k p).real {ω | IsAnchor k (List.ofFn ω.1) (List.ofFn ω.2) (p + j) j} =
      (1 - θ) ^ k := by
  classical
  rw [law_real_eq_sum hσ hθ₀ hθ₁, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, sampleProb, mul_assoc, ← Finset.mul_sum,
    sum_y_anchor hσ _ (by omega : p + j < n) hj]
  have hψ : ∀ x : Fin (n + k - 1) → Fin σ, (∏ t : Fin (m + k - 1), if j ≤ t.val ∧ t.val < j + k
      then mutationProb σ θ ((List.ofFn x).getD (p + t) 0) ((List.ofFn x).getD (p + j + t - j) 0)
      else 1) = (1 - θ) ^ k := by
    intro x
    rw [← prod_window_const (L := m + k - 1) j k (by omega) (1 - θ)]
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [show p + j + t - j = p + t by omega]
      simp [mutationProb]
    · rfl
  simp only [hψ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  have : (σ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne σ
  push_cast
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ this), one_mul]

/-- **Probability of a spurious anchor.** For `σ ≥ 2`, `0 ≤ θ ≤ 1`, `p + m ≤ n`, `i < n`, `j < m`
and `i ≠ p + j`, the anchor `(i, j)` is present with probability `σ^{-k}`, even when its `k`-mers
overlap the homologous ones.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds", Corollary 1. -/
theorem law_real_isAnchor_of_ne (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {i j : ℕ}
    (hi : i < n) (hj : j < m) (hij : i ≠ p + j) (hp : p + m ≤ n) :
    (law σ θ n m k p).real {ω | IsAnchor k (List.ofFn ω.1) (List.ofFn ω.2) i j} =
      ((σ : ℝ)⁻¹) ^ k := by
  classical
  rw [law_real_eq_sum hσ hθ₀ hθ₁, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, sampleProb, mul_assoc, ← Finset.mul_sum, sum_y_anchor hσ _ hi hj]
  rw [sum_x_window hσ hij k (by omega) (by omega) (by omega)]
  have : (σ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne σ
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ this), one_mul]

end AnchorProbability

section Expectations

variable {σ : ℕ} [NeZero σ] {θ : ℝ} {n m k p : ℕ}

/-- **Expected number of homologous anchors.** For `σ ≥ 2`, `0 ≤ θ ≤ 1`, `k ≥ 1` and `p + m ≤ n`,
`E[N_H] = m (1 - θ)^k`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds", Theorem 4. -/
theorem integral_numHomologous (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hk : 1 ≤ k)
    (hp : p + m ≤ n) :
    ∫ ω, (numHomologous k p (List.ofFn ω.1) (List.ofFn ω.2) : ℝ) ∂law σ θ n m k p =
      m * (1 - θ) ^ k := by
  classical
  simp only [numHomologous, List.length_ofFn, show m + k - 1 + 1 - k = m by omega,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [integral_law hσ hθ₀ hθ₁]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ j ∈ Finset.range m, ∑ ω : Sample σ n m k, sampleProb σ θ p ω *
      (if IsAnchor k (List.ofFn ω.1) (List.ofFn ω.2) (p + j) j then (1 : ℝ) else 0) =
      (1 - θ) ^ k := fun j hj => by
    rw [← law_real_isAnchor_homologous hσ hθ₀ hθ₁ (Finset.mem_range.1 hj) hp,
      law_real_eq_sum hσ hθ₀ hθ₁]
    rfl
  rw [Finset.sum_congr rfl h]
  simp

private theorem card_filter_ne (hp : p + m ≤ n) :
    (((Finset.range n ×ˢ Finset.range m).filter fun a : ℕ × ℕ => a.1 ≠ p + a.2).card : ℝ) =
      m * (n - 1) := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.range n ×ˢ Finset.range m) (fun a : ℕ × ℕ => a.1 = p + a.2)
  have h2 : ((Finset.range n ×ˢ Finset.range m).filter fun a : ℕ × ℕ => a.1 = p + a.2) =
      (Finset.range m).image fun j => (p + j, j) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hb⟩, rfl⟩
      exact ⟨b, hb, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨⟨by omega, hj⟩, rfl⟩
  rw [h2, Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.snd h),
    Finset.card_range, Finset.card_product, Finset.card_range, Finset.card_range] at h1
  have h3 : ((Finset.range n ×ˢ Finset.range m).filter fun a : ℕ × ℕ => a.1 ≠ p + a.2).card =
      n * m - m := by
    simp only [ne_eq]
    omega
  rw [h3, Nat.cast_sub (by nlinarith [show m ≤ n by omega])]
  push_cast
  ring

/-- **Expected number of spurious anchors.** For `σ ≥ 2`, `0 ≤ θ ≤ 1`, `k ≥ 1` and `p + m ≤ n`,
`E[N_S] = m (n - 1) σ^{-k}`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds", Theorem 4. -/
theorem integral_numSpurious (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hk : 1 ≤ k)
    (hp : p + m ≤ n) :
    ∫ ω, (numSpurious k p (List.ofFn ω.1) (List.ofFn ω.2) : ℝ) ∂law σ θ n m k p =
      m * (n - 1) * ((σ : ℝ)⁻¹) ^ k := by
  classical
  simp only [numSpurious, List.length_ofFn, show n + k - 1 + 1 - k = n by omega,
    show m + k - 1 + 1 - k = m by omega, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rw [integral_law hσ hθ₀ hθ₁]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ a ∈ Finset.range n ×ˢ Finset.range m, ∑ ω : Sample σ n m k, sampleProb σ θ p ω *
      (if a.1 ≠ p + a.2 ∧ IsAnchor k (List.ofFn ω.1) (List.ofFn ω.2) a.1 a.2 then (1 : ℝ)
        else 0) = if a.1 ≠ p + a.2 then ((σ : ℝ)⁻¹) ^ k else 0 := fun a ha => by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha
    split_ifs with hne
    · rw [← law_real_isAnchor_of_ne hσ hθ₀ hθ₁ ha.1 ha.2 hne hp, law_real_eq_sum hσ hθ₀ hθ₁]
      simp [hne]
    · simp [hne]
  rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, card_filter_ne hp]

/-- **Anchors split into homologous and spurious ones.** When `p` plus the number of `k`-mers of `t`
is at most the number of `k`-mers of `s`, `N = N_H + N_S`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds". -/
theorem numAnchors_eq_add {α : Type*} [DecidableEq α] (k p : ℕ) (s t : List α)
    (hp : p + (t.length + 1 - k) ≤ s.length + 1 - k) :
    numAnchors k s t = numHomologous k p s t + numSpurious k p s t := by
  unfold numAnchors numHomologous numSpurious
  rw [← Finset.card_filter_add_card_filter_not (p := fun a : ℕ × ℕ => a.1 = p + a.2),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · rw [← Finset.card_image_of_injective _
      (fun a b h => by simpa using congrArg Prod.snd h : Function.Injective fun j => (p + j, j))]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hb⟩, hab, rfl⟩
      exact ⟨b, ⟨hb, hab⟩, rfl, rfl⟩
    · rintro ⟨j, ⟨hj, hab⟩, rfl, rfl⟩
      exact ⟨⟨by omega, hj⟩, hab, rfl⟩
  · congr 1
    ext a
    simp only [Finset.mem_filter, ne_eq]
    tauto

/-- **Expected number of anchors.** For `σ ≥ 2`, `0 ≤ θ ≤ 1`, `k ≥ 1` and `p + m ≤ n`,
`E[N] = m (1 - θ)^k + m (n - 1) σ^{-k}`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Fundamental tools and bounds", Theorem 4. -/
theorem integral_numAnchors (hσ : 2 ≤ σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hk : 1 ≤ k)
    (hp : p + m ≤ n) :
    ∫ ω, (numAnchors k (List.ofFn ω.1) (List.ofFn ω.2) : ℝ) ∂law σ θ n m k p =
      m * (1 - θ) ^ k + m * (n - 1) * ((σ : ℝ)⁻¹) ^ k := by
  have h : ∀ ω : Sample σ n m k, (numAnchors k (List.ofFn ω.1) (List.ofFn ω.2) : ℝ) =
      numHomologous k p (List.ofFn ω.1) (List.ofFn ω.2) +
        numSpurious k p (List.ofFn ω.1) (List.ofFn ω.2) := fun ω => by
    rw [numAnchors_eq_add k p _ _ (by simp only [List.length_ofFn]; omega), Nat.cast_add]
  simp_rw [h]
  rw [integral_add (Integrable.of_finite) (Integrable.of_finite),
    integral_numHomologous hσ hθ₀ hθ₁ hk hp, integral_numSpurious hσ hθ₀ hθ₁ hk hp]

end Expectations

section Parameters

/-- **Mutation exponent.** `α = -log₄ (1 - θ)`, so that a homologous `k`-mer survives with
probability `(1 - θ)^k = 4^{-α k}`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results". -/
noncomputable def mutationExponent (θ : ℝ) : ℝ := -Real.logb 4 (1 - θ)

/-- **Seed length of the main theorem.** `k = ⌈C log₄ n⌉`, the integer ceiling of the `k`-mer length
`C log₄ n` of the source.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results", Theorem 1. -/
noncomputable def seedLength (C : ℝ) (n : ℕ) : ℕ := ⌈C * Real.logb 4 n⌉₊

/-- **Homologous gap bound.** `g(n) = (50 / 8) C log₄(n) ln(n) n^{C α}` with
`α = mutationExponent θ`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results", Theorem 1, and Methods, Lemma 6. -/
noncomputable def gapBound (C θ : ℝ) (n : ℕ) : ℝ :=
  50 / 8 * C * Real.logb 4 n * Real.log n * (n : ℝ) ^ (C * mutationExponent θ)

/-- **Gap parameter of the main theorem.** `ζ = 1 / (6 g(n))` with `g = gapBound C θ`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results", Theorem 1. -/
noncomputable def gapParameter (C θ : ℝ) (n : ℕ) : ℝ := 1 / (6 * gapBound C θ n)

/-- **Homologous k-mer survival at k = C log₄ n.** For `θ < 1` and `n > 0`,
`(1 - θ)^{C log₄ n} = n^{-C α}` with `α = mutationExponent θ`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results". -/
theorem one_sub_rpow_eq {θ : ℝ} (hθ₁ : θ < 1) (C : ℝ) {n : ℝ} (hn : 0 < n) :
    (1 - θ) ^ (C * Real.logb 4 n) = n ^ (-(C * mutationExponent θ)) := by
  have h1 : 0 < 1 - θ := by linarith
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos hn, mutationExponent, Real.logb, Real.logb]
  congr 1
  ring

/-- **Number of DNA k-mers at k = C log₄ n.** For `n > 0`, `4^{C log₄ n} = n^C`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results". -/
theorem four_rpow_eq (C : ℝ) {n : ℝ} (hn : 0 < n) : (4 : ℝ) ^ (C * Real.logb 4 n) = n ^ C := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn]

/-- **Divergence below 0.206 bounds the mutation exponent.** If `θ < 0.206`, then
`α = -log₄ (1 - θ) < 1/6`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Proof of nonsketched main result", proof of Theorem 1. -/
theorem mutationExponent_lt {θ : ℝ} (hθ : θ < 0.206) :
    mutationExponent θ < 1 / 6 := by
  have h1 : 0 < 1 - θ := by norm_num at hθ; linarith
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (-(1 / 6 : ℝ)) := by positivity
  have hpow : ((4 : ℝ) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) = 1 / 4 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hlt : (4 : ℝ) ^ (-(1 / 6 : ℝ)) < 1 - θ := by
    by_contra hc
    push Not at hc
    have := pow_le_pow_left₀ h1.le hc 6
    rw [hpow] at this
    norm_num at hθ
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.794)
      (by linarith : (0.794 : ℝ) ≤ 1 - θ) 6]
  have : -(1 / 6 : ℝ) < Real.logb 4 (1 - θ) := (Real.lt_logb_iff_rpow_lt (by norm_num) h1).2 hlt
  unfold mutationExponent
  linarith

/-- **Existence of compatible seed constants.** For `0 < α < 1/2`, some `C` satisfies both
`C > 2 / (1 - 2 α)` and `C α < 1/2` if and only if `α < 1/6`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Proof of nonsketched main result", proof of Theorem 1. -/
theorem exists_seedConstant_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    (∃ C : ℝ, 2 / (1 - 2 * α) < C ∧ C * α < 1 / 2) ↔ α < 1 / 6 := by
  have h1 : 0 < 1 - 2 * α := by linarith
  constructor
  · rintro ⟨C, hC, hCα⟩
    rw [div_lt_iff₀ h1] at hC
    nlinarith
  · intro hα
    refine ⟨(2 / (1 - 2 * α) + 1 / (2 * α)) / 2, ?_, ?_⟩
    · have : 2 / (1 - 2 * α) < 1 / (2 * α) := by
        rw [div_lt_div_iff₀ h1 (by linarith)]
        linarith
      linarith
    · have : 2 / (1 - 2 * α) * α < 1 / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
        linarith
      have h2 : 1 / (2 * α) * α = 1 / 2 := by field_simp
      nlinarith

end Parameters

end Domains.Biology.ComputationalBiology.SeedChainExtend
