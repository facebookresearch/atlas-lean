/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SeedChainExtend
public import CSLibExt.Bioinformatics.LocalKmerSelectionDensity

/-!
# Open syncmer sketching in the random-string model of seed-chain-extend

Shaw and Yu also analyze seed-chain-extend when only a sketch of the `k`-mers serves as seeds,
chosen by the open syncmer rule. Fix `s` and an order on the strings of length `s`. For `s ≤ k` a
`k`-mer contains `w = k - s + 1` overlapping `s`-mers; it is selected, an *open syncmer*, when its
smallest `s`-mer in the order, taking the rightmost one if the smallest occurs more than once,
starts at the `⌈w/2⌉`-th of the `w` positions. For `s > k` it contains none and is not selected.
Selection depends only on the `k`-mer itself, so equal `k`-mers are selected together. Anchors are
formed only from selected `k`-mers; chains, their score, extension and recoverability are those of
`Domains.Biology.ComputationalBiology.SeedChainExtend`.

In the model the order is uniformly random and independent of the strings and of the mutations.
It is given by a permutation `π` of the enumeration indices of the `σ^s` words of length `s`,
read through `randomRank` as in `CSLibExt.Bioinformatics.LocalKmerSelectionDensity`, and
expectations average over `π` uniformly. That module's `syncmer` takes the leftmost smallest
`s`-mer, so the open syncmer rule with rightmost ties is defined here.

Positions are counted from `0`, as in `SeedChainExtend`: the `⌈w/2⌉`-th of the `w` positions
(one-indexed) is the index `⌈w/2⌉ - 1`, which is `(w - 1)/2` when `w` is odd.

## Main definitions

* `IsOpenSyncmer`, `smerRank`: the open syncmer rule, with ties at the rightmost smallest
  `s`-mer, and the rank of an `s`-mer under an order `π`.
* `IsSelected`, `IsSketchedAnchor`, `IsSketchedChain`, `IsOptimalSketchedChain`,
  `numSketchedAnchors`: selected `k`-mers, the sketched anchors `A(i, j) J(i) J′(j)`, chains of
  them, optimal ones, and their number `N*`.
* `openSyncmerDensity`: the expected fraction `ρ` of selected `k`-mers, which the source writes
  `1/c`.
* `sketchedGapBound`, `sketchedGapParameter`: `g′(n)` and `ζ = 1 / (6 g′(n))`.

## Main results

* `isSelected_iff_of_isAnchor`, `isSketchedAnchor_iff`: the two `k`-mers of an anchor are selected
  together, so `J′(j)` repeats `J(i)` in a sketched anchor.
* `isSketchedChain_iff`: chains of sketched anchors are the chains whose entries are all sketched
  anchors.
* `smerRank_injective`: distinct strings of length `s` have distinct ranks.
* `isOpenSyncmer_of_length_eq`: a `k`-mer with `k = s` has one `s`-mer and is selected.
* `exists_isOptimalSketchedChain`: optimal sketched chains exist.
* `hasDensity_openSyncmerDensity`: `ρ` is the limiting expected fraction of selected `k`-mers of
  long uniformly random strings (`HasDensity`).
* `openSyncmerDensity_nonneg`, `openSyncmerDensity_le_one`, `openSyncmerDensity_self`:
  `0 ≤ ρ ≤ 1`, and `ρ = 1` when `k = s`.

## References

* J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
  time through an average-case analysis of the seed-chain-extend heuristic", Genome Research
  33(7) (2023), doi:10.1101/gr.277637.122: Results ("Theoretical results", Theorem 2) and Methods
  ("Sketching and local k-mer selection": the open syncmer rule, Theorem 7, Lemma 10, Definition 5
  and Corollary 4). The source credits open syncmers to Edgar (2021).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend

open Domains.Biology.ComputationalBiology.SeedChainExtend
open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.LocalKmerSelectionDensity (HasDensity hasDensity_pointwise pointwise
  randomRank)
open scoped BigOperators

section Selection

variable {α β : Type*} [LinearOrder β]

/-- **Open syncmer.** For a `k`-mer `x`, an `s` and a rank function on strings, `x` is an open
syncmer when, among its overlapping `s`-mers (`kmers s x`, `w = k - s + 1` of them for `s ≤ k`), the
rightmost one of least rank starts at the `⌈w/2⌉`-th position (one-indexed), that is, at the index
`⌈w/2⌉ - 1` counted from `0`: that `s`-mer has rank at most that of every `s`-mer of `x`, and
strictly less than that of every `s`-mer starting to its right. A string shorter than `s` has no
`s`-mer and is not selected. Ties go to the rightmost smallest `s`-mer, as in the source, whereas
`Cslib.Bioinformatics.LocalKmerSelectionDensity.syncmer` takes the leftmost one.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Sketching and local k-mer selection", which credits open syncmers to Edgar
(2021). -/
def IsOpenSyncmer (s : ℕ) (rank : List α → β) (x : List α) : Prop :=
  ∃ h : ((kmers s x).length + 1) / 2 - 1 < (kmers s x).length,
    ∀ (j : ℕ) (hj : j < (kmers s x).length),
      rank (kmers s x)[((kmers s x).length + 1) / 2 - 1] ≤ rank (kmers s x)[j] ∧
        (((kmers s x).length + 1) / 2 - 1 < j →
          rank (kmers s x)[((kmers s x).length + 1) / 2 - 1] < rank (kmers s x)[j])

instance (s : ℕ) (rank : List α → β) (x : List α) : Decidable (IsOpenSyncmer s rank x) := by
  unfold IsOpenSyncmer; infer_instance

/-- **Rank of an s-mer under an order.** For an alphabet `Fin σ` with `σ ≥ 1`, the rank of a
string `u` of length `s` under a permutation `π` of the enumeration indices of the `σ^s` words of
length `s` is `randomRank π` of the word `j ↦ u_j`; distinct strings of length `s` get distinct
ranks (`smerRank_injective`).

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Sketching and local k-mer selection" (the ordering on `s`-mers, which the
source chooses uniformly at random). -/
noncomputable def smerRank (σ s : ℕ) [NeZero σ]
    (π : Equiv.Perm (Fin (Fintype.card (Fin s → Fin σ)))) (u : List (Fin σ)) :
    Fin (Fintype.card (Fin s → Fin σ)) :=
  randomRank π fun j => u.getD j 0

/-- **Selected k-mer of a string.** `IsSelected k s rank x i` holds when the `k`-mer of `x`
starting at position `i` (counted from `0`) exists and is an open syncmer (`IsOpenSyncmer`); it is
the indicator `J(i)` of the source.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Sketching and local k-mer selection". -/
def IsSelected (k s : ℕ) (rank : List α → β) (x : List α) (i : ℕ) : Prop :=
  match (kmers k x)[i]? with
  | some u => IsOpenSyncmer s rank u
  | none => False

instance (k s : ℕ) (rank : List α → β) (x : List α) (i : ℕ) :
    Decidable (IsSelected k s rank x i) := by
  unfold IsSelected; split <;> infer_instance

/-- **Sketched anchor.** `IsSketchedAnchor k s rank x y i j` holds when `(i, j)` is an anchor of `x`
and `y` (`IsAnchor`) and both its `k`-mers are selected (`IsSelected`): the sketched anchor
`A(i, j)* = A(i, j) J(i) J′(j)` of the source.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Sketching and local k-mer selection", Definition 5. -/
def IsSketchedAnchor (k s : ℕ) (rank : List α → β) (x y : List α) (i j : ℕ) : Prop :=
  IsAnchor k x y i j ∧ IsSelected k s rank x i ∧ IsSelected k s rank y j

instance [DecidableEq α] (k s : ℕ) (rank : List α → β) (x y : List α) (i j : ℕ) :
    Decidable (IsSketchedAnchor k s rank x y i j) := by
  unfold IsSketchedAnchor; infer_instance

/-- **Chain of sketched anchors.** `IsSketchedChain k s rank x y c` holds when `c` is a chain of
anchors of `x` and `y` (`IsChain`: consecutive entries increase strictly in both coordinates and may
overlap) and, for every entry `(i, j)`, the `k`-mers of `x` at `i` and of `y` at `j` are selected
(`IsSelected`), so that every entry is a sketched anchor (`isSketchedChain_iff`).

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining", and Methods, "Sketching and local k-mer selection". -/
def IsSketchedChain (k s : ℕ) (rank : List α → β) (x y : List α) (c : List (ℕ × ℕ)) : Prop :=
  IsChain k x y c ∧ ∀ a ∈ c, IsSelected k s rank x a.1 ∧ IsSelected k s rank y a.2

instance [DecidableEq α] (k s : ℕ) (rank : List α → β) (x y : List α) (c : List (ℕ × ℕ)) :
    Decidable (IsSketchedChain k s rank x y c) := by
  unfold IsSketchedChain; infer_instance

/-- **Optimal chain of sketched anchors.** `IsOptimalSketchedChain k s rank x y ζ c` holds when `c`
is a chain of sketched anchors whose linear-gap score `score ζ` is at least that of every chain of
sketched anchors, the empty chain included.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Chaining" and Theorem 2. -/
def IsOptimalSketchedChain (k s : ℕ) (rank : List α → β) (x y : List α) (ζ : ℝ)
    (c : List (ℕ × ℕ)) : Prop :=
  IsSketchedChain k s rank x y c ∧ ∀ c', IsSketchedChain k s rank x y c' → score ζ c' ≤ score ζ c

/-- **Number of sketched anchors.** `N*`: the number of pairs `(i, j)` of `k`-mer positions of `x`
and `y` that are sketched anchors (`IsSketchedAnchor`).

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Sketching and local k-mer selection", Definition 5 and Corollary 4. -/
def numSketchedAnchors [DecidableEq α] (k s : ℕ) (rank : List α → β) (x y : List α) : ℕ :=
  ((Finset.range (x.length + 1 - k) ×ˢ Finset.range (y.length + 1 - k)).filter
    fun a => IsSketchedAnchor k s rank x y a.1 a.2).card

end Selection

/-- **Density of open syncmers.** `ρ`: the probability that a `k`-mer of i.i.d. uniform letters over
`Fin σ` is an open syncmer (`IsOpenSyncmer`) under the ranks `smerRank σ s π` of an independent
uniformly random permutation `π`, the average over `π` and the `k`-mer of the indicator of
selection. The source writes `1/c` for this expected fraction of selected `k`-mers.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results", and Methods, "Sketching and local k-mer selection" (the
density paragraph). -/
noncomputable def openSyncmerDensity (σ s k : ℕ) [NeZero σ] : ℝ :=
  𝔼 π : Equiv.Perm (Fin (Fintype.card (Fin s → Fin σ))), 𝔼 x : Fin k → Fin σ,
    if IsOpenSyncmer s (smerRank σ s π) (List.ofFn x) then (1 : ℝ) else 0

/-- **Homologous gap bound of the sketched theorem.**
`g′(n) = (200 / 8) C log₄(n) ln(n) ((3/2) n^{C α} + 2)` with `α = mutationExponent θ`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results", Theorem 2. -/
noncomputable def sketchedGapBound (C θ : ℝ) (n : ℕ) : ℝ :=
  200 / 8 * C * Real.logb 4 n * Real.log n * (3 / 2 * (n : ℝ) ^ (C * mutationExponent θ) + 2)

/-- **Gap parameter of the sketched theorem.** `ζ = 1 / (6 g′(n))` with `g′ = sketchedGapBound C θ`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Results, "Theoretical results", Theorem 2. -/
noncomputable def sketchedGapParameter (C θ : ℝ) (n : ℕ) : ℝ :=
  1 / (6 * sketchedGapBound C θ n)

section Lemmas

variable {α β : Type*} [LinearOrder β]

/-- **The k-mers of an anchor are selected together.** If `(i, j)` is an anchor of `x` and `y`, the
`k`-mer of `x` at `i` is selected exactly when the `k`-mer of `y` at `j` is: selection depends only
on the `k`-mer (`J(i) = J′(j)` when `A(i, j) = 1`).

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7)
(2023), Methods, "Sketching and local k-mer selection", proof of Lemma 10 and the remark after
Corollary 4. -/
theorem isSelected_iff_of_isAnchor {k s : ℕ} {rank : List α → β} {x y : List α} {i j : ℕ}
    (h : IsAnchor k x y i j) : IsSelected k s rank x i ↔ IsSelected k s rank y j := by
  unfold IsSelected
  rw [h.2]

/-- **A sketched anchor needs one selection.** `(i, j)` is a sketched anchor of `x` and `y` exactly
when it is an anchor and the `k`-mer of `x` at `i` is selected.

Source: derived here from the proof of Lemma 10 of J. Shaw and Y. W. Yu, "Proving sequence aligners
can guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem isSketchedAnchor_iff {k s : ℕ} {rank : List α → β} {x y : List α} {i j : ℕ} :
    IsSketchedAnchor k s rank x y i j ↔ IsAnchor k x y i j ∧ IsSelected k s rank x i :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (isSelected_iff_of_isAnchor h.1).1 h.2⟩⟩

/-- **A chain of sketched anchors is a chain of anchors.** Every chain of sketched anchors of `x`
and `y` is a chain of anchors of `x` and `y` (`IsChain`).

Source: derived here from Definition 5 of J. Shaw and Y. W. Yu, "Proving sequence aligners can
guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem IsSketchedChain.isChain {k s : ℕ} {rank : List α → β} {x y : List α} {c : List (ℕ × ℕ)}
    (h : IsSketchedChain k s rank x y c) : IsChain k x y c :=
  h.1

/-- **Chains of sketched anchors.** `c` is a chain of sketched anchors of `x` and `y` exactly when
every entry `(i, j)` of `c` is a sketched anchor (`IsSketchedAnchor`) and consecutive entries
increase strictly in both coordinates.

Source: derived here from Definition 5 of J. Shaw and Y. W. Yu, "Proving sequence aligners can
guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem isSketchedChain_iff {k s : ℕ} {rank : List α → β} {x y : List α} {c : List (ℕ × ℕ)} :
    IsSketchedChain k s rank x y c ↔ (∀ a ∈ c, IsSketchedAnchor k s rank x y a.1 a.2) ∧
      c.IsChain fun a b => a.1 < b.1 ∧ a.2 < b.2 :=
  ⟨fun h => ⟨fun a ha => ⟨h.1.1 a ha, h.2 a ha⟩, h.1.2⟩,
    fun h => ⟨⟨fun a ha => (h.1 a ha).1, h.2⟩, fun a ha => (h.1 a ha).2⟩⟩

/-- **Distinct s-mers have distinct ranks.** For strings `u` and `v` of length `s`, the ranks
`smerRank σ s π u` and `smerRank σ s π v` agree only when `u = v`: each permutation `π` orders the
strings of length `s` totally.

Source: derived here; J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in
almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome
Research 33(7) (2023), Methods, "Sketching and local k-mer selection", use an ordering of the
`s`-mers. -/
theorem smerRank_injective {σ s : ℕ} [NeZero σ]
    (π : Equiv.Perm (Fin (Fintype.card (Fin s → Fin σ)))) {u v : List (Fin σ)}
    (hu : u.length = s) (hv : v.length = s)
    (h : smerRank σ s π u = smerRank σ s π v) : u = v := by
  have hw : (fun j : Fin s => u.getD j 0) = fun j : Fin s => v.getD j 0 :=
    (Fintype.equivFin _).injective (π.injective h)
  apply List.ext_getElem (hu.trans hv.symm)
  intro t htu htv
  have := congrFun hw ⟨t, hu ▸ htu⟩
  simpa [List.getElem?_eq_getElem htu, List.getElem?_eq_getElem htv] using this

/-- **A k-mer with k = s is selected.** Under every rank function, a string `x` of length `s` is an
open syncmer: its single `s`-mer is `x`, the rightmost smallest at the first and only position
(`w = 1`, `⌈w/2⌉ = 1`).

Source: derived here from the open syncmer rule of J. Shaw and Y. W. Yu, "Proving sequence aligners
can guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem isOpenSyncmer_of_length_eq {s : ℕ} (rank : List α → β) {x : List α}
    (hx : x.length = s) : IsOpenSyncmer s rank x := by
  have hk : kmers s x = [x] := kmers_exact s x hx
  unfold IsOpenSyncmer
  simp only [hk, List.length_singleton, Nat.reduceAdd, Nat.reduceDiv, Nat.sub_self,
    zero_lt_one, exists_true_left]
  intro j hj
  obtain rfl : j = 0 := by omega
  exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩

/-- **Optimal sketched chains exist.** For all `k`, `s`, rank functions, strings `x`, `y` and gap
parameter `ζ`, some chain of sketched anchors is optimal: there are finitely many such chains, and
the empty chain is one.

Source: derived here from the chaining model of J. Shaw and Y. W. Yu, "Proving sequence aligners
can guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Results, "Chaining". -/
theorem exists_isOptimalSketchedChain (k s : ℕ) (rank : List α → β) (x y : List α) (ζ : ℝ) :
    ∃ c, IsOptimalSketchedChain k s rank x y ζ c := by
  have hfin : {c | IsSketchedChain k s rank x y c}.Finite :=
    (finite_setOf_isChain k x y).subset fun _ hc => hc.1
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ (score ζ) hfin
    ⟨[], by simp [IsSketchedChain, SeedChainExtend.IsChain]⟩
  exact ⟨c, hc, hmax⟩

/-- **The density is nonnegative.** `0 ≤ openSyncmerDensity σ s k`.

Source: derived here from the density of J. Shaw and Y. W. Yu, "Proving sequence aligners can
guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem openSyncmerDensity_nonneg (σ s k : ℕ) [NeZero σ] : 0 ≤ openSyncmerDensity σ s k :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split <;> norm_num

/-- **The density is at most one.** `openSyncmerDensity σ s k ≤ 1`.

Source: derived here from the density of J. Shaw and Y. W. Yu, "Proving sequence aligners can
guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem openSyncmerDensity_le_one (σ s k : ℕ) [NeZero σ] : openSyncmerDensity σ s k ≤ 1 := by
  unfold openSyncmerDensity
  calc _ ≤ 𝔼 _π : Equiv.Perm (Fin (Fintype.card (Fin s → Fin σ))), (1 : ℝ) :=
        Finset.expect_le_expect fun π _ => by
          calc _ ≤ 𝔼 _x : Fin k → Fin σ, (1 : ℝ) :=
                Finset.expect_le_expect fun x _ => by split <;> norm_num
            _ = 1 := Finset.expect_const Finset.univ_nonempty _
    _ = 1 := Finset.expect_const Finset.univ_nonempty _

/-- **Every k-mer is selected when k = s.** `openSyncmerDensity σ s s = 1`: a string of length `s`
has a single `s`-mer, which is selected under every order.

Source: derived here from the open syncmer rule of J. Shaw and Y. W. Yu, "Proving sequence aligners
can guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection". -/
theorem openSyncmerDensity_self (σ s : ℕ) [NeZero σ] : openSyncmerDensity σ s s = 1 := by
  unfold openSyncmerDensity
  simp only [isOpenSyncmer_of_length_eq _ (List.length_ofFn (f := _)), ite_true]
  rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty]

/-- **The density is the limiting selected fraction.** For `k > 0`, the one-local method
(`pointwise`) that selects a `k`-mer `W : Fin k → Fin σ` of a word when `List.ofFn W` is an open
syncmer under `smerRank σ s π`, with `π` averaged uniformly, has density `openSyncmerDensity σ s k`
(`HasDensity`): the expected fraction of selected `k`-mers of a uniformly random word of length `n`,
averaged also over `π`, tends to `ρ` as `n` grows.

Source: derived here from `hasDensity_pointwise`; J. Shaw and Y. W. Yu, "Proving sequence aligners
can guarantee accuracy in almost O(m log n) time through an average-case analysis of the
seed-chain-extend heuristic", Genome Research 33(7) (2023), Methods, "Sketching and local k-mer
selection", define the density as the expected fraction of selected `k`-mers over a string of
i.i.d. uniform letters. -/
theorem hasDensity_openSyncmerDensity (σ s : ℕ) [NeZero σ] {k : ℕ} (hk : 0 < k) :
    HasDensity (fun π : Equiv.Perm (Fin (Fintype.card (Fin s → Fin σ))) =>
      pointwise hk fun W : Fin k → Fin σ => IsOpenSyncmer s (smerRank σ s π) (List.ofFn W))
      (openSyncmerDensity σ s k) :=
  hasDensity_pointwise hk _

end Lemmas

end Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend
