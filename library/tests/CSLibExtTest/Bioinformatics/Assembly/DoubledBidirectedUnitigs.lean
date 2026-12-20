/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DoubledBidirectedUnitigs

/-!
# Tests for maximal unitigs of doubled versus bidirected de Bruijn graphs

Concrete checks over the DNA bases `A, C, G, T`, encoded as `0, 1, 2, 3 : Fin 4`, with the
Watson–Crick complement `dnaComplement`. The main example is the set
`K₁ = {CAC, AAC, ACT, CTA, ATA}` of the source's Figure 4: its doubled graph has the palindromic
maximal unitig `TAT → ATA`, whose first half is the maximal bidirected unitig `(ATA, 1)` with a
lonely inverted loop at its last endpoint side, and the nonpalindromic maximal unitig
`ACT → CTA`, which is also a maximal bidirected unitig. The set `K₂ = {ACC, CAC, CCG}` has a
palindromic maximal unitig of six `3`-mers, and `{AAA}` and `{ATA}` have circular unitigs in
their doubled graphs. Most checks evaluate the definitions directly with `decide`;
`noCircularUnitig_K₁` checks that `G_dbl(K₁)` has no circular unitig through the base
`CompactedDeBruijn.forcedPaths`, and the last check applies `maximalUnitigs_doubled_bidirected` to
`K₁`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.DoubledBidirectedUnitigs

open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (dnaComplement dnaComplement_involutive
  dnaComplement_ne Endpt rc)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (IsUnitig IsNonBranching IsCircular
  forcedPaths mem_forcedPaths)
open Cslib.Bioinformatics.Assembly.DeBruijn (spell)

/-- **Figure 4 set of canonical `3`-mers.** The set `K₁ = {CAC, AAC, ACT, CTA, ATA}` of canonical
DNA `3`-mers, encoded with `A, C, G, T = 0, 1, 2, 3`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG), Figures 4 and 5. -/
def K₁ : Finset (List (Fin 4)) := {[1, 0, 1], [0, 0, 1], [0, 1, 3], [1, 3, 0], [0, 3, 0]}

/-- **Set of canonical `3`-mers with a long palindromic unitig.** The set `K₂ = {ACC, CAC, CCG}`,
whose doubled graph has the maximal unitig `CAC → ACC → CCG → CGG → GGT → GTG` through all six of
its vertices, spelling the palindrome `CACCGGTG`. -/
def K₂ : Finset (List (Fin 4)) := {[0, 1, 1], [1, 0, 1], [1, 1, 2]}

/-- **Vertex side of a test word.** The vertex side `(u, s)` with strand bit `b`. -/
def sd (u : List (Fin 4)) (b : Bool) : Endpt (Fin 4) := toLex (u, b)

/-! ### The doubled graph -/

-- `K₁ ∪ K̄₁` adds `GTG, GTT, AGT, TAG, TAT`.
example : doubled dnaComplement K₁ =
    {[1, 0, 1], [0, 0, 1], [0, 1, 3], [1, 3, 0], [0, 3, 0], [2, 3, 2], [2, 3, 3], [0, 2, 3],
      [3, 0, 2], [3, 0, 3]} := by
  decide

example : IsCanonical dnaComplement K₁ := by
  unfold IsCanonical
  decide

-- `GTT` is not canonical, the palindrome `AT` is.
example : ¬IsCanonical dnaComplement {[2, 3, 3]} := by
  unfold IsCanonical
  decide

example : IsCanonical dnaComplement {[0, 3]} := by
  unfold IsCanonical
  decide

-- `TAT → ATA` is a palindromic maximal unitig of `G_dbl(K₁)`, spelling `TATA`.
example : IsUnitig (doubled dnaComplement K₁) [[3, 0, 3], [0, 3, 0]] := by
  decide

example : spell [[3, 0, 3], [0, 3, 0]] = [3, 0, 3, 0] ∧
    rc dnaComplement [3, 0, 3, 0] = [3, 0, 3, 0] := by
  decide

-- `ACT → CTA` is a nonpalindromic maximal unitig, spelling `ACTA`; `ACT` alone is not maximal.
example : IsUnitig (doubled dnaComplement K₁) [[0, 1, 3], [1, 3, 0]] := by
  decide

example : spell [[0, 1, 3], [1, 3, 0]] = [0, 1, 3, 0] ∧
    rc dnaComplement [0, 1, 3, 0] = [3, 0, 2, 3] := by
  decide

example : ¬IsUnitig (doubled dnaComplement K₁) [[0, 1, 3]] := by
  decide

example : IsUnitig (doubled dnaComplement K₂)
    [[1, 0, 1], [0, 1, 1], [1, 1, 2], [1, 2, 2], [2, 2, 3], [2, 3, 2]] := by
  decide

example : (doubled dnaComplement K₂).card = 6 ∧
    spell [[1, 0, 1], [0, 1, 1], [1, 1, 2], [1, 2, 2], [2, 2, 3], [2, 3, 2]] =
      [1, 0, 1, 1, 2, 2, 3, 2] ∧
    rc dnaComplement [1, 0, 1, 1, 2, 2, 3, 2] = [1, 0, 1, 1, 2, 2, 3, 2] := by
  decide

-- `G_dbl({AAA})` has the circular unitig `AAA → AAA`, and `G_dbl({ATA})` the circular unitig
-- `ATA → TAT → ATA`, whose vertex `TAT` is not in `{ATA}`.
example : ¬NoCircularUnitig dnaComplement {[0, 0, 0]} :=
  fun h => h [[0, 0, 0]] (by decide) (by decide)

example : ¬NoCircularUnitig dnaComplement {[0, 3, 0]} :=
  fun h => h [[0, 3, 0], [3, 0, 3]] (by decide) (by decide)

-- `G_dbl(K₁)` has no circular unitig: every non-branching path lies in `forcedPaths`.
private theorem not_isCircular_of_mem_forcedPaths :
    ∀ q ∈ forcedPaths (doubled dnaComplement K₁) 10,
      ¬IsCircular (doubled dnaComplement K₁) q := by
  decide +kernel

private theorem card_doubled_K₁ : (doubled dnaComplement K₁).card = 10 := by
  decide

private theorem mem_forcedPaths_K₁ (p : List (List (Fin 4)))
    (hp : IsNonBranching (doubled dnaComplement K₁) p) :
    p ∈ forcedPaths (doubled dnaComplement K₁) 10 := by
  have hle : p.toFinset.card ≤ (doubled dnaComplement K₁).card :=
    Finset.card_le_card fun x hx => hp.mem (List.mem_toFinset.1 hx)
  rw [List.toFinset_card_of_nodup hp.nodup, card_doubled_K₁] at hle
  exact (mem_forcedPaths (K := doubled dnaComplement K₁) (p := p) 10).2
    ⟨hp, Nat.le_succ_of_le hle⟩

private theorem noCircularUnitig_K₁ : NoCircularUnitig dnaComplement K₁ :=
  fun p hp => not_isCircular_of_mem_forcedPaths p (mem_forcedPaths_K₁ p hp)

/-! ### The bidirected graph -/

example :
    (sides K₁).card = 10 ∧ sd [0, 0, 1] true ∈ sides K₁ ∧ sd [2, 3, 3] false ∉ sides K₁ := by
  decide

-- `GTT` and `TTG` have a `(1, 0)`-oriented overlap, `AAC` and `TTG` a `(0, 0)`-oriented one;
-- `GTT` and `TTG` have no `(0, 0)`-oriented overlap.
example : IsOverlap dnaComplement (sd [2, 3, 3] true) (sd [3, 3, 2] false) ∧
    IsOverlap dnaComplement (sd [0, 0, 1] false) (sd [3, 3, 2] false) ∧
    ¬IsOverlap dnaComplement (sd [2, 3, 3] false) (sd [3, 3, 2] false) := by
  decide

-- `G_bid(K₁)` has seven edges, three of them inverted loops.
example : (edges dnaComplement K₁).card = 7 := by
  decide

example : s(sd [0, 3, 0] false, sd [0, 3, 0] false) ∈ edges dnaComplement K₁ := by
  decide

example : s(sd [0, 1, 3] true, sd [1, 3, 0] false) ∈ edges dnaComplement K₁ := by
  decide

example : s(sd [0, 3, 0] true, sd [1, 3, 0] true) ∈ edges dnaComplement K₁ := by
  decide

example : s(sd [0, 1, 3] false, sd [1, 3, 0] false) ∉ edges dnaComplement K₁ := by
  decide

-- An inverted loop counts twice in a degree.
example : degree dnaComplement K₁ (sd [0, 3, 0] false) = 2 ∧
    degree dnaComplement K₁ (sd [0, 3, 0] true) = 3 ∧
    degree dnaComplement K₁ (sd [1, 3, 0] true) = 3 ∧
    degree dnaComplement K₁ (sd [1, 0, 1] false) = 0 ∧
    degree dnaComplement K₁ (sd [0, 1, 3] false) = 2 ∧
    degree dnaComplement K₁ (sd [1, 3, 0] false) = 1 := by
  decide

-- The inverted loop at `(ATA, 0)` is lonely, those at `(ATA, 1)` and `(CTA, 1)` are not.
example : IsLonelyLoop dnaComplement K₁ (sd [0, 3, 0] false) ∧
    ¬IsLonelyLoop dnaComplement K₁ (sd [0, 3, 0] true) ∧
    ¬IsLonelyLoop dnaComplement K₁ (sd [1, 3, 0] true) ∧
    ¬IsLonelyLoop dnaComplement K₁ (sd [1, 3, 0] false) := by
  decide

example : IsBidWalk dnaComplement K₁ [sd [0, 1, 3] false, sd [1, 3, 0] false] ∧
    ¬IsBidWalk dnaComplement K₁ [sd [0, 1, 3] true, sd [1, 3, 0] false] ∧
    ¬IsBidWalk dnaComplement K₁ [] ∧ ¬IsBidWalk dnaComplement K₁ [sd [2, 3, 3] false] := by
  decide

-- `CAC → ACT` leaves `CAC` through a side of degree `1` but enters `ACT` through a side of degree
-- `2`; the walk `(ACT, 1), (CAC, 1)` is the other way round.
example : IsBidUnitig dnaComplement K₁ [sd [0, 1, 3] false, sd [1, 3, 0] false] ∧
    ¬IsBidUnitig dnaComplement K₁ [sd [1, 0, 1] false, sd [0, 1, 3] false] ∧
    ¬IsBidUnitig dnaComplement K₁ [sd [0, 1, 3] true, sd [1, 0, 1] true] ∧
    IsBidWalk dnaComplement K₁ [sd [1, 0, 1] false, sd [0, 1, 3] false] ∧
    IsBidWalk dnaComplement K₁ [sd [0, 1, 3] true, sd [1, 0, 1] true] := by
  decide

-- In `G_bid({AAA})` the walk `(AAA, 0), (AAA, 0)` has the degrees of a unitig but repeats a side.
example : IsBidWalk dnaComplement {[0, 0, 0]} [sd [0, 0, 0] false, sd [0, 0, 0] false] ∧
    degree dnaComplement {[0, 0, 0]} (sd [0, 0, 0] true) = 1 ∧
    degree dnaComplement {[0, 0, 0]} (sd [0, 0, 0] false) = 1 ∧
    ¬IsBidUnitig dnaComplement {[0, 0, 0]} [sd [0, 0, 0] false, sd [0, 0, 0] false] := by
  decide

example : IsMaximalBidUnitig dnaComplement K₁ [sd [0, 1, 3] false, sd [1, 3, 0] false] ∧
    IsMaximalBidUnitig dnaComplement K₁ [sd [0, 3, 0] false] ∧
    ¬IsMaximalBidUnitig dnaComplement K₁ [sd [0, 1, 3] false] ∧
    ¬IsMaximalBidUnitig dnaComplement K₁ [sd [1, 3, 0] false] := by
  decide

example : IsMaximalBidUnitig dnaComplement K₂
    [sd [1, 0, 1] false, sd [0, 1, 1] false, sd [1, 1, 2] false] := by
  decide

-- Its two shorter subwalks `(CAC, 0), (ACC, 0)` and `(ACC, 0), (CCG, 0)` are unitigs that extend at
-- one end, so they are not maximal.
example : IsBidUnitig dnaComplement K₂ [sd [1, 0, 1] false, sd [0, 1, 1] false] ∧
    ¬IsMaximalBidUnitig dnaComplement K₂ [sd [1, 0, 1] false, sd [0, 1, 1] false] ∧
    IsBidUnitig dnaComplement K₂ [sd [0, 1, 1] false, sd [1, 1, 2] false] ∧
    ¬IsMaximalBidUnitig dnaComplement K₂ [sd [0, 1, 1] false, sd [1, 1, 2] false] := by
  decide

-- `(ATA, 0)` has a lonely inverted loop at its first endpoint side, `(ATA, 1)` at its last one;
-- the empty list has no endpoint sides.
example : ¬FirstLoop dnaComplement K₁ [] ∧ ¬LastLoop dnaComplement K₁ [] := by
  decide

example : FirstLoop dnaComplement K₁ [sd [0, 3, 0] false] ∧
    ¬LastLoop dnaComplement K₁ [sd [0, 3, 0] false] ∧
    ¬FirstLoop dnaComplement K₁ [sd [0, 3, 0] true] ∧
    LastLoop dnaComplement K₁ [sd [0, 3, 0] true] := by
  decide

example :
    ¬FirstLoop dnaComplement K₂ [sd [1, 0, 1] false, sd [0, 1, 1] false, sd [1, 1, 2] false] ∧
    LastLoop dnaComplement K₂ [sd [1, 0, 1] false, sd [0, 1, 1] false, sd [1, 1, 2] false] ∧
    FirstLoop dnaComplement K₂ [sd [1, 1, 2] true, sd [0, 1, 1] true, sd [1, 0, 1] true] ∧
    ¬LastLoop dnaComplement K₂ [sd [1, 1, 2] true, sd [0, 1, 1] true, sd [1, 0, 1] true] := by
  decide

/-! ### The maps between the two graphs -/

example :
    rev [sd [0, 1, 3] false, sd [1, 3, 0] false] = [sd [1, 3, 0] true, sd [0, 1, 3] true] := by
  decide

-- `(CTA, 1), (ACT, 1)` spells `TAG ⊙ AGT = TAGT`.
example : bidSpell dnaComplement [sd [1, 3, 0] true, sd [0, 1, 3] true] = [3, 0, 2, 3] ∧
    bidSpell dnaComplement [sd [0, 1, 3] false, sd [1, 3, 0] false] = [0, 1, 3, 0] := by
  decide

example : walkMap dnaComplement [[3, 0, 2], [0, 2, 3]] = [sd [1, 3, 0] true, sd [0, 1, 3] true] ∧
    walkMap dnaComplement [[0, 1, 3], [1, 3, 0]] = [sd [0, 1, 3] false, sd [1, 3, 0] false] := by
  decide

example : headMap dnaComplement [[3, 0, 3], [0, 3, 0]] = [sd [0, 3, 0] true] := by
  decide

-- On lists of odd length `n + 1` the map keeps the first `⌊(n + 1) / 2⌋` entries.
example : headMap dnaComplement [[1, 0, 1], [0, 1, 1], [1, 1, 2]] = [sd [1, 0, 1] false] ∧
    headMap dnaComplement [[1, 0, 1]] = [] := by
  decide

example : headMap dnaComplement
    [[1, 0, 1], [0, 1, 1], [1, 1, 2], [1, 2, 2], [2, 2, 3], [2, 3, 2]] =
      [sd [1, 0, 1] false, sd [0, 1, 1] false, sd [1, 1, 2] false] := by
  decide

/-! ### The main theorem on `K₁` -/

-- The hypotheses of `maximalUnitigs_doubled_bidirected` hold for `K₁`, so the first half of the
-- palindromic maximal unitig `TAT → ATA` is a maximal bidirected unitig with a lonely inverted
-- loop only at its last endpoint side.
example : IsMaximalBidUnitig dnaComplement K₁ (headMap dnaComplement [[3, 0, 3], [0, 3, 0]]) ∧
    ¬FirstLoop dnaComplement K₁ (headMap dnaComplement [[3, 0, 3], [0, 3, 0]]) ∧
    LastLoop dnaComplement K₁ (headMap dnaComplement [[3, 0, 3], [0, 3, 0]]) :=
  (maximalUnitigs_doubled_bidirected dnaComplement_involutive dnaComplement_ne (k := 3)
    (by decide) (by decide) (by unfold IsCanonical; decide) noCircularUnitig_K₁).2.2.2.1
    ⟨by decide, by decide⟩

end Cslib.Bioinformatics.Assembly.DoubledBidirectedUnitigs
