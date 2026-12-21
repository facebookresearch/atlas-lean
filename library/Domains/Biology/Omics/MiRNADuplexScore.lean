/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.PositionWeightedLocal

/-!
# Position-weighted complementarity of a microRNA duplex

Both input strands are written 5′ to 3′. Reverse the target for antiparallel pairing, but do
not complement it: the substitution matrix itself scores complementarity. Number the *whole*
microRNA from one before taking any local alignment. Only paired residues are weighted;
opening or extending a gap is independent of the position.

This is the exact affine-gap optimum. John et al., Materials and Methods, “miRNA target
prediction” (first paragraph), describe a restricted gap-extension search in miRanda 1.0;
we do not reproduce that implementation shortcut. Formation energy and aligned orthologous-site
observations are inputs, not predictions made by the alignment score.

Source: B. John, A. J. Enright, A. Aravin, T. Tuschl, C. Sander and D. S. Marks,
“Human MicroRNA Targets”, PLoS Biology 2(11) (2004), e363, Materials and Methods,
“miRNA target prediction”. https://doi.org/10.1371/journal.pbio.0020363
-/

@[expose] public section

namespace Domains.Biology.Omics.MiRNADuplexScore

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Alignment
open Cslib.Bioinformatics.Alignment.PositionWeightedLocal

/-- The four RNA bases. -/
inductive Base where
  | A | C | G | U
  deriving DecidableEq, Repr

/-- The RNA substitution score is `+5` for A:U or G:C in either order, `+2` for G:U in either
order, and `-3` for every other pair. -/
def pairScore : Base → Base → ℤ
  | .A, .U | .U, .A | .C, .G | .G, .C => 5
  | .G, .U | .U, .G => 2
  | _, _ => -3

/-- The published profile is `2` at one-based microRNA positions `1 ≤ p ≤ 11` and `1` elsewhere.
Position zero is unused. -/
def positionWeight (p : ℕ) : ℤ := if 1 ≤ p ∧ p ≤ 11 then 2 else 1

/-- For a microRNA base `a` at position `p` and a target base `b` at any position `q`,
`weightedPair w (a, p) (b, q) = w p * pairScore a b`. Neither gap costs nor target positions
are weighted. -/
def weightedPair (w : ℕ → ℤ) (a b : Base × ℕ) : ℤ := w a.2 * pairScore a.1 b.1

/-- For a Watson–Crick pair (`pairScore a b = 5`), its contribution at `1 ≤ p ≤ 11` is
strictly larger than at `q > 11`. This compares fixed columns, not reoptimized site scores. -/
theorem proximal_match_gt_distal {a b : Base} (hab : pairScore a b = 5)
    {p q : ℕ} (hp : 1 ≤ p ∧ p ≤ 11) (hq : 11 < q) :
    weightedPair positionWeight (a, q) (b, 0) < weightedPair positionWeight (a, p) (b, 0) := by
  simp [weightedPair, positionWeight, hp, not_le.mpr hq, hab]

/-- On any fixed trace and for any integer `k`, weighting each pair by `k` gives `k` times
the pair-only score (zero gap costs) plus the gap-only score with unchanged costs `o, e`. -/
theorem affineScore_uniform (k o e : ℤ) (A : Alignment (Base × ℕ)) :
    affineScore (weightedPair (fun _ => k)) o e A =
      k * affineScore (fun a b => pairScore a.1 b.1) 0 0 A +
        affineScore (fun _ _ => 0) o e A :=
  affineScore_scale_pairs (fun (a b : Base × ℕ) => pairScore a.1 b.1) k o e A

/-- In a fixed trace with prefix `pre` and suffix `post`, changing the partner of `a` from
`c` to `b` changes the score by `w a.2 * (pairScore a.1 b.1 - pairScore a.1 c.1)`.
Neither the sign of `w` nor the adjacent gap runs are restricted. -/
theorem replace_pair_delta (w : ℕ → ℤ) (o e : ℤ) (a b c : Base × ℕ)
    (pre post : Alignment (Base × ℕ)) :
    affineScore (weightedPair w) o e (pre ++ (some a, some b) :: post) -
      affineScore (weightedPair w) o e (pre ++ (some a, some c) :: post) =
        w a.2 * (pairScore a.1 b.1 - pairScore a.1 c.1) := by
  rw [affineScore_replace_pair, weightedPair, weightedPair, mul_sub]

/-- For two strands supplied 5′ to 3′, maximize the weighted affine trace score over all local
alignments of the **whole, one-numbered microRNA** against the **reversed target**. A paired
column contributes `w p * pairScore a b`; a length-`k` gap run contributes `o + (k - 1) * e`.
Numbering precedes slicing, so a local start or gap never restarts the position count. -/
def siteScore (w : ℕ → ℤ) (o e : ℤ) (m target : List Base) : ℤ :=
  tableMax (weightedPair w) o e (m.zipIdx 1) (target.reverse.zipIdx 1)

/-- The miRanda site score `S = max_A S(A)` over local antiparallel alignments. A trace sums
`w p * pairScore a b` over pairs (`+5` Watson–Crick, `+2` wobble, `-3` mismatch), with `2×`
weight at positions 1–11 and `1×` elsewhere. Each gap run of length `k ≥ 1` contributes
`-8 - 2 * (k - 1)` (opening `-8`, extension `-2`), independently of position. -/
def duplexScore : List Base → List Base → ℤ := siteScore positionWeight (-8) (-2)

/-- Unit weights erase the position labels: the local score is the maximum of ordinary
unweighted Gotoh table values over intervals on the antiparallel strands. -/
theorem siteScore_one (o e : ℤ) (m target : List Base) :
    siteScore (fun _ => 1) o e m target = localTable pairScore o e m target.reverse := by
  have h : weightedPair (fun _ => 1) = fun a b => pairScore a.1 b.1 := by
    funext a b
    simp [weightedPair]
  simpa [siteScore, tableMax_eq_localTable, h, List.zipIdx_map_fst] using
    localTable_map Prod.fst pairScore o e (m.zipIdx 1) (target.reverse.zipIdx 1)

/-- With unit weights and equal nonpositive gap costs this is the Smith–Waterman table on
unannotated bases. Without equal gap costs the appropriate specialization is affine Gotoh. -/
theorem siteScore_one_linear (g : ℤ) (hg : g ≤ 0) (m target : List Base) :
    siteScore (fun _ => 1) g g m target = SmithWaterman.swTab pairScore g m target.reverse := by
  rw [siteScore_one, localTable_eq_swTab _ _ hg]

/-- Uniform rescaling of the entire score, including both gap costs, commutes with local
optimization for a nonnegative factor (also for zero). -/
theorem siteScore_scale (w : ℕ → ℤ) (k o e : ℤ) (hk : 0 ≤ k) (m target : List Base) :
    siteScore (fun p => k * w p) (k * o) (k * e) m target = k * siteScore w o e m target := by
  have h : weightedPair (fun p => k * w p) = fun a b => k * weightedPair w a b := by
    funext a b
    exact mul_assoc ..
  simpa only [siteScore, h] using tableMax_scale (weightedPair w) k o e hk _ _

/-- A better pair at any positively weighted position strictly improves a fixed trace, even in
the presence of gap runs on either side. It need not improve an optimum attained elsewhere. -/
theorem replace_pair_strict (w : ℕ → ℤ) (o e : ℤ) (a b c : Base × ℕ)
    (hw : 0 < w a.2) (hbc : pairScore a.1 c.1 < pairScore a.1 b.1)
    (pre post : Alignment (Base × ℕ)) :
    affineScore (weightedPair w) o e (pre ++ (some a, some c) :: post) <
      affineScore (weightedPair w) o e (pre ++ (some a, some b) :: post) := by
  apply sub_pos.mp
  rw [replace_pair_delta]
  exact mul_pos hw (sub_pos.mpr hbc)

/-- With fixed physical inputs, the site score is achieved, and upper-bounds every affine trace
on an infix of the numbered microRNA and an infix of the antiparallel target. -/
theorem siteScore_isGreatest (w : ℕ → ℤ) (o e : ℤ) (m target : List Base) :
    IsGreatest {z | ∃ A, IsLocalAlignment A (m.zipIdx 1) (target.reverse.zipIdx 1) ∧
      affineScore (weightedPair w) o e A = z} (siteScore w o e m target) :=
  tableMax_isGreatest ..

/-! ## Filtering and reporting scored sites -/

/-- The reference genomes for which John et al. report predictions. -/
inductive ReferenceSpecies where
  | human | zebrafish
  deriving DecidableEq, Repr

/-- The species pairs for which John et al. give identity thresholds. -/
inductive Comparison where
  | humanMouse | humanRat | zebrafishFugu
  deriving DecidableEq, Repr

/-- Human–mouse and human–rat comparisons support human reference sites; zebrafish–fugu
comparisons support zebrafish reference sites. -/
def Comparison.reference : Comparison → ReferenceSpecies
  | .humanMouse | .humanRat => .human
  | .zebrafishFugu => .zebrafish

/-- Evidence for a counterpart of this same miRNA site. The two positions refer to columns in
aligned UTRs (not the transcript positions used for reporting). Counts use the supplied site
alignment; `orthologousUTRs` records whether the UTRs belong to orthologous genes. -/
structure SiteComparison where
  /-- The reference and counterpart species being compared. -/
  species : Comparison
  /-- Whether the two aligned UTRs belong to orthologous genes. -/
  orthologousUTRs : Bool
  /-- Position of the reference hit in the aligned UTR coordinates. -/
  referenceColumn : ℕ
  /-- Position of the counterpart hit in the same aligned coordinate system. -/
  counterpartColumn : ℕ
  /-- Number of identical residues in the site comparison. -/
  identical : ℕ
  /-- Number of residues compared, the denominator of the sequence identity. -/
  compared : ℕ
  /-- Complementarity score of the match in the counterpart genome. -/
  counterpartScore : ℤ
  /-- Formation energy of that same counterpart duplex, in kcal/mol. -/
  counterpartEnergy : ℚ
  deriving DecidableEq, Repr

/-- A candidate site has both `S > 90` and `ΔG < -17` kcal/mol. The energy of formation from
the completely dissociated state is a separate input; equality at either threshold fails. -/
def candidateSite (score : ℤ) (energy : ℚ) : Bool := decide (90 < score ∧ energy < -17)

/-- A counterpart for the same or homologous microRNA must pass `S > 90` and `ΔG < -17`
kcal/mol in its own genome, come from an orthologous UTR, and lie within `±10` residues in
aligned UTR coordinates. The counts must satisfy `0 < compared` and `identical ≤ compared`.
Of the compared residues, at least 90% must be identical for human–mouse or human–rat, and
at least 70% for zebrafish–fugu. -/
def conserved (v : SiteComparison) : Bool :=
  let pct := match v.species with
    | .humanMouse | .humanRat => 90
    | .zebrafishFugu => 70
  candidateSite v.counterpartScore v.counterpartEnergy && v.orthologousUTRs &&
    decide (v.referenceColumn ≤ v.counterpartColumn + 10 ∧
      v.counterpartColumn ≤ v.referenceColumn + 10 ∧ 0 < v.compared ∧ v.identical ≤ v.compared ∧
      pct * v.compared ≤ 100 * v.identical)

/-- One scored reference-transcript hit with its formation energy and counterpart observations.
`position` is a nucleotide coordinate on `transcript`; unlike `referenceColumn`, it is local to
that transcript rather than to a cross-species alignment. -/
structure Hit (Transcript MiRNA : Type*) where
  /-- Reference species of this hit, not inferred from its counterpart evidence. -/
  reference : ReferenceSpecies
  /-- The reference transcript on which this hit occurs. -/
  transcript : Transcript
  /-- The microRNA paired at this site. -/
  mirna : MiRNA
  /-- Nucleotide position of the site on the reference transcript. -/
  position : ℕ
  /-- Complementarity score for the site, for example `duplexScore` on its duplex. -/
  score : ℤ
  /-- Free energy of formation of the aligned duplex, in kcal/mol. -/
  energy : ℚ
  /-- Site observations for the same or homologous miRNA in the comparison species. -/
  counterparts : List SiteComparison
  deriving DecidableEq, Repr

variable {T M : Type*}

/-- A hit with `S > 90` and `ΔG < -17` kcal/mol is retained if and only if it has a conserved
counterpart for **its own** reference species: either mouse or rat for human, fugu for zebrafish.
One observation must meet all the counterpart conditions. -/
def retained (h : Hit T M) : Bool :=
  candidateSite h.score h.energy && h.counterparts.any fun v =>
    decide (v.species.reference = h.reference) && conserved v

/-- A hit is retained exactly when its score exceeds 90, its energy is below `-17` kcal/mol,
and some single conserved observation in `h.counterparts` matches its reference species. -/
theorem retained_iff (h : Hit T M) : retained h = true ↔
    90 < h.score ∧ h.energy < -17 ∧
      ∃ v ∈ h.counterparts, v.species.reference = h.reference ∧ conserved v = true := by
  simp [retained, candidateSite, List.any_eq_true, and_assoc]

/-- Rank by decreasing score, then increasing energy. Equal score and energy give equal rank. -/
def ranksBefore (a b : Hit T M) : Bool :=
  decide (b.score < a.score ∨ (a.score = b.score ∧ a.energy ≤ b.energy))

private theorem ranks_trans (a b c : Hit T M) : ranksBefore a b → ranksBefore b c →
    ranksBefore a c := by
  simp only [ranksBefore, decide_eq_true_eq]
  rintro (h | ⟨h, he⟩) (k | ⟨k, ke⟩)
  · exact Or.inl (k.trans h)
  · exact Or.inl (k ▸ h)
  · exact Or.inl (h ▸ k)
  · exact Or.inr ⟨h.trans k, he.trans ke⟩

private theorem ranks_total (a b : Hit T M) : (ranksBefore a b || ranksBefore b a) = true := by
  simp only [ranksBefore, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy a.score b.score with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases le_total a.energy b.energy with he | he
    · exact Or.inl (Or.inr ⟨h, he⟩)
    · exact Or.inr (Or.inr ⟨h.symm, he⟩)
  · exact Or.inl (Or.inl h)

/-- Retained hits in descending score order, using lower energy to break score ties. -/
def rankedHits (hits : List (Hit T M)) : List (Hit T M) :=
  (hits.filter retained).mergeSort ranksBefore

/-- Ranking orders the retained hits by both keys. -/
theorem rankedHits_ordered (hits : List (Hit T M)) : (rankedHits hits).Pairwise
    (fun a b => ranksBefore a b = true) := List.pairwise_mergeSort ranks_trans ranks_total _

/-- No hit is introduced or lost at the ranking stage except those rejected by the filter. -/
theorem mem_rankedHits {h : Hit T M} {hits : List (Hit T M)} :
    h ∈ rankedHits hits ↔ h ∈ hits ∧ retained h = true := by
  rw [rankedHits, List.mem_mergeSort, List.mem_filter]

/-- Hits compete exactly when they have the same reference species and transcript, different
microRNAs, and positions at distance `≤ 25` nt (inclusive), measured on that transcript. -/
def competes [DecidableEq T] [DecidableEq M] (a b : Hit T M) : Bool :=
  decide (a.reference = b.reference ∧ a.transcript = b.transcript ∧ a.mirna ≠ b.mirna ∧
    a.position ≤ b.position + 25 ∧ b.position ≤ a.position + 25)

variable [DecidableEq T] [DecidableEq M]

/-- Scan a ranked list. Keep its first hit, remove the hits competing with it, and repeat on the
remaining list. Thus suppression is by a reported hit, not by a transitive proximity cluster. -/
def suppressNearby : List (Hit T M) → List (Hit T M)
  | [] => []
  | h :: hs => h :: suppressNearby (hs.filter fun t => !competes h t)
termination_by hs => hs.length
decreasing_by
  apply Nat.lt_succ_of_le
  simpa using List.length_filter_le (fun t : {t // t ∈ hs} => !competes h t.val) hs.attach

private theorem suppress_sublist (l : List (Hit T M)) : (suppressNearby l).Sublist l := by
  cases l with
  | nil => rw [suppressNearby]
  | cons h hs =>
    rw [suppressNearby]
    exact ((suppress_sublist _).trans List.filter_sublist).cons_cons h
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem suppress_separated (l : List (Hit T M)) :
    (suppressNearby l).Pairwise (fun a b => competes a b = false) := by
  cases l with
  | nil => rw [suppressNearby]; exact .nil
  | cons h hs =>
    rw [suppressNearby, List.pairwise_cons]
    refine ⟨fun x hx => ?_, suppress_separated _⟩
    have hm := (suppress_sublist _).subset hx
    simpa using (List.mem_filter.mp hm).2
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem suppress_covers {h : Hit T M} (l : List (Hit T M))
    (hl : l.Pairwise (fun a b => ranksBefore a b = true)) (hh : h ∈ l) :
    h ∈ suppressNearby l ∨
    ∃ w ∈ suppressNearby l, competes w h = true ∧ ranksBefore w h = true := by
  cases heq : l with
  | nil => simp [heq] at hh
  | cons x xs =>
    rw [heq] at hh hl
    rw [suppressNearby]
    rcases List.mem_cons.mp hh with rfl | hm
    · exact Or.inl List.mem_cons_self
    · obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      by_cases hc : competes x h = true
      · exact Or.inr ⟨x, List.mem_cons_self, hc, hx h hm⟩
      · have hmem : h ∈ xs.filter (fun t => !competes x t) := by simp [hm, hc]
        rcases suppress_covers _ (hxs.sublist List.filter_sublist) hmem with hp | ⟨w, hw, hc', hr⟩
        · exact Or.inl (List.mem_cons_of_mem _ hp)
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hc', hr⟩
termination_by l.length
decreasing_by rw [heq]; exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Rank retained hits by decreasing `S`, then increasing `ΔG`. A reported winner suppresses
other microRNAs on the same reference transcript at distance `≤ 25` nt. For overlapping
neighborhoods and exact two-key ties we use the following convention: only reported winners
suppress, and ties preserve input order. These choices are not specified by John et al. -/
def reportHits (hits : List (Hit T M)) : List (Hit T M) := suppressNearby (rankedHits hits)

/-- The report is a sublist of the ranked retained hits: every reported hit is retained
(`mem_rankedHits`), and the report preserves the two-key ordering (`rankedHits_ordered`). -/
theorem reportHits_sublist (hits : List (Hit T M)) : (reportHits hits).Sublist (rankedHits hits) :=
  suppress_sublist _

/-- Two reported hits cannot compete. -/
theorem reportHits_separated (hits : List (Hit T M)) :
    (reportHits hits).Pairwise (fun a b => competes a b = false) := suppress_separated _

/-- Every retained input hit is reported or directly suppressed by a reported, at-least-as-good
competitor. A rejected hit or a hit that was itself suppressed cannot suppress another. -/
theorem reportHits_covers {h : Hit T M} {hits : List (Hit T M)} (hm : h ∈ hits)
    (hr : retained h = true) : h ∈ reportHits hits ∨
    ∃ w ∈ reportHits hits, competes w h = true ∧ ranksBefore w h = true :=
  suppress_covers _ (rankedHits_ordered _) (mem_rankedHits.mpr ⟨hm, hr⟩)

/-- **Position-weighted complementarity score for miRNA-target duplexes.** A microRNA at
5′-end position `p` contributes its pair score (`+5` Watson–Crick, `+2` G:U, `-3` mismatch)
with `2×` weight at `1 ≤ p ≤ 11` and `1×` elsewhere. A gap run of length `k ≥ 1` contributes
`-8 - 2 * (k - 1)`; `S` is the attained maximum of `affineScore` on local alignments against
the reversed target. A hit is retained if and only if `S > 90`, `ΔG < -17` kcal/mol, and at least
one of its counterpart observations is conserved and has the hit's own reference species. That
same counterpart must pass both thresholds in its own genome, lie within `±10` residues in
aligned orthologous UTRs, and meet the site identity threshold: `≥ 90%` for human with mouse or
rat, or `≥ 70%` for zebrafish with fugu.

The report is a sublist of the retained hits ranked by decreasing score, then increasing energy.
No two reported hits compete: competition requires the same reference species and transcript,
different microRNAs, and a distance of at most 25 nt. Every omitted retained hit has a reported
competitor ranked at least as highly. The predicate leaves open which competitor survives an exact
tie or an overlap between neighborhoods. Only `reportHits` fixes these choices: it breaks exact
ties by input order and greedily suppresses competitors of each reported winner.

`reportHits_spec` proves the predicate for this report when each input score is computed from the
given strands. Formation energy and aligned counterpart observations are inputs. -/
def PositionWeightedComplementarity (hits : List (Hit T M)) (strand : M → List Base)
    (segment : Hit T M → List Base) (reported : List (Hit T M)) : Prop :=
  (∀ h ∈ hits,
    IsGreatest {z | ∃ A, IsLocalAlignment A ((strand h.mirna).zipIdx 1)
      ((segment h).reverse.zipIdx 1) ∧ affineScore (weightedPair positionWeight) (-8) (-2) A = z}
      h.score ∧
    (retained h = true ↔ 90 < h.score ∧ h.energy < -17 ∧
      ∃ v ∈ h.counterparts, v.species.reference = h.reference ∧ conserved v = true) ∧
    (retained h = true → h ∈ reported ∨
      ∃ w ∈ reported, competes w h = true ∧ ranksBefore w h = true)) ∧
  reported.Sublist (rankedHits hits) ∧ reported.Pairwise (fun a b => ranksBefore a b = true) ∧
  reported.Pairwise (fun a b => competes a b = false)

/-- If each input score is the computed `duplexScore` of its microRNA and target segment, the
greedy `reportHits` satisfies `PositionWeightedComplementarity`. In the unit-weight, linear-gap
special case, for every `g ≤ 0` the score reduces to Smith–Waterman on the unannotated strands. -/
theorem reportHits_spec (hits : List (Hit T M)) (strand : M → List Base)
    (segment : Hit T M → List Base)
    (hs : ∀ h ∈ hits, h.score = duplexScore (strand h.mirna) (segment h)) :
    PositionWeightedComplementarity hits strand segment (reportHits hits) ∧
    ∀ h ∈ hits, ∀ g : ℤ, g ≤ 0 → siteScore (fun _ => 1) g g (strand h.mirna) (segment h) =
      SmithWaterman.swTab pairScore g (strand h.mirna) (segment h).reverse := by
  refine ⟨⟨?_, reportHits_sublist hits, (rankedHits_ordered hits).sublist (reportHits_sublist hits),
    reportHits_separated hits⟩, fun h _ g hg => siteScore_one_linear g hg _ _⟩
  intro h hh
  refine ⟨?_, retained_iff h, reportHits_covers hh⟩
  rw [hs h hh]
  exact siteScore_isGreatest ..

end Domains.Biology.Omics.MiRNADuplexScore
