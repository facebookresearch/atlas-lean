/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Nussinov
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

import MathlibExt.Combinatorics.NoncrossingPartition.Pairing

/-!
# L & P matchings and inflated hairpins

A complete matching of an ordered backbone is represented by arcs with the left endpoint first.
Vertices are numbered from `0` to `2 * n - 1`, rather than from `1` to `2 * n`. The L & P family
starts from a single edge or a hairpin, inflates edges into ladders, and inserts whole noncrossing
matchings into gaps. The rearrangement of an inflated hairpin permutes the owners of its right
endpoints, keeping all endpoint positions fixed.

## References

* A. F. Jefferson, *The substitution decomposition of matchings and RNA secondary structures*,
  PhD thesis, University of Florida, 2015. The grammar and count are reported by Martinez and Riehl.
* M. A. Martinez and M. Riehl, *A bijection between the set of nesting-similarity classes and
  L & P matchings*, Discrete Mathematics & Theoretical Computer Science 19(2) (2018),
  [doi:10.23638/dmtcs-19-2-1](https://doi.org/10.23638/dmtcs-19-2-1), definitions and §1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.LPMatchings

open Finset
open Cslib.Bioinformatics.RNA.Nussinov (IsStructure)

/-- A pair of endpoint positions, with the left endpoint first for an arc of a matching.
Source: Martinez and Riehl (2018), introduction. -/
abbrev Arc := ℕ × ℕ

/-- A complete matching on `2 * n` positions has increasing, in-bounds arcs, disjoint endpoints,
and covers every position `0, …, 2 * n - 1`. Source: Martinez and Riehl (2018), introduction. -/
def IsComplete (n : ℕ) (M : Finset Arc) : Prop :=
  (∀ p ∈ M, p.1 < p.2 ∧ p.2 < 2 * n) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  (∀ v ∈ range (2 * n), ∃ p ∈ M, v = p.1 ∨ v = p.2)

/-- Arc `p` nests arc `q` if their endpoints are in the order `p₁ < q₁ < q₂ < p₂`.
Source: Martinez and Riehl (2018), introduction. -/
def Nests (p q : Arc) : Prop := p.1 < q.1 ∧ q.1 < q.2 ∧ q.2 < p.2

/-- Arc `p` crosses arc `q` from the left if the endpoints satisfy `p₁ < q₁ < p₂ < q₂`.
Source: Martinez and Riehl (2018), introduction. -/
def Crosses (p q : Arc) : Prop := p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2

/-- In a hairpin the left endpoints are adjacent and the right endpoints are adjacent in the
same order. Source: Martinez and Riehl (2018), Figure 1(a). -/
def FormsHairpin (p q : Arc) : Prop := q.1 = p.1 + 1 ∧ q.2 = p.2 + 1

/-- An arc set is a ladder if each distinct pair of arcs is nested in one direction.
Source: Martinez and Riehl (2018), Figure 1(b). -/
def IsLadder (A : Finset Arc) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Nests p q ∨ Nests q p

/-- Number of nested pairs; the arc with the smaller left endpoint is counted first.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def nestingCount (M : Finset Arc) : ℕ := by
  classical
  exact ((M.product M).filter fun p => Nests p.1 p.2).card

/-- Number of crossed pairs; the arc with the smaller left endpoint is counted first.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def crossingCount (M : Finset Arc) : ℕ := by
  classical
  exact ((M.product M).filter fun p => Crosses p.1 p.2).card

/-- The noncrossing condition on the matching diagram uses the existing RNA structure predicate
with every pair of letters allowed and minimum interior length zero. The separate `IsComplete`
predicate imposes that every vertex is matched. Source: Martinez and Riehl (2018), introduction. -/
def IsNoncrossing (n : ℕ) (M : Finset Arc) : Prop :=
  IsStructure (fun _ _ : Unit => True) 0 (List.replicate (2 * n) ()) M

private theorem isNoncrossing_of_noCrosses {n : ℕ} {M : Finset Arc} (hM : IsComplete n M)
    (h : ∀ p ∈ M, ∀ q ∈ M, ¬ Crosses p q) : IsNoncrossing n M := by
  refine ⟨fun p hp => by simpa using (hM.1 p hp).1, ?_, hM.2.1, h⟩
  intro p hp
  have hr := (hM.1 p hp).2
  have hl := (hM.1 p hp).1.trans hr
  exact ⟨(), (), by simp [hl], by simp [hr], trivial⟩

/-- A complete matching is noncrossing exactly when its crossing count is zero, as in Martinez
and Riehl (2018), introduction. The equivalence with the Nussinov representation is derived here. -/
theorem isNoncrossing_iff_crossingCount_eq_zero {n : ℕ} {M : Finset Arc}
    (hM : IsComplete n M) : IsNoncrossing n M ↔ crossingCount M = 0 := by
  classical
  have hzero : crossingCount M = 0 ↔ ∀ p ∈ M, ∀ q ∈ M, ¬ Crosses p q := by
    rw [crossingCount, card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h p hp q hq
      exact h (mk_mem_product hp hq)
    · rintro h ⟨p, q⟩ hpq
      exact h p (mem_product.mp hpq).1 q (mem_product.mp hpq).2
  rw [hzero]
  exact ⟨fun h => h.noncrossing, isNoncrossing_of_noCrosses hM⟩

/-- Replace arc `e` by a ladder of `extra + 1` arcs. Its left and right endpoint blocks replace
the old endpoints, retaining the order of all other positions. The right block is paired in reverse
order with the left block. Source: Martinez and Riehl (2018), introduction and Figure 1(b). -/
def inflateEdge (M : Finset Arc) (e : Arc) (extra : ℕ) : Finset Arc :=
  let shift := fun x : ℕ => x + (if e.1 < x then extra else 0) + (if e.2 < x then extra else 0)
  ((M.erase e).image fun p => (shift p.1, shift p.2)) ∪
    ((range (extra + 1)).image fun j => (e.1 + j, e.2 + 2 * extra - j))

/-- Insert a matching `N` on `2 * m` positions in one backbone gap of `M`. Position `cut` is the
first inserted position; `cut = 0` and `cut = 2 * n` give the two outside gaps of an `n`-edge
matching. Source: Martinez and Riehl (2018), §1, Figure 3. -/
def insertMatching (M N : Finset Arc) (cut m : ℕ) : Finset Arc :=
  let shift := fun x : ℕ => if x < cut then x else x + 2 * m
  (M.image fun p => (shift p.1, shift p.2)) ∪ (N.image fun p => (cut + p.1, cut + p.2))

/-- The L & P grammar starts with a single edge or a two-edge hairpin. One may inflate an edge
into a ladder or insert a complete noncrossing matching into one gap. Source: Jefferson (2015),
as reported by Martinez and Riehl (2018), introduction; see also their Figure 3. -/
inductive GeneratesLP : ℕ → Finset Arc → Prop
  | single : GeneratesLP 1 {(0, 1)}
  | hairpin : GeneratesLP 2 {(0, 2), (1, 3)}
  | inflate {n : ℕ} {M : Finset Arc} (h : GeneratesLP n M) {e : Arc} (he : e ∈ M)
      (extra : ℕ) : GeneratesLP (n + extra) (inflateEdge M e extra)
  | insert {n m cut : ℕ} {M N : Finset Arc} (h : GeneratesLP n M) (hc : cut ≤ 2 * n)
      (hN : IsComplete m N) (hnc : IsNoncrossing m N) :
      GeneratesLP (n + m) (insertMatching M N cut m)

/-- L & P matchings are the complete matchings given by the L & P grammar.
Source: Jefferson (2015), as reported by Martinez and Riehl (2018), introduction. -/
def IsLP (n : ℕ) (M : Finset Arc) : Prop := IsComplete n M ∧ GeneratesLP n M

/-- The two nonempty arc sets of a maximal inflated hairpin are ladders; every arc of `A` crosses
every arc of `B` from the left, and every crossing of the matching runs from `A` to `B`.
Source: Martinez and Riehl (2018), Definition 1. -/
def IsInflatedHairpin (M A B : Finset Arc) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A ⊆ M ∧ B ⊆ M ∧ IsLadder A ∧ IsLadder B ∧
    (∀ p ∈ A, ∀ q ∈ B, Crosses p q) ∧
    ∀ p ∈ M, ∀ q ∈ M, Crosses p q → p ∈ A ∧ q ∈ B

/-- Every arc outside the hairpin lies in one gap of its endpoints, including the two outside
intervals: it has no hairpin endpoint strictly between its two endpoints.
Source: Martinez and Riehl (2018), §1, Figure 3. -/
def InHairpinGaps (M A B : Finset Arc) : Prop :=
  ∀ p ∈ M, p ∉ A ∪ B → ∀ e ∈ A ∪ B, ¬ (p.1 < e.1 ∧ e.1 < p.2) ∧ ¬ (p.1 < e.2 ∧ e.2 < p.2)

/-- The positions of the left endpoints in the LR sequence. On a complete matching the complement
is exactly the right endpoints. Source: Martinez and Riehl (2018), introduction. -/
def leftEndpoints (M : Finset Arc) : Finset ℕ := M.image Prod.fst

/-- The noncrossing representative of a complete matching `M` is a complete and noncrossing
matching on the same backbone with the same left endpoint set, i.e. the same LR sequence.
Source: Martinez and Riehl (2018), introduction. -/
def IsNCRepresentative (n : ℕ) (M N : Finset Arc) : Prop :=
  IsComplete n N ∧ IsNoncrossing n N ∧ leftEndpoints N = leftEndpoints M

/-- Read arcs from left to right by right endpoint, identifying each arc by its left endpoint.
On a matching this is the same order of edge labels as in Martinez and Riehl (2018), Lemma 1. -/
def rightEndpointOwners (A : Finset Arc) : List ℕ :=
  ((A.image fun p => toLex (p.2, p.1)).sort).map fun p => (ofLex p).2

/-- Keep all endpoint positions but assign the increasing right endpoints of the hairpin first
to the arcs in `B` in reverse left-endpoint order, then to the arcs in `A` in reverse left-endpoint
order. Arcs outside the hairpin are left unchanged. Source: Martinez and Riehl (2018), Lemma 1. -/
def rearrangeHairpin (M A B : Finset Arc) : Finset Arc :=
  let owners := ((leftEndpoints B).sort).reverse ++ ((leftEndpoints A).sort).reverse
  let rights := ((A ∪ B).image Prod.snd).sort
  (M \ (A ∪ B)) ∪ (owners.zip rights).toFinset

/-- The finite set of all complete matchings on `2 * n` vertices. The enumeration by filtering
the powerset of the set of possible endpoint pairs is derived here. -/
noncomputable def completeMatchings (n : ℕ) : Finset (Finset Arc) := by
  classical
  exact ((range (2 * n)).product (range (2 * n))).powerset.filter (IsComplete n)

/-- A diagram occurs in the finite enumeration precisely when it is a complete matching; derived
here from the bounds on its endpoints. -/
theorem mem_completeMatchings {n : ℕ} {M : Finset Arc} :
    M ∈ completeMatchings n ↔ IsComplete n M := by
  classical
  rw [completeMatchings, mem_filter, mem_powerset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro p hp
  obtain ⟨hlt, hr⟩ := h.1 p hp
  exact mem_product.mpr ⟨mem_range.mpr (hlt.trans hr), mem_range.mpr hr⟩

/-- The number of complete noncrossing matchings on `2 * n` ordered positions.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def noncrossingCount (n : ℕ) : ℕ := by
  classical
  exact ((completeMatchings n).filter (IsNoncrossing n)).card

/-- The number of L & P matchings on `2 * n` ordered positions.
Source: Jefferson (2015), as reported by Martinez and Riehl (2018), introduction. -/
noncomputable def lpCount (n : ℕ) : ℕ := by
  classical
  exact ((completeMatchings n).filter (GeneratesLP n)).card

-- The Catalan count already exists for involutions. These conversions are private to its proof.
private def Paired (M : Finset Arc) (i j : ℕ) : Prop := (i, j) ∈ M ∨ (j, i) ∈ M

private theorem paired_exists {n : ℕ} {M : Finset Arc} (hM : IsComplete n M) {i : ℕ}
    (hi : i < 2 * n) : ∃ j, Paired M i j := by
  obtain ⟨⟨a, b⟩, hp, h | h⟩ := hM.2.2 i (mem_range.mpr hi)
  · exact ⟨b, Or.inl (h ▸ hp)⟩
  · exact ⟨a, Or.inr (h ▸ hp)⟩

private theorem paired_bounds {n : ℕ} {M : Finset Arc} (hM : IsComplete n M) {i j : ℕ}
    (hp : Paired M i j) : i < 2 * n ∧ j < 2 * n := by
  rcases hp with hp | hp
  · exact ⟨(hM.1 _ hp).1.trans (hM.1 _ hp).2, (hM.1 _ hp).2⟩
  · exact ⟨(hM.1 _ hp).2, (hM.1 _ hp).1.trans (hM.1 _ hp).2⟩

private theorem incidentArc_unique {n : ℕ} {M : Finset Arc} (hM : IsComplete n M)
    {i : ℕ} {p q : Arc} (hp : p ∈ M) (hq : q ∈ M) (hi : i = p.1 ∨ i = p.2)
    (hj : i = q.1 ∨ i = q.2) : p = q := by
  by_contra hne
  have hd := hM.2.1 p hp q hq hne
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega

private theorem paired_unique {n : ℕ} {M : Finset Arc} (hM : IsComplete n M) {i j k : ℕ}
    (hp : Paired M i j) (hq : Paired M i k) : j = k := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact congrArg Prod.snd (incidentArc_unique hM hp hq (.inl rfl) (.inl rfl))
  · have he := incidentArc_unique hM hp hq (.inl rfl) (.inr rfl)
    exact (congrArg Prod.snd he).trans (congrArg Prod.fst he)
  · have he := incidentArc_unique hM hp hq (.inr rfl) (.inl rfl)
    exact (congrArg Prod.fst he).trans (congrArg Prod.snd he)
  · exact congrArg Prod.fst (incidentArc_unique hM hp hq (.inr rfl) (.inr rfl))

private noncomputable def matchingPartner {n : ℕ} {M : Finset Arc} (hM : IsComplete n M)
    (i : ℕ) : ℕ := if hi : i < 2 * n then (paired_exists hM hi).choose else i

private theorem matchingPartner_paired {n : ℕ} {M : Finset Arc} (hM : IsComplete n M)
    {i : ℕ} (hi : i < 2 * n) : Paired M i (matchingPartner hM i) := by
  rw [matchingPartner, dite_eq_left hi]
  exact (paired_exists hM hi).choose_spec

private theorem matchingPartner_isNCMatching {n : ℕ} {M : Finset Arc} (hM : IsComplete n M)
    (hNC : IsNoncrossing n M) : NoncrossingPartition.IsNCMatching (2 * n) (matchingPartner hM) := by
  let f := matchingPartner hM
  change NoncrossingPartition.IsNCMatching (2 * n) f
  have hp {i : ℕ} (hi : i < 2 * n) : Paired M i (f i) := matchingPartner_paired hM hi
  have hlt {i : ℕ} (hi : i < 2 * n) : f i < 2 * n := (paired_bounds hM (hp hi)).2
  have hfix {i : ℕ} (hi : 2 * n ≤ i) : f i = i := by
    simp [f, matchingPartner, not_lt_of_ge hi]
  refine ⟨fun i hi => hlt hi, ?_, ?_, ?_, fun i hi => hfix hi⟩
  · intro i hi he
    rcases hp hi with h | h <;> have horder := (hM.1 _ h).1 <;> omega
  · intro i hi
    exact paired_unique hM (hp (hlt hi)) (Or.symm (hp hi))
  · intro a b hab hbfa
    have ha : a < 2 * n := by
      by_contra! h
      have hfa := hfix h
      omega
    have hb : b < 2 * n := hbfa.trans (hlt ha)
    have haArc : (a, f a) ∈ M := by
      rcases hp ha with h | h
      · exact h
      · have horder := (hM.1 _ h).1
        omega
    rcases hp hb with h | h
    · have horder := (hM.1 _ h).1
      have hne : (a, f a) ≠ (b, f b) := fun he => hab.ne (congrArg Prod.fst he)
      have hr := (hM.2.1 _ haArc _ h hne).2.2.2
      have hcross := hNC.noncrossing _ haArc _ h
      omega
    · have horder := (hM.1 _ h).1
      have hne : (f b, b) ≠ (a, f a) := fun he => hbfa.ne (congrArg Prod.snd he)
      have hl := (hM.2.1 _ h _ haArc hne).1
      have hcross := hNC.noncrossing _ h _ haArc
      omega

private def involutionArcs (n : ℕ) (f : ℕ → ℕ) : Finset Arc :=
  ((range (2 * n)).filter fun i => i < f i).image fun i => (i, f i)

private theorem mem_involutionArcs {n : ℕ} {f : ℕ → ℕ} {p : Arc} :
    p ∈ involutionArcs n f ↔ p.1 < 2 * n ∧ p.1 < p.2 ∧ f p.1 = p.2 := by
  rcases p with ⟨i, j⟩
  simp only [involutionArcs, mem_image, mem_filter, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨hk, hl⟩, rfl, h⟩
    exact ⟨hk, h ▸ hl, h⟩
  · rintro ⟨hi, hl, h⟩
    exact ⟨i, ⟨hi, h.symm ▸ hl⟩, rfl, h⟩

private theorem involutionArcs_paired {n : ℕ} {f : ℕ → ℕ}
    (hf : NoncrossingPartition.IsNCMatching (2 * n) f) {i : ℕ} (hi : i < 2 * n) :
    Paired (involutionArcs n f) i (f i) := by
  rcases lt_or_gt_of_ne (hf.ne i hi).symm with h | h
  · exact Or.inl (mem_involutionArcs.mpr ⟨hi, h, rfl⟩)
  · exact Or.inr (mem_involutionArcs.mpr ⟨hf.lt i hi, h, hf.invol i hi⟩)

private theorem involutionArcs_complete {n : ℕ} {f : ℕ → ℕ}
    (hf : NoncrossingPartition.IsNCMatching (2 * n) f) : IsComplete n (involutionArcs n f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hl, hlt, h⟩ := mem_involutionArcs.mp hp
    exact ⟨hlt, h ▸ hf.lt p.1 hl⟩
  · intro p hp q hq hne
    obtain ⟨hpl, hpo, hpf⟩ := mem_involutionArcs.mp hp
    obtain ⟨hql, hqo, hqf⟩ := mem_involutionArcs.mp hq
    have hpr : f p.2 = p.1 := hpf ▸ hf.invol p.1 hpl
    have hqr : f q.2 = q.1 := hqf ▸ hf.invol q.1 hql
    refine ⟨fun h => hne (Prod.ext h ?_), fun h => ?_, fun h => ?_,
      fun h => hne (Prod.ext ?_ h)⟩
    · rw [← hpf, ← hqf, h]
    · have he : p.2 = q.1 := by rw [← hpf, ← hqr, h]
      omega
    · have he : p.1 = q.2 := by rw [← hpr, ← hqf, h]
      omega
    · rw [← hpr, ← hqr, h]
  · intro i hi
    rcases involutionArcs_paired hf (mem_range.mp hi) with hp | hp
    · exact ⟨(i, f i), hp, .inl rfl⟩
    · exact ⟨(f i, i), hp, .inr rfl⟩

private theorem involutionArcs_noncrossing {n : ℕ} {f : ℕ → ℕ}
    (hf : NoncrossingPartition.IsNCMatching (2 * n) f) :
    IsNoncrossing n (involutionArcs n f) := by
  apply isNoncrossing_of_noCrosses (involutionArcs_complete hf)
  intro p hp q hq hcross
  have hpf := (mem_involutionArcs.mp hp).2.2
  have hqf := (mem_involutionArcs.mp hq).2.2
  have hnest := hf.nested p.1 q.1 hcross.1 (hpf.symm ▸ hcross.2.1)
  rw [hqf, hpf] at hnest
  exact (lt_asymm hcross.2.2) hnest.2

private noncomputable def ncMatchingEquiv (n : ℕ) :
    {M : Finset Arc // IsComplete n M ∧ IsNoncrossing n M} ≃
      NoncrossingPartition.NCMatching (2 * n) where
  toFun M := ⟨matchingPartner M.2.1, matchingPartner_isNCMatching M.2.1 M.2.2⟩
  invFun f := ⟨involutionArcs n f.1, involutionArcs_complete f.2, involutionArcs_noncrossing f.2⟩
  left_inv M := by
    apply Subtype.ext
    change involutionArcs n (matchingPartner M.2.1) = M.1
    ext p
    rcases p with ⟨i, j⟩
    rw [mem_involutionArcs]
    constructor
    · rintro ⟨hi, hl, h⟩
      have hp := matchingPartner_paired M.2.1 (show i < 2 * n from hi)
      rw [show matchingPartner M.2.1 i = j from h] at hp
      rcases hp with hp | hp
      · exact hp
      · have horder := (M.2.1.1 (j, i) hp).1
        omega
    · intro hp
      obtain ⟨hl, hr⟩ := M.2.1.1 (i, j) hp
      have hi := hl.trans hr
      exact ⟨hi, hl, paired_unique M.2.1 (matchingPartner_paired M.2.1 hi) (Or.inl hp)⟩
  right_inv f := by
    apply Subtype.ext
    funext i
    have hM := involutionArcs_complete f.2
    change matchingPartner hM i = f.1 i
    by_cases hi : i < 2 * n
    · exact paired_unique hM (matchingPartner_paired hM hi) (involutionArcs_paired f.2 hi)
    · rw [matchingPartner, dite_eq_right hi, f.2.fix i (Nat.le_of_not_gt hi)]

/-- The number of complete noncrossing arc matchings on `2 * n` ordered vertices is `catalan n`.
The transfer to arc sets is derived here from `NoncrossingPartition.card_ncMatching`, by matching
arcs with the pairs of a fixed-point-free involution. -/
theorem noncrossingCount_eq_catalan (n : ℕ) : noncrossingCount n = catalan n := by
  classical
  let s := (completeMatchings n).filter (IsNoncrossing n)
  have hm (M : Finset Arc) : M ∈ s ↔ IsComplete n M ∧ IsNoncrossing n M := by
    simp [s, mem_completeMatchings]
  calc
    noncrossingCount n = Nat.card ↥s := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rfl
    _ = Nat.card {M : Finset Arc // IsComplete n M ∧ IsNoncrossing n M} :=
      Nat.card_congr (Equiv.subtypeEquivRight hm)
    _ = Nat.card (NoncrossingPartition.NCMatching (2 * n)) :=
      Nat.card_congr (ncMatchingEquiv n)
    _ = catalan n := by
      rw [NoncrossingPartition.card_ncMatching, ite_eq_left (by omega),
        show (2 * n) / 2 = n by omega]

end Domains.Biology.ComputationalBiology.LPMatchings
