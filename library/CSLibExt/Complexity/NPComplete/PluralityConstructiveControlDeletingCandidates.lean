/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Plurality constructive control by deleting candidates

In the unique-winner model with complete preference lists, deciding whether at most `k`
deletions of other candidates can make the distinguished candidate the sole plurality winner
is NP-complete. Numbers use binary encoding. Malformed inputs are rejected.

The certificate is a list of candidate labels to delete when there are voters; for an empty
electorate the empty certificate suffices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates

open MetaMathlibExt BitstringEncoding ComplexityTheory

private abbrev Instance := PluralityConstructiveControlDeletingCandidatesInstance
private abbrev Votes := List (List ℕ)
private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ### The election -/

-- Complete a prescribed initial segment in increasing order.
private def ballot (p : ℕ) (l : List ℕ) :=
  l ++ (List.range (p + 1)).filter fun a => decide (a ∉ l)

private theorem ballot_perm {p : ℕ} {l : List ℕ} (hd : l.Nodup) (hl : ∀ a ∈ l, a ≤ p) :
    (ballot p l).Perm (List.range (p + 1)) := by
  have h : (ballot p l).Nodup := by
    refine List.nodup_append.mpr ⟨hd, List.nodup_range.filter _, ?_⟩
    intro a ha b hb e
    exact of_decide_eq_true (List.mem_filter.mp hb).2 (e ▸ ha)
  rw [List.perm_ext_iff_of_nodup h List.nodup_range]
  intro a
  by_cases ha : a ∈ l
  · simp [ballot, ha, Nat.lt_succ_of_le (hl a ha)]
  · simp [ballot, ha]

-- With the last label absent from the prefix, any surviving smaller label blocks it.
private theorem ballot_blocked {a p : ℕ} {S : Finset ℕ} {l : List ℕ}
    (ha : a ∈ S) (hap : a < p) (hp : p ∉ l) :
    (ballot p l).find? (· ∈ S) ≠ some p := by
  rw [ballot, List.range_succ, List.filter_append, ← List.append_assoc, List.find?_append]
  let t := l ++ (List.range p).filter fun x => decide (x ∉ l)
  have hat : a ∈ t := by by_cases h : a ∈ l <;> simp [t, h, hap]
  have hpt : p ∉ t := by simp [t, hp]
  cases h : t.find? (· ∈ S) with
  | none => exact False.elim (List.find?_eq_none.mp h a hat (by simpa using ha))
  | some b =>
    intro e
    have e' : b = p := Option.some.inj e
    exact hpt (e' ▸ List.mem_of_find?_eq_some h)

private def guards (n k : ℕ) := (List.range (k + 1)).map (n + ·)

private theorem mem_guards {n k a : ℕ} : a ∈ guards n k ↔ n ≤ a ∧ a < n + k + 1 := by
  simp only [guards, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨a - n, by omega, by omega⟩

private theorem guards_nodup (n k : ℕ) : (guards n k).Nodup :=
  (List.nodup_map_iff (fun _ _ h => Nat.add_left_cancel h)).mpr List.nodup_range

private def vertexVotes (n p : ℕ) := (List.range n).map fun a => ballot p [a, p]

private def edgeVotes (n p : ℕ) (es : Edges) := es.map fun e => ballot p [e.1, e.2, n]

private def guardVotes (n k p : ℕ) := (guards n k).map fun a => ballot p [a]

private def copies (r : ℕ) (V : Votes) := (List.replicate r V).flatten

-- Labels below n are vertices, the next k+1 labels are guards and the last label is p.
private def votes (n k p : ℕ) (es : Edges) :=
  let b := n + es.length
  List.replicate (b + 1) (ballot p [p]) ++ vertexVotes n p ++ edgeVotes n p es ++
    copies (b + k) (guardVotes n k p)

private def election (n k : ℕ) (es : Edges) : Instance :=
  let p := n + k + 1
  (p + 1, p, votes n k p es, k)

private theorem election_wf {n : ℕ} (k : ℕ) {es : Edges}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (election n k es) := by
  refine ⟨Nat.lt_succ_self _, fun l hl => ?_⟩
  simp only [election, votes, copies, List.mem_append, List.mem_flatten, List.mem_replicate,
    vertexVotes, edgeVotes, guardVotes, List.mem_map, List.mem_range] at hl
  rcases hl with (((⟨_, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨e, h, rfl⟩) | ⟨L, ⟨_, rfl⟩, hL⟩)
  · exact ballot_perm (by simp) (by simp)
  · exact ballot_perm (by simp; omega) (by simp; omega)
  · obtain ⟨hi, hj⟩ := he e h
    exact ballot_perm (by simp; omega) (by simp; omega)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
    have := mem_guards.mp ha
    exact ballot_perm (by simp) (by simp; omega)

/-! ### Scores -/

private theorem score_append (V W : Votes) (S : Finset ℕ) (a : ℕ) :
    pluralityScore (V ++ W) S a = pluralityScore V S a + pluralityScore W S a := by
  simp [pluralityScore]

private theorem score_copies (r : ℕ) (V : Votes) (S : Finset ℕ) (a : ℕ) :
    pluralityScore (copies r V) S a = r * pluralityScore V S a := by
  induction r with
  | zero => simp [copies, pluralityScore]
  | succ r ih =>
    rw [show copies (r + 1) V = V ++ copies r V by simp [copies, List.replicate_succ],
      score_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem score_map {α : Type} (L : List α) (f : α → List ℕ) (S : Finset ℕ) (a : ℕ) :
    pluralityScore (L.map f) S a =
      (L.filter fun x => (f x).find? (· ∈ S) = some a).length := by
  simp [pluralityScore, List.filter_map, Function.comp_def]

private theorem score_none {α : Type} {L : List α} {f : α → List ℕ} {S : Finset ℕ} {a : ℕ}
    (h : ∀ x ∈ L, (f x).find? (· ∈ S) ≠ some a) : pluralityScore (L.map f) S a = 0 := by
  rw [score_map, List.filter_eq_nil_iff.mpr (by simpa only [decide_eq_true_eq] using h)]
  rfl

private theorem score_base {p : ℕ} {S : Finset ℕ} (hp : p ∈ S) (r a : ℕ) :
    pluralityScore (List.replicate r (ballot p [p])) S a = if p = a then r else 0 := by
  rw [pluralityScore, List.filter_replicate]
  simp only [ballot, List.cons_append, List.find?_cons, decide_eq_true hp, decide_eq_true_eq,
    Option.some.injEq]
  split <;> simp

private def left (p : ℕ) (E : Finset ℕ) := Finset.range (p + 1) \ E

private theorem mem_left {a p : ℕ} {E : Finset ℕ} :
    a ∈ left p E ↔ a ≤ p ∧ a ∉ E := by simp [left]

private theorem score_vertices {n p : ℕ} {E : Finset ℕ} (hn : n < p) (hp : p ∈ left p E) :
    pluralityScore (vertexVotes n p) (left p E) p = (E ∩ Finset.range n).card := by
  rw [vertexVotes, score_map]
  have h : ((List.range n).filter fun a => (ballot p [a, p]).find? (· ∈ left p E) = some p) =
      (List.range n).filter fun a => decide (a ∈ E) := by
    apply List.filter_congr
    intro a ha
    have lt := (List.mem_range.mp ha).trans hn
    by_cases he : a ∈ E
    · have : a ∉ left p E := fun h => (mem_left.mp h).2 he
      simp [ballot, this, hp, he]
    · have : a ∈ left p E := mem_left.mpr ⟨lt.le, he⟩
      simp [ballot, this, lt.ne, he]
  rw [h, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext a
  simp [and_comm]

private theorem surviving_guard {n k : ℕ} {E : Finset ℕ} (hk : E.card ≤ k) :
    ∃ a ∈ guards n k, a ∈ left (n + k + 1) E := by
  have h : E.card < (guards n k).toFinset.card := by
    rw [List.toFinset_card_of_nodup (guards_nodup n k)]
    simpa [guards] using Nat.lt_succ_of_le hk
  obtain ⟨a, ha, hE⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have h' := List.mem_toFinset.mp ha
  exact ⟨a, h', mem_left.mpr ⟨(mem_guards.mp h').2.le, hE⟩⟩

private theorem score_p {n k : ℕ} {es : Edges} {E : Finset ℕ}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hk : E.card ≤ k)
    (hp : n + k + 1 ∉ E) :
    let p := n + k + 1
    pluralityScore (votes n k p es) (left p E) p =
      n + es.length + 1 + (E ∩ Finset.range n).card := by
  let p := n + k + 1
  have hn : n < p := by unfold p; omega
  have hps : p ∈ left p E := mem_left.mpr ⟨le_rfl, hp⟩
  obtain ⟨a, ha, hs⟩ := surviving_guard (n := n) hk
  have hap : a < p := (mem_guards.mp ha).2
  have hed : pluralityScore (edgeVotes n p es) (left p E) p = 0 := by
    apply score_none
    intro e h
    obtain ⟨hi, hj⟩ := he e h
    exact ballot_blocked hs hap (by simp; omega)
  have hgd : pluralityScore (guardVotes n k p) (left p E) p = 0 := by
    apply score_none
    intro g hg
    have hgp : g < p := (mem_guards.mp hg).2
    exact ballot_blocked hs hap (by simp [hgp.ne'])
  change pluralityScore (votes n k p es) (left p E) p = _
  simp only [votes, score_append, score_copies, score_base hps, ite_true, score_vertices hn hps,
    hed, hgd, Nat.mul_zero, Nat.add_zero]

private theorem guard_bound {a n k p : ℕ} {S : Finset ℕ} (es : Edges)
    (ha : a ∈ guards n k) (hs : a ∈ S) :
    pluralityScore (edgeVotes n p es) S a + (n + es.length + k) ≤
      pluralityScore (votes n k p es) S a := by
  have h : 0 < pluralityScore (guardVotes n k p) S a := by
    rw [guardVotes, score_map, List.length_filter_pos_iff]
    exact ⟨a, ha, by simp [ballot, hs]⟩
  have := Nat.mul_le_mul_left (n + es.length + k) h
  simp only [votes, score_append, score_copies]
  omega

private theorem score_guards {n k p : ℕ} {S : Finset ℕ} (h : ∀ g ∈ guards n k, g ∈ S) (a : ℕ) :
    pluralityScore (guardVotes n k p) S a = if a ∈ guards n k then 1 else 0 := by
  rw [guardVotes, score_map]
  have hfilter : (List.filter (fun g => (ballot p [g]).find? (· ∈ S) = some a) (guards n k)) =
      (guards n k).filter fun g => g == a := by
    apply List.filter_congr
    intro g hg
    rw [Bool.eq_iff_iff]
    simp [ballot, h g hg]
  rw [hfilter, ← List.count_eq_length_filter]
  split
  · exact List.count_eq_one_of_mem (guards_nodup n k) ‹_›
  · exact List.count_eq_zero_of_not_mem ‹_›

private theorem wins_of_independent {n k : ℕ} {es : Edges} {E : Finset ℕ}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hE : ∀ a ∈ E, a < n) (hc : E.card = k)
    (hi : ∀ e ∈ es, e.1 ∈ E → e.2 ∉ E) :
    let p := n + k + 1
    IsUniquePluralityWinner (votes n k p es) (left p E) p := by
  let p := n + k + 1
  have hn : n < p := by unfold p; omega
  have hp : p ∉ E := fun h => hn.asymm (hE p h)
  have hps : p ∈ left p E := mem_left.mpr ⟨le_rfl, hp⟩
  have hg (g : ℕ) (h : g ∈ guards n k) : g ∈ left p E := by
    obtain ⟨h₁, h₂⟩ := mem_guards.mp h
    exact mem_left.mpr ⟨h₂.le, fun hm => h₁.not_gt (hE _ hm)⟩
  have sub : E ⊆ Finset.range n := fun a ha => Finset.mem_range.mpr (hE a ha)
  have hscore : pluralityScore (votes n k p es) (left p E) p = n + es.length + 1 + k := by
    rw [score_p he hc.le hp, Finset.inter_eq_left.mpr sub, hc]
  refine ⟨hps, fun a _ hap => ?_⟩
  change pluralityScore (votes n k p es) (left p E) a < pluralityScore (votes n k p es) (left p E) p
  rw [hscore]
  have hpa : p ≠ a := Ne.symm hap
  simp only [votes, score_append, score_base hps, hpa, ↓reduceIte, score_copies,
    score_guards hg, Nat.zero_add]
  split
  next ha =>
    have hna := (mem_guards.mp ha).1
    have hv : pluralityScore (vertexVotes n p) (left p E) a = 0 := by
      apply score_none
      intro v h
      have hv := (List.mem_range.mp h).trans_le hna
      by_cases hs : v ∈ left p E <;> simp [ballot, hs, hps, hv.ne, hpa]
    have hed : pluralityScore (edgeVotes n p es) (left p E) a = 0 := by
      apply score_none
      intro e h
      obtain ⟨hu, hv⟩ := he e h
      by_cases hm : e.1 ∈ E
      · have h₁ : e.1 ∉ left p E := fun h => (mem_left.mp h).2 hm
        have h₂ : e.2 ∈ left p E := mem_left.mpr ⟨(hv.trans hn).le, hi e h hm⟩
        simp [ballot, h₁, h₂, (hv.trans_le hna).ne]
      · have h₁ : e.1 ∈ left p E := mem_left.mpr ⟨(hu.trans (hv.trans hn)).le, hm⟩
        simp [ballot, h₁, (hu.trans (hv.trans_le hna)).ne]
    rw [hv, hed, Nat.mul_one]
    omega
  next =>
    have hv : pluralityScore (vertexVotes n p) (left p E) a ≤ n := by
      rw [vertexVotes, score_map]
      exact (List.length_filter_le _ _).trans_eq List.length_range
    have hed : pluralityScore (edgeVotes n p es) (left p E) a ≤ es.length := by
      rw [edgeVotes, score_map]
      exact List.length_filter_le _ _
    omega

private theorem election_iff {n : ℕ} (k : ℕ) {es : Edges}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    PluralityConstructiveControlDeletingCandidatesFeasible (election n k es) ↔
      ∃ E : Finset ℕ, (∀ a ∈ E, a < n) ∧ E.card = k ∧ ∀ e ∈ es, e.1 ∈ E → e.2 ∉ E := by
  let p := n + k + 1
  have hn : n < p := by unfold p; omega
  change (∃ E : Finset ℕ, E ⊆ Finset.range (p + 1) ∧ p ∉ E ∧ E.card ≤ k ∧
    IsUniquePluralityWinner (votes n k p es) (left p E) p) ↔ _
  constructor
  · rintro ⟨E, -, hp, hk, -, hwin⟩
    have bound (a : ℕ) (ha : a ∈ guards n k) (hs : a ∈ left p E) :
        pluralityScore (edgeVotes n p es) (left p E) a + (n + es.length + k) <
          n + es.length + 1 + (E ∩ Finset.range n).card := by
      have h := (guard_bound (p := p) es ha hs).trans_lt (hwin a hs (mem_guards.mp ha).2.ne)
      rwa [score_p he hk hp] at h
    obtain ⟨g, hg, hs⟩ := surviving_guard (n := n) hk
    have := bound g hg hs
    have hsub : E ∩ Finset.range n ⊆ E := Finset.inter_subset_left
    have hcard := Finset.card_le_card hsub
    have heq : E ∩ Finset.range n = E := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hE (a : ℕ) (ha : a ∈ E) : a < n :=
      Finset.mem_range.mp (Finset.inter_eq_left.mp heq ha)
    refine ⟨E, hE, by omega, fun e h hu hv => ?_⟩
    have hns : n ∈ left p E := mem_left.mpr ⟨hn.le, fun h => (hE n h).false⟩
    have hbad := bound n (mem_guards.mpr ⟨le_rfl, hn⟩) hns
    have hpos : 0 < pluralityScore (edgeVotes n p es) (left p E) n := by
      rw [edgeVotes, score_map, List.length_filter_pos_iff]
      have h₁ : e.1 ∉ left p E := fun h => (mem_left.mp h).2 hu
      have h₂ : e.2 ∉ left p E := fun h => (mem_left.mp h).2 hv
      exact ⟨e, h, by simp [ballot, h₁, h₂, hns]⟩
    omega
  · rintro ⟨E, hE, hc, hi⟩
    exact ⟨E, fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_lt ((hE a ha).trans hn)),
      fun h => hn.asymm (hE p h), hc.le, wins_of_independent he hE hc hi⟩

/-! ### Polynomial-time list operations -/

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun z : α × β => f z.1 z.2)) : PolyRaw (fun x => (l x).filter (f x)) := by
  refine (hl.listFlatMap (f := fun x a => if f x a then [a] else [])
    (hf.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons a t ih => cases h : f x a <;> simp [h, ih]

private theorem polyAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun z : α × β => f z.1 z.2)) : PolyRaw (fun x => (l x).all (f x)) := by
  have h := (polyFilter (f := f) hl hf).comp PolyRaw.length
  refine ((h.pair (hl.comp PolyRaw.length)).comp PolyRaw.natEq).congr fun x => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true, List.length_filter_eq_length_iff]

private theorem polyMem {a : α → ℕ} {l : α → List ℕ} (ha : PolyRaw a) (hl : PolyRaw l) :
    PolyRaw (fun x => decide (a x ∈ l x)) := by
  have h := polyFilter (f := fun x b => decide (a x = b)) hl
    (((PolyRaw.fst.comp ha).pair PolyRaw.snd).comp PolyRaw.natEq)
  refine (((PolyRaw.const 0).pair (h.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_filter_pos_iff]

private theorem polyNot {f : α → Bool} (h : PolyRaw f) : PolyRaw (fun x => !f x) :=
  PolyRaw.boolOp (fun a _ => !a) h (PolyRaw.const false)

private theorem polyNotMem {a : α → ℕ} {l : α → List ℕ} (ha : PolyRaw a) (hl : PolyRaw l) :
    PolyRaw (fun x => decide (a x ∉ l x)) :=
  (polyNot (polyMem ha hl)).congr fun x => by simp

private theorem polyBallot {p : α → ℕ} {l : α → List ℕ}
    (hr : PolyRaw (fun x => List.range (p x + 1))) (hl : PolyRaw l) :
    PolyRaw (fun x => ballot (p x) (l x)) :=
  hl.append (polyFilter (f := fun x a => decide (a ∉ l x)) hr
    (polyNotMem PolyRaw.snd (PolyRaw.fst.comp hl)))

private theorem polyCopies {r : α → ℕ} {v : α → β} (hr : PolyRaw (fun x => List.range (r x)))
    (hv : PolyRaw v) : PolyRaw (fun x => List.replicate (r x) (v x)) :=
  (hr.listMap (f := fun x _ => v x) (PolyRaw.fst.comp hv)).congr fun x => by
    rw [List.map_const', List.length_range]

end

/-! ### Reduction from INDEPENDENT-SET -/

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private abbrev GraphData := ℕ × Edges × ℕ × ℕ

-- Reuse the validated adjacency-bit to edge-list conversion, ignoring the density threshold.
private def parse (x : Bits) : GraphData :=
  (bitDecode (α := GraphData) (cliqueToDensest x)).elim (0, [], 1, 0) (fun y => y)

private theorem polyParse : PolyRaw parse := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  exact PolyRaw.of_bits (isPolyTime_cliqueToDensest.comp (PolyRaw.decodeElim
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c c))
      (polyCanonical_prod c c)))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d))
      (polyDecodable_prod d d))) PolyRaw.id (0, [], 1, 0)))

private theorem parse_bounds (x : Bits) :
    (parse x).1 + (parse x).2.1.length + (parse x).2.2.1 ≤ (bitEncode x).length + 1 := by
  have hx := PolyRaw.length_le_encode_list x
  have hnil : (bitDecode (α := GraphData) []).elim (0, [], 1, 0) (fun y => y) = (0, [], 1, 0) := rfl
  unfold parse cliqueToDensest
  cases h : decodeKG x with
  | none => simp [hnil]
  | some q =>
    obtain ⟨k, n, b⟩ := q
    have hx' : x.length = k + n + b.length + 2 := by
      rw [decodeKG_eq_some_iff.mp h]
      simp [encodeKG]; omega
    by_cases hb : b.length = (pairs n).length
    · have := (edges_sublist n b).length_le
      simp only [hb, ↓reduceIte, bitDecode_bitEncode, Option.elim_some]
      omega
    · simp [hb, hnil]

private def transform (x : Bits) := election (parse x).1 (parse x).2.2.1 (parse x).2.1

private theorem polyTransform : PolyRaw transform := by
  let n := fun x => (parse x).1
  let k := fun x => (parse x).2.2.1
  let es := fun x => (parse x).2.1
  let p := fun x => n x + k x + 1
  let b := fun x => n x + (es x).length
  have hn : PolyRaw n := polyParse.comp PolyRaw.fst
  have hk : PolyRaw k := ((polyParse.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have he : PolyRaw es := (polyParse.comp PolyRaw.snd).comp PolyRaw.fst
  have hp : PolyRaw p := ((hn.pair hk).comp BinaryNatArith.natAdd_raw).comp PolyRaw.succ
  have hb : PolyRaw b := (hn.pair (he.comp PolyRaw.length)).comp BinaryNatArith.natAdd_raw
  have bounded (x : Bits) : b x + k x ≤ (bitEncode x).length + 1 := parse_bounds x
  have rng {g : Bits → ℕ} (hg : PolyRaw g) (h : ∀ x, g x ≤ b x + k x + 2) :=
    hg.range (Polynomial.X + Polynomial.C 3) (fun x => by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have := h x
      have := bounded x
      omega)
  have hr := rng (hp.comp PolyRaw.succ) (by intro x; dsimp [p, b]; omega)
  have hv : PolyRaw (fun x => vertexVotes (n x) (p x)) :=
    (rng hn (by intro x; dsimp [b]; omega)).listMap
      (f := fun x a => ballot (p x) [a, p x])
      (polyBallot (p := fun z : Bits × ℕ => p z.1) (PolyRaw.fst.comp hr)
        (PolyRaw.snd.cons (PolyRaw.fst.comp hp).singleton))
  have hd : PolyRaw (fun x => edgeVotes (n x) (p x) (es x)) :=
    he.listMap (f := fun x (e : ℕ × ℕ) => ballot (p x) [e.1, e.2, n x])
      (polyBallot (p := fun z : Bits × (ℕ × ℕ) => p z.1) (PolyRaw.fst.comp hr)
        ((PolyRaw.snd.comp PolyRaw.fst).cons
          ((PolyRaw.snd.comp PolyRaw.snd).cons (PolyRaw.fst.comp hn).singleton)))
  have hg : PolyRaw (fun x => guards (n x) (k x)) :=
    (rng (hk.comp PolyRaw.succ) (by intro x; omega)).listMap (f := fun x i => n x + i)
      (((PolyRaw.fst.comp hn).pair PolyRaw.snd).comp BinaryNatArith.natAdd_raw)
  have hgv : PolyRaw (fun x => guardVotes (n x) (k x) (p x)) :=
    hg.listMap (f := fun x g => ballot (p x) [g])
      (polyBallot (p := fun z : Bits × ℕ => p z.1) (PolyRaw.fst.comp hr) PolyRaw.snd.singleton)
  have hg' := polyCopies (rng ((hb.pair hk).comp BinaryNatArith.natAdd_raw)
    (by intro x; dsimp; omega)) hgv
  have hfirst := polyCopies (rng (hb.comp PolyRaw.succ) (by intro x; omega))
    (polyBallot (p := p) hr hp.singleton)
  exact (hp.comp PolyRaw.succ).pair (hp.pair
    ((((hfirst.append hv).append hd).append (hg'.comp PolyRaw.flatten)).pair hk))

private theorem indep_iff {k n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ E : Finset ℕ, (∀ a ∈ E, a < n) ∧ E.card = k ∧
        ∀ e ∈ edgesOfBits n bits, e.1 ∈ E → e.2 ∉ E := by
  simp only [← SimpleGraph.isNClique_compl, ← toGraph_map_not hb, exists_natClique_iff]
  refine exists_congr fun E => and_congr_right fun hE => and_congr_right fun _ => ?_
  constructor
  · intro h e he hu hv
    obtain ⟨hi, hj⟩ := edge_increasing he
    have hadj := (mem_edges hb hi hj).mp he
    have hneg := h _ hu _ hv hi
    rw [adjBits_map_not hb hi.ne (hE _ hu) hj, hadj] at hneg
    contradiction
  · intro h u hu v hv huv
    have hne : (u, v) ∉ edgesOfBits n bits := fun he => h _ he hu hv
    rw [mem_edges hb huv (hE _ hv)] at hne
    rw [adjBits_map_not hb huv.ne (hE _ hu) (hE _ hv)]
    simpa using hne

private theorem transform_correct (x : Bits) :
    indSetDec x = pluralityConstructiveControlDeletingCandidatesDec (bitEncode (transform x)) := by
  have hno : pluralityConstructiveControlDeletingCandidatesDec
      (bitEncode (election 0 1 [])) = false := by
    have he : ∀ e ∈ ([] : Edges), e.1 < e.2 ∧ e.2 < 0 := by simp
    simp only [pluralityConstructiveControlDeletingCandidatesDec, bitDecode_bitEncode,
      decide_eq_false_iff_not, election_iff 1 he]
    rintro ⟨-, E, hE, hc, -⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    exact Nat.not_lt_zero _ (hE a ha)
  have hbad (h : cliqueToDensest x = []) : transform x = election 0 1 [] := by
    have : parse x = (0, [], 1, 0) := by rw [parse, h]; rfl
    simp [transform, this]
  cases hx : decodeKG x with
  | none => rw [hbad (by rw [cliqueToDensest, hx]), hno, indSetDec, kgDec_of_decodeKG_eq_none hx]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    apply Bool.eq_iff_iff.mpr
    rw [indSetDec, decodeKG_eq_some_iff.mp hx, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have h : parse (encodeKG k n bits) = (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [parse, cliqueToDensest, decodeKG_encodeKG, hb]
      have he : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun _ h => edge_increasing h
      simp only [hb, true_and, transform, h, pluralityConstructiveControlDeletingCandidatesDec,
        bitDecode_bitEncode, decide_eq_true_eq, election_wf k he, election_iff k he, indep_iff hb]
    · rw [← decodeKG_eq_some_iff.mp hx, hbad (by simp [cliqueToDensest, hx, hb]), hno]
      simp [hb]

private theorem hardness : ∀ L : DecisionProblem, L ∈ NP →
    Cslib.CookLevin.PolyManyOneRed L pluralityConstructiveControlDeletingCandidatesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed indSetDec_npHard
    ⟨fun x => bitEncode (transform x), polyTransform.isPolyTime.comp polyEncode, transform_correct⟩

/-! ### Checking a deletion certificate -/

-- Enumerate positions in the given row, never the untrusted binary candidate count.
private def validRow (m : ℕ) (l : List ℕ) :=
  decide (l.length = m) && (List.range l.length).all fun a => decide (a ∈ l)

private theorem validRow_iff (m : ℕ) (l : List ℕ) :
    validRow m l = true ↔ l.Perm (List.range m) := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨rfl, h⟩
    have sub : List.range l.length ⊆ l := fun a => h a
    exact ((List.nodup_range.subperm sub).perm_of_length_le (by simp)).symm
  · intro h
    have hl := h.length_eq.trans List.length_range
    rw [hl]
    exact ⟨rfl, fun _ ha => h.symm.subset ha⟩

private def tally (m : ℕ) (V : Votes) (t : List ℕ) (a : ℕ) :=
  (V.filter fun l =>
    decide (a ∈ (l.filter fun x => decide (x < m) && decide (x ∉ t)).take 1)).length

private theorem tally_eq (m : ℕ) (V : Votes) (t : List ℕ) (a : ℕ) :
    tally m V t a = pluralityScore V (Finset.range m \ t.toFinset) a := by
  have h (x : ℕ) : (decide (x < m) && decide (x ∉ t)) =
      decide (x ∈ Finset.range m \ t.toFinset) := by rw [Bool.eq_iff_iff]; simp
  unfold tally pluralityScore
  congr 1
  apply List.filter_congr
  intro l _
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, h, List.take_one, List.head?_filter]
  simp

private def beats (m p : ℕ) (V : Votes) (t : List ℕ) (a : ℕ) :=
  decide (a = p) || decide (a ∈ t) || decide (tally m V t a < tally m V t p)

private def check (q : Instance × List ℕ) :=
  let i := q.1
  let t := q.2
  let V := i.2.2.1
  let p := i.2.1
  let k := i.2.2.2
  (decide (p < i.1) && V.all (validRow i.1)) &&
    if decide (V.length = 0) then !decide (k + 1 < i.1)
    else !decide (k < t.length) && decide (p ∉ t) &&
      (t.all fun a => decide (a < i.1)) && V.flatten.all (beats i.1 p V t)

-- With no voters, all surviving candidates tie. No list of exponentially many deletions is needed.
private theorem empty_iff {m p k : ℕ} (hp : p < m) :
    PluralityConstructiveControlDeletingCandidatesFeasible (m, p, [], k) ↔ m ≤ k + 1 := by
  have hm := Finset.mem_range.mpr hp
  constructor
  · rintro ⟨E, hE, -, hk, hp', hw⟩
    have h : Finset.range m \ E ⊆ ({p} : Finset ℕ) := by
      intro a ha
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact (Nat.lt_irrefl 0) (hw a ha hne)
    have hc := Finset.card_le_card h
    rw [Finset.card_sdiff_of_subset hE, Finset.card_range, Finset.card_singleton] at hc
    change E.card ≤ k at hk
    omega
  · intro h
    refine ⟨(Finset.range m).erase p, Finset.erase_subset _ _, Finset.notMem_erase _ _, ?_, ?_, ?_⟩
    · change ((Finset.range m).erase p).card ≤ k
      rw [Finset.card_erase_of_mem hm, Finset.card_range]
      omega
    · exact Finset.mem_sdiff.mpr ⟨hm, Finset.notMem_erase _ _⟩
    · intro a ha hne
      exact False.elim ((Finset.mem_sdiff.mp ha).2
        (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp ha).1⟩))

private theorem flatten_iff {m p k : ℕ} {V : Votes} (hw : WellFormed (m, p, V, k))
    (hv : V ≠ []) (a : ℕ) : a ∈ V.flatten ↔ a < m := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil V hv
  constructor
  · intro h
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp h
    exact List.mem_range.mp ((hw.2 r hr).subset ha)
  · intro h
    exact List.mem_flatten.mpr ⟨l, hl, (hw.2 l hl).symm.subset (List.mem_range.mpr h)⟩

private theorem check_iff (m p k : ℕ) (V : Votes) (t : List ℕ) :
    check ((m, p, V, k), t) = true ↔ WellFormed (m, p, V, k) ∧
      (if V = [] then m ≤ k + 1 else t.length ≤ k ∧ p ∉ t ∧ (∀ a ∈ t, a < m) ∧
        IsUniquePluralityWinner V (Finset.range m \ t.toFinset) p) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, validRow_iff, decide_eq_true_eq,
    WellFormed, List.length_eq_zero_iff]
  refine and_congr_right fun hw => ?_
  by_cases hv : V = []
  · simp [hv]
  simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq, beats, Bool.or_eq_true, tally_eq, IsUniquePluralityWinner,
    Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, flatten_iff (k := k) (p := p) hw hv]
  grind

private theorem sound {i : Instance} {t : List ℕ} (h : check (i, t) = true) :
    WellFormed i ∧ PluralityConstructiveControlDeletingCandidatesFeasible i := by
  obtain ⟨m, p, V, k⟩ := i
  obtain ⟨hw, hc⟩ := (check_iff _ _ _ _ _).mp h
  refine ⟨hw, ?_⟩
  split at hc
  next hv => subst V; exact (empty_iff hw.1).mpr hc
  next =>
    obtain ⟨hl, hp, hb, hwin⟩ := hc
    exact ⟨t.toFinset, fun a ha => Finset.mem_range.mpr (hb a (List.mem_toFinset.mp ha)),
      fun h => hp (List.mem_toFinset.mp h), (List.toFinset_card_le t).trans hl, hwin⟩

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : PluralityConstructiveControlDeletingCandidatesFeasible i) :
    ∃ t : List ℕ, check (i, t) = true ∧ (bitEncode t).length ≤
      i.2.2.1.flatten.length * (2 * i.2.2.1.flatten.length + 1) := by
  obtain ⟨m, p, V, k⟩ := i
  by_cases hv : V = []
  · subst V
    refine ⟨[], (check_iff _ _ _ _ _).mpr ⟨hw, ?_⟩, le_rfl⟩
    simpa using (empty_iff hw.1).mp hf
  obtain ⟨E, he, hp, hk, hwin⟩ := hf
  have hb (a : ℕ) (ha : a ∈ E.toList) : a < m :=
    Finset.mem_range.mp (he (Finset.mem_toList.mp ha))
  refine ⟨E.toList, (check_iff _ _ _ _ _).mpr ⟨hw, ?_⟩, ?_⟩
  · simp only [hv, ↓reduceIte, Finset.length_toList, Finset.toList_toFinset]
    exact ⟨hk, fun h => hp (Finset.mem_toList.mp h), hb, hwin⟩
  · have hs : List.range m ⊆ V.flatten :=
      fun a ha => (flatten_iff hw hv a).mpr (List.mem_range.mp ha)
    have hm : m ≤ V.flatten.length := by simpa using (List.nodup_range.subperm hs).length_le
    have hl : E.toList.length ≤ m := by
      simpa using (Finset.card_le_card he : E.card ≤ (Finset.range m).card)
    exact bounded_nat_list_encode_length_le E.toList V.flatten.length (hl.trans hm)
      (fun a ha => (hb a ha).trans_le hm)

/-! ### Running the verifier on bit strings -/

private theorem polyValid : PolyRaw (fun z : ℕ × List ℕ => validRow z.1 z.2) :=
  PolyRaw.boolOp Bool.and (((PolyRaw.snd.comp PolyRaw.length).pair PolyRaw.fst).comp PolyRaw.natEq)
    (polyAll (f := fun (z : ℕ × List ℕ) a => decide (a ∈ z.2))
      (PolyRaw.snd.comp PolyRaw.rangeLength) (polyMem PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)))

section
variable {α : Type} [BitstringEncoding α] {m p a : α → ℕ} {V : α → Votes} {t : α → List ℕ}

private theorem polyTally (hm : PolyRaw m) (hv : PolyRaw V) (ht : PolyRaw t) (ha : PolyRaw a) :
    PolyRaw (fun x => tally (m x) (V x) (t x) (a x)) := by
  have filtered : PolyRaw (fun z : α × List ℕ =>
      z.2.filter fun y => decide (y < m z.1) && decide (y ∉ t z.1)) :=
    polyFilter (f := fun (z : α × List ℕ) (y : ℕ) => decide (y < m z.1) && decide (y ∉ t z.1))
      PolyRaw.snd (PolyRaw.boolOp Bool.and
        ((PolyRaw.snd.pair (PolyRaw.fst.comp (PolyRaw.fst.comp hm))).comp PolyRaw.natLt)
        (polyNotMem PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.fst.comp ht))))
  have top := (filtered.pair (PolyRaw.const 0)).comp PolyRaw.dropTakeOne
  have first : PolyRaw (fun z : α × List ℕ =>
      (z.2.filter fun y => decide (y < m z.1) && decide (y ∉ t z.1)).take 1) :=
    top.congr fun z => by rw [List.drop_zero]
  exact (polyFilter (f := fun x (l : List ℕ) => decide (a x ∈
      (l.filter fun y => decide (y < m x) && decide (y ∉ t x)).take 1)) hv
    (polyMem (PolyRaw.fst.comp ha) first)).comp PolyRaw.length

private theorem polyBeats (hm : PolyRaw m) (hp : PolyRaw p) (hv : PolyRaw V)
    (ht : PolyRaw t) (ha : PolyRaw a) :
    PolyRaw (fun x => beats (m x) (p x) (V x) (t x) (a x)) :=
  PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or ((ha.pair hp).comp PolyRaw.natEq) (polyMem ha ht))
    (((polyTally hm hv ht ha).pair (polyTally hm hv ht hp)).comp PolyRaw.natLt)

end

private theorem polyCheck : PolyRaw check := by
  have hi : PolyRaw (fun q : Instance × List ℕ => q.1) := PolyRaw.fst
  have ht : PolyRaw (fun q : Instance × List ℕ => q.2) := PolyRaw.snd
  have hm := hi.comp PolyRaw.fst
  have hp := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have htail := (hi.comp PolyRaw.snd).comp PolyRaw.snd
  have hv := htail.comp PolyRaw.fst
  have hk := htail.comp PolyRaw.snd
  have rows := polyAll (f := fun (q : Instance × List ℕ) => validRow q.1.1) hv
    (((PolyRaw.fst.comp hm).pair PolyRaw.snd).comp polyValid)
  have ok := PolyRaw.boolOp Bool.and ((hp.pair hm).comp PolyRaw.natLt) rows
  have budget := polyNot ((hk.pair (ht.comp PolyRaw.length)).comp PolyRaw.natLt)
  have bound := polyAll (f := fun (q : Instance × List ℕ) a => decide (a < q.1.1)) ht
    ((PolyRaw.snd.pair (PolyRaw.fst.comp hm)).comp PolyRaw.natLt)
  have win := polyAll (f := fun (q : Instance × List ℕ) => beats q.1.1 q.1.2.1 q.1.2.2.1 q.2)
    (hv.comp PolyRaw.flatten) (polyBeats (PolyRaw.fst.comp hm) (PolyRaw.fst.comp hp)
      (PolyRaw.fst.comp hv) (PolyRaw.fst.comp ht) PolyRaw.snd)
  have test := ((hv.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have empty := polyNot (((hk.comp PolyRaw.succ).pair hm).comp PolyRaw.natLt)
  exact PolyRaw.boolOp Bool.and ok (test.ite empty (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and budget (polyNotMem hp ht)) bound) win))

private def input (x : Bits) : Instance := (bitDecode x).elim (0, 0, [], 0) (fun i => i)

private theorem polyInput : PolyRaw input := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  exact PolyRaw.of_bits (PolyRaw.decodeElim
    (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list c)) c)))
    (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list d)) d))) PolyRaw.id (0, 0, [], 0))

private def verify (q : Bits × Bits) :=
  let cert := bitDecode (α := List ℕ) q.2
  cert.isSome && check (input q.1, cert.elim [] (fun t => t))

private theorem polyVerify : IsPolyTime verify := by
  have d := polyDecodable_list polyDecodable_nat
  have cert := PolyRaw.of_bits (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat) d
    PolyRaw.id [])
  have good := PolyRaw.of_bits (d _ (PolyRaw.id (α := Bits)).isPolyTime)
  exact (PolyRaw.boolOp Bool.and (PolyRaw.snd.comp good)
    (((PolyRaw.fst.comp polyInput).pair (PolyRaw.snd.comp cert)).comp polyCheck)).isPolyTime

private theorem membership : pluralityConstructiveControlDeletingCandidatesDec ∈ NP := by
  have flat := (((polyInput.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst).comp
    PolyRaw.flatten
  obtain ⟨P, hP⟩ := IsPolyTime.length_bound (flat.isPolyTime.comp polyEncode)
  refine ⟨P * (Polynomial.C 2 * P + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [pluralityConstructiveControlDeletingCandidatesDec, hx, verify, input, check]
  | some i =>
    simp only [pluralityConstructiveControlDeletingCandidatesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, ht, hb⟩ := complete hw hf
      have hl := hP x
      change (bitEncode (input x).2.2.1.flatten).length ≤ P.eval x.length at hl
      rw [input, hx, Option.elim_some] at hl
      have h := (PolyRaw.length_le_encode_list _).trans hl
      refine ⟨bitEncode t, hb.trans ?_, by simp [verify, input, hx, ht]⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]
      exact Nat.mul_le_mul h (by omega)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some t =>
        simp only [verify, input, hx, hw, Option.isSome_some, Option.elim_some, Bool.true_and] at hv
        exact sound hv

/-- **PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES is NP-complete.** Source:
Bartholdi, Tovey and Trick (1992); Faliszewski, Hemaspaandra, Hemaspaandra and Rothe (2009),
Table 1. -/
public theorem pluralityConstructiveControlDeletingCandidates_npComplete :
    pluralityConstructiveControlDeletingCandidatesDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pluralityConstructiveControlDeletingCandidatesDec :=
  ⟨membership, hardness⟩

end MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates
