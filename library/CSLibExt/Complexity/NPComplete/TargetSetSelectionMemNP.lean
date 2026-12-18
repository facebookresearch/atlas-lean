/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TargetSetSelectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# TARGET SET SELECTION belongs to NP

A certificate for an instance `(n, E, t, K)` frames two certificates. The first is a certificate
of the GRAPH COLORING check `GraphColoring.Verification.gcCheck` for the instance `(n, E, n)`:
every graph on `n` vertices is `n`-colorable, so GRAPH COLORING accepts `(n, E, n)` exactly when
the edge list `E` is well formed (`graphColoringDec_reduce`), and the first certificate checks `E`.
The second is a triple `(V, S, R)`: a list `V` of vertex numbers, a list `S` of numbers, whose
entries below `n` name the vertices of a target set (larger entries are ignored), and a record
`(τᵥ, Uᵥ)` for each vertex `v`, a round `τᵥ` and a list `Uᵥ` of vertices. The check `check` asks
that `V` lists `n` numbers in increasing order below `n`, so that `V = (0, 1, …, n - 1)`; that `S`
has at most `K` entries; that `τᵥ ≤ n` for each vertex `v`, and that `v` occurs in `S` or `Uᵥ`
lists exactly `t(v)` vertices in increasing order below `n`, each joined to `v` by an edge and with
a round below `τᵥ`; and that `t` lists `n` positive thresholds and `0 < K ≤ n`. A list is checked to
be increasing by comparing adjacent entries, which makes its entries distinct.

* `check_sound`, `check_complete`: a passing certificate gives a target set of at most `K`
  vertices, those whose numbers `S` lists, whose activation reaches each vertex `v` within `τᵥ`
  rounds (by induction on `τᵥ`); and, on a well-formed instance, a target set of at most `K`
  vertices whose activation reaches every vertex within `n` rounds gives a passing certificate,
  with `τᵥ` the first round in which `v` is active (`certificateOf`), of at most `14 (n + 1)³` bits
  (`length_certificateOf_le`).
* `verify`: both checks on bit strings, the second read on the raw input with the polynomial-time
  loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`);
  `checkRaw_eq` relates it to `check`.
* `targetSetSelection_mem_NP`: TARGET SET SELECTION belongs to NP.

The layout of the check, its raw form and its polynomial-time proof follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the edge list is checked with the
GRAPH COLORING verifier as in `CSLibExt.Complexity.NPComplete.CutCoverCutCoverMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TargetSetSelection

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A certificate `(V, S, R)`: vertex numbers, numbers whose entries below `n` name the vertices of
a target set, and a record `(τᵥ, Uᵥ)` of a round and a list of vertices for each vertex `v`. -/
private abbrev Certificate := List ℕ × List ℕ × List (ℕ × List ℕ)

/-- `l` is nonempty and `l ++ [N]` is strictly increasing. -/
private def sortedBelow (N : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = (l.tail ++ [N]).length) &&
    (l.zip (l.tail ++ [N])).all fun p => decide (p.1 < p.2)

/-- Some edge of `E` joins `u` and `v`. -/
private def joined (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- The round of the vertex `u` in the records `R`, `0` past their end. -/
private def roundOf (R : List (ℕ × List ℕ)) (u : ℕ) : ℕ := (R.getD u (0, [])).1

/-- The record `(τ, U)` of the vertex `v` passes when `τ ≤ n` and either `v` occurs in `S` or `U`
is a nonempty strictly increasing list of numbers below `n` with `t(v)` entries, each entry `u`
joined to `v` by an edge of `E` and with `roundOf R u < τ`. Here `t(v)` is the `v`-th entry of
`T`, and `0` when `T` has none. -/
private def recordOk (n : ℕ) (E : List (ℕ × ℕ)) (T S : List ℕ) (R : List (ℕ × List ℕ)) (v : ℕ)
    (r : ℕ × List ℕ) : Bool :=
  !decide (n < r.1) && (S.any (fun s => decide (s = v)) ||
    (decide (r.2.length = T.getD v 0) && sortedBelow n r.2 &&
      r.2.all fun u => joined E u v && decide (roundOf R u < r.1)))

/-- The check of a certificate `(V, S, R)` against a decoded instance `(n, E, t, K)`: `V` lists `n`
numbers in increasing order below `n`, `S` has at most `K` entries, `V` and `R` pair up into
passing records, `t` lists `n` positive thresholds, and `0 < K ≤ n`. -/
private def check (i : TargetSetSelectionInstance) (c : Certificate) : Bool :=
  decide (c.1.length = i.1) && sortedBelow i.1 c.1 && !decide (i.2.2.2 < c.2.1.length) &&
    (decide (c.1.length = c.2.2.length) &&
      (c.1.zip c.2.2).all fun p => recordOk i.1 i.2.1 i.2.2.1 c.2.1 c.2.2 p.1 p.2) &&
    decide (i.2.2.1.length = i.1) && i.2.2.1.all (fun t => !decide (t = 0)) &&
    !decide (i.2.2.2 = 0) && !decide (i.1 < i.2.2.2)

private theorem zip_all_iff (N : ℕ) : ∀ (a : ℕ) (l : List ℕ),
    (((a :: l).zip (l ++ [N])).all fun p => decide (p.1 < p.2)) = true ↔
      (a :: (l ++ [N])).Pairwise (· < ·)
  | a, [] => by simp
  | a, b :: l => by
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      zip_all_iff N b l, List.pairwise_cons (a := a)]
    constructor
    · rintro ⟨hab, hp⟩
      refine ⟨fun x hx => ?_, hp⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact hab.trans (List.rel_of_pairwise_cons hp hx)
    · rintro ⟨h, hp⟩
      exact ⟨h b (by simp), hp⟩

private theorem sortedBelow_iff (N : ℕ) (l : List ℕ) :
    sortedBelow N l = true ↔ l ≠ [] ∧ (l ++ [N]).Pairwise (· < ·) := by
  cases l with
  | nil => simp [sortedBelow]
  | cons a l =>
    have hl : (a :: l).length = (l ++ [N]).length := by simp
    simp only [sortedBelow, List.tail_cons, hl, decide_true, Bool.true_and, zip_all_iff,
      List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true, true_and]

/-- A strictly increasing list of `n` naturals below `n` is `0, 1, …, n - 1`. -/
private theorem eq_range_of_sortedBelow {n : ℕ} {l : List ℕ} (hl : l.length = n)
    (h : sortedBelow n l = true) : l = List.range n := by
  obtain ⟨-, hp⟩ := (sortedBelow_iff n l).1 h
  rw [List.pairwise_append] at hp
  obtain ⟨hp, -, hlt⟩ := hp
  have hlt' : ∀ a ∈ l, a < n := fun a ha => hlt a ha n (by simp)
  refine hp.eq_of_mem_iff List.pairwise_lt_range fun a => ?_
  rw [List.mem_range]
  refine ⟨hlt' a, fun ha => ?_⟩
  have hsub : l.toFinset ⊆ Finset.range n := fun b hb =>
    Finset.mem_range.2 (hlt' b (List.mem_toFinset.1 hb))
  have hcard : (Finset.range n).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hp.nodup, hl]
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  exact List.mem_toFinset.1 (he ▸ Finset.mem_range.2 ha)

private theorem activated_monotone (i : TargetSetSelectionInstance) (S : Set (Fin i.1)) :
    Monotone (activated i S) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

/-- The vertices whose numbers a duplicate-free list of numbers below `n` lists are as many as
its entries. -/
private theorem ncard_mem_list {n : ℕ} {U : List ℕ} (hU : U.Nodup) (hlt : ∀ u ∈ U, u < n) :
    {w : Fin n | (w : ℕ) ∈ U}.ncard = U.length := by
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  have he : Fin.val '' {w : Fin n | (w : ℕ) ∈ U} = (U.toFinset : Set ℕ) := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.coe_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hu
      exact ⟨⟨u, hlt u hu⟩, hu, rfl⟩
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hU]

/-- **Soundness.** A passing certificate gives `n` positive thresholds, a bound `0 < K ≤ n` and a
target set of at most `K` vertices whose activation reaches every vertex within `n` rounds. -/
private theorem check_sound {i : TargetSetSelectionInstance} {c : Certificate}
    (h : check i c = true) :
    (i.2.2.1.length = i.1 ∧ (∀ t ∈ i.2.2.1, 0 < t) ∧ 0 < i.2.2.2 ∧ i.2.2.2 ≤ i.1) ∧
      TargetSetSelectionFeasible i := by
  classical
  obtain ⟨n, E, T, K⟩ := i
  obtain ⟨Ks, S, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hKl, hKs⟩, hSK⟩, hlen, hrec⟩, hTl⟩, hpos⟩, hK0⟩, hKn⟩ := h
  have hKs' := eq_range_of_sortedBelow hKl hKs
  subst hKs'
  rw [List.length_range] at hlen
  have hrec' : ∀ v < n, recordOk n E T S R v (R.getD v (0, [])) = true := by
    intro v hv
    have hvR : v < R.length := hlen ▸ hv
    refine hrec (v, R.getD v (0, [])) ?_
    rw [List.getD_eq_getElem _ _ hvR, List.mem_iff_getElem]
    exact ⟨v, by simp [hv, hvR], by simp⟩
  have hpos' : ∀ t ∈ T, 0 < t := fun t ht => Nat.pos_of_ne_zero (hpos t ht)
  refine ⟨⟨hTl, hpos', Nat.pos_of_ne_zero hK0, hKn⟩, ?_⟩
  let S' : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ S
  have hcard : S'.card ≤ K := by
    refine le_trans ?_ hSK
    calc S'.card = (S'.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ S.toFinset.card := Finset.card_le_card fun u hu => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S',
            Fin.valEmbedding_apply] at hu
          obtain ⟨w, hw, rfl⟩ := hu
          exact List.mem_toFinset.2 hw
      _ ≤ S.length := List.toFinset_card_le S
  -- Every vertex is active from its certified round on.
  have key : ∀ m, ∀ v : Fin n, roundOf R v = m →
      v ∈ activated (n, E, T, K) (S' : Set (Fin n)) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hvm
      have hv := hrec' v v.isLt
      simp only [recordOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt, List.any_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hv
      obtain ⟨-, hS | ⟨⟨hU, hsort⟩, hwit⟩⟩ := hv
      · obtain ⟨s, hs, rfl⟩ := hS
        have h0 : v ∈ activated (n, E, T, K) (S' : Set (Fin n)) 0 := by
          simp [activated, S', hs]
        exact activated_monotone _ _ (Nat.zero_le m) h0
      · set U := (R.getD (v : ℕ) (0, [])).2
        obtain ⟨hne, hp⟩ := (sortedBelow_iff n U).1 hsort
        rw [List.pairwise_append] at hp
        obtain ⟨hp, -, hlt⟩ := hp
        have hlt' : ∀ u ∈ U, u < n := fun u hu => hlt u hu n (by simp)
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil U hne
        have hm : 0 < m := by
          have := (hwit u₀ hu₀).2
          change roundOf R u₀ < roundOf R v at this
          omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine Or.inr ?_
        change threshold (n, E, T, K) v ≤ _
        have hsub : {w : Fin n | (w : ℕ) ∈ U} ⊆
            (Graph (n, E, T, K)).neighborSet v ∩ activated (n, E, T, K) (S' : Set (Fin n)) m' := by
          intro w hw
          rw [Set.mem_ofPred_eq] at hw
          obtain ⟨hj, hr⟩ := hwit w hw
          change roundOf R w < roundOf R v at hr
          refine ⟨?_, ?_⟩
          · simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hj
            rw [SimpleGraph.mem_neighborSet]
            change (Cslib.Complexity.Karp.edgeGraph n E).Adj v w
            rw [Cslib.Complexity.Karp.edgeGraph]
            obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hj
            · refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hvw => ?_, Or.inr ?_⟩
              · rw [hvw] at hr
                exact lt_irrefl _ hr
              · rw [← h1, ← h2]
                exact he
            · refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hvw => ?_, Or.inl ?_⟩
              · rw [hvw] at hr
                exact lt_irrefl _ hr
              · rw [← h1, ← h2]
                exact he
          · exact activated_monotone _ _ (by omega) (ih _ (by omega) w rfl)
        calc threshold (n, E, T, K) v = U.length := hU.symm
          _ = {w : Fin n | (w : ℕ) ∈ U}.ncard := (ncard_mem_list hp.nodup hlt').symm
          _ ≤ _ := Set.ncard_le_ncard hsub
  refine ⟨S', hcard, Set.eq_univ_of_forall fun v => ?_⟩
  have hv := hrec' v v.isLt
  simp only [recordOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt] at hv
  exact activated_monotone _ _ hv.1 (key _ v rfl)

open Classical in
/-- The first round in which `v` is active, `0` if it never is. -/
private noncomputable def firstRound (i : TargetSetSelectionInstance) (S : Set (Fin i.1))
    (v : Fin i.1) : ℕ :=
  if h : ∃ k, v ∈ activated i S k then Nat.find h else 0

open Classical in
/-- Up to `t(v)` numbers of neighbors `w` of `v` with `firstRound w < firstRound v`: the smallest
ones, in increasing order. When every vertex becomes active, as under the hypothesis of
`check_complete`, `firstRound` gives each vertex the first round in which it is active, and these
neighbors are active before the first round of `v`. -/
private noncomputable def witnesses (i : TargetSetSelectionInstance) (S : Set (Fin i.1))
    (v : Fin i.1) : List ℕ :=
  (((Finset.univ.filter fun w => (Graph i).Adj v w ∧ firstRound i S w < firstRound i S v).image
    Fin.val).sort (· ≤ ·)).take (threshold i v)

/-- The certificate of a set `S` of vertices: the numbers `0, …, n - 1`, the numbers of the
members of `S`, and for each vertex `v` the record `(firstRound v, witnesses v)`. -/
private noncomputable def certificateOf (i : TargetSetSelectionInstance) (S : Finset (Fin i.1)) :
    Certificate :=
  (List.range i.1, S.toList.map Fin.val,
    List.ofFn fun v : Fin i.1 => (firstRound i S v, witnesses i S v))

/-- **Completeness.** On a well-formed instance, a set of at most `K` vertices whose activation
reaches every vertex within `n` rounds passes with the certificate of that set. -/
private theorem check_complete {i : TargetSetSelectionInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hS : S.card ≤ i.2.2.2) (hact : activated i S i.1 = Set.univ) :
    check i (certificateOf i S) = true := by
  classical
  obtain ⟨n, E, T, K⟩ := i
  obtain ⟨-, hTl, hpos, hK0, hKn⟩ := hw
  dsimp only at hTl hpos hK0 hKn hS hact S ⊢
  set i : TargetSetSelectionInstance := (n, E, T, K)
  have hex : ∀ v : Fin n, ∃ k, v ∈ activated i S k := fun v => ⟨n, hact ▸ Set.mem_univ v⟩
  have hfr : ∀ v, firstRound i S v = Nat.find (hex v) := fun v => dite_eq_left (hex v)
  have hle : ∀ v, firstRound i S v ≤ n := fun v =>
    (hfr v) ▸ Nat.find_min' _ (hact ▸ Set.mem_univ v)
  have hin : ∀ v, v ∈ activated i S (firstRound i S v) := fun v => (hfr v) ▸ Nat.find_spec (hex v)
  have hfirst : ∀ v k, v ∈ activated i S k → firstRound i S v ≤ k := fun v k h =>
    (hfr v) ▸ Nat.find_min' _ h
  set R : List (ℕ × List ℕ) := List.ofFn fun v : Fin n => (firstRound i S v, witnesses i S v)
    with hR
  have hround : ∀ v : Fin n, roundOf R v = firstRound i S v := fun v => by
    rw [roundOf, hR, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hrec : ∀ v : Fin n,
      recordOk n E T (S.toList.map Fin.val) R v (firstRound i S v, witnesses i S v) = true := by
    intro v
    simp only [recordOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.any_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hle v, ?_⟩
    by_cases hvS : v ∈ S
    · exact Or.inl ⟨v, List.mem_map.2 ⟨v, Finset.mem_toList.2 hvS, rfl⟩, rfl⟩
    have hv0 : firstRound i S v ≠ 0 := by
      intro h0
      have h := hin v
      rw [h0] at h
      exact hvS (by simpa [activated] using h)
    obtain ⟨m', hm'⟩ : ∃ m', firstRound i S v = m' + 1 := ⟨firstRound i S v - 1, by omega⟩
    have hnot : v ∉ activated i S m' := fun h => by have := hfirst v m' h; omega
    have hthr : threshold i v ≤ ((Graph i).neighborSet v ∩ activated i S m').ncard := by
      have h := hin v
      rw [hm'] at h
      rcases h with h | h
      · exact absurd h hnot
      · exact h
    set A := Finset.univ.filter fun w => (Graph i).Adj v w ∧ firstRound i S w < firstRound i S v
      with hA
    have hsubA : (Graph i).neighborSet v ∩ activated i S m' ⊆ (A : Set (Fin n)) := by
      rintro w ⟨hw1, hw2⟩
      simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨hw1, by have := hfirst w m' hw2; omega⟩
    have hcardA : threshold i v ≤ A.card :=
      calc threshold i v ≤ _ := hthr
        _ ≤ (A : Set (Fin n)).ncard := Set.ncard_le_ncard hsubA
        _ = A.card := Set.ncard_coe_finset A
    set L := (A.image Fin.val).sort (· ≤ ·) with hL
    have hLlen : L.length = A.card := by
      rw [hL, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
    have hLsort : L.Pairwise (· < ·) :=
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2
    have hLmem : ∀ u ∈ L, ∃ w ∈ A, (w : ℕ) = u := fun u hu => by
      rw [hL, Finset.mem_sort, Finset.mem_image] at hu
      exact hu
    have hwit : witnesses i S v = L.take (threshold i v) := rfl
    have htv : threshold i v = T.getD v 0 := rfl
    have hpos' : 0 < threshold i v := by
      rw [htv, List.getD_eq_getElem _ _ (hTl ▸ v.isLt)]
      exact hpos _ (List.getElem_mem _)
    refine Or.inr ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hwit, List.length_take]
      change min (threshold i v) L.length = threshold i v
      omega
    · rw [sortedBelow_iff, hwit]
      refine ⟨?_, ?_⟩
      · intro h
        have h1 := congrArg List.length h
        rw [List.length_take, List.length_nil] at h1
        change min (threshold i v) L.length = 0 at h1
        omega
      · rw [List.pairwise_append]
        refine ⟨hLsort.sublist (List.take_sublist _ _), List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        obtain ⟨w, -, rfl⟩ := hLmem a (List.mem_of_mem_take ha)
        exact w.isLt
    · intro u hu
      rw [hwit] at hu
      obtain ⟨w, hwA, rfl⟩ := hLmem u (List.mem_of_mem_take hu)
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hwA
      obtain ⟨hadj, hlt⟩ := hwA
      refine ⟨?_, by rw [hround w]; exact hlt⟩
      change (Cslib.Complexity.Karp.edgeGraph n E).Adj v w at hadj
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hadj.2 with h | h
      · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
  have hn : 0 < n := lt_of_lt_of_le hK0 hKn
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.length_range, List.length_ofFn,
    List.length_map, Finset.length_toList]
  refine ⟨⟨⟨⟨⟨⟨⟨trivial, ?_⟩, hS⟩, trivial, ?_⟩, hTl⟩, ?_⟩, by omega⟩, hKn⟩
  · rw [sortedBelow_iff, ← List.range_succ]
    exact ⟨by simpa [List.range_eq_nil] using hn.ne', List.pairwise_lt_range⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip, List.length_range, List.length_ofFn, min_self] at hj
    simp only [List.getElem_zip, List.getElem_range, List.getElem_ofFn]
    exact hrec ⟨j, hj⟩
  · intro t ht
    exact (hpos t ht).ne'

/-! ### The check on raw bit strings -/

/-- `sortedBelow` on a raw list `L` and a raw bound `N`. -/
private def sortedBelowRaw (N L : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] L (afterFrame L ++ delimit N)

/-- An edge `e` joining `u` and `v`, read on `delimit u ++ v`. -/
private def joinedRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- A witness `u` of the vertex `v` of round `τ`, read on
`delimit E ++ delimit R ++ delimit v ++ τ`. -/
private def witnessRaw (c u : List Bool) : Bool :=
  anyF joinedRaw (delimit u ++ firstFrame (afterFrame (afterFrame c))) (firstFrame c) &&
    decide (decodeNat (firstFrame (frameAt u (firstFrame (afterFrame c)))) <
      decodeNat (afterFrame (afterFrame (afterFrame c))))

/-- A member `s` of the target set equal to the vertex `v`, read on `delimit v ++ s`. -/
private def memberRaw (v s : List Bool) : Bool :=
  decide (decodeNat s = decodeNat v)

/-- The record `r` of the vertex `v`, read on
`delimit N ++ delimit E ++ delimit T ++ delimit S ++ R`. -/
private def recordRaw (c v r : List Bool) : Bool :=
  !decide (decodeNat (firstFrame c) < decodeNat (firstFrame r)) &&
    (anyF memberRaw v (firstFrame (afterFrame (afterFrame (afterFrame c)))) ||
      (frameCountEq (frameAt v (firstFrame (afterFrame (afterFrame c)))) (afterFrame r) &&
        sortedBelowRaw (firstFrame c) (afterFrame r) &&
        allF witnessRaw (delimit (firstFrame (afterFrame c)) ++
          (delimit (afterFrame (afterFrame (afterFrame (afterFrame c)))) ++
            (delimit v ++ firstFrame r))) (afterFrame r)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (firstFrame w) && sortedBelowRaw (firstFrame x) (firstFrame w) &&
    !frameLt (afterFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w)) &&
    all2 recordRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (afterFrame (afterFrame x))) ++
          (delimit (firstFrame (afterFrame w)) ++ afterFrame (afterFrame w)))))
      (firstFrame w) (afterFrame (afterFrame w)) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    allF (fun _ t => !t.isEmpty) [] (firstFrame (afterFrame (afterFrame x))) &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame (afterFrame x))))

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem sortedBelowRaw_eq (N : List Bool) {L : List Bool} {l : List ℕ}
    (hL : bitDecode (α := List ℕ) L = some l) :
    sortedBelowRaw N L = sortedBelow (decodeNat N) l := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hL
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hL
  obtain rfl := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have ha : afterFrame (bs.map delimit).flatten ++ delimit N =
      ((bs.tail ++ [N]).map delimit).flatten := by
    cases bs with
    | nil => simp
    | cons b bs => simp
  rw [sortedBelowRaw, ha, all2_frames]
  simp only [sortedBelow, List.length_map, List.length_append, List.length_tail,
    List.length_cons, List.length_nil]
  congr 1
  have hm : (bs.map decodeNat).tail ++ [decodeNat N] = (bs.tail ++ [N]).map decodeNat := by
    cases bs <;> simp
  rw [hm, List.zip_map, List.all_map]
  rfl

private theorem decodeNat_frameAt {j x : List Bool} {l : List ℕ}
    (hx : bitDecode (α := List ℕ) x = some l) :
    decodeNat (frameAt j x) = l.getD (decodeNat j) 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hx
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
  simp only [frameAt, hb]
  have h0 : (0 : ℕ) = decodeNat [] := rfl
  rw [h0, List.getD_map]

private theorem round_frameAt {j x : List Bool} {R : List (ℕ × List ℕ)}
    (hx : bitDecode (α := List (ℕ × List ℕ)) x = some R) :
    decodeNat (firstFrame (frameAt j x)) = roundOf R (decodeNat j) := by
  by_cases hj : decodeNat j < R.length
  · have h : bitDecode (frameAt j x) = some (R[decodeNat j].1, R[decodeNat j].2) :=
      frameAt_decode hx hj
    rw [roundOf, List.getD_eq_getElem _ _ hj]
    exact decodeNat_eq_of_decode (decode_pair_fields h).1
  · change (undelimitBlocks x).bind (List.mapM bitDecode) = some R at hx
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
    have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    have hf : frameAt j x = [] := by
      simp only [frameAt, hb]
      exact List.getD_eq_default _ _ (by omega)
    rw [hf, roundOf, List.getD_eq_default _ _ (by omega)]
    rfl

private theorem isEmpty_eq (b : List Bool) : b.isEmpty = decide (decodeNat b = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decodeNat_eq_zero_iff, List.isEmpty_iff]

private theorem joinedRaw_eq (u v : List Bool) {e' : List Bool} {e : ℕ × ℕ}
    (he : bitDecode e' = some e) :
    joinedRaw (delimit u ++ v) e' =
      ((decide (e.1 = decodeNat u) && decide (e.2 = decodeNat v)) ||
        (decide (e.1 = decodeNat v) && decide (e.2 = decodeNat u))) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [joinedRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode h₁,
    decodeNat_eq_of_decode h₂]

private theorem witnessRaw_eq (Ew Rw v τ : List Bool) {E : List (ℕ × ℕ)}
    {R : List (ℕ × List ℕ)} {b : List Bool} {u : ℕ} (hE : bitDecode Ew = some E)
    (hR : bitDecode Rw = some R) (hb : bitDecode (α := ℕ) b = some u) :
    witnessRaw (delimit Ew ++ (delimit Rw ++ (delimit v ++ τ))) b =
      (joined E u (decodeNat v) && decide (roundOf R u < decodeNat τ)) := by
  simp only [witnessRaw, firstFrame_delimit, afterFrame_delimit, round_frameAt hR, joined]
  rw [anyF_decode hE (fun e' e he => joinedRaw_eq b v he), decodeNat_eq_of_decode hb]

private theorem recordRaw_eq (Nw Ew Tw Sw Rw : List Bool) {E : List (ℕ × ℕ)} {T S : List ℕ}
    {R : List (ℕ × List ℕ)} (hE : bitDecode Ew = some E) (hT : bitDecode Tw = some T)
    (hS : bitDecode Sw = some S) (hR : bitDecode Rw = some R) {k r : List Bool} {a : ℕ}
    {rec : ℕ × List ℕ} (hk : bitDecode (α := ℕ) k = some a) (hr : bitDecode r = some rec) :
    recordRaw (delimit Nw ++ (delimit Ew ++ (delimit Tw ++ (delimit Sw ++ Rw)))) k r =
      recordOk (decodeNat Nw) E T S R a rec := by
  obtain ⟨τ, U⟩ := rec
  obtain ⟨hτ, hU⟩ := decode_pair_fields hr
  simp only [recordRaw, recordOk, firstFrame_delimit, afterFrame_delimit,
    decodeNat_frameAt hT, sortedBelowRaw_eq _ hU, frameCountEq_decode hU]
  rw [anyF_decode (Q := fun s => decide (s = a)) hS (fun b s hb => by
      simp only [memberRaw, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hk]),
    allF_decode hU (fun b u hb => witnessRaw_eq Ew Rw k (firstFrame r) hE hR hb),
    decodeNat_eq_of_decode hk, decodeNat_eq_of_decode hτ]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TargetSetSelectionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, T, K⟩ := i
  obtain ⟨Ks, S, R⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hKs, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hR⟩ := decode_pair_fields hw₁
  simp only [checkRaw, check]
  rw [frameCountEq_decode hKs, sortedBelowRaw_eq _ hKs, frameLt_decode hS,
    all2_decode hKs hR (fun k r a rec hk hr => recordRaw_eq _ _ _ _ _ hE hT hS hR hk hr),
    frameCountEq_decode hT, allF_decode hT (fun b t hb => by
      rw [isEmpty_eq, decodeNat_eq_of_decode hb]),
    isEmpty_eq, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hK]

/-! ### The raw check is polynomial-time -/

private theorem polySortedBelowRaw {N L : List Bool → List Bool} (hN : IsPolyTime N)
    (hL : IsPolyTime L) : IsPolyTime fun s => sortedBelowRaw (N s) (L s) :=
  polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
    hL (polyAppend (hL.comp polyAfterFrame) (hN.comp polyDelimit))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJoined : IsPolyTime fun s => joinedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hWit : IsPolyTime fun s => witnessRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyAnyF hJoined (polyPack hA (((hF.comp hA).comp hA).comp hF)) (hF.comp hF))
      (polyNatLt ((polyFrameAt hA ((hF.comp hA).comp hF)).comp hF)
        (((hF.comp hA).comp hA).comp hA))
  have hMem : IsPolyTime fun s => memberRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hV := hA.comp hF
  have hR := hA.comp hA
  have hRec : IsPolyTime fun s => recordRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNotB (polyNatLt (hF.comp hF) (hR.comp hF)))
      (combine Bool.or (polyAnyF hMem hV ((((hF.comp hA).comp hA).comp hA).comp hF))
        (combine Bool.and
          (combine Bool.and
            (polyFrameCountEq (polyFrameAt hV (((hF.comp hA).comp hA).comp hF)) (hR.comp hA))
            (polySortedBelowRaw (hF.comp hF) (hR.comp hA)))
          (polyAllF hWit (polyPack ((hF.comp hA).comp hF)
            (polyPack ((((hF.comp hA).comp hA).comp hA).comp hA) (polyPack hV (hR.comp hF))))
            (hR.comp hA))))
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hT := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hKs := hW.comp hF
  have hS := (hW.comp hA).comp hF
  have hRs := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameCountEq hN hKs) (polySortedBelowRaw hN hKs))
      (polyNotB (polyFrameLt hK hS)))
      (polyAll2 hRec (polyPack hN (polyPack hE (polyPack hT (polyPack hS hRs)))) hKs hRs))
      (polyFrameCountEq hN hT))
      (polyAllF (P := fun _ t => !t.isEmpty) (polyNotB (hA.comp polyIsEmpty))
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hT))
      (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (polyNatLt hN hK))

/-! ### The edge list, checked by the GRAPH COLORING verifier -/

-- Sibling membership proofs that check a well-formed edge list with the GRAPH COLORING verifier
-- carry the same glue: the transducer `reduce` to the instance `(n, E, n)`, and the lemma
-- `graphColoringDec_reduce` that GRAPH COLORING accepts `(n, E, n)` exactly when it is well formed.

/-- The GRAPH COLORING instance `(n, E, n)` of a raw instance `(n, E, T, K)`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem decode_reduce {x : List Bool} {i : TargetSetSelectionInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (i.1, i.2.1, i.1) := by
  obtain ⟨n, E, T, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  -- A framed pair of raw strings decodes to the values that its two parts decode to.
  have hpair : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p r : List Bool)
      (a : α) (b : β), bitDecode p = some a → bitDecode r = some b →
        bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
    intro α β _ _ p r a b hp hr
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hp, hr]
  exact hpair _ _ _ _ hN (hpair _ _ _ _ hE hN)

open Classical in
/-- Every graph on `n` vertices is `n`-colorable, so GRAPH COLORING accepts `(n, E, n)` exactly
when it is well formed. -/
private theorem graphColoringDec_reduce {x : List Bool} {i : TargetSetSelectionInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.graphColoringDec (reduce x) =
      decide (GraphColoring.WellFormed (i.1, i.2.1, i.1)) := by
  have hcol : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) :=
    ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
  simp only [GraphColoring.graphColoringDec, decode_reduce hx]
  rw [Bool.eq_iff_iff]
  simp [hcol]

private theorem wellFormed_of_gcCheck {x w : List Bool} {i : TargetSetSelectionInstance}
    (hx : bitDecode x = some i) (h : GraphColoring.Verification.gcCheck (reduce x) w = true) :
    GraphColoring.WellFormed (i.1, i.2.1, i.1) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [decode_reduce hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [hw] at h
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier -/

/-- **The verifier.** The certificate frames a GRAPH COLORING certificate for `(n, E, n)` before
the certificate of the check: the instance and the second certificate decode, and both checks
pass. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TargetSetSelectionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable TargetSetSelectionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (hX.comp polyReduce)
    (hW.comp polyFirstFrame)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ (hW.comp polyAfterFrame))) hgc) (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** The certificate of a set of vertices whose activation reaches
every vertex within `n` rounds has at most `14 (n + 1)³` bits on `n` vertices. -/
private theorem length_certificateOf_le (i : TargetSetSelectionInstance) (S : Finset (Fin i.1))
    (hact : activated i S i.1 = Set.univ) :
    (bitEncode (certificateOf i S)).length ≤ 14 * (i.1 + 1) ^ 3 := by
  classical
  obtain ⟨n, E, T, K⟩ := i
  dsimp only at S hact ⊢
  set i : TargetSetSelectionInstance := (n, E, T, K)
  have hex : ∀ v : Fin n, ∃ k, v ∈ activated i S k := fun v => ⟨n, hact ▸ Set.mem_univ v⟩
  have hle : ∀ v, firstRound i S v ≤ n := fun v => by
    rw [firstRound, dite_eq_left (hex v)]
    exact Nat.find_min' _ (hact ▸ Set.mem_univ v)
  have hpow : n < 2 ^ n := Nat.lt_two_pow_self
  have hw : ∀ v, (witnesses i S v).length ≤ n ∧ ∀ u ∈ witnesses i S v, u < n := by
    intro v
    refine ⟨?_, fun u hu => ?_⟩
    · unfold witnesses
      rw [List.length_take, Finset.length_sort]
      refine (min_le_right _ _).trans ?_
      exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp [i]))
    · unfold witnesses at hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take hu))
      exact w.isLt
  have hKs := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range n) n (by simp) fun a ha => List.mem_range.1 ha
  have hS := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (S.toList.map Fin.val) n (by simpa using (Finset.card_le_univ S).trans (by simp))
    fun a ha => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
      exact w.isLt
  have hrec : ∀ r ∈ List.ofFn (fun v : Fin n => (firstRound i S v, witnesses i S v)),
      (bitEncode r).length ≤ (n + 1) * (2 * n + 1) := by
    intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hr
    change (delimit (bitEncode (firstRound i S v)) ++ bitEncode (witnesses i S v)).length ≤ _
    have h1 : (firstRound i S v).size ≤ n := Nat.size_le.2 (lt_of_le_of_lt (hle v) hpow)
    have h2 := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ n
      (hw v).1 (hw v).2
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  have hR := length_encode_list_le _ _ hrec
  rw [List.length_ofFn] at hR
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode (S.toList.map Fin.val)) ++
    bitEncode (List.ofFn fun v : Fin n => (firstRound i S v, witnesses i S v)))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **TARGET SET SELECTION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem targetSetSelection_mem_NP :
    targetSetSelectionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TargetSetSelectionInstance) x with
  | none => simp [targetSetSelectionDec, hx, verify]
  | some i =>
    simp only [targetSetSelectionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hact⟩
      have hgc : GraphColoring.graphColoringDec (reduce x) = true := by
        rw [graphColoringDec_reduce hx, decide_eq_true_eq]
        exact hw.1
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff _).1 hgc
      refine ⟨delimit w₁ ++ bitEncode (certificateOf i S), ?_, ?_⟩
      · rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hcert := length_certificateOf_le i S hact
        have hn : i.1 ≤ x.length := by
          obtain ⟨n, E, T, K⟩ := i
          obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
          obtain ⟨q, r', rfl, -, hr'⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
          have hT := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hr'
          have hTn : T.length = n := hw.2.1
          simp only [List.length_append, length_delimit]
          omega
        have hred : (reduce x).length ≤ 2 * x.length + 2 := by
          have h₁ := length_frames x
          have h₂ := length_frames (afterFrame x)
          simp only [reduce, List.length_append, length_delimit]
          omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_append,
          length_delimit]
        have h3 : (reduce x).length + 1 ≤ 3 * (x.length + 1) := by omega
        have h4 : 15 * ((reduce x).length + 1) ^ 2 ≤ 135 * (x.length + 1) ^ 2 := by
          nlinarith
        have h5 : 14 * (i.1 + 1) ^ 3 ≤ 14 * (x.length + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
        have h6 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      · simp only [verify, hx, Option.isSome_some, afterFrame_delimit, firstFrame_delimit,
          bitDecode_bitEncode, hc₁, checkRaw_eq hx (bitDecode_bitEncode _),
          check_complete hw hS hact, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, hx, Option.isSome_some, true_and] at hv
      obtain ⟨⟨hc, hgc⟩, hchk⟩ := hv
      cases hc' : bitDecode (α := Certificate) (afterFrame w) with
      | none => simp [hc'] at hc
      | some c =>
        rw [checkRaw_eq hx hc'] at hchk
        obtain ⟨⟨hT, hpos, hK0, hKn⟩, hfeas⟩ := check_sound hchk
        exact ⟨⟨wellFormed_of_gcCheck hx hgc, hT, hpos, hK0, hKn⟩, hfeas⟩

end MetaMathlibExt.Complexity.NPComplete.TargetSetSelection
