/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP

A certificate for an instance with `m` directed and undirected edges is a closed walk `W`, the
lengths `L` of its steps and a slack `d`. `check` asks that the instance is well formed, that every
step of `W` names an edge, that each step ends where the next one starts, the last where the first
starts, that every directed and every undirected edge is named by a step of its kind with its
endpoints, that `L` lists the lengths of the steps, and that the lengths and the slack sum to the
bound `B`.

* `check_sound`: a passing certificate gives a closed walk within the bound that covers every edge.
  As the endpoint pairs of the edges of each kind are distinct, a step naming an edge with the
  endpoints of an edge names that edge.
* `check_complete` and `exists_short`: a yes-instance passes the certificate `certOf` of a
  covering walk with at most `2m (m + 1)` steps. Cutting a closed piece out of a covering walk
  keeps it covering when every edge of the piece is traversed before it (`isCovering_cut`). In a
  walk with more than `2m (m + 1)` steps, one of the first `m + 1` blocks of `2m` consecutive steps
  traverses no edge for the first time, as there are at most `m` edges, and two of the `2m + 1`
  vertices where its steps and the next step start coincide, as there are at most `2m` endpoints;
  the piece between them can be cut (`exists_shorter`). The certificate has at most
  `75 (|x| + 1)³` bits on an encoding `x` of the instance (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Consecutive steps are compared by pairing the
  steps with the steps rotated by one. The endpoint pairs are made canonical by a finite-state
  scan on every frame, and their distinctness is the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`. The sum is checked with the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on canonical binary numbers.
  `checkRaw_eq` relates the raw check to `check`, and `polyVerify` says that it is
  polynomial-time.
* `chinesePostmanMixedGraphs_mem_NP`: CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP.

`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` are adapted from the private helpers of the
same names in `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `frames_of_decode` is the
forward direction of its private `bitDecode_list_iff`, whose reverse direction `decode_frames`
follows; `frames_of_decode` and `frameAt_of_le` are also adapted from the private
`blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`. `verify`,
`decodeNat_eq_of_decode`, `verify_of_decode`, `verify_of_decode_none_left`,
`verify_of_decode_none_right`, `polyVerify` and `size_decodeNat_le` are copied, for this module's
types, from those in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the proof
of `chinesePostmanMixedGraphs_mem_NP` follows that of `conjunctiveBooleanQuery_mem_NP` there.
`length_encode_list_le` generalizes the statement and proof of
`Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le` to lists of any type.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

/-! ### Short covering walks -/

/-- A closed walk that covers every edge within the bound. -/
private def IsCovering (i : ChinesePostmanMixedGraphsInstance) (walk : List Step) : Prop :=
  (∀ s ∈ walk, s.2.1 < if s.1 then i.2.1.length else i.2.2.1.length) ∧
    walk.IsChain (fun s t => (stepEnds i s).2 = (stepEnds i t).1) ∧
    walk.getLast?.map (fun s => (stepEnds i s).2) =
      walk.head?.map (fun s => (stepEnds i s).1) ∧
    (∀ j < i.2.1.length, ∃ s ∈ walk, s.1 = true ∧ s.2.1 = j) ∧
    (∀ j < i.2.2.1.length, ∃ s ∈ walk, s.1 = false ∧ s.2.1 = j) ∧
    (walk.map (stepLength i)).sum ≤ i.2.2.2

/-- The edge a step traverses: whether it is directed, and its index. -/
private def el (s : Step) : Bool × ℕ := (s.1, s.2.1)

/-- Cutting out a closed piece `W[p..q)` of a covering walk whose edges all occur before `p`
keeps it covering. -/
private theorem isCovering_cut {i : ChinesePostmanMixedGraphsInstance} {W : List Step}
    (hW : IsCovering i W) {p q : ℕ} (hpq : p < q) (hq : q < W.length)
    (hv : (stepEnds i (W[p]'(by omega))).1 = (stepEnds i W[q]).1)
    (hel : ∀ r, p ≤ r → ∀ (hr : r < q), ∃ s ∈ W.take p, el s = el (W[r]'(by omega))) :
    IsCovering i (W.take p ++ W.drop q) := by
  obtain ⟨hrange, hchain, hclosed, harcs, hedges, hsum⟩ := hW
  -- Every edge of `W` is traversed by a step of the shortened walk.
  have hcov : ∀ s ∈ W, ∃ s' ∈ W.take p ++ W.drop q, el s' = el s := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
    by_cases h₁ : r < p
    · exact ⟨W[r], List.mem_append_left _ (List.mem_take_iff_getElem.2 ⟨r, by omega, rfl⟩), rfl⟩
    by_cases h₂ : q ≤ r
    · refine ⟨W[r], List.mem_append_right _ ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨r - q, by simp; omega, by simp [show q + (r - q) = r by omega]⟩
    obtain ⟨s', hs', he⟩ := hel r (by omega) (by omega)
    exact ⟨s', List.mem_append_left _ hs', he⟩
  refine ⟨fun s hs => hrange s ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rcases List.mem_append.1 hs with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  · rw [List.isChain_append]
    refine ⟨hchain.take p, hchain.drop q, fun x hx y hy => ?_⟩
    have hp0 : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp at hx
      · exact h
    rw [List.getLast?_take, ite_eq_right (show ¬_ by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)] at hx
    simp only [Option.mem_def, Option.some_or, Option.some.injEq] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hq] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    have h := hchain.getElem (p - 1) (by omega)
    simp only [show p - 1 + 1 = p by omega] at h
    rw [h, hv]
  · rw [List.getLast?_append, List.getLast?_drop, ite_eq_right (show ¬_ by omega)]
    have hne : W.getLast? ≠ none := by
      rw [ne_eq, List.getLast?_eq_none_iff]
      intro h
      simp [h] at hq
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
    rw [hz] at hclosed ⊢
    simp only [Option.some_or]
    rw [hclosed, List.head?_append]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      rw [List.head?_eq_getElem? (l := W), List.getElem?_eq_getElem (by omega)]
      simp only [List.take_zero, List.head?_nil, Option.none_or]
      rw [List.head?_drop, List.getElem?_eq_getElem hq]
      simp only [Option.map_some, Option.some.injEq]
      exact hv
    · rw [List.head?_take, ite_eq_right (show ¬_ by omega)]
      cases hh : W.head? with
      | none =>
        rw [List.head?_eq_none_iff] at hh
        simp [hh] at hq
      | some a => simp
  · obtain ⟨s, hs, h1, h2⟩ := harcs j hj
    obtain ⟨s', hs', he⟩ := hcov s hs
    simp only [el, Prod.mk.injEq] at he
    exact ⟨s', hs', he.1.trans h1, he.2.trans h2⟩
  · obtain ⟨s, hs, h1, h2⟩ := hedges j hj
    obtain ⟨s', hs', he⟩ := hcov s hs
    simp only [el, Prod.mk.injEq] at he
    exact ⟨s', hs', he.1.trans h1, he.2.trans h2⟩
  · refine le_trans ?_ hsum
    have h₁ := List.sum_take_add_sum_drop (W.map (stepLength i)) p
    have h₂ := List.sum_take_add_sum_drop ((W.map (stepLength i)).drop p) (q - p)
    rw [List.drop_drop, show p + (q - p) = q by omega] at h₂
    simp only [List.map_append, List.sum_append, List.map_take, List.map_drop]
    omega

/-- A step whose edge has not occurred before it. -/
private def FirstAt (W : List Step) (r : ℕ) (hr : r < W.length) : Prop :=
  el W[r] ∉ (W.take r).map el

-- Two first occurrences of the same edge are at the same position.
private theorem firstAt_inj {W : List Step} {r r' : ℕ} {hr : r < W.length} {hr' : r' < W.length}
    (h : FirstAt W r hr) (h' : FirstAt W r' hr') (he : el W[r] = el W[r']) : r = r' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h' (List.mem_map.2 ⟨W[r], List.mem_take_iff_getElem.2 ⟨r, by omega, rfl⟩, he⟩)
  · exact h (List.mem_map.2 ⟨W[r'], List.mem_take_iff_getElem.2 ⟨r', by omega, rfl⟩, he.symm⟩)

/-- In a stretch `[t, u)` of steps none of which is a first occurrence, every edge already
occurs before `t`. -/
private theorem occurs_before {W : List Step} {t u : ℕ} (hu : u ≤ W.length)
    (hno : ∀ r, t ≤ r → ∀ (hr : r < u), ¬FirstAt W r (by omega)) :
    ∀ r, t ≤ r → ∀ (hr : r < u), ∃ s ∈ W.take t, el s = el (W[r]'(by omega)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr hr'
    have h := hno r hr hr'
    simp only [FirstAt, not_not, List.mem_map] at h
    obtain ⟨s, hs, he⟩ := h
    obtain ⟨r', hr'', rfl⟩ := List.mem_take_iff_getElem.1 hs
    by_cases hlt : r' < t
    · exact ⟨W[r'], List.mem_take_iff_getElem.2 ⟨r', by omega, rfl⟩, he⟩
    · obtain ⟨s', hs', he'⟩ := ih r' (by omega) (by omega) (by omega)
      exact ⟨s', hs', he'.trans he⟩

/-- The edges of an instance. -/
private def edgeSet (i : ChinesePostmanMixedGraphsInstance) : Finset (Bool × ℕ) :=
  (Finset.range i.2.1.length).image (fun j => (true, j)) ∪
    (Finset.range i.2.2.1.length).image (fun j => (false, j))

private theorem card_edgeSet_le (i : ChinesePostmanMixedGraphsInstance) :
    (edgeSet i).card ≤ i.2.1.length + i.2.2.1.length := by
  refine (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp))
    (Finset.card_image_le.trans (by simp))

private theorem el_mem_edgeSet {i : ChinesePostmanMixedGraphsInstance} {s : Step}
    (h : s.2.1 < if s.1 then i.2.1.length else i.2.2.1.length) : el s ∈ edgeSet i := by
  obtain ⟨b, j, c⟩ := s
  cases b
  · exact Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by simpa using h), rfl⟩)
  · exact Finset.mem_union_left _
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by simpa using h), rfl⟩)

/-- The endpoints of the edges of an instance. -/
private def endpoints (i : ChinesePostmanMixedGraphsInstance) : Finset ℕ :=
  (i.2.1.map (·.1) ++ i.2.1.map (·.2.1) ++ i.2.2.1.map (·.1) ++ i.2.2.1.map (·.2.1)).toFinset

private theorem card_endpoints_le (i : ChinesePostmanMixedGraphsInstance) :
    (endpoints i).card ≤ 2 * (i.2.1.length + i.2.2.1.length) := by
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append, List.length_map]
  omega

-- A step naming an edge starts at an endpoint.
private theorem start_mem_endpoints {i : ChinesePostmanMixedGraphsInstance} {s : Step}
    (h : s.2.1 < if s.1 then i.2.1.length else i.2.2.1.length) :
    (stepEnds i s).1 ∈ endpoints i := by
  obtain ⟨b, j, c⟩ := s
  simp only [endpoints, List.mem_toFinset, List.mem_append, List.mem_map]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hm : i.2.2.1.getD j (0, 0, 0) ∈ i.2.2.1 := by
      rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    cases c
    · simp only [stepEnds, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨_, hm, rfl⟩
    · simp only [stepEnds, Bool.false_eq_true, ↓reduceIte]
      exact Or.inl (Or.inr ⟨_, hm, rfl⟩)
  · simp only [↓reduceIte] at h
    have hm : i.2.1.getD j (0, 0, 0) ∈ i.2.1 := by
      rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    simp only [stepEnds, ↓reduceIte]
    exact Or.inl (Or.inl (Or.inl ⟨_, hm, rfl⟩))

/-- **Shortening.** A covering walk with more than `2m (m + 1)` steps, where `m` is the number of
edges, has a shorter covering walk. -/
private theorem exists_shorter {i : ChinesePostmanMixedGraphsInstance} {W : List Step}
    (hW : IsCovering i W)
    (hlen : (i.2.1.length + i.2.2.1.length + 1) * (2 * (i.2.1.length + i.2.2.1.length)) <
      W.length) :
    ∃ W', IsCovering i W' ∧ W'.length < W.length := by
  set m := i.2.1.length + i.2.2.1.length with hm
  set k := 2 * m with hk
  have hrange := hW.1
  have hpos : ∀ j < m + 1, j * k + k < W.length := by
    intro j hj
    have : (j + 1) * k ≤ (m + 1) * k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  -- Some block `[j k, j k + k)`, `j ≤ m`, holds no first occurrence.
  obtain ⟨j, hj, hfree⟩ : ∃ j < m + 1, ∀ r (h : r < W.length), j * k ≤ r → r < j * k + k →
      ¬FirstAt W r h := by
    by_contra hcon
    have hcon' : ∀ j < m + 1, ∃ r, ∃ h : r < W.length, j * k ≤ r ∧ r < j * k + k ∧
        FirstAt W r h := by
      intro j hj
      by_contra hc
      exact hcon ⟨j, hj, fun r h h1 h2 hfa => hc ⟨r, h, h1, h2, hfa⟩⟩
    choose f hfl hf using hcon'
    let g : ℕ → Bool × ℕ := fun j =>
      if hj : j < m + 1 then el (W[f j hj]'(hfl j hj)) else (true, 0)
    have hmaps : Set.MapsTo g (Finset.range (m + 1) : Set ℕ) (edgeSet i : Set (Bool × ℕ)) := by
      intro j hj
      have hj' : j < m + 1 := Finset.mem_range.1 hj
      simp only [g, dite_eq_left hj', Finset.mem_coe]
      exact el_mem_edgeSet (hrange _ (List.getElem_mem _))
    have hcard : (edgeSet i).card < (Finset.range (m + 1)).card := by
      rw [Finset.card_range]
      exact Nat.lt_succ_of_le (card_edgeSet_le i)
    obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have ha' : a < m + 1 := Finset.mem_range.1 ha
    have hb' : b < m + 1 := Finset.mem_range.1 hb
    simp only [g, dite_eq_left ha', dite_eq_left hb'] at he
    have hfab := firstAt_inj (hf a ha').2.2 (hf b hb').2.2 he
    have e₁ := (hf a ha').1
    have e₂ := (hf a ha').2.1
    have e₃ := (hf b hb').1
    have e₄ := (hf b hb').2.1
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · have : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (b + 1) * k ≤ a * k := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this
      omega
  -- In that block, two of the `k + 1` starts `j k, …, j k + k` coincide.
  have hend := hpos j hj
  set a := j * k with ha
  have key : ∀ t u, a ≤ t → t < u → u ≤ a + k → ∀ (ht : t < W.length) (hu : u < W.length),
      (stepEnds i W[t]).1 = (stepEnds i W[u]).1 → ∃ W', IsCovering i W' ∧ W'.length < W.length := by
    intro t u hat htu hua ht hu hv
    refine ⟨W.take t ++ W.drop u, isCovering_cut hW htu hu hv
      (occurs_before hu.le fun r hr hr' => hfree r _ (by omega) (by omega)), ?_⟩
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  let h : ℕ → ℕ := fun t => if ht : t < W.length then (stepEnds i W[t]).1 else 0
  have hmaps : Set.MapsTo h (Finset.Icc a (a + k) : Set ℕ) (endpoints i : Set ℕ) := by
    intro t ht
    have ht' := Finset.mem_Icc.1 ht
    simp only [h, dite_eq_left (show t < W.length by omega), Finset.mem_coe]
    exact start_mem_endpoints (hrange _ (List.getElem_mem _))
  have hcard : (endpoints i).card < (Finset.Icc a (a + k)).card := by
    rw [Nat.card_Icc]
    have := card_endpoints_le i
    omega
  obtain ⟨t, ht, u, hu, htu, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have ht' := Finset.mem_Icc.1 ht
  have hu' := Finset.mem_Icc.1 hu
  simp only [h, dite_eq_left (show t < W.length by omega),
    dite_eq_left (show u < W.length by omega)] at he
  rcases Nat.lt_or_gt_of_ne htu with hlt | hlt
  · exact key t u ht'.1 hlt hu'.2 _ _ he
  · exact key u t hu'.1 hlt ht'.2 _ _ he.symm

/-- **Short covering walks.** A covering walk exists only if one with at most `2m (m + 1)` steps
does, where `m` is the number of edges. -/
private theorem exists_short {i : ChinesePostmanMixedGraphsInstance} {W : List Step}
    (hW : IsCovering i W) : ∃ W', IsCovering i W' ∧
      W'.length ≤ (i.2.1.length + i.2.2.1.length + 1) * (2 * (i.2.1.length + i.2.2.1.length)) := by
  induction hn : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hle : W.length ≤
        (i.2.1.length + i.2.2.1.length + 1) * (2 * (i.2.1.length + i.2.2.1.length))
    · exact ⟨W, hW, hle⟩
    · obtain ⟨W', hW', hlt⟩ := exists_shorter hW (by omega)
      exact ih W'.length (by omega) hW' rfl

/-! ### The check on decoded instances -/

/-- A certificate: a walk, the lengths of its steps and a slack. -/
private abbrev Certificate := List Step × List ℕ × ℕ

/-- The edge at an index, `(0, 0, 0)` past the end of the list. -/
private def eAt (es : List (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ × ℕ × ℕ := es.getD j (0, 0, 0)

/-- An edge joins two distinct vertices below `n`. -/
private def vertOk (n : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1)

/-- No edge of `es` is the reverse of `e`. -/
private def revFree (es : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ) : Bool :=
  !es.any fun f => decide (f.1 = e.2.1) && decide (f.2.1 = e.1)

/-- Well-formedness, as a Boolean. -/
private def wf (i : ChinesePostmanMixedGraphsInstance) : Bool :=
  i.2.1.all (vertOk i.1) && decide ((i.2.1.map fun a => (a.1, a.2.1)).Nodup) &&
    i.2.2.1.all (vertOk i.1) && i.2.2.1.all (revFree i.2.2.1) &&
    decide ((i.2.2.1.map fun e => (e.1, e.2.1)).Nodup) && decide (0 < i.2.2.2)

-- The Boolean is well-formedness.
private theorem wf_iff (i : ChinesePostmanMixedGraphsInstance) : wf i = true ↔ WellFormed i := by
  obtain ⟨n, A, E, B⟩ := i
  simp only [wf, WellFormed, vertOk, revFree, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_false, List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨⟨hA, hAn⟩, hE⟩, hrev⟩, hEn⟩, hB⟩
    refine ⟨fun a ha => ⟨(hA a ha).1.1, (hA a ha).1.2, (hA a ha).2⟩, hAn,
      fun e he => ⟨(hE e he).1.1, (hE e he).1.2, (hE e he).2, ?_⟩, hEn, hB⟩
    rintro ⟨f, hf, hfe⟩
    simp only [Prod.mk.injEq] at hfe
    exact hrev e he f hf ⟨hfe.1, hfe.2⟩
  · rintro ⟨hA, hAn, hE, hEn, hB⟩
    refine ⟨⟨⟨⟨⟨fun a ha => ⟨⟨(hA a ha).1, (hA a ha).2.1⟩, (hA a ha).2.2⟩, hAn⟩,
      fun e he => ⟨⟨(hE e he).1, (hE e he).2.1⟩, (hE e he).2.2.1⟩⟩, ?_⟩, hEn⟩, hB⟩
    intro e he f hf h1
    exact (hE e he).2.2.2 ⟨f, hf, by rw [h1.1, h1.2]⟩

/-- A step names an edge of the instance. -/
private def inRange (i : ChinesePostmanMixedGraphsInstance) (s : Step) : Bool :=
  decide (s.2.1 < if s.1 then i.2.1.length else i.2.2.1.length)

/-- A step ends where the next one starts. -/
private def link (i : ChinesePostmanMixedGraphsInstance) (s t : Step) : Bool :=
  decide ((stepEnds i s).2 = (stepEnds i t).1)

/-- The walk is empty, or each step ends where the next one starts, cyclically. -/
private def chainOk (i : ChinesePostmanMixedGraphsInstance) (W : List Step) : Bool :=
  -- The length test always holds; it is the form in which the raw loop over pairs reads.
  W.isEmpty || (decide (W.length = (W.rotate 1).length) &&
    (W.zip (W.rotate 1)).all fun p => link i p.1 p.2)

/-- A step of kind `flag` names an edge of `es` with the endpoints of `e`. -/
private def hits (es : List (ℕ × ℕ × ℕ)) (flag : Bool) (e : ℕ × ℕ × ℕ) (s : Step) : Bool :=
  (s.1 == flag) && decide (s.2.1 < es.length) && decide ((eAt es s.2.1).1 = e.1) &&
    decide ((eAt es s.2.1).2.1 = e.2.1)

/-- Every directed and every undirected edge has a step of the walk naming an edge with its
endpoints. -/
private def covered (i : ChinesePostmanMixedGraphsInstance) (W : List Step) : Bool :=
  i.2.1.all (fun a => W.any (hits i.2.1 true a)) &&
    i.2.2.1.all (fun e => W.any (hits i.2.2.1 false e))

/-- The lengths `L` are those of the steps of `W`. -/
private def lensOk (i : ChinesePostmanMixedGraphsInstance) (W : List Step) (L : List ℕ) : Bool :=
  decide (W.length = L.length) && (W.zip L).all fun p => decide (p.2 = stepLength i p.1)

/-- The check of a certificate `(W, L, d)`. -/
private def check (i : ChinesePostmanMixedGraphsInstance) (c : Certificate) : Bool :=
  wf i && c.1.all (inRange i) && chainOk i c.1 && covered i c.1 && lensOk i c.1 c.2.1 &&
    decide (c.2.1.sum + c.2.2 = i.2.2.2)

-- A test holds on all pairs of a `zip` exactly when it holds at each common index.
private theorem zip_all_iff {X Y : Type} (l₁ : List X) (l₂ : List Y) (f : X × Y → Bool) :
    (l₁.zip l₂).all f = true ↔
      ∀ t (h₁ : t < l₁.length) (h₂ : t < l₂.length), f (l₁[t], l₂[t]) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h t h₁ h₂
    apply h
    have ht : t < (l₁.zip l₂).length := by simp [h₁, h₂]
    have := List.getElem_mem ht
    rwa [List.getElem_zip] at this
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    exact h t (by simp at ht; omega) (by simp at ht; omega)

/-- A nonempty walk is chained and closed exactly when each step ends where the next starts,
cyclically. -/
private theorem cyclic_iff (i : ChinesePostmanMixedGraphsInstance) {W : List Step} (hne : W ≠ []) :
    ((W.zip (W.rotate 1)).all fun p => link i p.1 p.2) = true ↔
      W.IsChain (fun s t => (stepEnds i s).2 = (stepEnds i t).1) ∧
        W.getLast?.map (fun s => (stepEnds i s).2) =
          W.head?.map (fun s => (stepEnds i s).1) := by
  have hpos : 0 < W.length := List.length_pos_iff.2 hne
  rw [zip_all_iff, List.isChain_iff_getElem, List.getLast?_eq_getElem?, List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hpos]
  simp only [List.getElem_rotate, link, decide_eq_true_eq, Option.map_some, Option.some.injEq,
    List.length_rotate]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, ?_⟩
    · have := h t (by omega) (by omega)
      simpa [Nat.mod_eq_of_lt ht] using this
    · have := h (W.length - 1) (by omega) (by omega)
      simpa [show W.length - 1 + 1 = W.length by omega] using this
  · rintro ⟨hc, hl⟩ t h₁ h₂
    by_cases ht : t + 1 < W.length
    · simp only [Nat.mod_eq_of_lt ht]
      exact hc t ht
    · have : t = W.length - 1 := by omega
      subst this
      simp only [show W.length - 1 + 1 = W.length by omega, Nat.mod_self]
      exact hl

-- The lengths pass exactly when they are those of the steps.
private theorem lensOk_iff (i : ChinesePostmanMixedGraphsInstance) (W : List Step) (L : List ℕ) :
    lensOk i W L = true ↔ L = W.map (stepLength i) := by
  rw [lensOk, Bool.and_eq_true, decide_eq_true_eq, zip_all_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hl, h⟩
    exact List.ext_getElem (by simp [hl]) fun t h₁ h₂ => by
      simpa using h t (by simpa using h₂) h₁
  · rintro rfl
    exact ⟨by simp, fun t h₁ h₂ => by simp⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a covering walk. -/
private theorem check_sound {i : ChinesePostmanMixedGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ChinesePostmanMixedGraphsFeasible i := by
  obtain ⟨W, L, d⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hwf, hrange⟩, hchain⟩, hcov⟩, hlens⟩, hsum⟩ := h
  have hW := (wf_iff i).1 hwf
  refine ⟨hW, W, fun s hs => ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have := List.all_eq_true.1 hrange s hs
    simpa [inRange] using this
  · by_cases hne : W = []
    · subst hne; exact List.isChain_nil
    · simp only [chainOk, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true,
        decide_eq_true_eq] at hchain
      exact ((cyclic_iff i hne).1 hchain.2).1
  · by_cases hne : W = []
    · subst hne; rfl
    · simp only [chainOk, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true,
        decide_eq_true_eq] at hchain
      exact ((cyclic_iff i hne).1 hchain.2).2
  · simp only [covered, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hcov
    obtain ⟨s, hs, hhit⟩ := hcov.1 _ (List.getElem_mem hj)
    simp only [hits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, eAt] at hhit
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hhit
    simp only [List.getD_eq_getElem _ _ h2, decide_eq_true_eq] at h3 h4
    refine ⟨s, hs, h1, ?_⟩
    have hnd := hW.2.1
    have := (hnd.getElem_inj_iff (i := s.2.1) (j := j) (hi := by simpa using h2)
      (hj := by simpa using hj)).1 (by simp [h3, h4])
    exact this
  · simp only [covered, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hcov
    obtain ⟨s, hs, hhit⟩ := hcov.2 _ (List.getElem_mem hj)
    simp only [hits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, eAt] at hhit
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hhit
    simp only [List.getD_eq_getElem _ _ h2, decide_eq_true_eq] at h3 h4
    refine ⟨s, hs, h1, ?_⟩
    have hnd := hW.2.2.2.1
    exact (hnd.getElem_inj_iff (i := s.2.1) (j := j) (hi := by simpa using h2)
      (hj := by simpa using hj)).1 (by simp [h3, h4])
  · rw [(lensOk_iff i W L).1 hlens] at hsum
    omega

/-- The certificate of a covering walk: the walk, its step lengths and the slack. -/
private def certOf (i : ChinesePostmanMixedGraphsInstance) (W : List Step) : Certificate :=
  (W, W.map (stepLength i), i.2.2.2 - (W.map (stepLength i)).sum)

/-- **Completeness.** A covering walk of a well-formed instance passes. -/
private theorem check_complete {i : ChinesePostmanMixedGraphsInstance} (hW : WellFormed i)
    {W : List Step} (hcov : IsCovering i W) : check i (certOf i W) = true := by
  obtain ⟨hrange, hchain, hclosed, harcs, hedges, hsum⟩ := hcov
  simp only [check, certOf, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨(wf_iff i).2 hW, List.all_eq_true.2 (fun s hs => ?_)⟩, ?_⟩, ?_⟩,
    (lensOk_iff i W _).2 rfl⟩, ?_⟩
  · simpa [inRange] using hrange s hs
  · by_cases hne : W = []
    · subst hne; rfl
    · simp only [chainOk, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true,
        decide_eq_true_eq, List.length_rotate, true_and]
      exact (cyclic_iff i hne).2 ⟨hchain, hclosed⟩
  · simp only [covered, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨fun a ha => ?_, fun e he => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨s, hs, h1, h2⟩ := harcs j hj
      refine ⟨s, hs, ?_⟩
      simp [hits, h1, h2, hj, eAt]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨s, hs, h1, h2⟩ := hedges j hj
      refine ⟨s, hs, ?_⟩
      simp [hits, h1, h2, hj, eAt]
  · exact decide_eq_true (Nat.add_sub_cancel' hsum)

/-! ### The check on raw bit strings -/

-- The kind, the index and the direction of a step, read on its encoding.
private def kindRaw (s : List Bool) : Bool := (firstFrame s).headD false
private def idxRaw (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def dirRaw (s : List Bool) : Bool := (afterFrame (afterFrame s)).headD false

-- The fields of an edge `(u, v, l)`, read on its encoding.
private def fstRaw (e : List Bool) : List Bool := firstFrame e
private def sndRaw (e : List Bool) : List Bool := firstFrame (afterFrame e)
private def lenRaw (e : List Bool) : List Bool := afterFrame (afterFrame e)

-- The edge a step names, read on `delimit A ++ E` and the step.
private def edgeOfRaw (c s : List Bool) : List Bool :=
  if kindRaw s then frameAt (idxRaw s) (firstFrame c) else frameAt (idxRaw s) (afterFrame c)

-- The vertices where a step starts and ends, read on `delimit A ++ E` and the step.
private def startRaw (c s : List Bool) : List Bool :=
  if kindRaw s || dirRaw s then fstRaw (edgeOfRaw c s) else sndRaw (edgeOfRaw c s)

private def endRaw (c s : List Bool) : List Bool :=
  if kindRaw s || dirRaw s then sndRaw (edgeOfRaw c s) else fstRaw (edgeOfRaw c s)

-- An edge `e` joins two distinct vertices below the number in `N`, read on `delimit N ++ e`.
private def vertOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (fstRaw e) < decodeNat N) && decide (decodeNat (sndRaw e) < decodeNat N) &&
    !decide (decodeNat (fstRaw e) = decodeNat (sndRaw e))

-- The edge `f` is the reverse of the edge `e`, read on `delimit e ++ f`.
private def revRaw (e f : List Bool) : Bool :=
  decide (decodeNat (fstRaw f) = decodeNat (sndRaw e)) &&
    decide (decodeNat (sndRaw f) = decodeNat (fstRaw e))

-- No edge of `E` is the reverse of `e`, read on `delimit E ++ e`.
private def revFreeRaw (E e : List Bool) : Bool := !anyF revRaw e E

-- The scan that sends the encoding of an edge `(u, v, l)` to the canonical encoding of `(u, v)`.
-- The state is `none` once the second field has ended; otherwise it records whether the second
-- field is being read, whether a payload bit is due, and the last payload bit.
private def pairStep : Option (Bool × Bool × Option Bool) → Bool →
    Option (Bool × Bool × Option Bool) × List Bool
  | none, _ => (none, [])
  | some (ph, false, l), true => (some (ph, true, l), [])
  | some (ph, true, _), b => (some (ph, false, some b), if ph then [b] else [true, b])
  | some (ph, false, l), false =>
    (if ph then none else some (true, false, none),
      if ph then (if l = some false then [true] else [])
      else (if l = some false then [true, true] else []) ++ [false])

-- The scan emits nothing at the end.
private def pairFinish : Option (Bool × Bool × Option Bool) → List Bool := fun _ => []

-- The endpoint pairs of the edges of `E` are distinct.
private def nodupRaw (E : List Bool) : Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
    (frameMap pairStep pairFinish (some (false, false, none)) E) [true, true]

-- Well-formedness, read on the encoding of an instance.
private def wfRaw (x : List Bool) : Bool :=
  allF vertOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    nodupRaw (firstFrame (afterFrame x)) &&
    allF vertOkRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    allF revFreeRaw (firstFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame (afterFrame x))) &&
    nodupRaw (firstFrame (afterFrame (afterFrame x))) &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty

-- A step names an edge, read on `delimit A ++ E` and the step.
private def inRangeRaw (c s : List Bool) : Bool :=
  if kindRaw s then frameLt (idxRaw s) (firstFrame c) else frameLt (idxRaw s) (afterFrame c)

-- A step `s` ends where the step `t` starts, read on `delimit (delimit A ++ E) ++ delimit s ++ t`.
private def linkRaw (c s t : List Bool) : Bool :=
  decide (decodeNat (endRaw c s) = decodeNat (startRaw c t))

-- The steps of a raw walk, the first one moved to the end.
private def rotRaw (w : List Bool) : List Bool := afterFrame w ++ delimit (firstFrame w)

-- The raw walk `w` is empty, or each step ends where the next one starts, cyclically.
private def chainRaw (c w : List Bool) : Bool := w.isEmpty || all2 linkRaw c w (rotRaw w)

-- A step `s` of kind `flag` names an edge of `es` with the endpoints of `e`, read on
-- `delimit (delimit e ++ es) ++ s`.
private def hitRaw (flag : Bool) (c s : List Bool) : Bool :=
  (if flag then kindRaw s else !kindRaw s) && frameLt (idxRaw s) (afterFrame c) &&
    decide (decodeNat (fstRaw (frameAt (idxRaw s) (afterFrame c))) =
      decodeNat (fstRaw (firstFrame c))) &&
    decide (decodeNat (sndRaw (frameAt (idxRaw s) (afterFrame c))) =
      decodeNat (sndRaw (firstFrame c)))

-- Some step of the walk `W` hits the edge `e` of `es`, read on `delimit (delimit W ++ es) ++ e`.
private def coveredByRaw (flag : Bool) (c e : List Bool) : Bool :=
  anyF (hitRaw flag) (delimit e ++ afterFrame c) (firstFrame c)

-- The length given for a step, read on `delimit (delimit A ++ E) ++ delimit s ++ l`.
private def lensRaw (c s l : List Bool) : Bool :=
  decide (decodeNat l = decodeNat (lenRaw (edgeOfRaw c s)))

-- The scan that makes a binary payload canonical: copy it, and end it with `true` if it ends
-- with `false`.
private def natStep : Option Bool → Bool → Option Bool × List Bool := fun _ b => (some b, [b])

private def natFinish : Option Bool → List Bool
  | some false => [true]
  | _ => []

-- The SUBSET-SUM encoding of the bound `K` and the numbers `lens` and `slack`, made canonical.
private def sumRaw (K lens slack : List Bool) : List Bool :=
  delimit (normalizeNat K) ++ (frameMap natStep natFinish none lens ++ delimit (normalizeNat slack))

-- The lengths `lens` and the slack sum to the bound `K`: the mask selects every number.
private def sumOkRaw (K lens slack : List Bool) : Bool :=
  ssCheck (sumRaw K lens slack) (frameMarks lens ++ [true])

-- The context `delimit A ++ E` of the step checks, read on the encoding of an instance.
private def ctxRaw (x : List Bool) : List Bool :=
  delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame (afterFrame x))

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  wfRaw x && allF inRangeRaw (ctxRaw x) (firstFrame w) && chainRaw (ctxRaw x) (firstFrame w) &&
    (allF (coveredByRaw true) (delimit (firstFrame w) ++ firstFrame (afterFrame x))
        (firstFrame (afterFrame x)) &&
      allF (coveredByRaw false) (delimit (firstFrame w) ++ firstFrame (afterFrame (afterFrame x)))
        (firstFrame (afterFrame (afterFrame x)))) &&
    all2 lensRaw (ctxRaw x) (firstFrame w) (firstFrame (afterFrame w)) &&
    sumOkRaw (afterFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w))
      (afterFrame (afterFrame w))

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ChinesePostmanMixedGraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = !decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp only [List.isEmpty_cons, Nat.pos_iff_ne_zero, ne_eq, this, not_false_eq_true,
      decide_true, Bool.not_true]

-- A raw list that decodes is the frames of payloads that decode to its elements.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_frames {α : Type} [BitstringEncoding α] (ps : List (List Bool)) :
    bitDecode (α := List α) (ps.map delimit).flatten = ps.mapM bitDecode := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

-- Past the last frame, `frameAt` gives the empty payload.
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (by omega)

private theorem triple_fields {e : List Bool} {a : ℕ × ℕ × ℕ} (h : bitDecode e = some a) :
    decodeNat (fstRaw e) = a.1 ∧ decodeNat (sndRaw e) = a.2.1 ∧ decodeNat (lenRaw e) = a.2.2 := by
  obtain ⟨u, v, l⟩ := a
  obtain ⟨hu, hvl⟩ := decode_pair_fields h
  obtain ⟨hv, hl⟩ := decode_pair_fields hvl
  exact ⟨decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hl⟩

-- The fields of the edge at a binary index, `(0, 0, 0)` past the end of the list.
private theorem edge_fields {E : List Bool} {es : List (ℕ × ℕ × ℕ)} (hE : bitDecode E = some es)
    (j : List Bool) :
    decodeNat (fstRaw (frameAt j E)) = (eAt es (decodeNat j)).1 ∧
      decodeNat (sndRaw (frameAt j E)) = (eAt es (decodeNat j)).2.1 ∧
      decodeNat (lenRaw (frameAt j E)) = (eAt es (decodeNat j)).2.2 := by
  by_cases hj : decodeNat j < es.length
  · rw [eAt, List.getD_eq_getElem _ _ hj]
    exact triple_fields (frameAt_decode hE hj)
  · rw [frameAt_of_le hE (by omega), eAt, List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl, rfl⟩

private theorem step_fields {s : List Bool} {st : Step} (h : bitDecode s = some st) :
    kindRaw s = st.1 ∧ decodeNat (idxRaw s) = st.2.1 ∧ dirRaw s = st.2.2 := by
  obtain ⟨b, j, d⟩ := st
  obtain ⟨hb, hjd⟩ := decode_pair_fields h
  obtain ⟨hj, hd⟩ := decode_pair_fields hjd
  simp only [kindRaw, idxRaw, dirRaw, bool_eq_of_decode hb, bool_eq_of_decode hd, List.headD_cons,
    decodeNat_eq_of_decode hj, and_self]

-- The fields of the edge a step names.
private theorem edgeOf_fields {i : ChinesePostmanMixedGraphsInstance} {A E s : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {st : Step}
    (h : bitDecode s = some st) :
    decodeNat (fstRaw (edgeOfRaw (delimit A ++ E) s)) =
        (if st.1 then eAt i.2.1 st.2.1 else eAt i.2.2.1 st.2.1).1 ∧
      decodeNat (sndRaw (edgeOfRaw (delimit A ++ E) s)) =
        (if st.1 then eAt i.2.1 st.2.1 else eAt i.2.2.1 st.2.1).2.1 ∧
      decodeNat (lenRaw (edgeOfRaw (delimit A ++ E) s)) =
        (if st.1 then eAt i.2.1 st.2.1 else eAt i.2.2.1 st.2.1).2.2 := by
  obtain ⟨hk, hj, -⟩ := step_fields h
  obtain ⟨b, j, d⟩ := st
  simp only at hk hj ⊢
  cases b
  · simp only [edgeOfRaw, hk, afterFrame_delimit, Bool.false_eq_true, ↓reduceIte, ← hj]
    exact edge_fields hE (idxRaw s)
  · simp only [edgeOfRaw, hk, firstFrame_delimit, ↓reduceIte, ← hj]
    exact edge_fields hA (idxRaw s)

private theorem ends_raw {i : ChinesePostmanMixedGraphsInstance} {A E s : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {st : Step}
    (h : bitDecode s = some st) :
    decodeNat (startRaw (delimit A ++ E) s) = (stepEnds i st).1 ∧
      decodeNat (endRaw (delimit A ++ E) s) = (stepEnds i st).2 := by
  obtain ⟨hk, -, hd⟩ := step_fields h
  obtain ⟨hu, hv, -⟩ := edgeOf_fields hA hE h
  obtain ⟨b, j, d⟩ := st
  simp only at hk hd hu hv ⊢
  simp only [startRaw, endRaw, hk, hd]
  cases b <;> cases d <;> simp_all [stepEnds, eAt]

private theorem len_raw {i : ChinesePostmanMixedGraphsInstance} {A E s : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {st : Step}
    (h : bitDecode s = some st) :
    decodeNat (lenRaw (edgeOfRaw (delimit A ++ E) s)) = stepLength i st := by
  obtain ⟨-, -, hl⟩ := edgeOf_fields hA hE h
  rw [hl]
  obtain ⟨b, j, d⟩ := st
  cases b <;> rfl

private theorem vertOkRaw_eq (N e : List Bool) {a : ℕ × ℕ × ℕ} (he : bitDecode e = some a) :
    vertOkRaw N e = vertOk (decodeNat N) a := by
  obtain ⟨hu, hv, -⟩ := triple_fields he
  rw [vertOkRaw, vertOk, hu, hv]

private theorem revFreeRaw_eq {E e : List Bool} {es : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ}
    (hE : bitDecode E = some es) (he : bitDecode e = some a) : revFreeRaw E e = revFree es a := by
  obtain ⟨hu, hv, -⟩ := triple_fields he
  rw [revFreeRaw, revFree, anyF_decode hE]
  intro f b hf
  obtain ⟨hfu, hfv, -⟩ := triple_fields hf
  rw [revRaw, hfu, hfv, hu, hv]

private theorem getLast?_cons_or (b : Bool) (q : List Bool) (l : Option Bool) :
    (b :: q).getLast?.or l = q.getLast?.or (some b) := by
  cases h : q.getLast? <;> simp [List.getLast?_cons, h]

private theorem scan_pair_done (rest : List Bool) : scan pairStep pairFinish none rest = [] := by
  induction rest with
  | nil => rfl
  | cons b rest ih => simp [scan, pairStep, ih]

private theorem scan_pair_first (q rest : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (some (false, false, l)) (delimit q ++ rest) =
      q.flatMap (fun b => [true, b]) ++
        ((if q.getLast?.or l = some false then [true, true] else []) ++ [false]) ++
        scan pairStep pairFinish (some (true, false, none)) rest := by
  induction q generalizing l with
  | nil =>
    simp [delimit, scan, pairStep]
    congr
  | cons b q ih =>
    simp only [delimit, List.cons_append, scan, pairStep, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.flatMap_cons]
    rw [ih (some b), getLast?_cons_or]

private theorem scan_pair_second (q rest : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (some (true, false, l)) (delimit q ++ rest) =
      q ++ (if q.getLast?.or l = some false then [true] else []) := by
  induction q generalizing l with
  | nil =>
    simp [delimit, scan, pairStep, scan_pair_done]
    congr
  | cons b q ih =>
    simp only [delimit, List.cons_append, scan, pairStep, ↓reduceIte, List.nil_append]
    rw [ih (some b), getLast?_cons_or]

private theorem normalizeNat_eq' (q : List Bool) :
    normalizeNat q = q ++ (if q.getLast? = some false then [true] else []) := by
  rw [normalizeNat]
  cases h : q.getLast? with
  | none => simp
  | some c => cases c <;> simp

-- The scan sends the encoding of an edge `(u, v, l)` to the canonical encoding of `(u, v)`.
private theorem pair_code {p : List Bool} {a : ℕ × ℕ × ℕ} (h : bitDecode p = some a) :
    scan pairStep pairFinish (some (false, false, none)) p = bitEncode ((a.1, a.2.1) : ℕ × ℕ) := by
  obtain ⟨u, v, l⟩ := a
  obtain ⟨pu, r, rfl, hu, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨pv, pl, rfl, hv, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  rw [scan_pair_first, scan_pair_second]
  change _ = delimit (encodeNat u) ++ encodeNat v
  rw [← decodeNat_eq_of_decode hu, ← decodeNat_eq_of_decode hv,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, normalizeNat_eq', normalizeNat_eq',
    delimit_append]
  cases h₁ : pu.getLast? with
  | none => simp [delimit]
  | some c => cases c <;> cases pv.getLast? <;> simp [delimit]

-- The raw multiplicity check is the distinctness of the endpoint pairs.
private theorem nodupRaw_eq {E : List Bool} {es : List (ℕ × ℕ × ℕ)} (hE : bitDecode E = some es) :
    nodupRaw E = decide ((es.map fun e => (e.1, e.2.1)).Nodup) := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode hE
  have hmap : frameMap pairStep pairFinish (some (false, false, none)) (ps.map delimit).flatten =
      (((es.map fun e => (e.1, e.2.1)).map fun q : ℕ × ℕ => bitEncode q).map delimit).flatten := by
    rw [frameMap_frames]
    clear hE
    induction hf with
    | nil => rfl
    | cons hp _ ih => simp only [List.map_cons, List.flatten_cons, ih, pair_code hp]
  have hinj : Function.Injective fun q : ℕ × ℕ => bitEncode q :=
    (BitstringEncoding.toEncoding (α := ℕ × ℕ)).encode_injective
  rw [nodupRaw, hmap, Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  generalize es.map (fun e => (e.1, e.2.1)) = P
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h q
    by_cases hq : q ∈ P
    · have := h q hq; omega
    · rw [List.count_eq_zero_of_not_mem hq]; omega
  · intro h q _
    have := h q; omega

private theorem wfRaw_eq {x : List Bool} {i : ChinesePostmanMixedGraphsInstance}
    (hx : bitDecode x = some i) : wfRaw x = wf i := by
  obtain ⟨n, A, E, B⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hB⟩ := decode_pair_fields hx₂
  have hv : ∀ e a, bitDecode e = some a → vertOkRaw (firstFrame x) e = vertOk n a :=
    fun e a he => by rw [vertOkRaw_eq _ e he, decodeNat_eq_of_decode hN]
  rw [wfRaw, wf, allF_decode hA hv, nodupRaw_eq hA, allF_decode hE hv,
    allF_decode hE (fun e a he => revFreeRaw_eq hE he), nodupRaw_eq hE, isEmpty_eq,
    decodeNat_eq_of_decode hB, Bool.not_not]

private theorem inRangeRaw_eq {i : ChinesePostmanMixedGraphsInstance} {A E s : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {st : Step}
    (h : bitDecode s = some st) : inRangeRaw (delimit A ++ E) s = inRange i st := by
  obtain ⟨hk, hj, -⟩ := step_fields h
  obtain ⟨b, j, d⟩ := st
  simp only at hk hj
  cases b <;> simp [inRangeRaw, inRange, hk, frameLt_decode hA, frameLt_decode hE, hj]

private theorem linkRaw_eq {i : ChinesePostmanMixedGraphsInstance} {A E s t : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {st tt : Step}
    (hs : bitDecode s = some st) (ht : bitDecode t = some tt) :
    linkRaw (delimit A ++ E) s t = link i st tt := by
  rw [linkRaw, link, (ends_raw hA hE hs).2, (ends_raw hA hE ht).1]

private theorem chainRaw_eq {i : ChinesePostmanMixedGraphsInstance} {A E Wr : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {W : List Step}
    (hW : bitDecode Wr = some W) : chainRaw (delimit A ++ E) Wr = chainOk i W := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode hW
  cases hf with
  | nil => rfl
  | @cons p a ps' W' hp hf' =>
    have hrot : bitDecode (α := List Step) (rotRaw ((p :: ps').map delimit).flatten) =
        some ((a :: W').rotate 1) := by
      have he : rotRaw ((p :: ps').map delimit).flatten = ((ps' ++ [p]).map delimit).flatten := by
        simp [rotRaw]
      rw [he, decode_frames, List.mapM_eq_some_iff_forall₂, List.rotate_cons_succ,
        List.rotate_zero]
      exact List.rel_append hf' (List.Forall₂.cons hp List.Forall₂.nil)
    have hne : (((p :: ps').map delimit).flatten).isEmpty = false := by
      have hd : delimit p ≠ [] := by cases p <;> simp [delimit]
      rw [List.map_cons, List.flatten_cons]
      cases h : delimit p with
      | nil => exact absurd h hd
      | cons _ _ => rfl
    rw [chainRaw, chainOk, all2_decode hW hrot (fun x y a b ha hb => linkRaw_eq hA hE ha hb), hne]
    rfl

private theorem hitRaw_eq (flag : Bool) {es' e s : List Bool} {es : List (ℕ × ℕ × ℕ)}
    {a : ℕ × ℕ × ℕ} {st : Step} (hes : bitDecode es' = some es) (he : bitDecode e = some a)
    (hs : bitDecode s = some st) : hitRaw flag (delimit e ++ es') s = hits es flag a st := by
  obtain ⟨hk, hj, -⟩ := step_fields hs
  obtain ⟨hu, hv, -⟩ := triple_fields he
  obtain ⟨hfu, hfv, -⟩ := edge_fields hes (idxRaw s)
  simp only [hitRaw, hits, firstFrame_delimit, afterFrame_delimit, hk, frameLt_decode hes, hfu,
    hfv, hu, hv, hj]
  congr 1
  congr 1
  congr 1
  cases flag <;> cases st.1 <;> rfl

private theorem coveredByRaw_eq (flag : Bool) {Wr es' e : List Bool} {W : List Step}
    {es : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ} (hW : bitDecode Wr = some W)
    (hes : bitDecode es' = some es) (he : bitDecode e = some a) :
    coveredByRaw flag (delimit Wr ++ es') e = W.any (hits es flag a) := by
  rw [coveredByRaw, firstFrame_delimit, afterFrame_delimit,
    anyF_decode hW (fun s st hs => hitRaw_eq flag hes he hs)]

private theorem lensRaw_eq {i : ChinesePostmanMixedGraphsInstance} {A E s l : List Bool}
    (hA : bitDecode A = some i.2.1) (hE : bitDecode E = some i.2.2.1) {st : Step} {n : ℕ}
    (hs : bitDecode s = some st) (hl : bitDecode (α := ℕ) l = some n) :
    lensRaw (delimit A ++ E) s l = decide (n = stepLength i st) := by
  rw [lensRaw, len_raw hA hE hs, decodeNat_eq_of_decode hl]

private theorem scan_nat_aux : ∀ (q : Option Bool) (p : List Bool),
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q)
  | q, [] => by simp [scan]
  | q, b :: p => by
    rw [scan, natStep]
    simp only [List.cons_append, List.nil_append, scan_nat_aux (some b) p]
    cases p with
    | nil => rfl
    | cons c p =>
      cases h : (c :: p).getLast? with
      | none => simp at h
      | some x => simp [h]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some c => cases c <;> simp [natFinish]

private theorem sumOkRaw_eq {K lens slack : List Bool} {ls : List ℕ}
    (hl : bitDecode (α := List ℕ) lens = some ls) :
    sumOkRaw K lens slack = decide (ls.sum + decodeNat slack = decodeNat K) := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode hl
  have hmap : frameMap natStep natFinish none (ps.map delimit).flatten =
      ls.flatMap fun a => delimit (encodeNat a) := by
    rw [frameMap_frames]
    clear hl
    induction hf with
    | nil => rfl
    | cons hp _ ih =>
      simp only [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at ih ⊢
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih, decodeNat_eq_of_decode hp]
  have hraw : sumRaw K (ps.map delimit).flatten slack =
      Cslib.Complexity.Karp.encodeSS (ls ++ [decodeNat slack]) (decodeNat K) := by
    simp only [sumRaw, hmap, Cslib.Complexity.Karp.encodeSS, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have hmask : frameMarks (ps.map delimit).flatten ++ [true] =
      List.replicate (ls ++ [decodeNat slack]).length true := by
    rw [frameMarks_frames, hf.length_eq, List.length_append, List.length_singleton,
      List.replicate_succ']
  rw [sumOkRaw, hraw, hmask]
  have := Cslib.Complexity.Karp.SSVerify.ssCheck_encode (ls ++ [decodeNat slack]) (decodeNat K)
    (List.replicate (ls ++ [decodeNat slack]).length true)
  rw [Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, List.sum_append,
    List.sum_singleton] at this
  rw [Bool.eq_iff_iff, this, decide_eq_true_iff]

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : ChinesePostmanMixedGraphsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  have hwf := wfRaw_eq hx
  obtain ⟨n, A, E, B⟩ := i
  obtain ⟨W, L, d⟩ := c
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hB⟩ := decode_pair_fields hx₂
  obtain ⟨hW, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hL, hd⟩ := decode_pair_fields hw₁
  rw [checkRaw, check, hwf, ctxRaw,
    allF_decode hW (fun s st hs => inRangeRaw_eq (i := (n, A, E, B)) hA hE hs),
    chainRaw_eq (i := (n, A, E, B)) hA hE hW,
    allF_decode hA (fun e a he => coveredByRaw_eq true hW hA he),
    allF_decode hE (fun e a he => coveredByRaw_eq false hW hE he),
    all2_decode hW hL (fun s l st m hs hl => lensRaw_eq (i := (n, A, E, B)) hA hE hs hl),
    sumOkRaw_eq hL, decodeNat_eq_of_decode hd, decodeNat_eq_of_decode hB]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : ChinesePostmanMixedGraphsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ChinesePostmanMixedGraphsInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyKind {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => kindRaw (g s) :=
  polyHead (hg.comp polyFirstFrame)

private theorem polyDir {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => dirRaw (g s) :=
  polyHead ((hg.comp polyAfterFrame).comp polyAfterFrame)

private theorem polyIdx {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => idxRaw (g s) :=
  (hg.comp polyAfterFrame).comp polyFirstFrame

private theorem polyFst {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => fstRaw (g s) :=
  hg.comp polyFirstFrame

private theorem polySnd {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => sndRaw (g s) :=
  (hg.comp polyAfterFrame).comp polyFirstFrame

private theorem polyLen {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => lenRaw (g s) :=
  (hg.comp polyAfterFrame).comp polyAfterFrame

private theorem polyEdgeOf {c st : List Bool → List Bool} (hc : IsPolyTime c)
    (hst : IsPolyTime st) :
    IsPolyTime fun s => edgeOfRaw (c s) (st s) :=
  polyIte (polyKind hst) (polyFrameAt (polyIdx hst) (hc.comp polyFirstFrame))
    (polyFrameAt (polyIdx hst) (hc.comp polyAfterFrame))

private theorem polyStart {c st : List Bool → List Bool} (hc : IsPolyTime c) (hst : IsPolyTime st) :
    IsPolyTime fun s => startRaw (c s) (st s) :=
  polyIte (combine Bool.or (polyKind hst) (polyDir hst)) (polyFst (polyEdgeOf hc hst))
    (polySnd (polyEdgeOf hc hst))

private theorem polyEnd {c st : List Bool → List Bool} (hc : IsPolyTime c) (hst : IsPolyTime st) :
    IsPolyTime fun s => endRaw (c s) (st s) :=
  polyIte (combine Bool.or (polyKind hst) (polyDir hst)) (polySnd (polyEdgeOf hc hst))
    (polyFst (polyEdgeOf hc hst))

private theorem polyNodup {E : List Bool → List Bool} (hE : IsPolyTime E) :
    IsPolyTime fun s => nodupRaw (E s) :=
  (polyPair (hE.comp (polyFrameMap pairStep pairFinish (some (false, false, none))))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)

private theorem polySumOk {K lens slack : List Bool → List Bool} (hK : IsPolyTime K)
    (hl : IsPolyTime lens) (hs : IsPolyTime slack) :
    IsPolyTime fun s => sumOkRaw (K s) (lens s) (slack s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hsum : IsPolyTime fun s => sumRaw (K s) (lens s) (slack s) :=
    polyAppend ((hK.comp hn).comp polyDelimit)
      (polyAppend (hl.comp (polyFrameMap natStep natFinish none)) ((hs.comp hn).comp polyDelimit))
  have hmarks : IsPolyTime frameMarks := polyScan marksStep (fun _ => []) false
  exact (polyPair hsum (polyAppend (hl.comp hmarks)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hb := hA.comp hA
  -- The checks on one edge or one step, read on packed inputs.
  have hVert : IsPolyTime fun s => vertOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (polyFst hA) hF) (polyNatLt (polySnd hA) hF))
      (polyNotB (polyNatEq (polyFst hA) (polySnd hA)))
  have hRev : IsPolyTime fun s => revRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyFst hA) (polySnd hF)) (polyNatEq (polySnd hA) (polyFst hF))
  have hRevFree : IsPolyTime fun s => revFreeRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAnyF hRev hA hF)
  have hRange : IsPolyTime fun s => inRangeRaw (firstFrame s) (afterFrame s) :=
    polyIteB (polyKind hA) (polyFrameLt (polyIdx hA) (hF.comp hF))
      (polyFrameLt (polyIdx hA) (hF.comp hA))
  have hLink : IsPolyTime fun s =>
      linkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (polyEnd hF ha) (polyStart hF hb)
  have hLens : IsPolyTime fun s =>
      lensRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq hb (polyLen (polyEdgeOf hF ha))
  have hHit (flag : Bool) : IsPolyTime fun s => hitRaw flag (firstFrame s) (afterFrame s) := by
    have hk : IsPolyTime fun s =>
        (if flag then kindRaw (afterFrame s) else !kindRaw (afterFrame s)) := by
      cases flag
      · exact polyNotB (polyKind hA)
      · exact polyKind hA
    exact combine Bool.and (combine Bool.and (combine Bool.and hk
      (polyFrameLt (polyIdx hA) (hF.comp hA)))
      (polyNatEq (polyFst (polyFrameAt (polyIdx hA) (hF.comp hA))) (polyFst (hF.comp hF))))
      (polyNatEq (polySnd (polyFrameAt (polyIdx hA) (hF.comp hA))) (polySnd (hF.comp hF)))
  have hCov (flag : Bool) : IsPolyTime fun s => coveredByRaw flag (firstFrame s) (afterFrame s) :=
    polyAnyF (hHit flag) (polyPack hA (hF.comp hA)) (hF.comp hF)
  -- The fields of the instance and the certificate.
  have hN := hX.comp hF
  have hAr := (hX.comp hA).comp hF
  have hEr := ((hX.comp hA).comp hA).comp hF
  have hB := ((hX.comp hA).comp hA).comp hA
  have hWr := hW.comp hF
  have hL := (hW.comp hA).comp hF
  have hd := (hW.comp hA).comp hA
  have hctx : IsPolyTime fun s => ctxRaw (X s) := polyPack hAr hEr
  have hwf : IsPolyTime fun s => wfRaw (X s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hVert hN hAr) (polyNodup hAr)) (polyAllF hVert hN hEr))
      (polyAllF hRevFree hEr hEr)) (polyNodup hEr)) (polyNotB (hB.comp polyIsEmpty))
  have hchain : IsPolyTime fun s => chainRaw (ctxRaw (X s)) (W s |> firstFrame) :=
    combine Bool.or (hWr.comp polyIsEmpty)
      (polyAll2 hLink hctx hWr (polyAppend (hWr.comp hA) ((hWr.comp hF).comp polyDelimit)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    hwf (polyAllF hRange hctx hWr)) hchain)
    (combine Bool.and (polyAllF (hCov true) (polyPack hWr hAr) hAr)
      (polyAllF (hCov false) (polyPack hWr hEr) hEr)))
    (polyAll2 hLens hctx hWr hL)) (polySumOk hB hL hd)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hedge : PolyDecodable (ℕ × ℕ × ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable ChinesePostmanMixedGraphsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hedge)
      (polyDecodable_prod (polyDecodable_list hedge) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_step (st : Step) : (bitEncode st).length = 2 * st.2.1.size + 5 := by
  obtain ⟨b, j, d⟩ := st
  change (delimit [b] ++ (delimit (encodeNat j) ++ [d])).length = _
  simp only [List.length_append, length_delimit, List.length_singleton,
    BinaryNatEncoding.length_encodeNat]
  omega

-- On an encoding `x` of an instance, the instance has at most `|x|` edges and its bound has at
-- most `|x| + 1` bits.
private theorem raw_bounds {x : List Bool} {i : ChinesePostmanMixedGraphsInstance}
    (hx : bitDecode x = some i) :
    i.2.1.length + i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, A, E, B⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ap, r₂, rfl, hAp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Ep, Bp, rfl, hEp, hBp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hAl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
  have hEl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hBs := size_decodeNat_le Bp
  rw [decodeNat_eq_of_decode hBp] at hBs
  simp only [List.length_append, length_delimit]
  omega

-- The certificate of a covering walk with at most `2m (m + 1)` steps has at most `75 (|x| + 1)³`
-- bits on an encoding `x` of the instance.
private theorem length_certOf_le {x : List Bool} {i : ChinesePostmanMixedGraphsInstance}
    (hx : bitDecode x = some i) {W : List Step} (hW : IsCovering i W)
    (hlen : W.length ≤
      (i.2.1.length + i.2.2.1.length + 1) * (2 * (i.2.1.length + i.2.2.1.length))) :
    (bitEncode (certOf i W)).length ≤ 75 * (x.length + 1) ^ 3 := by
  obtain ⟨hm, hBs⟩ := raw_bounds hx
  obtain ⟨hrange, -, -, -, -, hsum⟩ := hW
  set Y := x.length + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hWY : W.length ≤ 2 * Y * Y := by
    have h₁ : (i.2.1.length + i.2.2.1.length + 1) * (2 * (i.2.1.length + i.2.2.1.length)) ≤
        Y * (2 * Y) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : Y * (2 * Y) = 2 * Y * Y := by ring
    omega
  have hidx : ∀ st ∈ W, st.2.1.size ≤ Y := fun st hst => by
    have h := hrange st hst
    have h' : st.2.1 < i.2.1.length + i.2.2.1.length + 1 := by split_ifs at h <;> omega
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hlens : ∀ l ∈ W.map (stepLength i), l.size ≤ Y := fun l hl =>
    (Nat.size_le_size ((List.le_sum_of_mem hl).trans hsum)).trans hBs
  have hslack : (i.2.2.2 - (W.map (stepLength i)).sum).size ≤ Y :=
    (Nat.size_le_size (Nat.sub_le _ _)).trans hBs
  have h₁ := length_encode_list_le W (2 * Y + 5) fun st hst => by
    rw [length_encode_step]
    have := hidx st hst
    omega
  have h₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y hlens
  rw [List.length_map] at h₂
  change (delimit (bitEncode W) ++ (delimit (bitEncode (W.map (stepLength i))) ++
    encodeNat (i.2.2.2 - (W.map (stepLength i)).sum))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have h₃ : W.length * (2 * (2 * Y + 5) + 1) ≤ 2 * Y * Y * (2 * (2 * Y + 5) + 1) :=
    Nat.mul_le_mul_right _ hWY
  have h₄ : W.length * (2 * Y + 1) ≤ 2 * Y * Y * (2 * Y + 1) := Nat.mul_le_mul_right _ hWY
  have h₅ : 2 * (2 * Y * Y * (2 * (2 * Y + 5) + 1)) + 1 + (2 * (2 * Y * Y * (2 * Y + 1)) + 1) +
      Y ≤ 75 * Y ^ 3 := by nlinarith
  omega

/-- **CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem chinesePostmanMixedGraphs_mem_NP :
    chinesePostmanMixedGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 75 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ChinesePostmanMixedGraphsInstance) x with
  | none =>
    simp [chinesePostmanMixedGraphsDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [chinesePostmanMixedGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, W, hW⟩
      obtain ⟨W', hW', hlen⟩ := exists_short (W := W) hW
      refine ⟨bitEncode (certOf i W'), ?_, ?_⟩
      · simpa using length_certOf_le hx hW' hlen
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hwf hW'
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
