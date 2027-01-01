/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Rotate
import Mathlib.Order.Interval.Finset.Nat

/-!
# CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP

For an instance with `m` directed and undirected edges in total and bound `B`, `check` takes a
list `W` of steps, a list `L` of lengths and a slack `d`. It checks that the instance is well
formed, that the steps name valid edges and form a closed walk covering every edge by kind and
index, and that `L` lists the step lengths and sums to `B` after adding `d`.

* `check_sound`: a passing certificate gives a well-formed instance with a covering walk of
  total length at most `B`.
* `check_complete` and `exists_short`: every well-formed, feasible instance has a covering walk
  within the bound with at most `2m (m + 1)` steps. For this walk, `certOf` gives a witness that
  passes `check` and encodes in at most `15 n³` bits, where `n` is the canonical encoding length
  of the instance (`length_certOf_le`).
* `polyCheck` proves that the check runs in polynomial time on canonical encodings.
  `mem_NP_of_polyRaw` handles decoding and canonicalization for both inputs.

To shorten a covering walk within the bound with more than `2m (m + 1)` steps, consider the
first `m + 1` blocks of `2m` steps. Some block contains no first traversal of an edge. Among the
starts of its steps and the next step, two coincide, since there are at most `2m` endpoints
(`exists_shorter`). Every edge between those positions already occurs before the first of them,
so cutting out that closed piece preserves coverage and the length bound (`isCovering_cut`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-- The end vertices of the steps agree with the start vertices shifted by one step, cyclically. -/
private def chainOk (i : ChinesePostmanMixedGraphsInstance) (W : List Step) : Bool :=
  decide (W.map (fun s => (stepEnds i s).2) = (W.rotate 1).map (fun s => (stepEnds i s).1))

/-- Each directed and each undirected edge index occurs in a step of the corresponding kind. -/
private def covered (i : ChinesePostmanMixedGraphsInstance) (W : List Step) : Bool :=
  (List.range i.2.1.length).all (fun j => W.any fun s => decide (s.1 = true ∧ s.2.1 = j)) &&
    (List.range i.2.2.1.length).all (fun j => W.any fun s => decide (s.1 = false ∧ s.2.1 = j))

/-- The check of a certificate `(W, L, d)`. -/
private def check (i : ChinesePostmanMixedGraphsInstance) (c : Certificate) : Bool :=
  wf i && c.1.all (inRange i) && chainOk i c.1 && covered i c.1 &&
    decide (c.2.1 = c.1.map (stepLength i)) && decide (c.2.1.sum + c.2.2 = i.2.2.2)

private theorem cyclic_iff (i : ChinesePostmanMixedGraphsInstance) (W : List Step) :
    chainOk i W = true ↔
      W.IsChain (fun s t => (stepEnds i s).2 = (stepEnds i t).1) ∧
        W.getLast?.map (fun s => (stepEnds i s).2) =
          W.head?.map (fun s => (stepEnds i s).1) := by
  by_cases hne : W = []
  · subst W; simp [chainOk]
  have hpos : 0 < W.length := List.length_pos_iff.2 hne
  rw [chainOk, decide_eq_true_eq, List.ext_getElem_iff,
    List.isChain_iff_getElem, List.getLast?_eq_getElem?, List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hpos]
  simp only [List.getElem_map, List.getElem_rotate, List.length_map, List.length_rotate,
    true_and, Option.map_some, Option.some.injEq]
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

/-- **Soundness.** A passing certificate gives a well-formed instance with a covering walk. -/
private theorem check_sound {i : ChinesePostmanMixedGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ChinesePostmanMixedGraphsFeasible i := by
  obtain ⟨W, L, d⟩ := c
  simp only [check, Bool.and_eq_true, wf_iff, List.all_eq_true, inRange, decide_eq_true_eq,
    cyclic_iff, covered, List.mem_range, List.any_eq_true, and_assoc] at h
  obtain ⟨hwf, hrange, hchain, hclosed, harcs, hedges, rfl, hsum⟩ := h
  exact ⟨hwf, W, hrange, hchain, hclosed, harcs, hedges, by omega⟩

/-- The certificate of a covering walk: the walk, its step lengths and the slack. -/
private def certOf (i : ChinesePostmanMixedGraphsInstance) (W : List Step) : Certificate :=
  (W, W.map (stepLength i), i.2.2.2 - (W.map (stepLength i)).sum)

/-- **Completeness.** A covering walk of a well-formed instance passes. -/
private theorem check_complete {i : ChinesePostmanMixedGraphsInstance} (hW : WellFormed i)
    {W : List Step} (hcov : IsCovering i W) : check i (certOf i W) = true := by
  obtain ⟨hrange, hchain, hclosed, harcs, hedges, hsum⟩ := hcov
  simp only [check, certOf, Bool.and_eq_true, wf_iff, List.all_eq_true, inRange,
    decide_eq_true_eq, cyclic_iff, covered, List.mem_range, List.any_eq_true, and_assoc, true_and]
  exact ⟨hW, hrange, hchain, hclosed, harcs, hedges, decide_eq_true (Nat.add_sub_cancel' hsum)⟩

/-! ### Polynomial time and the size of the witness from a short covering walk -/

attribute [local fun_prop] PolyRaw.listSum

private theorem polyCheck :
    PolyRaw (fun z : ChinesePostmanMixedGraphsInstance × Certificate => check z.1 z.2) := by
  have rotate (W : List Step) : W.rotate 1 = W.drop 1 ++ W.take 1 := by
    cases W <;> simp [List.rotate_cons_succ]
  have nodup (l : List (ℕ × ℕ)) : decide l.Nodup = decide (l.dedup = l) := by
    simp [List.dedup_eq_self]
  unfold check wf vertOk revFree inRange chainOk stepEnds covered stepLength
  simp only [rotate, nodup]
  fun_prop

private theorem length_certOf_le {i : ChinesePostmanMixedGraphsInstance} {W : List Step}
    (hW : IsCovering i W)
    (hlen : W.length ≤
      (i.2.1.length + i.2.2.1.length + 1) * (2 * (i.2.1.length + i.2.2.1.length))) :
    (bitEncode (certOf i W)).length ≤ 15 * (bitEncode i).length ^ 3 := by
  set n := (bitEncode i).length with hn
  have hA := PolyRaw.length_le_encode_list i.2.1
  have hE := PolyRaw.length_le_encode_list i.2.2.1
  simp only [PolyRaw.length_encode_prod] at hn
  have hm : 2 * (i.2.1.length + i.2.2.1.length) + 3 ≤ n := by omega
  have hB : (bitEncode i.2.2.2).length ≤ n := by omega
  have hlen' : W.length ≤ n * n := hlen.trans (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨hrange, -, -, -, -, hsum⟩ := hW
  have hsteps := PolyRaw.length_encode_list_le W n fun s hs => by
    have hj := hrange s hs
    have hsize : s.2.1.size ≤ s.2.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_singleton,
      BinaryNatEncoding.length_bitEncode]
    split_ifs at hj <;> omega
  have hlens := PolyRaw.length_encode_list_le (W.map (stepLength i)) n fun l hl =>
    (PolyRaw.length_encode_nat_mono ((List.le_sum_of_mem hl).trans hsum)).trans hB
  have hslack := (PolyRaw.length_encode_nat_mono
    (Nat.sub_le i.2.2.2 (W.map (stepLength i)).sum)).trans hB
  rw [List.length_map] at hlens
  have hprod := Nat.mul_le_mul_right (2 * n + 1) hlen'
  simp only [certOf, PolyRaw.length_encode_prod]
  have : 2 * (n * n * (2 * n + 1)) + 1 + (2 * (n * n * (2 * n + 1)) + 1 + n) ≤ 15 * n ^ 3 := by
    nlinarith [show 1 ≤ n by omega]
  omega

/-- **CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem chinesePostmanMixedGraphs_mem_NP :
    chinesePostmanMixedGraphsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ChinesePostmanMixedGraphsFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc
      (polyCanonical_prod hc polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd
      (polyDecodable_prod hd polyDecodable_nat)))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_bool
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    ?_ polyCheck (fun _ _ h => check_sound h) (Polynomial.C 15 * Polynomial.X ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := ChinesePostmanMixedGraphsInstance) x <;>
      simp [chinesePostmanMixedGraphsDec, hx]
  · rintro i ⟨hwf, W, hW⟩
    obtain ⟨W', hW', hlen⟩ := exists_short (W := W) hW
    exact ⟨certOf i W', check_complete hwf hW', by simpa using length_certOf_le hW' hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
