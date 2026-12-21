/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionDefs
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to minimum weight AND/OR graph solution

`satDec_polyManyOneRed_minimumWeightAndOrGraphSolution` factors through Vertex Cover.
The root forces an OR vertex for each edge. Each selected endpoint pays for a single
arc to a common sink, even if several edge vertices choose that endpoint. An additional
OR vertex has arcs to all endpoints and to the sink, giving every nonroot vertex an incoming arc.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)

private def rootArcs (n m : ℕ) : List (ℕ × ℕ) :=
  (0, 1) :: (List.range m).map fun j => (0, n + 3 + j)

private def endpointArcs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => [(1, v + 3), (v + 3, 2)]

private def choiceArcs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap fun (e, j) => [(n + 3 + j, e.1 + 3), (n + 3 + j, e.2 + 3)]

private def arcs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  rootArcs n es.length ++ (1, 2) :: (endpointArcs n ++ choiceArcs n es)

private def budget (k m : ℕ) := 2 * (m + 1) + k

private def graph (n k : ℕ) (es : List (ℕ × ℕ)) : MinimumWeightAndOrGraphSolutionInstance :=
  (n + 3 + es.length, 0, (arcs n es).map fun e => (e.1, e.2, 1),
    true :: List.replicate (n + 2 + es.length) false, budget k es.length)

private lemma mem_rootArcs {n m x y : ℕ} :
    (x, y) ∈ rootArcs n m ↔ x = 0 ∧ (y = 1 ∨ n + 3 ≤ y ∧ y < n + 3 + m) := by
  simp only [rootArcs, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩) <;> omega
  · rintro ⟨rfl, rfl | ⟨hl, hu⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨y - (n + 3), by omega, rfl, by omega⟩

private lemma mem_endpointArcs {n x y : ℕ} :
    (x, y) ∈ endpointArcs n ↔
      (x = 1 ∧ 3 ≤ y ∧ y < n + 3) ∨ (3 ≤ x ∧ x < n + 3 ∧ y = 2) := by
  simp only [endpointArcs, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega
  · rintro (⟨rfl, hy, hyn⟩ | ⟨hx, hxn, rfl⟩)
    · exact ⟨y - 3, by omega, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨x - 3, by omega, Or.inr ⟨by omega, rfl⟩⟩

private lemma mem_choiceArcs {n x y : ℕ} {es : List (ℕ × ℕ)} :
    (x, y) ∈ choiceArcs n es ↔
      ∃ j : Fin es.length, x = n + 3 + j.val ∧ (y = es[j].1 + 3 ∨ y = es[j].2 + 3) := by
  simp only [choiceArcs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨e, j⟩, hj, he⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hj
    obtain ⟨hj', heq⟩ := hj
    change j < es.length at hj'
    change es[j] = e at heq
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    exact ⟨⟨j, hj'⟩, by tauto, by tauto⟩
  · rintro ⟨j, rfl, rfl | rfl⟩
    · exact ⟨(es[j], j.val),
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt), by simp⟩
    · exact ⟨(es[j], j.val),
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt), by simp⟩

private lemma mem_arcs {n x y : ℕ} {es : List (ℕ × ℕ)} :
    (x, y) ∈ arcs n es ↔ (x, y) ∈ rootArcs n es.length ∨
      (x = 1 ∧ y = 2) ∨ (x, y) ∈ endpointArcs n ∨ (x, y) ∈ choiceArcs n es := by
  simp [arcs]

private lemma arc_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ} (h : (x, y) ∈ arcs n es) :
    x < n + 3 + es.length ∧ y < n + 3 + es.length := by
  simp only [arcs, List.mem_append, List.mem_cons, Prod.mk.injEq, mem_rootArcs,
    mem_endpointArcs, mem_choiceArcs] at h
  rcases h with hr | hp | hv | ⟨j, hsrc, ht⟩
  · omega
  · omega
  · omega
  · have hj := he es[j] (List.getElem_mem j.isLt)
    have := j.isLt
    omega

private lemma arcs_nodup {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (arcs n es).Nodup := by
  have hr : (rootArcs n es.length).Nodup := by
    rw [rootArcs, List.nodup_cons]
    refine ⟨?_, List.nodup_range.map ?_⟩
    · simp
      omega
    · intro a b h
      have hh := congrArg Prod.snd h
      change n + 3 + a = n + 3 + b at hh
      omega
  have hv : (endpointArcs n).Nodup := by
    rw [endpointArcs, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp
    · apply List.nodup_range.imp
      intro i j hne a hi hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl <;>
        rcases hj with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  have hc : (choiceArcs n es).Nodup := by
    rw [choiceArcs, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, j⟩ hj
      have hm : e ∈ es := by
        have hh := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)
        obtain ⟨hi, hget⟩ := hh
        change j < es.length at hi
        change es[j] = e at hget
        exact hget ▸ List.getElem_mem hi
      have := (he e hm).1
      simp
      omega
    · have hidx : (es.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd, ← List.range_eq_range']
        exact List.nodup_range
      rw [List.Nodup, List.pairwise_map] at hidx
      apply hidx.imp
      rintro ⟨a, i⟩ ⟨b, j⟩ hij e hi hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl <;>
        rcases hj with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  rw [arcs, List.nodup_append, List.nodup_cons, List.nodup_append]
  refine ⟨hr, ⟨?_, hv, hc, ?_⟩, ?_⟩
  · simp [mem_endpointArcs, mem_choiceArcs]
  · rintro ⟨x, y⟩ h₁ e h₂ rfl
    rw [mem_endpointArcs] at h₁
    obtain ⟨j, hj, _⟩ := mem_choiceArcs.mp h₂
    omega
  · rintro ⟨x, y⟩ h₁ e h₂ rfl
    simp only [mem_rootArcs] at h₁
    simp only [List.mem_cons, List.mem_append, Prod.mk.injEq, mem_endpointArcs,
      mem_choiceArcs] at h₂
    rcases h₂ with h | h | ⟨j, hj, _⟩ <;> omega

private lemma arc_head_ne_zero {n x y : ℕ} {es : List (ℕ × ℕ)} (h : (x, y) ∈ arcs n es) :
    y ≠ 0 := by
  simp only [mem_arcs, mem_rootArcs, mem_endpointArcs, mem_choiceArcs] at h
  rcases h with hr | hp | hv | ⟨j, hsrc, ht⟩ <;> omega

private lemma graph_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (graph n k es) := by
  refine ⟨by simp [graph], ?_, ?_, ?_, ?_, by simp [graph]; omega, by simp [graph, budget]⟩
  · rintro a ha
    obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp ha
    exact ⟨(arc_bounds he h).1, (arc_bounds he h).2, Nat.one_pos⟩
  · simpa [graph, List.map_map, Function.comp_def] using arcs_nodup he
  · let height (v : ℕ) := if v < 2 then v else if v = 2 then 4 else if v < n + 3 then 3 else 2
    refine ⟨height, ?_⟩
    rintro a ha
    obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp ha
    simp only [arcs, List.mem_append, List.mem_cons, Prod.mk.injEq, mem_rootArcs,
      mem_endpointArcs, mem_choiceArcs] at h
    rcases h with hr | hp | hv | ⟨j, hsrc, ht⟩
    · change height x < height y
      unfold height
      split_ifs <;> omega
    · change height x < height y
      unfold height
      split_ifs <;> omega
    · change height x < height y
      unfold height
      split_ifs <;> omega
    · have hj := he es[j] (List.getElem_mem j.isLt)
      change height x < height y
      unfold height
      split_ifs <;> omega
  · change ∀ v < n + 3 + es.length,
      (∀ a ∈ (arcs n es).map (fun e => (e.1, e.2, (1 : ℕ))), a.2.1 ≠ v) ↔ v = 0
    intro v hv
    have hin : ∀ v, 0 < v → v < n + 3 + es.length → ∃ x, (x, v) ∈ arcs n es := by
      intro v hp hv
      by_cases h : v = 2
      · exact ⟨1, by simp [arcs, h]⟩
      by_cases h' : 3 ≤ v ∧ v < n + 3
      · exact ⟨1, by simp [arcs, mem_endpointArcs, h']⟩
      exact ⟨0, List.mem_append_left _ (mem_rootArcs.mpr ⟨rfl, by omega⟩)⟩
    constructor
    · intro h
      by_contra hn
      obtain ⟨x, hx⟩ := hin v (Nat.pos_of_ne_zero hn) hv
      exact h (x, v, 1) (List.mem_map.mpr ⟨(x, v), hx, rfl⟩) rfl
    · rintro rfl a ha
      obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp ha
      exact arc_head_ne_zero h

private def ArcSolution (n k : ℕ) (es : List (ℕ × ℕ)) (A : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ A, e ∈ arcs n es) ∧
  (∀ e ∈ rootArcs n es.length, e ∈ A) ∧
  (∀ e ∈ A, (∃ w, (e.2, w) ∈ arcs n es) → ∃ w, (e.2, w) ∈ A) ∧
  A.card ≤ budget k es.length

private lemma feasible_iff {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    MinimumWeightAndOrGraphSolutionFeasible (graph n k es) ↔
      ∃ A, ArcSolution n k es A := by
  let L := arcs n es
  let W := L.map fun e => (e.1, e.2, (1 : ℕ))
  have label (v : ℕ) :
      (graph n k es).2.2.2.1.getD v false = (v == 0) := by
    cases v with
    | zero => rfl
    | succ v =>
      simp only [graph, List.getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
  have wt (j : ℕ) (hj : j < W.length) : (W.getD j (0, 0, 0)).2.2 = 1 := by
    rw [List.getD_eq_getElem _ _ hj]
    simp [W]
  have get (j : ℕ) (hj : j < W.length) :
      (W[j].1, W[j].2.1) = L[j]'(by simpa [W] using hj) := by
    simp [W]
  have getD (j : ℕ) (hj : j < W.length) :
      L.getD j (0, 0) = (W[j].1, W[j].2.1) := by
    rw [get j hj, List.getD_eq_getElem]
  have locate {e : ℕ × ℕ} (hm : e ∈ L) : ∃ j : ℕ, ∃ hj : j < W.length,
      (W[j].1, W[j].2.1) = e := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨j, by simpa [W] using hj, get _ _⟩
  constructor
  · rintro ⟨V, I, hroot, hV, hI, hand, hor, hsum⟩
    have hlt (j : ℕ) (hj : j ∈ I) : j < W.length := (hI j hj).choose
    have hweight : ∑ j ∈ I, (W.getD j (0, 0, 0)).2.2 = I.card := by
      exact (Finset.sum_congr rfl fun j hj => wt j (hlt j hj)).trans (by simp)
    change ∑ j ∈ I, (W.getD j (0, 0, 0)).2.2 ≤ budget k es.length at hsum
    rw [hweight] at hsum
    let A := I.image fun j => L.getD j (0, 0)
    refine ⟨A, ?_, ?_, ?_, Finset.card_image_le.trans hsum⟩
    · intro e h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      rw [List.getD_eq_getElem _ _ (by simpa [W] using hlt j hj)]
      exact List.getElem_mem _
    · rintro ⟨x, y⟩ h
      have hx := (mem_rootArcs.mp h).1
      subst x
      obtain ⟨j, hj, heq⟩ := locate (List.mem_append_left _ h)
      have hjI := hand 0 hroot rfl j hj (congrArg Prod.fst heq)
      exact Finset.mem_image.mpr ⟨j, hjI, (getD j hj).trans heq⟩
    · intro e hm hex
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      rw [getD j (hlt j hj)] at hex ⊢
      let v := (W[j]'(hlt j hj)).2.1
      have hv : v ∈ V := (hI j hj).choose_spec.2
      have hne : v ≠ 0 := by
        have hm : (W[j]'(hlt j hj) |>.1, v) ∈ arcs n es := by
          have hh := get j (hlt j hj)
          change ((W[j]'(hlt j hj)).1, v) = L[j]'(by simpa [W] using hlt j hj) at hh
          rw [hh]
          exact List.getElem_mem _
        exact arc_head_ne_zero hm
      obtain ⟨w, hw⟩ := hex
      have hout : ∃ a ∈ W, a.1 = v :=
        ⟨(v, w, 1), List.mem_map.mpr ⟨(v, w), hw, rfl⟩, rfl⟩
      have hlabel : (graph n k es).2.2.2.1.getD v false = false := by
        rw [label]
        simp [hne]
      obtain ⟨i, hi, hil, hsrc⟩ := hor v hv hlabel hout
      change i < W.length at hil
      change (W[i]'hil).1 = v at hsrc
      change ∃ w, (v, w) ∈ A
      exact ⟨W[i].2.1, Finset.mem_image.mpr ⟨i, hi, by rw [getD i hil, hsrc]⟩⟩
  · rintro ⟨A, sub, root, close, cost⟩
    let ix (e : ℕ × ℕ) := L.idxOf e
    let I := A.image ix
    let V := insert 0 (A.image Prod.fst ∪ A.image Prod.snd)
    have ix_lt (e : ℕ × ℕ) (h : e ∈ A) : ix e < W.length := by
      simpa [W] using List.idxOf_lt_length_of_mem (sub e h)
    have ix_get (e : ℕ × ℕ) (h : e ∈ A) :
        (W[ix e]'(ix_lt e h)).1 = e.1 ∧ (W[ix e]'(ix_lt e h)).2.1 = e.2 := by
      have hh := get (ix e) (ix_lt e h)
      rw [List.getElem_idxOf] at hh
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    have selected (j : ℕ) (hj : j < W.length)
        (h : (W[j].1, W[j].2.1) ∈ A) : j ∈ I := by
      refine Finset.mem_image.mpr ⟨_, h, ?_⟩
      rw [get j hj]
      exact (arcs_nodup he).idxOf_getElem j _
    refine ⟨V, I, by change 0 ∈ V; simp [V], ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [V, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hv
      rcases hv with rfl | ⟨⟨x, y⟩, h, rfl⟩ | ⟨⟨x, y⟩, h, rfl⟩
      · simp [graph]
      · exact (arc_bounds he (sub _ h)).1
      · exact (arc_bounds he (sub _ h)).2
    · intro j hj
      obtain ⟨e, h, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hx, hy⟩ := ix_get e h
      refine ⟨ix_lt e h, ?_, ?_⟩
      · change (W[ix e]'(ix_lt e h)).1 ∈ V
        rw [hx]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h))
      · change (W[ix e]'(ix_lt e h)).2.1 ∈ V
        rw [hy]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h))
    · intro v _ hv j hj hsrc
      rw [label] at hv
      have hz : v = 0 := beq_iff_eq.mp hv
      change j < W.length at hj
      have hsrc' : (W[j]'hj).1 = 0 := hsrc.trans hz
      have hm : (W[j].1, W[j].2.1) ∈ arcs n es := by rw [get j hj]; exact List.getElem_mem _
      apply selected j hj
      apply root
      rw [hsrc', mem_arcs, mem_endpointArcs, mem_choiceArcs] at hm
      rw [hsrc']
      rcases hm with h | h | h | ⟨i, hi, _⟩
      · exact h
      all_goals omega
    · intro v hv hl hex
      rw [label] at hl
      have hn : v ≠ 0 := fun h => by subst v; cases hl
      have make (e : ℕ × ℕ) (h : e ∈ A) (hh : e.1 = v) :
          ∃ j ∈ I, ∃ hj : j < W.length, W[j].1 = v :=
        ⟨ix e, Finset.mem_image_of_mem _ h, ix_lt e h, (ix_get e h).1.trans hh⟩
      simp only [V, Finset.mem_insert, hn, false_or, Finset.mem_union, Finset.mem_image] at hv
      rcases hv with ⟨e, h, rfl⟩ | ⟨e, h, rfl⟩
      · exact make e h rfl
      · obtain ⟨a, ha, hsrc⟩ := hex
        obtain ⟨⟨x, y⟩, hp, rfl⟩ := List.mem_map.mp ha
        change x = e.2 at hsrc
        subst x
        obtain ⟨w, hw⟩ := close e h ⟨y, hp⟩
        exact make _ hw rfl
    · calc
        ∑ j ∈ I, (W.getD j (0, 0, 0)).2.2 = I.card := by
          rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, smul_eq_mul, mul_one]
          intro j hj
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
          exact wt _ (ix_lt p hp)
        _ ≤ A.card := Finset.card_image_le
        _ ≤ budget k es.length := cost

private lemma pay_arc {n v : ℕ} {es : List (ℕ × ℕ)} (hv : v < n) :
    (v + 3, 2) ∈ arcs n es :=
  mem_arcs.mpr (Or.inr (Or.inr (Or.inl (mem_endpointArcs.mpr (Or.inr (by omega))))))

private lemma gate_arc {n : ℕ} {es : List (ℕ × ℕ)} (i : Fin es.length) :
    (0, n + 3 + i.val) ∈ rootArcs n es.length := by
  have := i.isLt
  exact mem_rootArcs.mpr ⟨rfl, by omega⟩

private lemma arcSolution_iff {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (∃ A, ArcSolution n k es A) ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ v ∈ S, v < n) ∧
        ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  classical
  let R := (rootArcs n es.length).toFinset
  let pay (v : ℕ) : ℕ × ℕ := (v + 3, 2)
  have pay_inj : Function.Injective pay := by
    intro a b h
    have := congrArg Prod.fst h
    dsimp [pay] at this
    omega
  have rcard : R.card = es.length + 1 := by
    have h : (rootArcs n es.length).Nodup :=
      (arcs_nodup he).of_append_left
    change (rootArcs n es.length).toFinset.card = _
    rw [List.toFinset_card_of_nodup h]
    simp [rootArcs]
  have choice (j : Fin es.length) (w : ℕ)
      (hw : w = es[j].1 + 3 ∨ w = es[j].2 + 3) :
      (n + 3 + j.val, w) ∈ arcs n es :=
    mem_arcs.mpr (Or.inr (Or.inr (Or.inr (mem_choiceArcs.mpr ⟨j, rfl, hw⟩))))
  have pay_only {x y : ℕ} (hx : 3 ≤ x) (hn : x < n + 3) (h : (x, y) ∈ arcs n es) :
      y = 2 := by
    rcases mem_arcs.mp h with h | h | h | h
    · have := (mem_rootArcs.mp h).1
      omega
    · omega
    · rcases mem_endpointArcs.mp h with h | h <;> omega
    · obtain ⟨j, hj, _⟩ := mem_choiceArcs.mp h
      omega
  constructor
  · rintro ⟨A, hsub, hroot, hclose, hcost⟩
    let S := (Finset.range n).filter fun v => pay v ∈ A
    have hR : R ⊆ A := fun e h => hroot e (List.mem_toFinset.mp h)
    have aux : (0, 1) ∈ A := hroot _ (by simp [rootArcs])
    obtain ⟨w, hw⟩ := hclose (0, 1) aux ⟨2, by simp [arcs]⟩
    have choices (j : Fin es.length) :
        ∃ y, (n + 3 + j.val, y) ∈ A ∧ (y = es[j].1 + 3 ∨ y = es[j].2 + 3) := by
      obtain ⟨y, hy⟩ := hclose _ (hroot _ (gate_arc j)) ⟨_, choice j _ (Or.inl rfl)⟩
      refine ⟨y, hy, ?_⟩
      rcases mem_arcs.mp (hsub _ hy) with h | h | h | h
      · have := (mem_rootArcs.mp h).1
        omega
      · omega
      · rcases mem_endpointArcs.mp h with h | h <;> omega
      · obtain ⟨i, hi, hh⟩ := mem_choiceArcs.mp h
        have hij : i = j := Fin.ext (by omega)
        subst i
        exact hh
    choose dest hdest hends using choices
    let f (j : Fin es.length) : ℕ × ℕ := (n + 3 + j.val, dest j)
    let C := insert (1, w) (Finset.univ.image f)
    let P := S.image pay
    have hc_mem {e : ℕ × ℕ} (h : e ∈ C) : e.1 = 1 ∨ n + 3 ≤ e.1 := by
      rw [Finset.mem_insert, Finset.mem_image] at h
      rcases h with rfl | ⟨j, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (by simp [f])
    have pc : P.card = S.card := Finset.card_image_of_injective _ pay_inj
    have cc : C.card = es.length + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
      · simp
      · intro a b h
        apply Fin.ext
        have := congrArg Prod.fst h
        dsimp [f] at this
        omega
      · intro h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        have := congrArg Prod.fst hj
        dsimp [f] at this
        omega
    have hd₁ : Disjoint R C := Finset.disjoint_left.mpr fun e hR hC => by
      obtain ⟨x, y⟩ := e
      have hx := (mem_rootArcs.mp (List.mem_toFinset.mp hR)).1
      have := hc_mem hC
      omega
    have hd₂ : Disjoint (R ∪ C) P := Finset.disjoint_left.mpr fun e hRC hP => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
      have hv := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      rcases Finset.mem_union.mp hRC with hR | hC
      · have := (mem_rootArcs.mp (List.mem_toFinset.mp hR)).1
        omega
      · have := hc_mem hC
        change v + 3 = 1 ∨ n + 3 ≤ v + 3 at this
        omega
    have hall : (R ∪ C) ∪ P ⊆ A := by
      intro e hh
      rcases Finset.mem_union.mp hh with hRC | hP
      · rcases Finset.mem_union.mp hRC with hR' | hC
        · exact hR hR'
        · rw [Finset.mem_insert, Finset.mem_image] at hC
          rcases hC with rfl | ⟨j, _, rfl⟩
          · exact hw
          · exact hdest j
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
        exact (Finset.mem_filter.mp hv).2
    have hc := (Finset.card_le_card hall).trans hcost
    rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
      rcard, cc, pc, budget] at hc
    refine ⟨S, by omega, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1, ?_⟩
    intro e hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    let i : Fin es.length := ⟨j, hj⟩
    have bounds := he _ hm
    have paid (v : ℕ) (hv : v < n) (h : dest i = v + 3) : v ∈ S := by
      have hdest' := hdest i
      rw [h] at hdest'
      obtain ⟨y, hy⟩ := hclose _ hdest' ⟨2, pay_arc hv⟩
      have hy' := pay_only (x := v + 3) (by omega) (by omega) (hsub _ hy)
      simpa [S, hv, pay, hy'] using hy
    rcases hends i with h | h
    · exact Or.inl (paid _ (bounds.1.trans bounds.2) h)
    · exact Or.inr (paid _ bounds.2 h)
  · rintro ⟨S, hk, hn, hcover⟩
    have endpoints (j : Fin es.length) :
        ∃ v ∈ S, v = es[j].1 ∨ v = es[j].2 := by
      rcases hcover es[j] (List.getElem_mem j.isLt) with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    choose v hv hv' using endpoints
    let f (j : Fin es.length) : ℕ × ℕ := (n + 3 + j.val, v j + 3)
    let C := insert (1, 2) (Finset.univ.image f)
    let P := S.image pay
    have claim (j : Fin es.length) : f j ∈ arcs n es := by
      apply choice
      rcases hv' j with h | h
      · exact Or.inl (congrArg (· + 3) h)
      · exact Or.inr (congrArg (· + 3) h)
    have sink (w : ℕ) : (2, w) ∉ arcs n es := by
      simp only [mem_arcs, mem_rootArcs, mem_endpointArcs, mem_choiceArcs]
      rintro (h | h | h | ⟨j, hj, _⟩) <;> omega
    have hc : C.card ≤ es.length + 1 := by
      have h := Finset.card_insert_le (a := (1, 2)) (s := Finset.univ.image f)
      have hi : (Finset.univ.image f).card ≤ es.length :=
        Finset.card_image_le.trans (by simp)
      dsimp [C]
      omega
    refine ⟨(R ∪ C) ∪ P, ?_, ?_, ?_, ?_⟩
    · intro e h
      rcases Finset.mem_union.mp h with hRC | hP
      · rcases Finset.mem_union.mp hRC with hr | hc
        · exact List.mem_append_left _ (List.mem_toFinset.mp hr)
        · rw [Finset.mem_insert, Finset.mem_image] at hc
          rcases hc with rfl | ⟨j, _, rfl⟩
          · simp [arcs]
          · exact claim j
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hP
        exact pay_arc (hn _ hu)
    · intro e h
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    · intro e h hex
      rcases Finset.mem_union.mp h with hRC | hP
      · rcases Finset.mem_union.mp hRC with hr | hc
        · obtain ⟨x, y⟩ := e
          obtain ⟨_, hy | ⟨hl, hu⟩⟩ := mem_rootArcs.mp (List.mem_toFinset.mp hr)
          · subst y
            exact ⟨2, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_self _ _))⟩
          · let j : Fin es.length := ⟨y - (n + 3), by omega⟩
            have hy : n + 3 + j.val = y := by dsimp [j]; omega
            rw [← hy]
            exact ⟨v j + 3, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))⟩
        · rw [Finset.mem_insert, Finset.mem_image] at hc
          rcases hc with rfl | ⟨j, _, rfl⟩
          · obtain ⟨w, hw⟩ := hex
            exact (sink w hw).elim
          · exact ⟨2, Finset.mem_union_right _ (Finset.mem_image_of_mem pay (hv j))⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨w, hw⟩ := hex
        exact (sink w hw).elim
    · have h := Finset.card_union_le (R ∪ C) P
      have h' := Finset.card_union_le R C
      rw [rcard] at h'
      have hp : P.card ≤ S.card := Finset.card_image_le
      unfold budget
      omega

private lemma edges_spec {n : ℕ} {bits : List Bool} (hl : bits.length = (pairs n).length) :
    ∀ u v, (u, v) ∈ edgesOfBits n bits ↔ u < v ∧ v < n ∧ adjBits n bits u v = true := by
  intro u v
  have keys : ((pairs n).zip bits).map Prod.fst = pairs n :=
    List.map_fst_zip (by omega)
  have lookup (b : Bool) (h : ((u, v), b) ∈ (pairs n).zip bits) :
      u < v ∧ v < n ∧ adjBits n bits u v = b := by
    have hp := mem_pairs.mp (List.of_mem_zip h).1
    refine ⟨hp.1, hp.2, ?_⟩
    rw [adjBits, min_eq_left hp.1.le, max_eq_right hp.1.le,
      KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) h]
    rfl
  have filter : (u, v) ∈ edgesOfBits n bits ↔ ((u, v), true) ∈ (pairs n).zip bits := by
    simp only [edgesOfBits, Cslib.Complexity.DensestKSubgraph.Internal.markedEdges,
      List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, b⟩, hm, he⟩
      cases b <;> simp_all
    · exact fun h => ⟨_, h, rfl⟩
  rw [filter]
  refine ⟨lookup true, ?_⟩
  rintro ⟨huv, hv, ha⟩
  have hm : (u, v) ∈ ((pairs n).zip bits).map Prod.fst := by
    rw [keys]
    exact mem_pairs.mpr ⟨huv, hv⟩
  obtain ⟨⟨p, b⟩, hp, rfl : p = (u, v)⟩ := List.mem_map.mp hm
  rwa [← (lookup b hp).2.2, ha] at hp

private lemma cover_iff {n k : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ S : Finset ℕ, S.card ≤ k ∧ (∀ v ∈ S, v < n) ∧
      ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S) ↔
      ∃ T : Finset (Fin n), T.card = k ∧ (toGraph n bits).IsVertexCover (T : Set (Fin n)) := by
  constructor
  · rintro ⟨S, hS, hb, hc⟩
    let T : Finset (Fin n) := S.preimage Fin.val Fin.val_injective.injOn
    have hT : T.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hS
    obtain ⟨U, hTU, -, hU⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ T) hT (by simpa using hk)
    refine ⟨U, hU, ?_⟩
    intro u v hadj
    have orient {a b : Fin n} (h : a.val < b.val) (ha : adjBits n bits a b = true) :
        a ∈ U ∨ b ∈ U := by
      have hmem := (edges_spec hl a b).mpr ⟨h, b.isLt, ha⟩
      exact (hc _ hmem).imp
        (fun hm => hTU (Finset.mem_preimage.mpr hm))
        (fun hm => hTU (Finset.mem_preimage.mpr hm))
    rcases lt_or_gt_of_ne (fun h => hadj.1 (Fin.ext h)) with h | h
    · exact orient h hadj.2
    · exact (orient h hadj.symm.2).symm
  · rintro ⟨T, hT, h⟩
    let S := T.map Fin.valEmbedding
    refine ⟨S, by simp [S, hT], ?_, ?_⟩
    · intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact v.isLt
    · rintro ⟨u, v⟩ hm
      obtain ⟨huv, hv, ha⟩ := (edges_spec hl u v).mp hm
      let a : Fin n := ⟨u, huv.trans hv⟩
      let b : Fin n := ⟨v, hv⟩
      have hab : (toGraph n bits).Adj a b := ⟨fun he => huv.ne (congrArg Fin.val he), ha⟩
      exact (h hab).imp
        (fun ha => Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        (fun hb => Finset.mem_map.mpr ⟨b, hb, rfl⟩)

/-! ### Writing the reduction in polynomial time -/

open Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polySize polyDecode polyEncode polyLengthLe)

private theorem polyId : IsPolyTime (id : List Bool → List Bool) := polyDecode polyEncode

private lemma decode_binary (n : ℕ) : decodeNat (encodeNat n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

private lemma polyCount : IsPolyTime (fun x : List Bool => encodeNat x.length) := by
  open Cslib.Complexity.PolynomialEncoding.UnaryNat in
  have h : IsPolyTime (fun x : List Bool => delimit (encodeNat x.length)) := by
    apply Host.isPolyTime_reduction (c := component true) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro x
    let inputStacks := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
      (x.map fun _ => EmitSS.U)
    obtain ⟨S, hrun, hout, _⟩ := run_framed x.length [] false inputStacks
      (by simp [inputStacks, MetaMathlibExt.TM2Program.cnt]) (by simp [inputStacks])
      (by simp [inputStacks]) (by simp [inputStacks])
    exact ⟨false, S, by simpa [inputStacks, component] using hrun, by simpa using hout⟩
  convert h.comp polyFirstFrame using 2 with x
  simpa only [Function.comp_apply, List.append_nil] using
    (firstFrame_delimit (encodeNat x.length) []).symm

-- Clip a row of ones followed by zeros to the reserve length. The remaining zeros
-- represent the unused portion of the reserve.
private def spend (data reserve : List Bool) : List Bool :=
  List.replicate (reserve.length - data.length) false

private lemma polySpend {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => spend (a x) (b x)) := by
  let mark := scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ()
  let zeros := scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ()
  let keep := scan (fun (_ : Unit) (b : Bool) => ((), if b then [] else [false]))
    (fun _ => []) ()
  have hmark (w : List Bool) : mark w = List.replicate w.length true := by
    induction w <;> simp [mark, scan, List.replicate_succ, *]
  have hzeros (w : List Bool) : zeros w = List.replicate w.length false := by
    induction w <;> simp [zeros, scan, List.replicate_succ, *]
  have hkeep (w : List Bool) : keep w = w.filter (!·) := by
    induction w with
    | nil => rfl
    | cons v w ih => cases v <;> simp [keep, scan, ih]
  have hclip (i j k : ℕ) (hj : j ≤ k) :
      (List.zipWith xor (List.replicate i true ++ List.replicate k false)
        (List.replicate j false)).filter (!·) = List.replicate (j - i) false := by
    induction j generalizing i k with
    | zero => simp
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          simpa [List.replicate_succ] using
            congrArg (false :: ·) (ih 0 k (by omega))
        | succ i =>
          simpa [List.replicate_succ] using ih i (k + 1) (by omega)
  have hm : IsPolyTime mark := polyScan _ _ _
  have hz : IsPolyTime zeros := polyScan _ _ _
  have hk : IsPolyTime keep := polyScan _ _ _
  have hzip := Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor_replicate 0
  have hp := ((polyPair (polyAppend (ha.comp hm) (hb.comp hz)) (hb.comp hz)).comp hzip).comp hk
  convert hp using 2 with x
  simpa only [Function.comp_apply, List.replicate_zero, List.nil_append, hmark, hzeros,
    hkeep, spend] using (hclip (a x).length (b x).length (b x).length le_rfl).symm

private def emitState (ctx todo idx reserve out : List Bool) : List Bool :=
  delimit ctx ++ (delimit todo ++ (delimit idx ++ (delimit reserve ++ out)))

private def emitStep (chunk : List Bool → List Bool) (s : List Bool) : List Bool :=
  let ctx := firstFrame s
  let t := afterFrame s
  let todo := firstFrame t
  let u := afterFrame t
  let idx := firstFrame u
  let v := afterFrame u
  let reserve := firstFrame v
  let data := chunk (delimit ctx ++ idx)
  if todo.isEmpty then s else if reserve.length < data.length then s else
    emitState ctx todo.tail (false :: idx) (spend data reserve) (afterFrame v ++ data)

private lemma polyEmitStep {chunk : List Bool → List Bool} (h : IsPolyTime chunk) :
    IsPolyTime (emitStep chunk) := by
  have ht := polyAfterFrame
  have hu := ht.comp ht
  have hv := hu.comp ht
  have hc := polyFirstFrame
  have hn := ht.comp hc
  have hi := hu.comp hc
  have hr := hv.comp hc
  have hd := (polyPack hc hi).comp h
  have hle := (polyPair hr hd).comp polyLengthLe
  have hlt : IsPolyTime (fun s : List Bool => decide
      ((firstFrame (afterFrame (afterFrame (afterFrame s)))).length <
        (chunk (delimit (firstFrame s) ++ firstFrame (afterFrame (afterFrame s)))).length)) := by
    convert polyNotB hle using 2 with s
    simp only [Function.comp_apply, ← decide_not, Nat.not_le]
  convert polyIte (hn.comp polyIsEmpty) polyId
    (polyIte hlt polyId (polyPack hc (polyPack (hn.comp polyTail)
      (polyPack (polyAppend (polyConst [false]) hi)
        (polyPack (polySpend hd hr) (polyAppend (hv.comp ht) hd)))))) using 2 with s
  simp [emitStep, emitState, Function.comp_def]

private lemma emitStep_length (chunk : List Bool → List Bool) (s : List Bool) :
    (bitEncode (emitStep chunk s)).length ≤ (bitEncode s).length + 18 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_frames (afterFrame (afterFrame (afterFrame s)))
  simp only [emitStep, length_bitEncode_bits]
  split
  · omega
  · split
    · omega
    · simp only [emitState, List.length_append, length_delimit, List.length_cons,
        spend, List.length_replicate, List.length_tail]
      omega

private def emitted (s : List Bool) := afterFrame (afterFrame (afterFrame (afterFrame s)))

private lemma emit_run (chunk : List Bool → List Bool) (c todo reserve out : List Bool) (i t : ℕ)
    (ht : todo.length ≤ t) (B : ℕ)
    (hw : ∀ j ∈ List.range' i todo.length,
      (chunk (delimit c ++ List.replicate j false)).length ≤ B)
    (hr : todo.length * B ≤ reserve.length) :
    emitted ((emitStep chunk)^[t] (emitState c todo (List.replicate i false) reserve out)) =
      out ++ (List.range' i todo.length).flatMap
        (fun j => chunk (delimit c ++ List.replicate j false)) := by
  induction todo generalizing i t reserve out with
  | nil =>
    have h : emitStep chunk (emitState c [] (List.replicate i false) reserve out) =
        emitState c [] (List.replicate i false) reserve out := by simp [emitStep, emitState]
    rw [Function.iterate_fixed h]
    simp [emitted, emitState]
  | cons b todo ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let d := chunk (delimit c ++ List.replicate i false)
      have hd : d.length ≤ B := hw i (by simp [List.range'_succ])
      have hs : d.length ≤ reserve.length := by
        simp only [List.length_cons, Nat.add_mul, one_mul] at hr
        omega
      have hstep : emitStep chunk (emitState c (b :: todo) (List.replicate i false) reserve out) =
          emitState c todo (List.replicate (i + 1) false) (spend d reserve) (out ++ d) := by
        simp [emitStep, emitState, d, hs, List.replicate_succ]
      rw [Function.iterate_succ_apply, hstep]
      have hw' : ∀ j ∈ List.range' (i + 1) todo.length,
          (chunk (delimit c ++ List.replicate j false)).length ≤ B := by
        intro j hj
        exact hw j (by simp [List.range'_succ, hj])
      have hr' : todo.length * B ≤ (spend d reserve).length := by
        simp only [List.length_cons, Nat.add_mul, one_mul] at hr
        rw [spend, List.length_replicate]
        omega
      rw [ih _ _ _ _ (by simpa using ht) hw' hr']
      simp [List.range'_succ, d, List.append_assoc]

private lemma polyEmit {chunk ctx count : List Bool → List Bool}
    (h : IsPolyTime chunk) (hc : IsPolyTime ctx) (hn : IsPolyTime count) :
    IsPolyTime (fun s => (List.range (count s).length).flatMap
      (fun i => chunk (delimit (ctx s) ++ List.replicate i false))) := by
  obtain ⟨p, hp⟩ := h.length_bound
  let job (s : List Bool) := delimit (ctx s) ++ count s
  let reserve (s : List Bool) := List.replicate ((Polynomial.X * p).eval (job s).length) false
  let init (s : List Bool) := emitState (ctx s) (count s) [] (reserve s) []
  have hr : IsPolyTime reserve := (polyPack hc hn).comp (polySize (Polynomial.X * p))
  have hi : IsPolyTime init := polyPack hc (polyPack hn
    (polyPack (polyConst []) (polyPack hr (polyConst []))))
  have hk := (polyEmitStep h).iterate 18 (emitStep_length chunk)
  have ho : IsPolyTime emitted :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  convert (hi.comp hk).comp ho using 2 with x
  have len : (count x).length ≤ (job x).length := by simp [job]
  have ht : (count x).length ≤ (bitEncode (init x)).length + 1 := by
    simp only [init, emitState, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  have hw (j : ℕ) (hj : j ∈ List.range' 0 (count x).length) :
      (chunk (delimit (ctx x) ++ List.replicate j false)).length ≤ p.eval (job x).length := by
    have hj' : j < (count x).length := by simpa [← List.range_eq_range'] using hj
    apply (hp _).trans
    apply MetaMathlibExt.TM2Composition.eval_mono
    simpa [job] using hj'.le
  have hs : (count x).length * p.eval (job x).length ≤ (reserve x).length := by
    simpa [reserve, Polynomial.eval_mul] using Nat.mul_le_mul_right (p.eval (job x).length) len
  simpa [init, ← List.range_eq_range'] using
    (emit_run chunk (ctx x) (count x) (reserve x) [] 0 _ ht _ hw hs).symm

-- The first two zero bits separate the cover size, the vertex count and the adjacency bits.
-- Only the ones in the vertex-count field produce output.
private def vertexMarkStep (phase : Option Bool) (bit : Bool) : Option Bool × List Bool :=
  (if bit then phase else if phase = some false then some true else none,
    if bit && phase == some true then [true] else [])

private def vertexMarks := scan vertexMarkStep (fun _ => []) (some false)

private lemma vertexMarks_spec (k n : ℕ) (s : List Bool) :
    vertexMarks (encodeKG k n s) = List.replicate n true := by
  have stop : scan vertexMarkStep (fun _ => []) none s = [] := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simp [scan, vertexMarkStep, ih]
  have skip (r : List Bool) :
      scan vertexMarkStep (fun _ => []) (some false) (List.replicate k true ++ false :: r) =
        scan vertexMarkStep (fun _ => []) (some true) r := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, vertexMarkStep] using ih
  rw [vertexMarks, encodeKG, skip]
  induction n with
  | zero => simpa [scan, vertexMarkStep] using stop
  | succ n ih => simp [List.replicate_succ, scan, vertexMarkStep, ih]

private def arcBits (u v : List Bool) : List Bool :=
  delimit (delimit u ++ (delimit v ++ encodeNat 1))

private lemma polyArc {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => arcBits (u x) (v x)) :=
  (polyPack hu (polyPack hv (polyConst (encodeNat 1)))).comp polyDelimit

private def edgeWords (es : List (ℕ × ℕ)) : List Bool := bitEncode es

private def codeArcs (l : List (ℕ × ℕ)) : List Bool :=
  l.flatMap fun e => arcBits (encodeNat e.1) (encodeNat e.2)

private lemma codeArcs_eq (l : List (ℕ × ℕ)) :
    codeArcs l = bitEncode (l.map fun e => (e.1, e.2, (1 : ℕ))) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change arcBits (encodeNat e.1) (encodeNat e.2) ++ codeArcs l =
      delimit (bitEncode ((e.1, e.2, 1) : ℕ × ℕ × ℕ)) ++
        bitEncode (l.map fun e => (e.1, e.2, (1 : ℕ)))
    rw [ih]
    change arcBits (encodeNat e.1) (encodeNat e.2) ++ _ =
      delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++ bitEncode (1 : ℕ))) ++ _
    simp only [BinaryNatEncoding.bitEncode_nat, arcBits]

-- The iteration machine presents each chunk with a framed context and a unary index.
private def indexedChunk (chunk : List Bool → ℕ → List Bool) (input : List Bool) : List Bool :=
  chunk (firstFrame input) (afterFrame input).length

private def rootChunk (order : List Bool) (index : ℕ) : List Bool :=
  arcBits (encodeNat 0) (encodeNat (decodeNat order + 3 + index))

private def endpointChunk (_ : List Bool) (index : ℕ) : List Bool :=
  codeArcs [(1, index + 3), (index + 3, 2)]

private def choiceChunk (ctx : List Bool) (index : ℕ) : List Bool :=
  let edge := frameAt (encodeNat index) (afterFrame ctx)
  let gate := encodeNat (decodeNat (firstFrame ctx) + 3 + index)
  [firstFrame edge, afterFrame edge].flatMap fun endpoint =>
    arcBits gate (encodeNat (decodeNat endpoint + 3))

private lemma polyRootChunk : IsPolyTime (indexedChunk rootChunk) := by
  have plus := polyEncodeAdd (polyEncodeAdd polyFirstFrame (polyConst (encodeNat 3)))
    (polyAfterFrame.comp polyCount)
  convert polyArc (polyConst (encodeNat 0)) plus using 2 with s
  simp [indexedChunk, rootChunk]

private lemma polyEndpointChunk : IsPolyTime (indexedChunk endpointChunk) := by
  have plus := polyEncodeAdd (polyAfterFrame.comp polyCount) (polyConst (encodeNat 3))
  convert polyAppend (polyArc (polyConst (encodeNat 1)) plus)
    (polyArc plus (polyConst (encodeNat 2))) using 2 with s
  simp [indexedChunk, endpointChunk, codeArcs]

private lemma polyChoiceChunk : IsPolyTime (indexedChunk choiceChunk) := by
  have hj := polyAfterFrame.comp polyCount
  have hn := polyFirstFrame.comp polyFirstFrame
  have hsrc := polyEncodeAdd (polyEncodeAdd hn (polyConst (encodeNat 3))) hj
  have hp := polyFrameAt hj (polyFirstFrame.comp polyAfterFrame)
  have ha := polyEncodeAdd (hp.comp polyFirstFrame) (polyConst (encodeNat 3))
  have hb := polyEncodeAdd (hp.comp polyAfterFrame) (polyConst (encodeNat 3))
  convert polyAppend (polyArc hsrc ha) (polyArc hsrc hb) using 2 with s
  simp [indexedChunk, choiceChunk]

private def tabulate (chunk : List Bool → ℕ → List Bool) (ctx counts : List Bool) :=
  (List.range counts.length).flatMap (chunk ctx)

private def labelBits (s : List Bool) :=
  [true, true, false] ++ scan (fun (_ : Unit) _ => ((), [true, false, false])) (fun _ => []) () s

private lemma labelBits_eq (s : List Bool) :
    labelBits s = bitEncode (true :: List.replicate s.length false) := by
  unfold labelBits
  congr 1
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.length_cons, List.replicate_succ, scan]
    rw [ih]
    rfl

private def gadgetArcs (order edges vertices : List Bool) : List Bool :=
  let marks := frameMarks edges
  (codeArcs [(0, 1)] ++ tabulate rootChunk order marks) ++
    ((codeArcs [(1, 2)] ++ tabulate endpointChunk [] vertices) ++
      tabulate choiceChunk (delimit order ++ edges) marks)

private def writeGadget (vertices fields : List Bool) : List Bool :=
  let order := firstFrame fields
  let edges := firstFrame (afterFrame fields)
  let limit := firstFrame (afterFrame (afterFrame fields))
  if fields.isEmpty then [] else if decodeNat order < decodeNat limit then [] else
    let m := (frameMarks edges).length
    let bound := encodeNat (budget (decodeNat limit) m)
    let labels := labelBits (vertices ++ ([false, false] ++ frameMarks edges))
    delimit (encodeNat (decodeNat order + 3 + m)) ++ (delimit [] ++
      (delimit (gadgetArcs order edges vertices) ++ (delimit labels ++ bound)))

private def convert (input : List Bool) : List Bool :=
  writeGadget (vertexMarks input) (cliqueToDensest input)

private lemma polyConvert : IsPolyTime convert := by
  have hd := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hn := hd.comp polyFirstFrame
  have he := (hd.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hv : IsPolyTime vertexMarks := polyScan _ _ _
  have hmarks : IsPolyTime frameMarks := polyScan _ _ _
  have hm := he.comp hmarks
  have hroot := polyEmit polyRootChunk hn hm
  have hend := polyEmit polyEndpointChunk (polyConst []) hv
  have hchoice := polyEmit polyChoiceChunk (polyPack hn he) hm
  have hbody := polyAppend (polyAppend (polyConst (codeArcs [(0, 1)])) hroot)
    (polyAppend (polyAppend (polyConst (codeArcs [(1, 2)])) hend) hchoice)
  have hnum := polyEncodeAdd (polyEncodeAdd hn (polyConst (encodeNat 3))) (hm.comp polyCount)
  have hmul := polyEncodeMul (polyConst (encodeNat 2))
    (polyEncodeAdd (hm.comp polyCount) (polyConst (encodeNat 1)))
  have hbudget := polyEncodeAdd hmul hk
  have hlab : IsPolyTime labelBits := polyAppend (polyConst _) (polyScan _ _ _)
  convert polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst [])
      (polyPack hnum (polyPack (polyConst []) (polyPack hbody
        (polyPack ((polyAppend hv (polyAppend (polyConst [false, false]) hm)).comp hlab)
          hbudget))))) using 2 with s
  simp [convert, writeGadget, gadgetArcs, tabulate, indexedChunk, budget, Function.comp_def]

private lemma frameAt_edge (es : List (ℕ × ℕ)) (j : ℕ) (hj : j < es.length) :
    frameAt (encodeNat j) (edgeWords es) = bitEncode es[j] := by
  change (match undelimitBlocks ((es.map bitEncode).map delimit).flatten with
    | some bs => bs.getD (decodeNat (encodeNat j)) []
    | none => []) = bitEncode es[j]
  rw [undelimitBlocks_flatten_delimit, decode_binary]
  exact (List.getD_eq_getElem _ _ (by simpa using hj)).trans (List.getElem_map ..)

private lemma convert_valid (k n : ℕ) (bits : List Bool) (hl : bits.length = (pairs n).length)
    (hk : k ≤ n) : convert (encodeKG k n bits) = bitEncode (graph n k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  have hd : cliqueToDensest (encodeKG k n bits) =
      delimit (encodeNat n) ++ (delimit (edgeWords es) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    rw [cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
    simp only [hl, ite_true]
    rfl
  have hne (p r : List Bool) : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
  have hm : frameMarks (edgeWords es) = List.replicate es.length true := by
    change frameMarks ((es.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  have hr : tabulate rootChunk (encodeNat n) (List.replicate es.length true) =
      codeArcs ((List.range es.length).map fun j => (0, n + 3 + j)) := by
    simp only [tabulate, List.length_replicate, codeArcs, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    exact congrArg (fun v => arcBits (encodeNat 0) (encodeNat (v + 3 + j))) (decode_binary n)
  have hp : tabulate endpointChunk [] (List.replicate n true) = codeArcs (endpointArcs n) := by
    unfold tabulate codeArcs endpointArcs
    rw [List.length_replicate]
    exact List.flatMap_assoc.symm
  have hc : tabulate choiceChunk (delimit (encodeNat n) ++ edgeWords es)
        (List.replicate es.length true) = codeArcs (choiceArcs n es) := by
    simp only [tabulate, List.length_replicate, codeArcs, choiceArcs, List.flatMap_assoc]
    have zip : es.zipIdx = (List.range es.length).map
        (fun j => (es.getD j (0, 0), j)) := by
      apply List.ext_getElem
      · simp
      · intro j h₁ h₂
        have hj : j < es.length := by simpa using h₁
        simp [hj]
    rw [zip, List.flatMap_map]
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ hj']
    have hpair : bitEncode es[j] =
        delimit (encodeNat es[j].1) ++ encodeNat es[j].2 := rfl
    simp [choiceChunk, frameAt_edge es j hj', hpair, arcBits]
  have hb : codeArcs (arcs n es) =
      codeArcs [(0, 1)] ++ codeArcs ((List.range es.length).map fun j => (0, n + 3 + j)) ++
        (codeArcs [(1, 2)] ++ codeArcs (endpointArcs n) ++ codeArcs (choiceArcs n es)) := by
    simp [codeArcs, arcs, rootArcs, List.flatMap_append, List.append_assoc]
  simp only [convert, writeGadget, gadgetArcs, hd, hne, firstFrame_delimit, afterFrame_delimit,
    vertexMarks_spec, hm, List.length_replicate, decode_binary, Nat.not_lt.mpr hk,
    Bool.false_eq_true, ite_false,
    hr, hp, hc, labelBits_eq, List.length_append, List.length_cons, List.length_nil]
  rw [← hb, codeArcs_eq]
  change _ = bitEncode (graph n k es)
  have hlen : n + (0 + 1 + 1 + es.length) = n + 2 + es.length := by omega
  rw [hlen]
  rfl

private lemma convert_correct (x : List Bool) :
    vertexCoverDec x = minimumWeightAndOrGraphSolutionDec (convert x) := by
  have reject (h : cliqueToDensest x = []) : minimumWeightAndOrGraphSolutionDec (convert x) =
      false := by rw [convert, h]; rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some inst =>
    obtain ⟨k, n, bits⟩ := inst
    by_cases hl : bits.length = (pairs n).length
    · obtain rfl := decodeKG_eq_some_iff.mp hx
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      by_cases hk : k ≤ n
      · rw [convert_valid k n bits hl hk]
        simp only [minimumWeightAndOrGraphSolutionDec, bitDecode_bitEncode, decide_eq_true_eq]
        have he (e : ℕ × ℕ) (h : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
          obtain ⟨u, v⟩ := e
          exact ⟨((edges_spec hl u v).mp h).1, ((edges_spec hl u v).mp h).2.1⟩
        rw [and_iff_right (graph_wellFormed he), feasible_iff he, arcSolution_iff he,
          cover_iff hl hk]
      · have hc : convert (encodeKG k n bits) = [] := by
          have hd : cliqueToDensest (encodeKG k n bits) =
              delimit (encodeNat n) ++ (delimit (edgeWords (edgesOfBits n bits)) ++
                (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
            rw [cliqueToDensest, hx]
            simp only [hl, ite_true]
            rfl
          simp [convert, writeGadget, hd, Nat.lt_of_not_ge hk]
        rw [hc]
        change (∃ s : Finset (Fin n), s.card = k ∧ _) ↔ false = true
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, _⟩
        have h := Finset.card_le_univ s
        simp [hs, hk] at h
    · rw [reject (by simp [cliqueToDensest, hx, hl]), decodeKG_eq_some_iff.mp hx]
      rw [vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to MINIMUM WEIGHT AND/OR GRAPH SOLUTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS16]; Sahni (1974). -/
public theorem satDec_polyManyOneRed_minimumWeightAndOrGraphSolution :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumWeightAndOrGraphSolutionDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨convert, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution
