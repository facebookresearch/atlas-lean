/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumTestSetLinkFailuresDefs

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to minimum test set for locating single link failures

`satDec_polyManyOneRed_minimumTestSetLinkFailures` sends a SAT input through 3-colorability
and vertex cover to a directed acyclic graph. In each edge gadget, the mandatory tests leave
one pair of links indistinguishable. A test from a cover vertex to the shared sink separates
that pair in every incident gadget. Conversely, assigning each extra test to a vertex recovers
a cover within the budget. The reduction generates the graph and its test budget in polynomial
time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetLinkFailures

open FaultDetectionDirectedGraphs Relation

private abbrev Slot := Fin 11
private abbrev Row (es : List (ℕ × ℕ)) := Fin es.length

-- Slots 0 and 1 are the endpoints of the cover edge. Slots 2 through 4 are
-- private sources, 5 is the branch point, 6 and 7 are the branch ends, and
-- 8 and 9 are private sinks. Slot 10 is a sink shared across all gadgets.
private def links : List (Slot × Slot) :=
  [(0, 5), (1, 5), (2, 6), (3, 6), (4, 7), (5, 6), (5, 7),
   (6, 8), (6, 9), (6, 10), (7, 8), (7, 9),
   (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (2, 10),
   (3, 8), (3, 9), (3, 10), (4, 8), (4, 9)]

private def mandatory : List (Slot × Slot) :=
  links.filter fun p => p.1.val < 5 && 8 ≤ p.2.val

private def successors (a : Slot) : List Slot :=
  match a.val with
  | 0 | 1 => [5, 6, 7, 8, 9, 10]
  | 2 | 3 => [6, 8, 9, 10]
  | 4 => [7, 8, 9]
  | 5 => [6, 7, 8, 9, 10]
  | 6 => [8, 9, 10]
  | 7 => [8, 9]
  | _ => []

private def step (a b : Slot) : Prop := b ∈ successors a

private instance instDecidableStep (a b : Slot) : Decidable (step a b) :=
  inferInstanceAs (Decidable (b ∈ successors a))

private def hits (p e : Slot × Slot) : Prop :=
  (p.1 = e.1 ∨ step p.1 e.1) ∧ (e.2 = p.2 ∨ step e.2 p.2)

private instance instDecidableHits (p e : Slot × Slot) : Decidable (hits p e) :=
  inferInstanceAs (Decidable ((_ = _ ∨ step p.1 e.1) ∧ (_ = _ ∨ step e.2 p.2)))

set_option maxRecDepth 4096 in
private theorem step_spec : ∀ a b : Slot, step a b ↔
    (a, b) ∈ links ∨ ∃ c : Slot, (a, c) ∈ links ∧ step c b := by decide

set_option maxRecDepth 4096 in
private theorem step_trans : ∀ a b c : Slot, step a b → step b c → step a c := by decide

set_option maxRecDepth 4096 in
private theorem step_order : ∀ a b : Slot, step a b → a < b ∧ b.val ≥ 5 ∧ a.val < 8 := by
  decide

set_option maxRecDepth 4096 in
private theorem link_inner : ∀ p ∈ links, (2 ≤ p.1.val ∧ p.1.val ≠ 10) ∨
    (2 ≤ p.2.val ∧ p.2.val ≠ 10) := by decide

set_option maxRecDepth 4096 in
private theorem mandatory_spec : ∀ p ∈ mandatory, p ∈ links ∧ p.1.val < 5 ∧ 8 ≤ p.2.val := by
  decide

private theorem mandatory_inner : ∀ p ∈ mandatory, (2 ≤ p.1.val ∧ p.1.val ≠ 10) ∨
    (2 ≤ p.2.val ∧ p.2.val ≠ 10) :=
  fun p hp => link_inner p (mandatory_spec p hp).1

set_option maxRecDepth 4096 in
private theorem mandatory_hits : ∀ e ∈ links, ∃ p ∈ mandatory, hits p e := by decide

set_option maxRecDepth 4096 in
private theorem mandatory_separates : ∀ e ∈ links, ∀ f ∈ links,
    (∀ p ∈ mandatory, hits p e ↔ hits p f) →
    e = f ∨ (e = (5, 6) ∧ f = (5, 7)) ∨ (e = (5, 7) ∧ f = (5, 6)) := by decide

set_option maxRecDepth 4096 in
private theorem mandatory_twins : ∀ p ∈ mandatory, hits p (5, 6) ↔ hits p (5, 7) := by decide

private theorem cover_hits : ∀ a : Slot, a.val < 2 →
    hits (a, 10) (5, 6) ∧ ¬ hits (a, 10) (5, 7) := by decide

private theorem reaches_tail : ∀ a : Slot, a = 5 ∨ step a 5 → a = 5 ∨ a = 0 ∨ a = 1 := by
  decide

private def tag (a : Slot) : ℕ := if a.val < 2 then 0 else if a = 10 then 1 else a.val

private def slotCoord (i : ℕ) (e : ℕ × ℕ) (a : Slot) : ℕ :=
  if a = 0 then e.1 else if a = 1 then e.2 else if a = 10 then 0 else i

private def coord {es : List (ℕ × ℕ)} (i : Row es) (a : Slot) : ℕ := slotCoord i.val es[i.val] a

private def label {es : List (ℕ × ℕ)} (i : Row es) (a : Slot) : ℕ := 16 * coord i a + tag a

private theorem tag_lt (a : Slot) : tag a < 16 := by
  revert a
  decide

private theorem tag_eq {a b : Slot} (h : tag a = tag b) : a = b ∨ (a.val < 2 ∧ b.val < 2) := by
  revert h
  revert a b
  decide

private theorem tag_inner {a b : Slot} (ha : 2 ≤ a.val) (h : tag a = tag b) :
    a = b := (tag_eq h).resolve_right fun hh => (Nat.not_lt_of_ge ha) hh.1

private theorem label_eq {es : List (ℕ × ℕ)} {i j : Row es} {a b : Slot}
    (h : label i a = label j b) : tag a = tag b ∧ coord i a = coord j b := by
  have ha := tag_lt a
  have hb := tag_lt b
  unfold label at h
  omega

private theorem label_inner {es : List (ℕ × ℕ)} {i j : Row es} {a b : Slot}
    (ha : 2 ≤ a.val) (hb : a.val ≠ 10) (h : label i a = label j b) : i = j ∧ a = b := by
  have hne : a ≠ 10 := fun he => hb (congrArg Fin.val he)
  obtain ⟨htag, hc⟩ := label_eq h
  have hab := tag_inner ha htag
  subst b
  have h0 : a ≠ 0 := fun h => by subst a; omega
  have h1 : a ≠ 1 := fun h => by subst a; omega
  exact ⟨Fin.ext (by simpa [coord, slotCoord, h0, h1, hne] using hc), rfl⟩

private theorem label_inj {es : List (ℕ × ℕ)} (i : Row es) (hne : es[i.val].1 ≠ es[i.val].2) :
    Function.Injective (label i) := by
  intro a b h
  obtain ⟨ht, hc⟩ := label_eq h
  rcases tag_eq ht with h | ⟨ha, hb⟩
  · exact h
  have h' (c : Slot) (hc : c.val < 2) : c = 0 ∨ c = 1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | h
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext h)
  rcases h' a ha with rfl | rfl <;> rcases h' b hb with rfl | rfl <;>
    simp_all (config := {decide := true}) [coord, slotCoord]

private theorem label_bound {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (i : Row es) (a : Slot) :
    label i a < 16 * (n + es.length + 1) := by
  have hi := i.isLt
  have ht := tag_lt a
  obtain ⟨h₁, h₂⟩ := h _ (List.getElem_mem i.isLt)
  unfold label coord slotCoord
  split <;> try omega
  split <;> try omega
  split <;> omega

private def gadget {es : List (ℕ × ℕ)} (i : Row es) : List (ℕ × ℕ) :=
  links.map fun p => (label i p.1, label i p.2)

private def instanceOf (n k : ℕ) (es : List (ℕ × ℕ)) : FaultDetectionDirectedGraphsInstance :=
  (16 * (n + es.length + 1),
   (10, 1) :: (List.ofFn (gadget (es := es))).flatten,
   1 + 12 * es.length + k)

private theorem label_ne_marker {es : List (ℕ × ℕ)} (i : Row es) (a : Slot) : label i a ≠ 10 := by
  have ha : tag a < 10 := by revert a; decide
  unfold label
  omega

private theorem label_sink {es : List (ℕ × ℕ)} (i : Row es) : label i 10 = 1 := by
  simp [label, coord, slotCoord, tag]

private theorem label_eq_sink {es : List (ℕ × ℕ)} {i : Row es} {a : Slot}
    (h : label i a = 1) : a = 10 := by
  have hs := label_eq (h.trans (label_sink i).symm)
  exact (tag_eq hs.1).resolve_right fun h => (by decide : ¬ (10 : Slot).val < 2) h.2

private theorem instance_links {n k : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} :
    (x, y) ∈ (instanceOf n k es).2.1 ↔
    (x = 10 ∧ y = 1) ∨ ∃ (i : Row es) (a b : Slot),
      (a, b) ∈ links ∧ x = label i a ∧ y = label i b := by
  simp only [instanceOf, List.mem_cons, Prod.mk.injEq, List.mem_flatten, List.mem_ofFn,
    exists_exists_eq_and, gadget, List.mem_map, Prod.exists]
  aesop

private def rank (x : ℕ) : ℕ := if x % 16 = 1 then 10 else if x % 16 = 10 then 0 else x % 16

private theorem rank_label {es : List (ℕ × ℕ)} (i : Row es) (a : Slot) :
    rank (label i a) = if a.val < 2 then 0 else a.val := by
  have ht := tag_lt a
  have hm : label i a % 16 = tag a := by unfold label; omega
  rw [rank, hm]
  clear hm ht i es
  revert a
  decide

private theorem step_rank (a b : Slot) (h : step a b) :
    (if a.val < 2 then 0 else a.val) < (if b.val < 2 then 0 else b.val) := by
  obtain ⟨hab, hb, -⟩ := step_order a b h
  simp only [ite_eq_right (by omega : ¬ b.val < 2)]
  split <;> omega

private def through (es : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x = 10 ∧ y = 1) ∨ ∃ (i : Row es) (a b : Slot),
    step a b ∧ x = label i a ∧ y = label i b

private theorem through_trans {es : List (ℕ × ℕ)} {x y z : ℕ}
    (hxy : through es x y) (hyz : through es y z) : through es x z := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨i, a, b, hab, rfl, rfl⟩
  · rcases hyz with ⟨h, -⟩ | ⟨j, c, d, hcd, h, -⟩
    · omega
    · have := label_eq_sink h.symm
      subst c
      have := (step_order _ _ hcd).2.2
      omega
  · rcases hyz with ⟨h, -⟩ | ⟨j, c, d, hcd, h, rfl⟩
    · exact (label_ne_marker i b h).elim
    · have hb := (step_order _ _ hab).2.1
      have hc := (step_order _ _ hcd).2.2
      have hb' : b.val ≠ 10 := by
        intro he
        have he' : b = 10 := Fin.ext he
        subst b
        rw [label_sink] at h
        have := label_eq_sink h.symm
        subst c
        omega
      obtain ⟨rfl, rfl⟩ := label_inner (by omega) hb' h
      exact Or.inr ⟨i, a, d, step_trans _ _ _ hab hcd, rfl, rfl⟩

private theorem adj_through {n k : ℕ} {es : List (ℕ × ℕ)}
    {a b : Fin (instanceOf n k es).1} (h : (Graph (instanceOf n k es)).Adj a b) :
    through es a.val b.val := by
  rcases instance_links.mp h with h | ⟨i, c, d, hd, ha, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, c, d, (step_spec c d).2 (Or.inl hd), ha, hb⟩

private theorem through_rank {es : List (ℕ × ℕ)} {x y : ℕ} (h : through es x y) :
    rank x < rank y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, a, b, hab, rfl, rfl⟩
  · decide
  · rw [rank_label, rank_label]
    exact step_rank _ _ hab

private theorem instance_acyclic {n k : ℕ} {es : List (ℕ × ℕ)}
    {a b : Fin (instanceOf n k es).1} (h : TransGen (Graph (instanceOf n k es)).Adj a b) :
    rank a.val < rank b.val := by
  induction h with
  | single h => exact through_rank (adj_through h)
  | tail _ h ih => exact ih.trans (through_rank (adj_through h))

private theorem instance_wf {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (instanceOf n k es) := by
  have hbd : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have inj (i : Row es) := label_inj i (h _ (List.getElem_mem i.isLt)).2.2
  refine ⟨?_, ?_, fun v hv => (Nat.lt_irrefl (rank v.val)) (instance_acyclic hv), by
    change 0 < 1 + 12 * es.length + k
    omega⟩
  · have hrow (i : Row es) : (gadget i).Nodup :=
      (show links.Nodup by decide).map
        (fun a b he => Prod.ext (inj i (congrArg Prod.fst he)) (inj i (congrArg Prod.snd he)))
    have hdis (i j : Row es) (hne : i ≠ j) : List.Disjoint (gadget i) (gadget j) := by
      intro p hp hq
      obtain ⟨⟨a, b⟩, hl, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨c, d⟩, _, he⟩ := List.mem_map.mp hq
      rcases link_inner (a, b) hl with ha | hb
      · exact hne (label_inner ha.1 ha.2 (congrArg Prod.fst he).symm).1
      · exact hne (label_inner hb.1 hb.2 (congrArg Prod.snd he).symm).1
    change ((10, 1) :: (List.ofFn (gadget (es := es))).flatten).Nodup
    rw [List.nodup_cons]
    constructor
    · intro hm
      simp only [List.mem_flatten, List.mem_ofFn] at hm
      obtain ⟨_, ⟨i, rfl⟩, hm⟩ := hm
      obtain ⟨⟨a, b⟩, _, he⟩ := List.mem_map.mp hm
      exact label_ne_marker i a (congrArg Prod.fst he)
    · rw [List.ofFn_eq_map, ← List.flatMap_def, List.nodup_flatMap]
      exact ⟨fun i _ => hrow i, (List.nodup_finRange _).imp (fun {i j} hij => hdis i j hij)⟩
  · rintro ⟨a, b⟩ hab
    rcases instance_links.mp hab with ⟨rfl, rfl⟩ | ⟨i, c, d, _, rfl, rfl⟩
    · change 10 < 16 * (n + es.length + 1) ∧ 1 < 16 * (n + es.length + 1)
      omega
    · exact ⟨label_bound hbd i c, label_bound hbd i d⟩

private abbrev Node (n k : ℕ) (es : List (ℕ × ℕ)) := Fin (instanceOf n k es).1

private def node {n k : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (i : Row es) (a : Slot) : Node n k es := ⟨label i a, label_bound h i a⟩

private def marker (n k : ℕ) (es : List (ℕ × ℕ)) : Node n k es :=
  ⟨10, by change 10 < 16 * (n + es.length + 1); omega⟩

private def sink (n k : ℕ) (es : List (ℕ × ℕ)) : Node n k es :=
  ⟨1, by change 1 < 16 * (n + es.length + 1); omega⟩

private def source {n k : ℕ} {es : List (ℕ × ℕ)} {u : ℕ} (hu : u < n) : Node n k es :=
  ⟨16 * u, by change 16 * u < 16 * (n + es.length + 1); omega⟩

private theorem node_sink {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) :
    node (n := n) (k := k) h i 10 = sink n k es :=
  Fin.ext (label_sink i)

private theorem node_source0 {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (i : Row es) :
    node (k := k) h i 0 = source (k := k) (es := es) (h _ (List.getElem_mem i.isLt)).1 :=
  Fin.ext (by simp [node, source, label, coord, slotCoord, tag])

private theorem node_source1 {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (i : Row es) :
    node (k := k) h i 1 = source (k := k) (es := es) (h _ (List.getElem_mem i.isLt)).2 :=
  Fin.ext (by simp [node, source, label, coord, slotCoord, tag])

private theorem node_adj {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) {a b : Slot}
    (he : (a, b) ∈ links) :
    (Graph (instanceOf n k es)).Adj (node h i a) (node h i b) :=
  instance_links.mpr (Or.inr ⟨i, a, b, he, rfl, rfl⟩)

private abbrev Reach {n k : ℕ} {es : List (ℕ × ℕ)} :=
  ReflTransGen (Graph (instanceOf n k es)).Adj

private theorem reach_cases {n k : ℕ} {es : List (ℕ × ℕ)}
    {x y : Node n k es} (h : Reach x y) : x = y ∨ through es x.val y.val := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl | hp
    · exact Or.inr (adj_through h)
    · exact Or.inr (through_trans hp (adj_through h))

private theorem reach_of_step {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) {a b : Slot}
    (hab : a = b ∨ step a b) : Reach (node (n := n) (k := k) h i a) (node h i b) := by
  rcases hab with rfl | hab
  · exact .refl
  induction hd : (11 - a.val) using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    rcases (step_spec a b).mp hab with he | ⟨c, he, hcb⟩
    · exact .single (node_adj i he)
    · have hlt := (step_order a c ((step_spec a c).mpr (Or.inl he))).1
      change a.val < c.val at hlt
      exact (.single (node_adj i he) : Reach _ _).trans (ih _ (by omega) hcb rfl)

private theorem reach_to {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) {a : Slot}
    (ha : a.val < 8) (x : Node n k es) :
    Reach x (node h i a) ↔ ∃ b : Slot, (b = a ∨ step b a) ∧ x = node h i b := by
  constructor
  · intro hr
    rcases reach_cases hr with rfl | ⟨hm, hy⟩ | ⟨j, b, c, hbc, hx, hy⟩
    · exact ⟨a, Or.inl rfl, rfl⟩
    · have he : a = 10 := label_eq_sink hy
      subst a
      omega
    · have hc := (step_order b c hbc).2.1
      have hc' : c.val ≠ 10 := by
        intro he
        have hc' : c = 10 := Fin.ext he
        subst c
        rw [label_sink] at hy
        have := label_eq_sink hy
        subst a
        omega
      obtain ⟨rfl, rfl⟩ := label_inner (by omega) hc' hy.symm
      exact ⟨b, Or.inr hbc, Fin.ext hx⟩
  · rintro ⟨b, hb, rfl⟩
    exact reach_of_step i hb

private theorem reach_from {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) {a : Slot}
    (ha : 5 ≤ a.val) (x : Node n k es) :
    Reach (node h i a) x ↔ ∃ b : Slot, (a = b ∨ step a b) ∧ x = node h i b := by
  constructor
  · intro hr
    rcases reach_cases hr with rfl | ⟨hx, _⟩ | ⟨j, b, c, hbc, hx, hy⟩
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact (label_ne_marker i a hx).elim
    · have hb := (step_order b c hbc).2.2
      have he : b.val ≥ 5 := by
        rcases tag_eq (label_eq hx).1 with rfl | he
        · exact ha
        · omega
      obtain ⟨rfl, rfl⟩ := label_inner (by omega) (by omega) hx.symm
      exact ⟨c, Or.inr hbc, Fin.ext hy⟩
  · rintro ⟨b, hb, rfl⟩
    exact reach_of_step i hb

private theorem reach_to_source {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) {a : Slot}
    (ha : a.val < 5) (x : Node n k es) (hr : Reach x (node h i a)) : x = node h i a := by
  obtain ⟨b, rfl | hb, rfl⟩ := (reach_to i (by omega) x).mp hr
  · rfl
  · have := (step_order b a hb).2.1
    omega

private theorem reach_from_sink {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) {a : Slot}
    (ha : 8 ≤ a.val) (x : Node n k es) (hr : Reach (node h i a) x) : x = node h i a := by
  obtain ⟨b, rfl | hb, rfl⟩ := (reach_from i (by omega) x).mp hr
  · rfl
  · have := (step_order a b hb).2.2
    omega

private theorem reach_to_marker {n k : ℕ} {es : List (ℕ × ℕ)} {x : Node n k es}
    (h : Reach x (marker n k es)) : x = marker n k es := by
  rcases reach_cases h with he | ⟨_, hm⟩ | ⟨i, a, b, _, _, he⟩
  · exact he
  · change (10 : ℕ) = 1 at hm
    omega
  · exact (label_ne_marker i b he.symm).elim

private theorem reach_from_global {n k : ℕ} {es : List (ℕ × ℕ)} {x : Node n k es}
    (h : Reach (sink n k es) x) : x = sink n k es := by
  rcases reach_cases h with he | ⟨hm, _⟩ | ⟨i, a, b, hab, he, _⟩
  · exact he.symm
  · change (1 : ℕ) = 10 at hm
    omega
  · have := label_eq_sink he.symm
    subst a
    have := (step_order _ _ hab).2.2
    omega

private def inRow {n k : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (i : Row es) (p : Slot × Slot) : Node n k es × Node n k es :=
  (node h i p.1, node h i p.2)

private theorem hit_row {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es)
    (hne : es[i.val].1 ≠ es[i.val].2) (p e : Slot × Slot) (he : e ∈ links) :
    TestFails (instanceOf n k es) (inRow h i p) (node h i e.1) (node h i e.2) ↔ hits p e := by
  have hstep := step_order _ _ ((step_spec e.1 e.2).mpr (Or.inl he))
  change (Reach (node h i p.1) (node h i e.1) ∧ Reach (node h i e.2) (node h i p.2)) ↔ _
  rw [reach_to i hstep.2.2, reach_from i hstep.2.1]
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
    have hpa := label_inj i hne (congrArg Fin.val ha')
    have hpb := label_inj i hne (congrArg Fin.val hb')
    simpa [hits, hpa, hpb] using And.intro ha hb
  · intro hp
    exact ⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2, rfl⟩⟩

private theorem miss_other {n k : ℕ} {es : List (ℕ × ℕ)} {h} {i j : Row es}
    (hne : i ≠ j) (p e : Slot × Slot) (hp : p ∈ mandatory) (he : e ∈ links) :
    ¬ TestFails (instanceOf n k es) (inRow h i p) (node h j e.1) (node h j e.2) := by
  intro hf
  have hl := step_order _ _ ((step_spec e.1 e.2).mpr (Or.inl he))
  obtain ⟨a, _, ha⟩ := (reach_to j hl.2.2 _).mp hf.1
  obtain ⟨b, _, hb⟩ := (reach_from j hl.2.1 _).mp hf.2
  rcases mandatory_inner p hp with hloc | hloc
  · exact hne (label_inner hloc.1 hloc.2 (congrArg Fin.val ha)).1
  · exact hne (label_inner hloc.1 hloc.2 (congrArg Fin.val hb)).1

private theorem marker_misses {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es)
    (e : Slot × Slot) (he : e ∈ links) :
    ¬ TestFails (instanceOf n k es) (marker n k es, sink n k es)
      (node h i e.1) (node h i e.2) := by
  intro hf
  have ho := (step_order _ _ ((step_spec e.1 e.2).mpr (Or.inl he))).2.2
  obtain ⟨a, _, ha⟩ := (reach_to i ho _).mp hf.1
  exact label_ne_marker i a (congrArg Fin.val ha.symm)

private theorem hit_marker {n k : ℕ} {es : List (ℕ × ℕ)} (p : Node n k es × Node n k es) :
    TestFails (instanceOf n k es) p (marker n k es) (sink n k es) ↔
      p = (marker n k es, sink n k es) := by
  constructor
  · intro h
    exact Prod.ext (reach_to_marker h.1) (reach_from_global h.2)
  · rintro rfl
    exact ⟨.refl, .refl⟩

private abbrev MandatorySlot := {p : Slot × Slot // p ∈ mandatory}

open scoped Classical in
private noncomputable def baseline {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : Finset (Node n k es × Node n k es) :=
  insert (marker n k es, sink n k es)
    (Finset.univ.image fun p : Row es × MandatorySlot => inRow h p.1 p.2.val)

private theorem mem_baseline {n k : ℕ} {es : List (ℕ × ℕ)} {h} {p : Node n k es × Node n k es} :
    p ∈ baseline h ↔ p = (marker n k es, sink n k es) ∨
      ∃ (i : Row es) (q : Slot × Slot), q ∈ mandatory ∧ p = inRow h i q := by
  classical
  simp only [baseline, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (he | ⟨⟨i, q⟩, he⟩)
    · exact Or.inl he
    · exact Or.inr ⟨i, q.val, q.property, he.symm⟩
  · rintro (he | ⟨i, q, hq, he⟩)
    · exact Or.inl he
    · exact Or.inr ⟨(i, ⟨q, hq⟩), he.symm⟩

private theorem baseline_card {n k : ℕ} {es : List (ℕ × ℕ)}
    {h : ∀ e ∈ es, e.1 < n ∧ e.2 < n}
    (hne : ∀ e ∈ es, e.1 ≠ e.2) : (baseline (n := n) (k := k) h).card = 1 + 12 * es.length := by
  classical
  have inj : Function.Injective (fun p : Row es × MandatorySlot =>
      inRow (k := k) h p.1 p.2.val) := by
    rintro ⟨i, ⟨p, hp⟩⟩ ⟨j, ⟨q, hq⟩⟩ he
    have hval₁ : label i p.1 = label j q.1 := congrArg (fun r => r.1.val) he
    have hval₂ : label i p.2 = label j q.2 := congrArg (fun r => r.2.val) he
    have hij : i = j := by
      rcases mandatory_inner p hp with h₁ | h₂
      · exact (label_inner h₁.1 h₁.2 hval₁).1
      · exact (label_inner h₂.1 h₂.2 hval₂).1
    subst j
    have hi := label_inj i (hne _ (List.getElem_mem i.isLt))
    exact Prod.ext rfl (Subtype.ext (Prod.ext (hi hval₁) (hi hval₂)))
  have hmark : (marker n k es, sink n k es) ∉ Finset.univ.image
      (fun p : Row es × MandatorySlot => inRow (k := k) h p.1 p.2.val) := by
    intro hp
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
    exact label_ne_marker q.1 q.2.val.1 (congrArg (fun r => r.1.val) hq)
  rw [baseline, Finset.card_insert_of_notMem hmark, Finset.card_image_of_injective _ inj,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hm : Fintype.card MandatorySlot = 12 := by decide
  rw [hm]
  omega

private theorem baseline_covers {n k : ℕ} {es : List (ℕ × ℕ)} {h}
    (hne : ∀ e ∈ es, e.1 ≠ e.2) {a b : Node n k es}
    (he : (Graph (instanceOf n k es)).Adj a b) :
    ∃ p ∈ baseline h, TestFails (instanceOf n k es) p a b := by
  rcases instance_links.mp he with ⟨ha, hb⟩ | ⟨i, c, d, hd, ha, hb⟩
  · have ha' : a = marker n k es := Fin.ext ha
    have hb' : b = sink n k es := Fin.ext hb
    subst a b
    exact ⟨_, mem_baseline.mpr (Or.inl rfl), ⟨.refl, .refl⟩⟩
  · have ha' : a = node h i c := Fin.ext ha
    have hb' : b = node h i d := Fin.ext hb
    subst a b
    obtain ⟨p, hp, hh⟩ := mandatory_hits (c, d) hd
    exact ⟨inRow h i p, mem_baseline.mpr (Or.inr ⟨i, p, hp, rfl⟩),
      (hit_row i (hne _ (List.getElem_mem i.isLt)) p (c, d) hd).mpr hh⟩

private theorem baseline_forced {n k : ℕ} {es : List (ℕ × ℕ)} {h}
    {T : Finset (Node n k es × Node n k es)}
    (hT : ∀ a b, (Graph (instanceOf n k es)).Adj a b →
      ∃ p ∈ T, TestFails (instanceOf n k es) p a b) :
    baseline h ⊆ T := by
  intro p hp
  rcases mem_baseline.mp hp with rfl | ⟨i, q, hq, rfl⟩
  · obtain ⟨r, hr, hh⟩ := hT (marker n k es) (sink n k es) (instance_links.mpr (Or.inl ⟨rfl, rfl⟩))
    rwa [(hit_marker r).mp hh] at hr
  · obtain ⟨he, hsrc, hsnk⟩ := mandatory_spec q hq
    obtain ⟨r, hr, hh⟩ := hT _ _ (node_adj (h := h) i he)
    have hEq : r = inRow h i q :=
      Prod.ext (reach_to_source i hsrc _ hh.1) (reach_from_sink i hsnk _ hh.2)
    rwa [hEq] at hr

private def Covered (es : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S

private def HasCover (n k : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ v ∈ S, v < n) ∧ Covered es S

private def owner (es : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  if x % 16 = 0 then x / 16 else (es[x / 16]?.getD (0, 0)).1

private theorem owner_at_tail {n k : ℕ} {es : List (ℕ × ℕ)} {h} (i : Row es) (x : Node n k es)
    (hx : Reach x (node h i 5)) :
    owner es x.val = es[i.val].1 ∨ owner es x.val = es[i.val].2 := by
  obtain ⟨a, ha, rfl⟩ := (reach_to i (by decide : (5 : Slot).val < 8) x).mp hx
  rcases reaches_tail a ha with rfl | rfl | rfl
  · left
    change owner es (label i 5) = _
    have hmod : (16 * i.val + 5) % 16 = 5 := by omega
    have hdiv : (16 * i.val + 5) / 16 = i.val := by omega
    change (if (16 * i.val + 5) % 16 = 0 then (16 * i.val + 5) / 16
      else (es[(16 * i.val + 5) / 16]?.getD (0, 0)).1) = _
    simp [hmod, hdiv]
  · left
    change owner es (16 * es[i.val].1) = _
    simp [owner]
  · right
    change owner es (16 * es[i.val].2) = _
    simp [owner]

private theorem feasible_cover {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : ∀ e ∈ es, e.1 ≠ e.2)
    (h : MinimumTestSetLinkFailuresFeasible (instanceOf n k es)) : HasCover n k es := by
  classical
  obtain ⟨T, hT, _, hsep⟩ := h
  let B := baseline (k := k) hb
  have hB : B ⊆ T := baseline_forced fun a b he => (hsep a b he).1
  let extra := T \ B
  let S := (extra.image fun p => owner es p.1.val).filter (· < n)
  refine ⟨S, ?_, fun v hv => (Finset.mem_filter.mp hv).2, ?_⟩
  · have hcard := Finset.card_sdiff_of_subset hB
    have hbase := baseline_card (k := k) (h := hb) hn
    have hS : S.card ≤ extra.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le)
    change T.card ≤ 1 + 12 * es.length + k at hT
    change B.card = _ at hbase
    change extra.card = T.card - B.card at hcard
    omega
  · intro e he
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem he
    let i : Row es := ⟨r, hr⟩
    change es[i.val] = e at heq
    have inj := label_inj i (by rw [heq]; exact hn e he)
    have hne : inRow (k := k) hb i (5, 6) ≠ inRow (k := k) hb i (5, 7) := by
      intro he'
      have he'' : (6 : Slot) = 7 := inj (congrArg (fun p => p.2.val) he')
      contradiction
    have hl₆ : ((5, 6) : Slot × Slot) ∈ links := by decide
    have hl₇ : ((5, 7) : Slot × Slot) ∈ links := by decide
    obtain ⟨p, hp, hdiff⟩ := (hsep _ _ (node_adj i hl₆)).2 _ _ (node_adj i hl₇) hne
    have hpB : p ∉ B := by
      intro hmem
      rcases mem_baseline.mp hmem with rfl | ⟨j, q, hq, rfl⟩
      · exact hdiff (iff_of_false (marker_misses i (5, 6) hl₆) (marker_misses i (5, 7) hl₇))
      · by_cases hij : j = i
        · subst j
          have hi := hn _ (List.getElem_mem i.isLt)
          exact hdiff ((hit_row i hi q (5, 6) hl₆).trans
            ((mandatory_twins q hq).trans (hit_row i hi q (5, 7) hl₇).symm))
        · exact hdiff (iff_of_false (miss_other hij q (5, 6) hq hl₆)
            (miss_other hij q (5, 7) hq hl₇))
    have htail : Reach p.1 (node (k := k) hb i 5) := by
      by_contra ht
      exact hdiff (iff_of_false (fun hf => ht hf.1) (fun hf => ht hf.1))
    have hown := owner_at_tail i p.1 htail
    rw [heq] at hown
    have hi : owner es p.1.val ∈ extra.image (fun q => owner es q.1.val) :=
      Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hp, hpB⟩)
    rcases hown with hown | hown
    · exact Or.inl (Finset.mem_filter.mpr ⟨hown ▸ hi, (hb e he).1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hown ▸ hi, (hb e he).2⟩)

private theorem cover_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : ∀ e ∈ es, e.1 ≠ e.2)
    (h : HasCover n k es) : MinimumTestSetLinkFailuresFeasible (instanceOf n k es) := by
  classical
  obtain ⟨S, hcard, hbound, hcover⟩ := h
  let B := baseline (k := k) hb
  let chosen := S.attach.image fun v =>
    (source (k := k) (es := es) (hbound v.val v.property), sink n k es)
  let T := B ∪ chosen
  have incl : B ⊆ T := Finset.subset_union_left
  have cov {a b : Node n k es} (he : (Graph (instanceOf n k es)).Adj a b) :
      ∃ p ∈ T, TestFails (instanceOf n k es) p a b := by
    obtain ⟨p, hp, hh⟩ := baseline_covers (h := hb) hn he
    exact ⟨p, incl hp, hh⟩
  refine ⟨T, ?_, ?_, fun a b he => ⟨cov he, ?_⟩⟩
  · have h₁ := Finset.card_union_le B chosen
    have h₂ : chosen.card ≤ S.card := Finset.card_image_le.trans (Finset.card_attach (s := S)).le
    have h₃ : B.card = 1 + 12 * es.length := baseline_card hn
    change T.card ≤ 1 + 12 * es.length + k
    change T.card ≤ B.card + chosen.card at h₁
    omega
  · intro p hp heq
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases mem_baseline.mp hp with rfl | ⟨i, q, hq, rfl⟩
      · have hf : (10 : ℕ) = 1 := congrArg Fin.val heq
        contradiction
      · have hi := label_inj i (hn _ (List.getElem_mem i.isLt))
        have h' := mandatory_spec q hq
        have hh := congrArg Fin.val heq
        change label i q.1 = label i q.2 at hh
        have hh' := congrArg Fin.val (hi hh)
        omega
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
      have hv : 16 * v.val = 1 := congrArg Fin.val heq
      omega
  · intro a' b' he' hne
    by_contra hs
    push Not at hs
    have equiv (p : Node n k es × Node n k es) (hp : p ∈ T) :
        TestFails (instanceOf n k es) p a b ↔ TestFails (instanceOf n k es) p a' b' :=
      hs p hp
    have neitherMarker {a b : Node n k es} (he : (Graph (instanceOf n k es)).Adj a b)
        (hh : TestFails (instanceOf n k es) (marker n k es, sink n k es) a b) :
        (a, b) = (marker n k es, sink n k es) := by
      rcases instance_links.mp he with ⟨ha, ht⟩ | ⟨i, c, d, hl, ha, ht⟩
      · exact Prod.ext (Fin.ext ha) (Fin.ext ht)
      · have ha' : a = node hb i c := Fin.ext ha
        have hb' : b = node hb i d := Fin.ext ht
        subst a b
        exact (marker_misses i (c, d) hl hh).elim
    rcases instance_links.mp he with ⟨ha, hbb⟩ | ⟨i, c, d, hl, ha, hbb⟩
    · have ha' : a = marker n k es := Fin.ext ha
      have hb' : b = sink n k es := Fin.ext hbb
      subst a b
      exact hne (neitherMarker he' ((equiv _ (incl (mem_baseline.mpr (Or.inl rfl)))).mp
        ⟨.refl, .refl⟩)).symm
    rcases instance_links.mp he' with ⟨ha', hb'⟩ | ⟨j, c', d', hl', ha', hb'⟩
    · have ha'' : a' = marker n k es := Fin.ext ha'
      have hb'' : b' = sink n k es := Fin.ext hb'
      subst a' b'
      exact hne (neitherMarker he ((equiv _ (incl (mem_baseline.mpr (Or.inl rfl)))).mpr
        ⟨.refl, .refl⟩))
    have ha₁ : a = node hb i c := Fin.ext ha
    have hb₁ : b = node hb i d := Fin.ext hbb
    have ha₂ : a' = node hb j c' := Fin.ext ha'
    have hb₂ : b' = node hb j d' := Fin.ext hb'
    subst a b a' b'
    have hi := hn _ (List.getElem_mem i.isLt)
    have hij : i = j := by
      by_contra hneq
      obtain ⟨q, hq, hh⟩ := mandatory_hits (c, d) hl
      exact miss_other hneq q (c', d') hq hl' ((equiv _ (incl
        (mem_baseline.mpr (Or.inr ⟨i, q, hq, rfl⟩)))).mp
        ((hit_row i hi q (c, d) hl).mpr hh))
    subst j
    have hsame (p : Slot × Slot) (hp : p ∈ mandatory) : hits p (c, d) ↔ hits p (c', d') :=
      (hit_row i hi p (c, d) hl).symm.trans ((equiv _ (incl
        (mem_baseline.mpr (Or.inr ⟨i, p, hp, rfl⟩)))).trans (hit_row i hi p (c', d') hl'))
    have hdist : ∃ p ∈ T,
        ¬ (TestFails (instanceOf n k es) p (node hb i 5) (node hb i 6) ↔
          TestFails (instanceOf n k es) p (node hb i 5) (node hb i 7)) := by
      have pick (s : Slot) (hs : s.val < 2) (hm : inRow hb i (s, 10) ∈ T) :
          ∃ p ∈ T, ¬ (TestFails (instanceOf n k es) p (node hb i 5) (node hb i 6) ↔
            TestFails (instanceOf n k es) p (node hb i 5) (node hb i 7)) := by
        have hf := cover_hits s hs
        refine ⟨_, hm, fun heq => hf.2 ?_⟩
        exact (hit_row i hi (s, 10) (5, 7) (by decide)).mp
          (heq.mp ((hit_row i hi (s, 10) (5, 6) (by decide)).mpr hf.1))
      rcases hcover _ (List.getElem_mem i.isLt) with h₀ | h₁
      · apply pick 0 (by decide)
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨⟨_, h₀⟩, Finset.mem_attach _ _, by
          simp only [inRow, node_source0 hb, node_sink]⟩
      · apply pick 1 (by decide)
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨⟨_, h₁⟩, Finset.mem_attach _ _, by
          simp only [inRow, node_source1 hb, node_sink]⟩
    obtain ⟨p, hp, hdiff⟩ := hdist
    have hcompat := equiv p hp
    rcases mandatory_separates _ hl _ hl' hsame with heq | ⟨heq, heq'⟩ | ⟨heq, heq'⟩
    · exact hne (congrArg (inRow hb i) heq)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
      exact hdiff hcompat
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
      exact hdiff hcompat.symm

/-! ### From three colors to vertex cover -/

open Cslib.Complexity.Karp

private def colorSlot (v c : ℕ) : ℕ := 3 * v + c

private def triangle (v : ℕ) : List (ℕ × ℕ) :=
  [(colorSlot v 0, colorSlot v 1), (colorSlot v 0, colorSlot v 2),
   (colorSlot v 1, colorSlot v 2)]

private def sameColor (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(colorSlot e.1 0, colorSlot e.2 0), (colorSlot e.1 1, colorSlot e.2 1),
   (colorSlot e.1 2, colorSlot e.2 2)]

private def coverRows (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap triangle ++ es.flatMap sameColor

private theorem coverRows_valid {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ e ∈ coverRows n es, e.1 < 3 * n ∧ e.2 < 3 * n ∧ e.1 ≠ e.2 := by
  intro e he
  rw [coverRows, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    have hv' := List.mem_range.mp hv
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp [colorSlot] <;> omega
  · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
    obtain ⟨h₁, h₂, h₃⟩ := hes _ hp
    simp only [sameColor, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp [colorSlot] <;> omega

private def trianglePairs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

private theorem trianglePair_or_swap : ∀ a b : Fin 3, a ≠ b →
    (a.val, b.val) ∈ trianglePairs ∨ (b.val, a.val) ∈ trianglePairs := by decide

private theorem triangle_covered {n : ℕ} {es : List (ℕ × ℕ)} {S : Finset ℕ}
    (hS : Covered (coverRows n es) S) {v : ℕ} (hv : v < n) {a b : Fin 3} (hab : a ≠ b) :
    colorSlot v a.val ∈ S ∨ colorSlot v b.val ∈ S := by
  have ht (c d : ℕ) (he : (c, d) ∈ trianglePairs) :
      colorSlot v c ∈ S ∨ colorSlot v d ∈ S := by
    have hm : (colorSlot v c, colorSlot v d) ∈ triangle v :=
      List.mem_map_of_mem (f := fun p => (colorSlot v p.1, colorSlot v p.2)) he
    exact hS _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hm⟩))
  exact (trianglePair_or_swap a b hab).elim (ht _ _) (fun h => (ht _ _ h).symm)

private theorem sameColor_mem (e : ℕ × ℕ) (c : Fin 3) :
    (colorSlot e.1 c.val, colorSlot e.2 c.val) ∈ sameColor e := by
  have hc : ∀ c : Fin 3, c.val ∈ ([0, 1, 2] : List ℕ) := by decide
  exact List.mem_map_of_mem (f := fun j => (colorSlot e.1 j, colorSlot e.2 j)) (hc c)

private theorem hasCover_of_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {f : ℕ → Fin 3} (hf : ColProper f es) : HasCover (3 * n) (2 * n) (coverRows n es) := by
  classical
  let slots : Finset (Fin n × Fin 3) := Finset.univ.filter fun p => p.2 ≠ f p.1.val
  let S := slots.image fun p => colorSlot p.1.val p.2.val
  have hcount : slots.card = 2 * n := by
    let excluded : Finset (Fin n × Fin 3) :=
      Finset.univ.image fun v : Fin n => (v, f v.val)
    have he : excluded.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hs : slots = Finset.univ \ excluded := by
      ext ⟨v, c⟩
      simp [slots, excluded, eq_comm]
    rw [hs, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, he]
    omega
  have hs (v c : ℕ) (hv : v < n) (hc : c < 3) (hne : (⟨c, hc⟩ : Fin 3) ≠ f v) :
      colorSlot v c ∈ S := by
    exact Finset.mem_image.mpr ⟨(⟨v, hv⟩, ⟨c, hc⟩), by simp [slots, hne], rfl⟩
  refine ⟨S, Finset.card_image_le.trans hcount.le, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨v, c⟩, _, rfl⟩ := Finset.mem_image.mp hx
    have hv := v.isLt
    have hc := c.isLt
    dsimp [colorSlot]
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
      have hv' := List.mem_range.mp hv
      have ht (a b : Fin 3) (hab : a ≠ b) :
          colorSlot v a.val ∈ S ∨ colorSlot v b.val ∈ S := by
        by_cases ha : a = f v
        · exact Or.inr (hs _ _ hv' b.isLt (ha ▸ hab.symm))
        · exact Or.inl (hs _ _ hv' a.isLt ha)
      simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ht 0 1 (by decide)
      · exact ht 0 2 (by decide)
      · exact ht 1 2 (by decide)
    · obtain ⟨e', he', he⟩ := List.mem_flatMap.mp he
      obtain ⟨h₀, h₁, _⟩ := hes _ he'
      have ht (c : Fin 3) : colorSlot e'.1 c.val ∈ S ∨ colorSlot e'.2 c.val ∈ S := by
        by_cases hc : c = f e'.1
        · exact Or.inr (hs _ _ h₁ c.isLt (hc ▸ hf _ he'))
        · exact Or.inl (hs _ _ h₀ c.isLt hc)
      simp only [sameColor, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ht 0
      · exact ht 1
      · exact ht 2

private theorem coloring_of_hasCover {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : HasCover (3 * n) (2 * n) (coverRows n es)) : ∃ f, ColProper f es := by
  classical
  obtain ⟨S, hcard, _, hcover⟩ := h
  let picked : Finset (Fin n × Fin 3) :=
    Finset.univ.filter fun p => colorSlot p.1.val p.2.val ∈ S
  let missing := Finset.univ \ picked
  have hp : picked.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun p => colorSlot p.1.val p.2.val)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · rintro ⟨u, a⟩ _ ⟨v, b⟩ _ he
      have ha := a.isLt
      have hb := b.isLt
      change 3 * u.val + a.val = 3 * v.val + b.val at he
      have huv : u.val = v.val := by omega
      have hab : a.val = b.val := by omega
      exact Prod.ext (Fin.ext huv) (Fin.ext hab)
  have hm : n ≤ missing.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hm' (p : Fin n × Fin 3) : p ∈ missing ↔ colorSlot p.1.val p.2.val ∉ S := by
    simp [missing, picked]
  have hi : Set.InjOn Prod.fst (missing : Set (Fin n × Fin 3)) := by
    rintro ⟨u, a⟩ ha ⟨v, b⟩ hb hu
    change u = v at hu
    subst v
    by_contra he
    have hab : a ≠ b := fun h => he (Prod.ext rfl h)
    exact (triangle_covered hcover u.isLt hab).elim ((hm' (u, a)).mp ha) ((hm' (u, b)).mp hb)
  have hsur : missing.image Prod.fst = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn hi]
    exact hm
  have hcol (v : Fin n) : ∃ c : Fin 3, colorSlot v.val c.val ∉ S := by
    have hv : v ∈ missing.image Prod.fst := hsur.symm ▸ Finset.mem_univ v
    obtain ⟨⟨u, c⟩, hp, hu⟩ := Finset.mem_image.mp hv
    exact ⟨c, hu ▸ (hm' (u, c)).mp hp⟩
  let f : ℕ → Fin 3 := fun v => if hv : v < n then (hcol ⟨v, hv⟩).choose else 0
  refine ⟨f, fun e he heq => ?_⟩
  obtain ⟨h₀, h₁, _⟩ := hes _ he
  have hx : colorSlot e.1 (f e.1).val ∉ S := by simpa [f, h₀] using (hcol ⟨e.1, h₀⟩).choose_spec
  have hy : colorSlot e.2 (f e.2).val ∉ S := by simpa [f, h₁] using (hcol ⟨e.2, h₁⟩).choose_spec
  have hc := hcover _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e, he, sameColor_mem e (f e.1)⟩))
  rw [heq] at hx hc
  exact hc.elim hx hy

/-! ### Polynomial generation of encoded lists -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyEncode polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

open GraphColoring.Hardness (reduceCol_range gad gad_good target colorable_target_iff convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

-- The coloring transducer already converts a unary vertex count to binary. On the edgeless
-- graph its first output field is the count itself.
private theorem polyEncodeLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (f x).length) := by
  let emitOne (_ : Unit) (_ : Bool) : Unit × Bits := ((), [true])
  have unary (w : Bits) : scan emitOne (fun _ => [false]) () w = encodeE w.length [] := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, emitOne, ih, encodeE, List.replicate_succ]
  have h := ((hf.comp (polyScan emitOne (fun _ => [false]) ())).comp isPolyTime_convF).comp
    polyFirstFrame
  convert h using 2 with x
  simp only [Function.comp_apply, unary, convF_encodeE]
  change encodeNat (f x).length = firstFrame (delimit (encodeNat ((f x).length + 3 * 0)) ++ _)
  rw [firstFrame_delimit, Nat.mul_zero, Nat.add_zero]

private def bitAt (j : ℕ) (s : Bits) : Bits := s[j]?.toList

private theorem frameAt_getD {α : Type} [BitstringEncoding α] (l : List α) (j : ℕ) :
    frameAt (encodeNat j) (bitEncode l) = (l[j]?.map bitEncode).getD [] := by
  unfold frameAt
  rw [decode_encodeNat]
  change (match undelimitBlocks ((l.map bitEncode).map delimit).flatten with
    | some bs => bs.getD j []
    | none => []) = _
  rw [undelimitBlocks_flatten_delimit]
  simp [List.getD_eq_getElem?_getD]

private theorem polyBitAt {j s : Bits → Bits} (hj : IsPolyTime j) (hs : IsPolyTime s) :
    IsPolyTime (fun x => bitAt (j x).length (s x)) := by
  convert polyFrameAt (polyEncodeLength hj) (hs.comp polyEncode) using 2 with x
  simp only [Function.comp_apply, frameAt_getD]
  unfold bitAt
  cases (s x)[(j x).length]? <;> rfl

private def emitCfg (x limit pad : Bits) := delimit x ++ (delimit limit ++ pad)

private def emitState (cfg row col out : Bits) :=
  delimit cfg ++ (delimit row ++ (delimit col ++ out))

-- The cursors are unary. Each step either appends a single output bit or
-- advances to the next row. The pad reserves enough iterations for both.
private def emitStep (write : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let cfg := firstFrame s
  let row := firstFrame (afterFrame s)
  let col := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let b := bitAt col.length (write (firstFrame cfg) row.length)
  if (firstFrame (afterFrame cfg)).length ≤ row.length then s
  else if b.isEmpty then emitState cfg (false :: row) [] out
  else emitState cfg row (false :: col) (out ++ b)

private theorem polyEmitStep {write : Bits → ℕ → Bits}
    (hw : IsPolyTime (fun s => write (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (emitStep write) := by
  have ha := polyAfterFrame
  have hr := ha.comp polyFirstFrame
  have hc := (ha.comp ha).comp polyFirstFrame
  have ho := (ha.comp ha).comp ha
  have hb := polyBitAt hc ((polyPack (polyFirstFrame.comp polyFirstFrame) hr).comp hw)
  have hstop := (polyPair hr ((polyFirstFrame.comp ha).comp polyFirstFrame)).comp polyLengthLe
  have hstate {r c o : Bits → Bits} (h₁ : IsPolyTime r) (h₂ : IsPolyTime c) (h₃ : IsPolyTime o) :
      IsPolyTime (fun s => emitState (firstFrame s) (r s) (c s) (o s)) :=
    polyPack polyFirstFrame (polyPack h₁ (polyPack h₂ h₃))
  have hnext := hstate (polyAppend (polyConst [false]) hr) (polyConst []) ho
  have hmore := hstate hr (polyAppend (polyConst [false]) hc) (polyAppend ho hb)
  convert polyIte hstop Cslib.Complexity.isPolyTime_id
    (polyIte (hb.comp polyIsEmpty) hnext hmore) using 2 with s
  simp [emitStep, Function.comp_def]

private theorem emitStep_bound (write : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (emitStep write s)).length ≤ (bitEncode s).length + 18 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have hb (n : ℕ) (x : Bits) : (bitAt n x).length ≤ 1 := by
    unfold bitAt
    cases x[n]? <;> simp [Option.toList]
  unfold emitStep
  dsimp only
  split
  · omega
  · split <;> simp only [emitState, List.length_append, length_delimit, List.length_cons,
      List.length_nil] <;> have := hb (firstFrame (afterFrame (afterFrame s))).length
        (write (firstFrame (firstFrame s)) (firstFrame (afterFrame s)).length) <;> omega

private theorem emit_one (write : Bits → ℕ → Bits) (x limit pad row : Bits)
    (hr : row.length < limit.length) (pre todo out : Bits)
    (he : write x row.length = pre ++ todo) :
    (emitStep write)^[todo.length + 1]
      (emitState (emitCfg x limit pad) row (List.replicate pre.length false) out) =
    emitState (emitCfg x limit pad) (false :: row) [] (out ++ todo) := by
  have boundary (pre todo : Bits) (h : write x row.length = pre ++ todo) :
      bitAt pre.length (write x row.length) = todo.head?.toList := by
    rw [h]
    unfold bitAt
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    cases todo <;> rfl
  induction todo generalizing pre out with
  | nil =>
    simp [emitStep, emitState, emitCfg, Nat.not_le_of_lt hr, boundary pre [] he]
  | cons b todo ih =>
    have hnext : write x row.length = (pre ++ [b]) ++ todo := by
      simpa [List.append_assoc] using he
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : emitStep write
        (emitState (emitCfg x limit pad) row (List.replicate pre.length false) out) =
        emitState (emitCfg x limit pad) row (List.replicate (pre ++ [b]).length false)
          (out ++ [b]) := by
      simp [emitStep, emitState, emitCfg, Nat.not_le_of_lt hr, boundary pre (b :: todo) he,
        List.replicate_succ]
    rw [hs, ih _ _ hnext]
    simp [List.append_assoc]

private def emitCost (write : Bits → ℕ → Bits) (x : Bits) (r count : ℕ) : ℕ :=
  ((List.range' r count).map fun j => (write x j).length + 1).sum

private theorem emit_run (write : Bits → ℕ → Bits) (x limit pad row out : Bits)
    (count fuel : ℕ) (hlen : row.length + count = limit.length)
    (hf : emitCost write x row.length count ≤ fuel) :
    afterFrame (afterFrame (afterFrame ((emitStep write)^[fuel]
      (emitState (emitCfg x limit pad) row [] out)))) =
    out ++ (List.range' row.length count).flatMap (write x) := by
  induction count generalizing row out fuel with
  | zero =>
    have hstop : limit.length ≤ row.length := by omega
    have hfix : emitStep write (emitState (emitCfg x limit pad) row [] out) =
        emitState (emitCfg x limit pad) row [] out := by
      simp [emitStep, emitState, emitCfg, hstop]
    rw [Function.iterate_fixed hfix]
    simp [emitState]
  | succ count ih =>
    have hlt : row.length < limit.length := by omega
    let block := write x row.length
    let rest := fuel - (block.length + 1)
    have ht : block.length + 1 + emitCost write x (row.length + 1) count ≤ fuel := by
      simpa [emitCost, List.range'_succ, block] using hf
    have he : fuel = rest + (block.length + 1) := by unfold rest; omega
    rw [he, Function.iterate_add_apply]
    have honce := emit_one write x limit pad row hlt [] block out (by simp [block])
    change (emitStep write)^[block.length + 1] (emitState (emitCfg x limit pad) row [] out) =
      emitState (emitCfg x limit pad) (false :: row) [] (out ++ block) at honce
    rw [honce]
    rw [ih (false :: row) _ rest (by simp only [List.length_cons]; omega) (by
      change emitCost write x (row.length + 1) count ≤ rest
      unfold rest
      omega)]
    simp [List.range'_succ, block, List.append_assoc]

private theorem polyEmit {rows : Bits → Bits} {write : Bits → ℕ → Bits}
    (hr : IsPolyTime rows)
    (hw : IsPolyTime (fun s => write (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (fun x => (List.range (rows x).length).flatMap (write x)) := by
  obtain ⟨q, hq⟩ := hw.length_bound
  let pad (x : Bits) := List.replicate
    ((Polynomial.X * (q + 1)).eval (delimit x ++ rows x).length) false
  have hp : IsPolyTime pad := (polyPack Cslib.Complexity.isPolyTime_id hr).comp (polySize _)
  have hcfg : IsPolyTime (fun x => emitCfg x (rows x) (pad x)) :=
    polyPack Cslib.Complexity.isPolyTime_id (polyPack hr hp)
  have hinit : IsPolyTime (fun x => emitState (emitCfg x (rows x) (pad x)) [] [] []) :=
    polyPack hcfg (polyConst _)
  have hloop := (polyEmitStep hw).iterate 18 (emitStep_bound write)
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  convert (hinit.comp hloop).comp ha using 2 with x
  have hn (j : ℕ) (hj : j ∈ List.range (rows x).length) :
      (write x j).length + 1 ≤ q.eval (delimit x ++ rows x).length + 1 := by
    have hh := hq (delimit x ++ List.replicate j false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at hh
    apply Nat.add_le_add_right (hh.trans (TM2Composition.eval_mono _ _)) 1
    simpa using (List.mem_range.mp hj).le
  have hcost : emitCost write x 0 (rows x).length ≤ (pad x).length := by
    unfold emitCost
    rw [← List.range_eq_range']
    refine (List.sum_le_sum hn).trans ?_
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul,
      pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by simp)
  have hsize : (pad x).length ≤
      (bitEncode (emitState (emitCfg x (rows x) (pad x)) [] [] [])).length + 1 := by
    simp [emitState, emitCfg, length_delimit, length_bitEncode_bits]
    omega
  simpa [Function.comp_def, ← List.range_eq_range'] using
    (emit_run write x (rows x) (pad x) [] [] _ _ (by simp) (hcost.trans hsize)).symm

private theorem polyNatConst (c : ℕ) : IsPolyTime (fun _ : Bits => encodeNat c) :=
  polyConst _

private theorem polyAdd {f g : Bits → ℕ} (hf : IsPolyTime (fun s => encodeNat (f s)))
    (hg : IsPolyTime (fun s => encodeNat (g s))) :
    IsPolyTime (fun s => encodeNat (f s + g s)) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem polyScale (c : ℕ) {f : Bits → ℕ} (hf : IsPolyTime (fun s => encodeNat (f s))) :
    IsPolyTime (fun s => encodeNat (c * f s)) := by
  simpa only [decode_encodeNat] using polyEncodeMul (polyNatConst c) hf

private theorem polyEdge {f g : Bits → ℕ} (hf : IsPolyTime (fun s => encodeNat (f s)))
    (hg : IsPolyTime (fun s => encodeNat (g s))) :
    IsPolyTime (fun s => bitEncode (f s, g s)) := polyPack hf hg

private theorem polyRecords {α β : Type} [BitstringEncoding β] (xs : List α)
    (f : Bits → α → β) (hf : ∀ a ∈ xs, IsPolyTime (fun s => bitEncode (f s a))) :
    IsPolyTime (fun s => bitEncode (xs.map (f s))) := by
  induction xs with
  | nil => exact polyConst []
  | cons a xs ih =>
    exact polyPack (hf a (by simp)) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private def vertexCounter (x : Bits) := x ++ x ++ x

private theorem polyVertexCounter : IsPolyTime vertexCounter :=
  polyAppend (polyAppend Cslib.Complexity.isPolyTime_id Cslib.Complexity.isPolyTime_id)
    Cslib.Complexity.isPolyTime_id

private def edgePayload (x : Bits) := firstFrame (afterFrame (convF x))

private theorem polyEdgePayload : IsPolyTime edgePayload :=
  (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private def readEdge (es : Bits) (j : ℕ) : ℕ × ℕ :=
  let p := frameAt (encodeNat j) es
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem readEdge_encode (es : List (ℕ × ℕ)) {j : ℕ} (h : j < es.length) :
    readEdge (bitEncode es) j = es[j] := by
  rw [readEdge, frameAt_getD, List.getElem?_eq_getElem h]
  change (decodeNat (firstFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2)),
    decodeNat (afterFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2))) = _
  simp

private theorem readEdge_poly {f : Bits → Bits} {j : Bits → ℕ}
    (hf : IsPolyTime f) (hj : IsPolyTime (fun s => encodeNat (j s))) :
    IsPolyTime (fun s => encodeNat (readEdge (f s) (j s)).1) ∧
      IsPolyTime (fun s => encodeNat (readEdge (f s) (j s)).2) := by
  have h := polyFrameAt hj hf
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact ⟨by simpa [Function.comp_def, readEdge, normalizeNat_eq_encode_decode] using
      ((h.comp polyFirstFrame).comp hn),
    by simpa [Function.comp_def, readEdge, normalizeNat_eq_encode_decode] using
      ((h.comp polyAfterFrame).comp hn)⟩

private def rowsFor (x : Bits) : List (ℕ × ℕ) :=
  let payload := edgePayload x
  let edges := (List.range (marks [true] payload).length).map (readEdge payload)
  coverRows (vertexCounter x).length edges

private theorem polyRowsEncoding : IsPolyTime (fun x => bitEncode (rowsFor x)) := by
  have idx := polyEncodeLength polyAfterFrame
  have col {g : Bits → ℕ} (hg : IsPolyTime fun s => encodeNat (g s)) (c : ℕ) :
      IsPolyTime (fun s => encodeNat (colorSlot (g s) c)) :=
    polyAdd (polyScale 3 hg) (polyNatConst c)
  have ht : IsPolyTime (fun s => bitEncode (triangle (afterFrame s).length)) := by
    apply polyRecords ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ))
      (fun s p => (colorSlot (afterFrame s).length p.1, colorSlot (afterFrame s).length p.2))
    intro c _
    exact polyEdge (col idx c.1) (col idx c.2)
  obtain ⟨hl, hr⟩ := readEdge_poly (polyFirstFrame.comp polyEdgePayload) idx
  have he : IsPolyTime (fun s =>
      bitEncode (sameColor (readEdge (edgePayload (firstFrame s)) (afterFrame s).length))) := by
    apply polyRecords [0, 1, 2]
      (fun s c => (colorSlot (readEdge (edgePayload (firstFrame s)) (afterFrame s).length).1 c,
        colorSlot (readEdge (edgePayload (firstFrame s)) (afterFrame s).length).2 c))
    intro c _
    exact polyEdge (col hl c) (col hr c)
  have triangles := polyEmit (write := fun _ v => bitEncode (triangle v)) polyVertexCounter ht
  have edges := polyEmit (write := fun x j => bitEncode (sameColor (readEdge (edgePayload x) j)))
    (polyEdgePayload.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))) he
  convert polyAppend triangles edges using 2 with x
  simp only [rowsFor, coverRows, marks, Function.comp_apply, bitEncode_eq_flatMap,
    List.flatMap_append, List.flatMap_map, List.flatMap_assoc]

private theorem marks_length (es : List (ℕ × ℕ)) :
    (marks [true] (bitEncode es)).length = es.length := by
  change (marks [true] ((es.map bitEncode).map delimit).flatten).length = _
  rw [marks_frames, List.length_map]
  induction es with
  | nil => rfl
  | cons e es ih => simpa only [List.length_cons, List.replicate_succ, List.flatten_cons,
      List.singleton_append] using congrArg (· + 1) ih

private theorem rowsFor_spec {x : Bits} {es : List (ℕ × ℕ)} (he : edgePayload x = bitEncode es) :
    rowsFor x = coverRows (vertexCounter x).length es := by
  simp only [rowsFor, he, marks_length]
  apply congrArg (coverRows (vertexCounter x).length)
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [readEdge_encode es hj]

private def rowCounter (x : Bits) := marks [true] (bitEncode (rowsFor x))

private theorem polyRowCounter : IsPolyTime rowCounter :=
  polyRowsEncoding.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))

private def encodeRow (x : Bits) (i : ℕ) : Bits :=
  let e := readEdge (bitEncode (rowsFor x)) i
  bitEncode (links.map fun p =>
    (16 * slotCoord i e p.1 + tag p.1, 16 * slotCoord i e p.2 + tag p.2))

private theorem polyEncodeRow :
    IsPolyTime (fun s => encodeRow (firstFrame s) (afterFrame s).length) := by
  have hi := polyEncodeLength polyAfterFrame
  obtain ⟨hl, hr⟩ := readEdge_poly (polyFirstFrame.comp polyRowsEncoding) hi
  have hc (a : Slot) : IsPolyTime (fun s => encodeNat (slotCoord (afterFrame s).length
      (readEdge (bitEncode (rowsFor (firstFrame s))) (afterFrame s).length) a)) := by
    by_cases h₀ : a = 0
    · simpa [slotCoord, h₀] using hl
    by_cases h₁ : a = 1
    · simpa [slotCoord, h₀, h₁] using hr
    by_cases ht : a = 10
    · simpa [slotCoord, h₀, h₁, ht] using polyNatConst 0
    · simpa [slotCoord, h₀, h₁, ht, Function.comp_def] using hi
  have hp (a : Slot) := polyAdd (polyScale 16 (hc a)) (polyNatConst (tag a))
  exact polyRecords links _ (fun p _ => polyEdge (hp p.1) (hp p.2))

private def failureInstance (x : Bits) : FaultDetectionDirectedGraphsInstance :=
  instanceOf (3 * (vertexCounter x).length) (2 * (vertexCounter x).length) (rowsFor x)

private theorem encodeGadgets (x : Bits) :
    (List.range (rowsFor x).length).flatMap (encodeRow x) =
      bitEncode (List.ofFn (gadget (es := rowsFor x))).flatten := by
  have hrow (i : Row (rowsFor x)) : encodeRow x i.val = bitEncode (gadget i) := by
    simp only [encodeRow, readEdge_encode (rowsFor x) i.isLt, gadget, label, coord]
  have hindices : (List.finRange (rowsFor x).length).map Fin.val =
      List.range (rowsFor x).length := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [← hindices, List.flatMap_map, List.ofFn_eq_map, ← List.flatMap_def, bitEncode_eq_flatMap,
    List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  simpa only [bitEncode_eq_flatMap, Function.comp_apply] using hrow i

private theorem polyFailureEncoding : IsPolyTime (fun x => bitEncode (failureInstance x)) := by
  have hn := polyEncodeLength polyVertexCounter
  have hm := polyEncodeLength polyRowCounter
  have vertices := polyScale 16 (polyAdd (polyAdd (polyScale 3 hn) hm) (polyNatConst 1))
  have arcs := polyAppend (polyConst (bitEncode ([(10, 1)] : List (ℕ × ℕ))))
    (polyEmit (write := encodeRow) polyRowCounter polyEncodeRow)
  have budget := polyAdd (polyAdd (polyNatConst 1) (polyScale 12 hm)) (polyScale 2 hn)
  convert polyPack vertices (polyPack arcs budget) using 2 with x
  simp only [rowCounter, marks_length, encodeGadgets]
  rfl

private theorem graph_size {n : ℕ} {es : List (ℕ × ℕ)} :
    n + 3 * es.length ≤ (vertexCounter (encodeE n es)).length := by
  have hr (xs : List (ℕ × ℕ)) : xs.length ≤ (edgeBits xs).length := by
    induction xs with
    | nil => simp [edgeBits]
    | cons e xs ih =>
      change xs.length + 1 ≤ ((List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false])) ++ edgeBits xs).length
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
  have hlen : (encodeE n es).length = n + 1 + (edgeBits es).length := by
    unfold encodeE
    change (List.replicate n true ++ false :: edgeBits es).length = _
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  simp only [vertexCounter, List.length_append, hlen]
  have := hr es
  omega

private theorem output_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      minimumTestSetLinkFailuresDec (bitEncode (failureInstance (encodeE n es))) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have hbits : edgePayload (encodeE n es) = bitEncode (gad n es) := by
    rw [edgePayload, convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  have hg := (gad_good n es n le_rfl hb).2
  have hsmall : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧
      e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hbig : ∀ e ∈ gad n es, e.1 < (vertexCounter (encodeE n es)).length ∧
      e.2 < (vertexCounter (encodeE n es)).length ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hsmall e he).1.trans_le graph_size, (hsmall e he).2.1.trans_le graph_size, (hsmall e he).2.2⟩
  have hv := coverRows_valid hbig
  let N := (vertexCounter (encodeE n es)).length
  let rows := coverRows N (gad n es)
  have hbd (e : ℕ × ℕ) (he : e ∈ rows) : e.1 < 3 * N ∧ e.2 < 3 * N :=
    ⟨(hv e he).1, (hv e he).2.1⟩
  have hne (e : ℕ × ℕ) (he : e ∈ rows) : e.1 ≠ e.2 := (hv e he).2.2
  rw [failureInstance, rowsFor_spec hbits]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb, ← colorable_target_iff h]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hsmall]
  simp only [minimumTestSetLinkFailuresDec, bitDecode_bitEncode, decide_eq_true_eq,
    instance_wf hv, true_and]
  constructor
  · rintro ⟨f, hf⟩
    exact cover_feasible hbd hne (hasCover_of_coloring hbig hf)
  · intro hf
    exact coloring_of_hasCover hbig (feasible_cover hbd hne hf)

/-- **SAT reduces to MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Ibaraki, Kameda and Toida (1981); Johnson (1985). -/
public theorem satDec_polyManyOneRed_minimumTestSetLinkFailures :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumTestSetLinkFailuresDec := by
  refine ⟨(fun x => bitEncode (failureInstance x)) ∘ reduceCol,
    isPolyTime_reduceCol.comp polyFailureEncoding, fun x => ?_⟩
  obtain ⟨n, es, hx, he⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, output_correct he]

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetLinkFailures
