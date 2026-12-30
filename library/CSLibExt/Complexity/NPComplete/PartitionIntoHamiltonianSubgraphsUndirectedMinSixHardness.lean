/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Hardness of partition into Hamiltonian subgraphs of size at least six

Reduce from exact cover by 3-sets. Each occurrence of an element in a triple gets a ten-cycle
with two chords. Link the three cycles of each triple in a ring. Using one link forces the next:
the alternative would close a five-cycle. The links thus select whole triples. Each element has
a three-vertex path whose endpoints connect to its occurrences, forcing a unique selection.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix

open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

private abbrev Slot (n : ℕ) := Fin n × Fin 3

variable {n m : ℕ}

private def Cover (e : Slot n → Fin m) : Prop :=
  ∃ s : Fin n → Prop, ∀ x, ∃! i : Slot n, s i.1 ∧ e i = x

variable {a : ExactCoverBy3SetsInstance}

private def element (h : ExactCoverBy3Sets.WellFormed a) (i : Slot a.2.length) : Fin (3 * a.1) :=
  let row := a.2.get i.1
  have hw := h row (List.get_mem ..)
  let j : Fin row.length := ⟨i.2, by rw [hw.1]; exact i.2.isLt⟩
  ⟨row.get j, hw.2.2 _ (List.get_mem ..)⟩

private theorem occurrence (h : ExactCoverBy3Sets.WellFormed a) (r : Fin a.2.length)
    (x : Fin (3 * a.1)) : x.val ∈ a.2.get r ↔ ∃ j, element h (r, j) = x := by
  have hw := h _ (List.get_mem a.2 r)
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j, by rw [← hw.1]; exact j.isLt⟩, Fin.ext hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨j, by rw [hw.1]; exact j.isLt⟩, congrArg Fin.val hj⟩

-- The source counts lists by value, not by position. Choose just one index for each value.
private theorem cover_iff (h : ExactCoverBy3Sets.WellFormed a) :
    ExactCoverBy3SetsFeasible a ↔ Cover (element h) := by
  classical
  constructor
  · rintro ⟨l, hl, hc⟩
    choose pick hp using fun t : {t // t ∈ l} => List.mem_iff_get.mp (hl.subset t.property)
    refine ⟨fun r => ∃ b, pick b = r, fun x => ?_⟩
    obtain ⟨t, ⟨ht, hx⟩, hu⟩ := hc x x.isLt
    let b : {t // t ∈ l} := ⟨t, ht⟩
    obtain ⟨j, hj⟩ := (occurrence h (pick b) x).mp (by rw [hp]; exact hx)
    refine ⟨(pick b, j), ⟨⟨b, rfl⟩, hj⟩, ?_⟩
    rintro ⟨r, k⟩ ⟨⟨c, rfl⟩, hk⟩
    have eq : c = b := Subtype.ext (hu c.val ⟨c.property, by
      rw [← hp c]; exact (occurrence h (pick c) x).mpr ⟨k, hk⟩⟩)
    subst c
    have hinj := List.nodup_iff_injective_get.mp (h _ (List.get_mem a.2 (pick b))).2.1
    have heq := hinj (congrArg Fin.val (hk.trans hj.symm))
    have hval := congrArg Fin.val heq
    exact Prod.ext rfl (Fin.ext hval)
  · rintro ⟨s, hs⟩
    let p := fun t => ∃ r, s r ∧ a.2.get r = t
    refine ⟨a.2.filter (fun t => decide (p t)), List.filter_sublist, fun x hx => ?_⟩
    obtain ⟨⟨r, j⟩, ⟨hr, hj⟩, hu⟩ := hs ⟨x, hx⟩
    simp only [List.mem_filter, decide_eq_true_eq, p]
    refine ⟨a.2.get r, ⟨⟨List.get_mem .., r, hr, rfl⟩, (occurrence h r ⟨x, hx⟩).mpr ⟨j, hj⟩⟩, ?_⟩
    rintro _ ⟨⟨_, r', hr', rfl⟩, hx'⟩
    obtain ⟨k, hk⟩ := (occurrence h r' ⟨x, hx⟩).mp hx'
    exact congrArg a.2.get (congrArg Prod.fst (hu (r', k) ⟨hr', hk⟩))

private theorem cover_bound {e : Slot n → Fin (3 * m)} (hc : Cover e) : m ≤ n := by
  obtain ⟨s, hs⟩ := hc
  have surj : Function.Surjective e := fun x => ⟨_, (hs x).exists.choose_spec.2⟩
  have := Fintype.card_le_of_surjective e surj
  simp [Slot] at this
  omega

/-! ### The graph on labelled vertices -/

private abbrev Vertex (n m : ℕ) := (Fin m × Fin 3) ⊕ (Slot n × Fin 10)
private abbrev term (x : Fin m) (k : Fin 3) : Vertex n m := .inl (x, k)
private abbrev node (i : Slot n) (k : Fin 10) : Vertex n m := .inr (i, k)

private def shift (i : Slot n) : Slot n := (i.1, i.2 + 1)

private def inside : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 0),
    (1, 5), (3, 7)]

variable (e : Slot n → Fin m)

private def Arc : Vertex n m → Vertex n m → Prop
  | .inl (x, k), .inl (y, l) => x = y ∧ ((k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 2))
  | .inl _, .inr _ => False
  | .inr (i, k), .inl (y, l) => e i = y ∧ ((k = 8 ∧ l = 0) ∨ (k = 6 ∧ l = 2))
  | .inr (i, k), .inr (j, l) =>
    (i = j ∧ (k, l) ∈ inside) ∨ (shift i = j ∧ k = 2 ∧ l = 0)

private def Near (v w : Vertex n m) := Arc e v w ∨ Arc e w v

private def Factor : Prop :=
  ∃ σ : Equiv.Perm (Vertex n m), ∀ v, Near e v (σ v) ∧ ∀ k < 6, 0 < k → (σ ^ k) v ≠ v

private def block (i : Slot n) : List (Vertex n m × Vertex n m) :=
  inside.map (fun p => (node i p.1, node i p.2)) ++
    [(node i 2, node (shift i) 0), (node i 8, term (e i) 0), (node i 6, term (e i) 2)]

private def bridge (x : Fin m) : List (Vertex n m × Vertex n m) :=
  [(term x 0, term x 1), (term x 1, term x 2)]

private def arcs : List (Vertex n m × Vertex n m) :=
  (List.finRange m).flatMap bridge ++
    ((List.finRange n).product (List.finRange 3)).flatMap (block e)

private theorem mem_arcs (v w : Vertex n m) : (v, w) ∈ arcs e ↔ Arc e v w := by
  have hm : ∀ i : Slot n, i ∈ (List.finRange n).product (List.finRange 3) := by
    rintro ⟨r, j⟩
    exact List.mem_product.mpr ⟨List.mem_finRange r, List.mem_finRange j⟩
  rcases v with ⟨x, k⟩ | ⟨i, k⟩ <;> rcases w with ⟨y, l⟩ | ⟨j, l⟩ <;>
    simp [arcs, block, bridge, hm, term, node, Arc, List.mem_flatMap,
      Prod.exists, and_or_left, exists_or, eq_comm] <;> grind

private theorem arc_asymm (v w : Vertex n m) : Arc e v w → ¬ Arc e w v := by
  have h : ∀ k l : Fin 10, (k, l) ∈ inside ∨ (k = 2 ∧ l = 0) →
      ¬ ((l, k) ∈ inside ∨ (l = 2 ∧ k = 0)) := by decide
  rcases v with ⟨x, k⟩ | ⟨i, k⟩ <;> rcases w with ⟨y, l⟩ | ⟨j, l⟩ <;> simp only [Arc]
  · grind
  · simp
  · simp
  · specialize h k l
    tauto

private theorem arcs_nodup : (arcs e).Nodup := by
  have left (x : Fin m) {p : Vertex n m × Vertex n m} (hp : p ∈ bridge x) :
      ∃ k, p.1 = term x k := by
    simp only [bridge, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩
  have right (i : Slot n) {p} (hp : p ∈ block e i) : ∃ k, p.1 = node i k := by
    simp only [block, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  rw [arcs, List.nodup_append', List.nodup_flatMap, List.nodup_flatMap]
  refine ⟨⟨fun x _ => by simp [bridge, term], (List.nodup_finRange m).imp ?_⟩,
    ⟨?_, ((List.nodup_finRange n).product (List.nodup_finRange 3)).imp ?_⟩, ?_⟩
  · intro x y h p hp hq
    obtain ⟨k, hk⟩ := left x hp
    obtain ⟨l, hl⟩ := left y hq
    exact h (congrArg Prod.fst (Sum.inl.inj (hk.symm.trans hl)))
  · intro i _
    rw [block, List.nodup_append']
    refine ⟨(show inside.Nodup by decide).map ?_, by simp [node, term], ?_⟩
    · intro a b hab
      simpa [node, Prod.ext_iff] using hab
    · intro p hp hq
      obtain ⟨⟨k, l⟩, hkl, rfl⟩ := List.mem_map.mp hp
      simp [node, term] at hq
      have h : (2, 0) ∉ inside := by decide
      grind
  · intro i j h p hp hq
    obtain ⟨k, hk⟩ := right i hp
    obtain ⟨l, hl⟩ := right j hq
    exact h (congrArg Prod.fst (Sum.inr.inj (hk.symm.trans hl)))
  · intro p hp hq
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    obtain ⟨k, hk⟩ := left x hx
    obtain ⟨l, hl⟩ := right i hi
    cases hk.symm.trans hl

/-! ### Orienting the cycles from a cover -/

-- The selected path is 0,9,8, then the element's bridge, then 6,7,3,4,5,1,2.
private def follow (i : Slot n) : Fin 10 → Vertex n m
  | 0 => node i 9
  | 1 => node i 2
  | 2 => node (shift i) 0
  | 3 => node i 4
  | 4 => node i 5
  | 5 => node i 1
  | 6 => node i 7
  | 7 => node i 3
  | 8 => term (e i) 0
  | 9 => node i 8

variable (s : Fin n → Prop) [DecidablePred s] (owner : Fin m → Slot n)

private def step : Vertex n m → Vertex n m
  | .inl (x, 0) => term x 1
  | .inl (x, 1) => term x 2
  | .inl (x, 2) => node (owner x) 6
  | .inr (i, k) => if s i.1 then follow e i k else node i (k + 1)

private theorem step_surj (ho : ∀ x, s (owner x).1 ∧ e (owner x) = x)
    (hb : ∀ i : Slot n, s i.1 → owner (e i) = i) : Function.Surjective (step e s owner) := by
  rintro (⟨x, k⟩ | ⟨i, k⟩)
  · fin_cases k
    · exact ⟨node (owner x) 8, by simp [step, follow, (ho x).1, (ho x).2, term]⟩
    · exact ⟨term x 0, rfl⟩
    · exact ⟨term x 1, rfl⟩
  by_cases hi : s i.1
  · fin_cases k
    · refine ⟨node (i.1, i.2 - 1) 2, ?_⟩
      simp [step, node, hi, follow, shift]
    · exact ⟨node i 5, by simp [step, node, hi, follow]⟩
    · exact ⟨node i 1, by simp [step, node, hi, follow]⟩
    · exact ⟨node i 7, by simp [step, node, hi, follow]⟩
    · exact ⟨node i 3, by simp [step, node, hi, follow]⟩
    · exact ⟨node i 4, by simp [step, node, hi, follow]⟩
    · exact ⟨term (e i) 2, by simp [step, node, hb i hi]⟩
    · exact ⟨node i 6, by simp [step, node, hi, follow]⟩
    · exact ⟨node i 9, by simp [step, node, hi, follow]⟩
    · exact ⟨node i 0, by simp [step, node, hi, follow]⟩
  · exact ⟨node i (k - 1), by simp [step, node, hi]⟩

private def Long {α : Type} (f : α → α) (v : α) :=
  f v ≠ v ∧ f (f v) ≠ v ∧ f (f (f v)) ≠ v ∧ f (f (f (f v))) ≠ v ∧ f (f (f (f (f v)))) ≠ v

private theorem step_spec (ho : ∀ x, s (owner x).1 ∧ e (owner x) = x)
    (hb : ∀ i : Slot n, s i.1 → owner (e i) = i) (v : Vertex n m) :
    Near e v (step e s owner v) ∧ Long (step e s owner) v := by
  rcases v with ⟨x, k⟩ | ⟨i, k⟩
  · fin_cases k <;> simp +decide [Long, step, follow, node, term, (ho x).1, (ho x).2, Near, Arc]
  · by_cases hi : s i.1
    · fin_cases k <;>
        simp +decide [Long, step, follow, node, term, hi, hb, Near, Arc, shift]
    · fin_cases k <;> simp +decide [Long, step, node, hi, Near, Arc]

private theorem factor_of_cover (hc : Cover e) : Factor e := by
  classical
  obtain ⟨p, hp⟩ := hc
  choose f hf using fun x => (hp x).exists
  have back : ∀ i : Slot n, p i.1 → f (e i) = i :=
    fun i hi => (hp (e i)).unique (hf _) ⟨hi, rfl⟩
  let σ := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (step_surj e p f hf back))
  refine ⟨σ, fun v => ⟨(step_spec e p f hf back v).1, fun k hk hk' => ?_⟩⟩
  have hl : Long σ v := (step_spec e p f hf back v).2
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] <;>
    unfold Long at hl <;> tauto

/-! ### Recovering a cover -/

private def Uses {α : Type} (σ : Equiv.Perm α) (v w : α) := σ v = w ∨ σ w = v

private theorem Uses.symm {α : Type} {σ : Equiv.Perm α} {v w : α} (h : Uses σ v w) :
    Uses σ w v := Or.symm h

private theorem Uses.only {α : Type} {σ : Equiv.Perm α} {v a b c : α}
    (ha : Uses σ v a) (hb : Uses σ v b) (hc : Uses σ v c) : a = b ∨ a = c ∨ b = c := by
  have hi : ∀ x y, σ x = σ y → x = y := fun _ _ heq => σ.injective heq
  unfold Uses at *
  grind

private def Valid (σ : Equiv.Perm (Vertex n m)) : Prop :=
  ∀ v, Near e v (σ v) ∧ ∀ k < 6, 0 < k → (σ ^ k) v ≠ v

variable {e} {σ : Equiv.Perm (Vertex n m)}

private theorem Valid.two (h : Valid e σ) (v : Vertex n m) :
    ∃ w z, w ≠ z ∧ Uses σ v w ∧ Uses σ v z ∧ Near e v w ∧ Near e v z := by
  refine ⟨σ v, σ.symm v, ?_, .inl rfl, .inr (σ.apply_symm_apply v), (h v).1, ?_⟩
  · intro he
    apply (h v).2 2 (by decide) (by decide)
    rw [pow_two, Equiv.Perm.mul_apply, he, σ.apply_symm_apply]
  · have hn := (h (σ.symm v)).1
    rw [σ.apply_symm_apply] at hn
    exact Or.symm hn

private theorem Valid.force (h : Valid e σ) (v a b : Vertex n m)
    (f : ∀ w, Near e v w → w = a ∨ w = b) : Uses σ v a ∧ Uses σ v b := by
  obtain ⟨w, z, hwz, hw, hz, nw, nz⟩ := h.two v
  rcases f w nw with rfl | rfl <;> rcases f z nz with rfl | rfl <;> grind

private theorem Valid.without (h : Valid e σ) (v a b c : Vertex n m)
    (f : ∀ w, Near e v w → w = a ∨ w = b ∨ w = c) (hc : ¬ Uses σ v c) :
    Uses σ v a ∧ Uses σ v b := by
  obtain ⟨w, z, hwz, hw, hz, nw, nz⟩ := h.two v
  have := f w nw
  have := f z nz
  grind

private theorem Valid.noFive (h : Valid e σ) (i : Slot n)
    (h12 : Uses σ (node i 1) (node i 2)) (h23 : Uses σ (node i 2) (node i 3))
    (h34 : Uses σ (node i 3) (node i 4)) (h45 : Uses σ (node i 4) (node i 5))
    (h51 : Uses σ (node i 5) (node i 1)) : False := by
  have hi : ∀ x y, σ x = σ y → x = y := fun _ _ heq => σ.injective heq
  apply (h (node i 1)).2 5 (by decide) (by decide)
  simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  unfold Uses node at *
  grind

private def Selected (e : Slot n → Fin m) (σ : Equiv.Perm (Vertex n m)) (i : Slot n) :=
  Uses σ (node i 8) (term (e i) 0)

-- Taking the element edge at 8 forces the link at 2. Conversely, an incoming link at 0
-- forces both chords: using 2-3 with the first chord would close 1-2-3-4-5-1.
private theorem propagate (h : Valid e σ) (i : Slot n) :
    (Selected e σ i → Uses σ (node i 2) (node (shift i) 0)) ∧
    (∀ j : Slot n, Uses σ (node i 0) (node j 2) → Selected e σ i) := by
  have h4 := h.force (node i 4) (node i 3) (node i 5) (by
    rintro (⟨x, l⟩ | ⟨j, l⟩) <;> simp +decide [Near, Arc, inside, node]; grind)
  have h9 := h.force (node i 9) (node i 0) (node i 8) (by
    rintro (⟨x, l⟩ | ⟨j, l⟩) <;> simp +decide [Near, Arc, inside, node]; grind)
  have h2 := h.without (node i 2) (node i 1) (node (shift i) 0) (node i 3) (by
    rintro (⟨x, l⟩ | ⟨j, l⟩) <;> simp +decide [Near, Arc, inside, node]; grind)
  have h3 := h.without (node i 3) (node i 4) (node i 7) (node i 2) (by
    rintro (⟨x, l⟩ | ⟨j, l⟩) <;> simp +decide [Near, Arc, inside, node]; grind)
  constructor
  · intro hs
    have h7 := h.without (node i 7) (node i 3) (node i 6) (node i 8) (by
      rintro (⟨x, l⟩ | ⟨j, l⟩) <;> simp +decide [Near, Arc, inside, node]; grind)
      (fun u => by simpa [node, term] using h9.2.symm.only hs u.symm)
    exact (h2 (fun u => by simpa [node] using h4.1.symm.only h7.1.symm u.symm)).2
  · intro j hu
    have h1 := h.without (node i 1) (node i 2) (node i 5) (node i 0) (by
      rintro (⟨x, l⟩ | ⟨j, l⟩) <;> simp +decide [Near, Arc, inside, node]; grind)
      (fun u => by simpa [node] using h9.1.symm.only hu u.symm)
    have h37 := (h3 (fun u => h.noFive i h1.1 u.symm h4.1.symm h4.2 h1.2.symm)).2
    have h6 := h.without (node i 6) (node i 7) (term (e i) 2) (node i 5) (by
      rintro (⟨x, l⟩ | ⟨k, l⟩) <;> simp +decide [Near, Arc, inside, node, term] <;> grind)
      (fun u => by simpa [node] using h4.2.symm.only h1.2.symm u.symm)
    exact (h.without (node i 8) (node i 9) (term (e i) 0) (node i 7) (by
      rintro (⟨x, l⟩ | ⟨k, l⟩) <;> simp +decide [Near, Arc, inside, node, term] <;> grind)
      (fun u => by simpa [node] using h37.symm.only h6.1.symm u.symm)).2

private theorem terminal (h : Valid e σ) (x : Fin m) :
    ∃! i : Slot n, Selected e σ i ∧ e i = x := by
  have hm := (h.force (term x 1) (term x 0) (term x 2) (by
    rintro (⟨y, l⟩ | ⟨i, l⟩) <;> simp +decide [Near, Arc, term]; grind)).1.symm
  have near (w) (hw : Near e (term x 0) w) :
      w = term x 1 ∨ ∃ i, w = node i 8 ∧ e i = x := by
    rcases w with ⟨y, l⟩ | ⟨i, l⟩ <;> simp +decide [Near, Arc, term, node] at hw ⊢ <;> grind
  obtain ⟨w, z, hwz, hw, hz, nw, nz⟩ := h.two (term x 0)
  have ex : ∃ i, Uses σ (term x 0) (node i 8) ∧ e i = x := by
    rcases near w nw with rfl | ⟨i, rfl, hi⟩
    · rcases near z nz with rfl | ⟨i, rfl, hi⟩
      · exact (hwz rfl).elim
      · exact ⟨i, hz, hi⟩
    · exact ⟨i, hw, hi⟩
  obtain ⟨i, hi, he⟩ := ex
  refine ⟨i, ⟨by rw [Selected, he]; exact hi.symm, he⟩, ?_⟩
  rintro j ⟨hj, hjx⟩
  rw [Selected, hjx] at hj
  simpa [term, node] using hm.only hj.symm hi

private theorem cover_of_factor (hf : Factor e) : Cover e := by
  obtain ⟨p, hp⟩ := hf
  have turn (i : Slot n) (hi : Selected e p i) : Selected e p (shift i) :=
    (propagate hp (shift i)).2 i ((propagate hp i).1 hi).symm
  have all (r : Fin n) (j k : Fin 3) (hj : Selected e p (r, j)) : Selected e p (r, k) := by
    have h : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 1 + 1 := by decide
    rcases h j k with rfl | rfl | rfl
    · exact hj
    · exact turn _ hj
    · exact turn _ (turn _ hj)
  refine ⟨fun r => Selected e p (r, 0), fun x => ?_⟩
  obtain ⟨⟨r, j⟩, ⟨hr, he⟩, hu⟩ := terminal hp x
  exact ⟨(r, j), ⟨all r j 0 hr, he⟩, fun i hi => hu i ⟨all i.1 0 i.2 hi.1, hi.2⟩⟩

/-! ### Labelling the vertices and emitting the edge list -/

private abbrev Output := PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance

private def label : Vertex n m ≃ Fin (m * 3 + n * 3 * 10) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

private def labels (p : Vertex n m × Vertex n m) : ℕ × ℕ := (label p.1, label p.2)

private abbrev labelled (e : Slot n → Fin m) : Output :=
  (m * 3 + n * 3 * 10, (arcs e).map labels)

private theorem labels_injective : Function.Injective (labels (n := n) (m := m)) := by
  intro p q h
  exact Prod.ext (label.injective (Fin.ext (congrArg Prod.fst h)))
    (label.injective (Fin.ext (congrArg Prod.snd h)))

private theorem mem_labelled (e : Slot n → Fin m) (v w : Vertex n m) :
    ((label v).val, (label w).val) ∈ (labelled e).2 ↔ Arc e v w := by
  rw [← mem_arcs]
  change labels (v, w) ∈ (arcs e).map labels ↔ _
  exact List.mem_map_of_injective labels_injective

private theorem labelled_wf (e : Slot n → Fin m) : WellFormed (labelled e) := by
  refine ⟨(arcs_nodup e).map labels_injective, ?_⟩
  intro p hp
  obtain ⟨⟨v, w⟩, hvw, rfl⟩ := List.mem_map.mp hp
  have ha := (mem_arcs e v w).mp hvw
  refine ⟨(label v).isLt, (label w).isLt, ?_, fun h =>
    arc_asymm e v w ha ((mem_labelled e w v).mp h)⟩
  intro he
  have eq : v = w := label.injective (Fin.ext he)
  subst w
  exact arc_asymm e v v ha ha

private theorem labelled_adj (e : Slot n → Fin m) (v w : Vertex n m) :
    (Graph (labelled e)).Adj (label v) (label w) ↔ Near e v w := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rw [mem_labelled e v w, mem_labelled e w v]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, Near]
  refine and_iff_right_of_imp ?_
  intro h eq
  subst w
  exact arc_asymm e v v (h.elim id id) (h.elim id id)

private theorem labelled_iff (e : Slot n → Fin m) :
    PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible (labelled e) ↔ Cover e := by
  rw [show Cover e ↔ Factor e from ⟨factor_of_cover e, cover_of_factor⟩]
  unfold PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible Factor
  let f := label (n := n) (m := m)
  rw [f.permCongrHom.surjective.exists]
  apply exists_congr
  intro p
  rw [f.surjective.forall]
  apply forall_congr'
  intro v
  simp only [← map_pow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    ne_eq, Equiv.apply_eq_iff_eq, f, labelled_adj]

private def gadgetId (m r j k : ℕ) := m * 3 + (k + 10 * (j + 3 * r))

private def emit (m r x j : ℕ) : List (ℕ × ℕ) :=
  let g := gadgetId m r j
  (inside.map (fun p => (p.1.val, p.2.val))).map (fun p => (g p.1, g p.2)) ++
    [(g 2, gadgetId m r (if decide (j = 2) then 0 else j + 1) 0),
      (g 8, 0 + 3 * x), (g 6, 2 + 3 * x)]

private def graphOf (m : ℕ) (rows : List (List ℕ)) : Output :=
  (m * 3 + rows.length * 3 * 10,
    (List.range m).flatMap (fun x => [(0 + 3 * x, 1 + 3 * x), (1 + 3 * x, 2 + 3 * x)]) ++
    rows.zipIdx.flatMap (fun r => r.1.zipIdx.flatMap (fun p => emit m r.2 p.1 p.2)))

private theorem zipIdx_fin {α : Type} (l : List α) (h : l.length = n) :
    l.zipIdx = (List.finRange n).map fun i => (l.get ⟨i.val, h.symm ▸ i.isLt⟩, i.val) := by
  subst n
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem graphOf_eq (h : ExactCoverBy3Sets.WellFormed a) :
    graphOf (3 * a.1) a.2 = labelled (element h) := by
  have hr : List.range (3 * a.1) = (List.finRange (3 * a.1)).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  unfold graphOf labelled arcs
  rw [List.map_append, List.map_flatMap, hr, List.flatMap_map, zipIdx_fin a.2 rfl,
    List.flatMap_map, List.map_flatMap, List.product, List.flatMap_assoc]
  congr 2
  apply congrArg (List.flatMap · _) -- pointwise on the rows
  funext r
  dsimp only
  rw [zipIdx_fin _ (h _ (List.get_mem a.2 r)).1, List.flatMap_map, List.flatMap_map]
  congr 1
  funext j
  have hj : (if decide (j.val = 2) then 0 else j.val + 1) = (j + 1).val := by
    fin_cases j <;> decide
  simp only [block, emit, List.map_map, List.map_append, List.map_cons, List.map_nil, hj]
  rfl

/-! ### Polynomial time on the binary encoding -/

open PolyRaw FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private def admissible (a : ExactCoverBy3SetsInstance) : Bool :=
  decide (a.1 < a.2.length + 1) && a.2.all fun l =>
    decide (l.length = 3) && decide l.Nodup && l.all fun x => decide (x < 3 * a.1)

private theorem admissible_iff : admissible a ↔
    a.1 ≤ a.2.length ∧ ExactCoverBy3Sets.WellFormed a := by
  simp [admissible, ExactCoverBy3Sets.WellFormed, and_assoc]

-- Bound the range even on malformed input. A binary universe size alone does not suffice.
private def universeSize (a : ExactCoverBy3SetsInstance) := if admissible a then 3 * a.1 else 0

private def reject : Output := (0, [(0, 0)])

private def reduce (a : ExactCoverBy3SetsInstance) : Output :=
  if admissible a then graphOf (universeSize a) a.2 else reject

private theorem reject_false : ¬ WellFormed reject := by
  unfold WellFormed reject
  decide

private theorem reduce_correct (a : ExactCoverBy3SetsInstance) :
    (ExactCoverBy3Sets.WellFormed a ∧ ExactCoverBy3SetsFeasible a) ↔
    WellFormed (reduce a) ∧
      PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible (reduce a) := by
  by_cases ha : admissible a
  · have hw := (admissible_iff.mp ha).2
    simp only [reduce, ha, ↓reduceIte, universeSize, graphOf_eq hw, labelled_wf, labelled_iff,
      hw, true_and, cover_iff hw]
  · rw [reduce, ite_eq_right ha]
    simp only [reject_false, false_and, iff_false]
    rintro ⟨hw, hc⟩
    exact ha (admissible_iff.mpr ⟨cover_bound ((cover_iff hw).mp hc), hw⟩)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem poly_all {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).all (p a) := by
  have bad := listFlatMap (f := fun a b => if p a b then [] else [false]) hl
    (hp.ite nil (const [false]))
  refine (((bad.comp length).pair (const 0)).comp natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  simp

private theorem poly_admissible : PolyRaw admissible := by
  have enc : PolyRaw fun l : List ℕ => bitEncode l := ⟨_, polyEncode, fun _ => rfl⟩
  have nd : PolyRaw fun l : List ℕ => decide l.Nodup :=
    (enc.comp (of_bits (BanksWinner.polyNodupRaw true polyId))).congr fun l =>
      BanksWinner.nodupRaw_nat (bitDecode_bitEncode l)
  refine boolOp (· && ·) ((fst.pair ((snd.comp length).comp succ)).comp natLt) ?_
  refine poly_all (l := fun a : ExactCoverBy3SetsInstance => a.2)
    (p := fun a l => decide (l.length = 3) && decide l.Nodup &&
      l.all fun x => decide (x < 3 * a.1)) snd ?_
  refine boolOp (· && ·) (boolOp (· && ·) (((snd.comp length).pair (const 3)).comp natEq)
    (snd.comp nd)) ?_
  exact poly_all (l := fun z : ExactCoverBy3SetsInstance × List ℕ => z.2)
    (p := fun z x => decide (x < 3 * z.1.1)) snd
    ((snd.pair ((const 3).natMul (fst.comp (fst.comp fst)))).comp natLt)

private theorem poly_id {u r j k : α → ℕ} (hu : PolyRaw u) (hr : PolyRaw r)
    (hj : PolyRaw j) (hk : PolyRaw k) : PolyRaw fun a => gadgetId (u a) (r a) (j a) (k a) :=
  (hu.natMul (const 3)).natAdd (hk.natAdd ((const 10).natMul (hj.natAdd ((const 3).natMul hr))))

private theorem poly_emit {u r x j : α → ℕ} (hu : PolyRaw u) (hr : PolyRaw r)
    (hx : PolyRaw x) (hj : PolyRaw j) : PolyRaw fun a => emit (u a) (r a) (x a) (j a) := by
  have g (k : ℕ) := poly_id hu hr hj (const k)
  have next := ((hj.pair (const 2)).comp natEq).ite (const 0) (hj.comp succ)
  have ports := cons ((g 2).pair (poly_id hu hr next (const 0)))
    (cons ((g 8).pair ((const 0).natAdd ((const 3).natMul hx)))
      ((g 6).pair ((const 2).natAdd ((const 3).natMul hx))).singleton)
  have links := listMap (h := fun _ : α => inside.map fun p => (p.1.val, p.2.val))
    (f := fun a p => (gadgetId (u a) (r a) (j a) p.1, gadgetId (u a) (r a) (j a) p.2))
    (const _) ((poly_id (fst.comp hu) (fst.comp hr) (fst.comp hj) snd_fst).pair
      (poly_id (fst.comp hu) (fst.comp hr) (fst.comp hj) snd_snd))
  exact links.append ports

private theorem poly_blocks {u : α → ℕ} {rows : α → List (List ℕ)}
    (hu : PolyRaw u) (hr : PolyRaw rows) : PolyRaw (fun a => (rows a).zipIdx.flatMap fun r =>
      r.1.zipIdx.flatMap fun p => emit (u a) r.2 p.1 p.2) := by
  have row := listFlatMapIdx (h := fun z : α × List ℕ × ℕ => z.2.1)
    (f := fun z p => emit (u z.1) z.2.2 p.1 p.2) snd_fst
    (poly_emit (fst.comp (fst.comp hu)) (fst.comp snd_snd) snd_fst snd_snd)
  exact listFlatMapIdx (f := fun a r => r.1.zipIdx.flatMap fun p => emit (u a) r.2 p.1 p.2) hr row

private theorem poly_graphOf {u : α → ℕ} {rows : α → List (List ℕ)}
    (hu : PolyRaw u) (hr : PolyRaw rows) (ran : PolyRaw fun a => List.range (u a)) :
    PolyRaw fun a => graphOf (u a) (rows a) := by
  have t (k : ℕ) : PolyRaw fun p : α × ℕ => k + 3 * p.2 :=
    (const k).natAdd ((const 3).natMul snd)
  have paths := listFlatMap (f := fun _ x => [(0 + 3 * x, 1 + 3 * x), (1 + 3 * x, 2 + 3 * x)])
    ran (cons ((t 0).pair (t 1)) ((t 1).pair (t 2)).singleton)
  exact pair ((hu.natMul (const 3)).natAdd
    (((hr.comp length).natMul (const 3)).natMul (const 10))) (paths.append (poly_blocks hu hr))

private theorem poly_reduce : PolyRaw reduce := by
  have hu : PolyRaw universeSize := poly_admissible.ite ((const 3).natMul fst) (const 0)
  have ran := hu.range (Polynomial.C 3 * Polynomial.X) fun a => by
    have hl := length_le_encode_list a.2
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, encode_prod, List.length_append]
    unfold universeSize
    split
    · rename_i ha
      have := (admissible_iff.mp ha).1
      omega
    · omega
  exact poly_admissible.ite (poly_graphOf hu snd ran) (const reject)

/-- **SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS for undirected graphs and parts of size
at least 6.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT13], comment (Papadimitriou);
Hell, Kirkpatrick, Kratochvíl and Kříž (1988). -/
public theorem satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphsUndirectedMinSix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoHamiltonianSubgraphsUndirectedMinSixDec := by
  apply ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  refine ⟨_, (decodeElim hc hd poly_reduce reject).comp polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  unfold exactCoverBy3SetsDec partitionIntoHamiltonianSubgraphsUndirectedMinSixDec
  rw [Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [reject_false]
  | some a =>
    classical
    constructor
    · exact fun h => decide_eq_true ((reduce_correct a).mp (of_decide_eq_true h))
    · exact fun h => decide_eq_true ((reduce_correct a).mpr (of_decide_eq_true h))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix
