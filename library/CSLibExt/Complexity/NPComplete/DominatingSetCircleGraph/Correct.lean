/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# From three colours to chords

Each vertex owns three consecutive ports. In the gap between each pair of consecutive ports
of a vertex put a triangle of chords. The middle chord (the guard) only meets the other two
chords of that triangle. Those two chords reach respectively the left and right ports. Thus
one choice per triangle can cover any two ports but not all three. The omitted port names the
colour. For every edge, link the two copies of each port with a chord. A link is dominated
exactly when at least one endpoint's port is covered, since the budget is exhausted on guards.

A spare vertex keeps the budget positive even for the empty graph. The edge index separates
endpoints at a common port, so repeated edges are harmless.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph.Reduction

open Cslib.Complexity.Karp

/-- Coordinate with major position `a` and tie breaker `i` between zero and `m` inclusive. -/
def pt (m a i : ℕ) := (m + 1) * a + i

/-- The three chords of slot `s`: left choice, guard, right choice, in that order. -/
def pick (m s j : ℕ) : ℕ × ℕ :=
  (pt m (7 * s + (if j = 0 then 0 else if j = 1 then 3 else 4)) 0,
   pt m (7 * s + (if j = 0 then 5 else if j = 1 then 6 else 9)) 0)

/-- Six chords, in two triangles, for vertex `v` of a graph with `m` edges. -/
def block (m v : ℕ) :=
  (List.range 2).flatMap fun b => (List.range 3).map fun j => pick m (3 * v + b) j

/-- Link the ports of colour `k` of two vertices `u < v`, for the edge at index `i`. -/
def link (m u v i k : ℕ) : ℕ × ℕ :=
  (pt m (7 * (3 * u + k) + 1) (i + 1), pt m (7 * (3 * v + k) + 1) (i + 1))

/-- The three links of the edge in position `i`, with endpoints sorted. -/
def links (es : List (ℕ × ℕ)) (i : ℕ) :=
  let e := es.getD i (0, 0)
  (List.range 3).map fun k => link es.length (min e.1 e.2) (max e.1 e.2) i k

/-- The chord instance for a graph on `n` vertices with edge list `es`. -/
def target (n : ℕ) (es : List (ℕ × ℕ)) : DominatingSetCircleGraphInstance :=
  ((List.range (n + 1)).flatMap (block es.length) ++ (List.range es.length).flatMap (links es),
    (n + 1) * 2)

private abbrev Good (n : ℕ) (es : List (ℕ × ℕ)) :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem major {m i : ℕ} (hi : i ≤ m) {a b : ℕ} (h : a < b) (j : ℕ) :
    pt m a i < pt m b j := by
  have := Nat.mul_le_mul_left (m + 1) h
  rw [Nat.mul_succ] at this
  unfold pt
  omega

private theorem pt_eq {m a b i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    pt m a i = pt m b j ↔ a = b ∧ i = j := by
  constructor
  · intro h
    have hab : a = b := by
      rcases lt_trichotomy a b with h' | h' | h'
      · exact ((major hi h' j).ne h).elim
      · exact h'
      · exact ((major hj h' i).ne h.symm).elim
    subst b
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem left_lt {m a b i : ℕ} (hi : i ≤ m) :
    pt m a 0 < pt m b i ↔ a < b ∨ (a = b ∧ 0 < i) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact iff_of_true (major (Nat.zero_le _) h _) (Or.inl h)
  · simp [pt]
  · exact iff_of_false (major hi h 0).not_gt (by omega)

private theorem right_lt {m a b i : ℕ} (hi : i ≤ m) : pt m a i < pt m b 0 ↔ a < b := by
  constructor
  · intro h
    by_contra! he
    have := Nat.mul_le_mul_left (m + 1) he
    unfold pt at h
    omega
  · exact fun h => major hi h _

private def ends (l : List (ℕ × ℕ)) := l.flatMap fun p => [p.1, p.2]

private theorem nodup_blocks (m n : ℕ) : (ends ((List.range n).flatMap (block m))).Nodup := by
  let offsets := [0, 5, 3, 6, 4, 9, 7, 12, 10, 13, 11, 16]
  have eq (v : ℕ) : ends (block m v) = offsets.map (fun a => pt m (21 * v + a) 0) := by
    simp [ends, block, List.range_succ, offsets, pick, Nat.mul_add, ← Nat.mul_assoc,
      Nat.add_assoc]
  unfold ends
  rw [List.flatMap_assoc, List.nodup_flatMap]
  constructor
  · intro v _
    rw [show (block m v).flatMap _ = _ from eq v]
    exact List.Nodup.map (fun a b h => Nat.add_left_cancel
      ((pt_eq (Nat.zero_le m) (Nat.zero_le m)).mp h).1) (by decide : offsets.Nodup)
  · apply List.nodup_range.imp
    intro v w h
    change List.Disjoint (ends (block m v)) (ends (block m w))
    rw [eq, eq, List.disjoint_iff_ne]
    intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have bd : ∀ z ∈ offsets, z ≤ 16 := by decide
    have := bd x hx
    have := bd y hy
    have := ((pt_eq (Nat.zero_le m) (Nat.zero_le m)).mp e).1
    omega

private theorem edge_info {es : List (ℕ × ℕ)} {n i : ℕ} (hb : Good n es) (hi : i < es.length) :
    let e := es.getD i (0, 0)
    min e.1 e.2 < max e.1 e.2 ∧ max e.1 e.2 < n := by
  rw [List.getD_eq_getElem _ _ hi]
  have := hb es[i] (List.getElem_mem hi)
  dsimp
  omega

private theorem ends_links {es : List (ℕ × ℕ)} {i a : ℕ} (ha : a ∈ ends (links es i)) :
    ∃ t, a = pt es.length t (i + 1) := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp ha
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem nodup_ends {n : ℕ} {es : List (ℕ × ℕ)} (hb : Good n es) :
    (ends (target n es).1).Nodup := by
  unfold target ends
  rw [List.flatMap_append, List.nodup_append]
  refine ⟨nodup_blocks _ _, ?_, ?_⟩
  · rw [List.flatMap_assoc, List.nodup_flatMap]
    constructor
    · intro i hi
      have hi := List.mem_range.mp hi
      have h := (edge_info hb hi).1
      rw [List.getD_eq_getElem _ _ hi] at h
      simp only [links, List.getD_eq_getElem _ _ hi]
      simp [List.range_succ, link,
        pt_eq (show i + 1 ≤ es.length from hi) (show i + 1 ≤ es.length from hi)]
      omega
    · apply List.nodup_range.imp_of_mem
      intro i j hi hj h
      change List.Disjoint (ends (links es i)) (ends (links es j))
      rw [List.disjoint_iff_ne]
      intro a ha b hb e
      obtain ⟨x, rfl⟩ := ends_links (es := es) (i := i) ha
      obtain ⟨y, rfl⟩ := ends_links (es := es) (i := j) hb
      exact h (Nat.succ.inj ((pt_eq (List.mem_range.mp hi) (List.mem_range.mp hj)).mp e).2)
  · intro a ha b hb e
    rw [List.flatMap_assoc] at hb
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hb
    obtain ⟨y, rfl⟩ := ends_links (es := es) (i := i) h
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact Nat.zero_ne_add_one _ ((pt_eq (Nat.zero_le _) (List.mem_range.mp hi)).mp e).2

private theorem wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (hb : Good n es) :
    WellFormed (target n es) := by
  refine ⟨?_, nodup_ends hb, by simp only [target]; omega, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, h'⟩ := List.mem_flatMap.mp hv
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h'
      simp only [pick, right_lt (Nat.zero_le _)]
      split_ifs <;> omega
    · obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp h
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp h'
      have hi := List.mem_range.mp hi
      have := (edge_info hb hi).1
      exact major hi (by omega) _
  · have len (vs : List ℕ) : (vs.flatMap (block es.length)).length = vs.length * 6 := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        have h : (block es.length v).length = 6 := rfl
        rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; omega
    simp only [target, List.length_append, len, List.length_range]
    omega

private def meets (p q : ℕ × ℕ) : Prop :=
  p = q ∨ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

private theorem meets_symm {p q : ℕ × ℕ} : meets p q → meets q p := by
  rintro (rfl | h | h)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem triangle (m s j k : ℕ) : meets (pick m s j) (pick m s k) := by
  simp only [meets, pick, Prod.mk.injEq, pt_eq (Nat.zero_le m) (Nat.zero_le m),
    right_lt (Nat.zero_le m), and_true]
  split_ifs <;> omega

private theorem guard {m s t j : ℕ} (h : meets (pick m s j) (pick m t 1)) : s = t := by
  simp only [meets, pick, Prod.mk.injEq, pt_eq (Nat.zero_le m) (Nat.zero_le m),
    right_lt (Nat.zero_le m), Nat.one_ne_zero, ite_false, ite_true, and_true] at h
  split_ifs at h <;> omega

private theorem port {m u v i : ℕ} (hu : u < v) (hi : i < m) (s j k : ℕ) :
    meets (pick m s j) (link m u v i k) ↔
      (j = 0 ∧ (s = 3 * u + k ∨ s = 3 * v + k)) ∨
      (j ≠ 0 ∧ j ≠ 1 ∧ (s + 1 = 3 * u + k ∨ s + 1 = 3 * v + k)) := by
  have hi' : i + 1 ≤ m := hi
  simp only [meets, pick, link, Prod.mk.injEq, pt_eq (Nat.zero_le m) hi',
    left_lt hi', right_lt hi']
  split_ifs <;> omega

-- Each vertex (including the spare one) has two slots, indexed by `Fin 2`.
local notation "Slot" n:max => Fin (n + 1) × Fin 2
private def pos {n : ℕ} (s : Slot n) := 3 * s.1.val + s.2.val

private theorem pos_inj {n : ℕ} : Function.Injective (pos (n := n)) := by
  intro s t h
  unfold pos at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem pick_mem {n : ℕ} {es : List (ℕ × ℕ)} (s : Slot n) (j : Fin 3) :
    pick es.length (pos s) j.val ∈ (target n es).1 :=
  List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨s.1.val, List.mem_range.mpr s.1.isLt,
    List.mem_flatMap.mpr ⟨s.2.val, List.mem_range.mpr s.2.isLt,
      List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩⟩⟩))

private theorem cases_chord {n : ℕ} {es : List (ℕ × ℕ)}
    {p : ℕ × ℕ} (hp : p ∈ (target n es).1) :
    (∃ s : Slot n, ∃ j : Fin 3, p = pick es.length (pos s) j.val) ∨
    ∃ e ∈ es, ∃ i < es.length, ∃ k < 3,
      p = link es.length (min e.1 e.2) (max e.1 e.2) i k := by
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨(⟨v, List.mem_range.mp hv⟩, ⟨b, List.mem_range.mp hb⟩),
      ⟨j, List.mem_range.mp hj⟩, rfl⟩
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hi := List.mem_range.mp hi
    refine .inr ⟨es.getD i (0, 0), ?_, i, hi, k, List.mem_range.mp hk, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

private theorem per_guard {n : ℕ} {es : List (ℕ × ℕ)} (hb : Good n es)
    {p : ℕ × ℕ} (hp : p ∈ (target n es).1) (s : Slot n)
    (h : meets p (pick es.length (pos s) 1)) : ∃ j : Fin 3, p = pick es.length (pos s) j := by
  rcases cases_chord hp with ⟨t, j, rfl⟩ | ⟨e, he, i, hi, k, _, rfl⟩
  · exact ⟨j, by rw [guard h]⟩
  · have := hb e he
    have hv : min e.1 e.2 < max e.1 e.2 := by omega
    have := (port hv hi _ _ _).mp (meets_symm h)
    omega

private theorem dominates_iff {l : List (ℕ × ℕ)} (hl : (ends l).Nodup)
    {D : Finset (Fin l.length)} : (circleGraph l).IsDominating ↑D ↔
      ∀ p ∈ l, ∃ d : D, meets (l.get d.val) p := by
  have hn : l.Nodup := by
    apply (List.nodup_flatMap.mp hl).2.imp
    intro a b h e
    subst b
    exact h (a := a.1) (by simp) (by simp)
  constructor
  · intro h p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    rcases h i with hi | ⟨j, hj, ha⟩
    · exact ⟨⟨i, hi⟩, .inl rfl⟩
    · exact ⟨⟨j, hj⟩, .inr ((SimpleGraph.fromRel_adj _ _ _).mp ha).2⟩
  · intro h i
    obtain ⟨⟨j, hj⟩, h⟩ := h (l.get i) (List.get_mem l i)
    by_cases e : j = i
    · subst j; exact .inl hj
    · exact .inr ⟨j, hj, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨e, h.resolve_left (mt hn.get_inj_iff.mp e)⟩⟩

private def Covers {n : ℕ} (es : List (ℕ × ℕ)) (f : Slot n → Fin 3) :=
  ∀ p ∈ (target n es).1, ∃ s, meets (pick es.length (pos s) (f s)) p

private theorem feasible_iff {n : ℕ} {es : List (ℕ × ℕ)} (hb : Good n es) :
    DominatingSetCircleGraphFeasible (target n es) ↔ ∃ f : Slot n → Fin 3, Covers es f := by
  classical
  let l := (target n es).1
  have card : Fintype.card (Slot n) = (target n es).2 := by
    simp [target, Fintype.card_prod]
  constructor
  · rintro ⟨D, hD, h⟩
    have hd := (dominates_iff (nodup_ends hb)).mp h
    have guards (s : Slot n) : ∃ d : D, ∃ j : Fin 3, l.get d.val = pick es.length (pos s) j := by
      obtain ⟨d, h⟩ := hd _ (pick_mem s 1)
      exact ⟨d, per_guard hb (List.get_mem l d.val) s h⟩
    choose d f hd' using guards
    have inj : Function.Injective d := by
      intro s t e
      apply pos_inj
      apply guard (m := es.length) (j := (f s).val)
      rw [← hd', e, hd']
      exact triangle _ _ _ _
    have bij := (Fintype.bijective_iff_injective_and_card d).mpr
      ⟨inj, le_antisymm (Fintype.card_le_of_injective d inj) (by simpa [card] using hD)⟩
    refine ⟨f, fun p hp => ?_⟩
    obtain ⟨a, ha⟩ := hd p hp
    obtain ⟨s, rfl⟩ := bij.2 a
    exact ⟨s, by rw [← hd']; exact ha⟩
  · rintro ⟨f, hf⟩
    choose d hd using fun s : Slot n => List.mem_iff_get.mp (pick_mem (es := es) s (f s))
    refine ⟨Finset.univ.image d, Finset.card_image_le.trans ?_,
      (dominates_iff (nodup_ends hb)).mpr ?_⟩
    · exact le_of_eq (Finset.card_univ.trans card)
    · intro p hp
      obtain ⟨s, h⟩ := hf p hp
      refine ⟨⟨d s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩, ?_⟩
      rw [← hd] at h
      exact h

private def choice {n : ℕ} (c : ℕ → Fin 3) (s : Slot n) : Fin 3 :=
  if s.2.val < (c s.1).val then 0 else 2

private theorem covers_choice {n : ℕ} {es : List (ℕ × ℕ)} (hb : Good n es)
    {c : ℕ → Fin 3} (hc : ColProper c es) : Covers (n := n) es (choice c) := by
  intro p hp
  rcases cases_chord hp with ⟨s, j, rfl⟩ | ⟨e, he, i, hi, k, hk, rfl⟩
  · exact ⟨s, triangle _ _ _ _⟩
  have := hb e he
  have hl : min e.1 e.2 < max e.1 e.2 := by omega
  obtain ⟨v, hv, hvk⟩ : ∃ v, (v = e.1 ∨ v = e.2) ∧ (c v).val ≠ k := by
    have hn := hc e he
    by_cases h : (c e.1).val = k
    · exact ⟨e.2, Or.inr rfl, fun h' => hn (Fin.ext (h.trans h'.symm))⟩
    · exact ⟨e.1, Or.inl rfl, h⟩
  by_cases h : k < (c v).val
  · refine ⟨(⟨v, by omega⟩, ⟨k, by omega⟩), (port hl hi _ _ _).mpr ?_⟩
    simp only [pos, choice, h, ite_true, Fin.val_zero]
    refine .inl ⟨trivial, ?_⟩
    omega
  · refine ⟨(⟨v, by omega⟩, ⟨k - 1, by omega⟩), (port hl hi _ _ _).mpr ?_⟩
    have h' : ¬ k - 1 < (c v).val := by omega
    simp only [pos, choice, h', ite_false]
    omega

private def omitted {n : ℕ} (f : Slot n → Fin 3) (v : ℕ) : Fin 3 :=
  if h : v < n + 1 then
    if f (⟨v, h⟩, 0) ≠ 0 then 0 else if f (⟨v, h⟩, 1) ≠ 2 then 2 else 1
  else 0

private theorem miss {n : ℕ} (f : Slot n → Fin 3) (s : Slot n) (v k : ℕ)
    (hk : k < 3) (he : (omitted f v).val = k) :
    ¬ ((f s).val = 0 ∧ pos s = 3 * v + k) ∧
    ¬ ((f s).val ≠ 0 ∧ (f s).val ≠ 1 ∧ pos s + 1 = 3 * v + k) := by
  by_cases h : s.1.val = v
  · subst v
    obtain ⟨a, b⟩ := s
    have h : b = 0 ∨ b = 1 := by omega
    rcases h with rfl | rfl <;>
      simp only [omitted, pos, dite_eq_left a.isLt, Fin.eta] at he ⊢ <;>
      split_ifs at he <;> omega
  · unfold pos
    omega

private theorem proper_of_covers {n : ℕ} {es : List (ℕ × ℕ)} (hb : Good n es)
    {f : Slot n → Fin 3} (hf : Covers es f) : ColProper (omitted f) es := by
  intro e he h
  have := hb e he
  have hl : min e.1 e.2 < max e.1 e.2 := by omega
  let k := (omitted f e.1).val
  have hk : k < 3 := (omitted f e.1).isLt
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem he
  have hm : link es.length (min e.1 e.2) (max e.1 e.2) i k ∈ (target n es).1 := by
    apply List.mem_append.mpr ∘ Or.inr
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [links, List.getD_eq_getElem _ _ hi, ei]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  obtain ⟨s, hs⟩ := hf _ hm
  have h₁ := miss f s e.1 k hk rfl
  have h₂ := miss f s e.2 k hk (congrArg Fin.val h.symm)
  have := (port hl hi _ _ _).mp hs
  omega

/-- On any loop-free edge list in range, the encoded chord instance has the same answer
as the unary three-colouring instance. -/
theorem target_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    dominatingSetCircleGraphDec (BitstringEncoding.bitEncode (target n es)) =
      col3Dec (encodeE n es) := by
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [dominatingSetCircleGraphDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed hb, true_and, feasible_iff hb]
  exact ⟨fun ⟨f, hf⟩ => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, omitted f,
    proper_of_covers hb hf⟩, fun ⟨_, c, hc⟩ => ⟨choice c, covers_choice hb hc⟩⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph.Reduction
