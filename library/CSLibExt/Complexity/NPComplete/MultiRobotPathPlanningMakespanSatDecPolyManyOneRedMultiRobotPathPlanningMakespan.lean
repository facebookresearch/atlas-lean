/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespanDefs
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Tactic.IntervalCases
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to multi-robot path planning with bounded makespan

`satDec_polyManyOneRed_multiRobotPathPlanningMakespan` reduces SAT to instances with
makespan bound three. In the first intermediate layer, each copy of a variable either keeps
its position or shifts one position around a cycle. Injectivity forces all copies to agree.
In the second intermediate layer, each clause robot selects an unoccupied position
corresponding to a satisfied literal. The distance between the outer layers forces
each robot to move forward at all three steps.

The construction starts from dense CNF-SAT. Polynomial-time scans and bounded loops
emit the graph and endpoints in the canonical instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev Slots := ℕ → ℕ → Option Bool

private def index (n r c : ℕ) := r * n + c
private def clause (n c : ℕ) := n * n + c
private def count (n : ℕ) := clause n n
private def next (n c : ℕ) := if c + 1 = n then 0 else c + 1
private def bit (b : Bool) : ℕ := if b then 1 else 0
private def first (n r c : ℕ) (b : Bool) := index n r (if b then next n c else c)
private def second (p : ℕ) (b : Bool) := 2 * p + bit b
private def vertex (t p : ℕ) := 4 * p + t
private def capacity (n : ℕ) := 8 * count n + 4

private theorem index_lt {n r c : ℕ} (hr : r < n) (hc : c < n) :
    index n r c < n * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  unfold index
  omega

private theorem index_inj {n r c s d : ℕ} (hc : c < n) (hd : d < n)
    (h : index n r c = index n s d) : r = s ∧ c = d := by
  have lt (a b x y : ℕ) (hab : a < b) (hx : x < n) :
      a * n + x < b * n + y := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at h
    omega
  have hrs : r = s := by
    rcases lt_trichotomy r s with hlt | he | hgt
    · exact False.elim ((lt r s c d hlt hc).ne h)
    · exact he
    · exact False.elim ((lt s r d c hgt hd).ne h.symm)
  subst s
  exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem index_surj {n p : ℕ} (hp : p < n * n) :
    ∃ r < n, ∃ c < n, index n r c = p := by
  have hn : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    simp [he] at hp
  refine ⟨p / n, (Nat.div_lt_iff_lt_mul hn).2 hp, p % n, Nat.mod_lt _ hn, ?_⟩
  simpa [index, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div p n

private theorem next_lt {n c : ℕ} (hc : c < n) : next n c < n := by
  unfold next
  split <;> omega

private theorem next_ne {n c : ℕ} (hn : 2 ≤ n) (_hc : c < n) : next n c ≠ c := by
  unfold next
  split <;> omega

private theorem next_inj {n c d : ℕ} (_hc : c < n) (_hd : d < n)
    (h : next n c = next n d) : c = d := by
  unfold next at h
  split at h <;> split at h <;> omega

private theorem first_lt {n r c : ℕ} (hr : r < n) (hc : c < n) (b : Bool) :
    first n r c b < n * n := by
  cases b
  · exact index_lt hr hc
  · exact index_lt hr (next_lt hc)

private theorem second_inj {p q : ℕ} {b d : Bool} (h : second p b = second q d) :
    p = q ∧ b = d := by
  cases b <;> cases d <;> simp [second, bit] at h ⊢ <;> omega

private theorem vertex_inj {t u p q : ℕ} (ht : t < 4) (hu : u < 4)
    (h : vertex t p = vertex u q) : t = u ∧ p = q := by
  unfold vertex at h
  omega

private theorem vertex_lt {n t p : ℕ} (ht : t < 4) (hp : p < 2 * count n + 1) :
    vertex t p < capacity n := by
  unfold vertex capacity
  omega

-- Each track records its robot number and its two intermediate slots.
private def variableTrack (n r c : ℕ) (b : Bool) : ℕ × ℕ × ℕ :=
  (index n r c, first n r c b, second (index n r c) b)

private def clauseTrack (n c s : ℕ) : ℕ × ℕ × ℕ := (clause n c, clause n c, s)

private def variableTracks (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun r => (List.range n).flatMap fun c =>
    [variableTrack n r c false, variableTrack n r c true]

private def clauseSlots (n : ℕ) (active : ℕ → Bool) (lit : Slots) (c : ℕ) : List ℕ :=
  if active c then
    (List.range n).filterMap fun r => (lit c r).map fun b => second (index n r c) (!b)
  else [second (clause n c) false]

private def allTracks (n : ℕ) (active : ℕ → Bool) (lit : Slots) : List (ℕ × ℕ × ℕ) :=
  variableTracks n ++ (List.range n).flatMap fun c =>
    (clauseSlots n active lit c).map (clauseTrack n c)

private def edge01 (p a : ℕ) : ℕ × ℕ := (vertex 0 p, vertex 1 a)
private def edge12 (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (vertex 1 t.2.1, vertex 2 t.2.2)
private def edge23 (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (vertex 2 t.2.2, vertex 3 t.1)

private def edges01 (n : ℕ) : List (ℕ × ℕ) :=
  (variableTracks n).map (fun t => edge01 t.1 t.2.1) ++
    (List.range n).map (fun c => edge01 (clause n c) (clause n c))

private def edges (n : ℕ) (active : ℕ → Bool) (lit : Slots) : List (ℕ × ℕ) :=
  let ts := allTracks n active lit
  (edges01 n ++ ts.map edge12) ++ ts.map edge23

private def endpoints (p : ℕ) : ℕ × ℕ := (vertex 0 p, vertex 3 p)

private def instanceOf (n : ℕ) (active : ℕ → Bool) (lit : Slots) :
    MultiRobotPathPlanningMakespanInstance :=
  (capacity n, edges n active lit, (List.range (count n)).map endpoints, 3)

private theorem in_variableTracks {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ variableTracks n ↔
      ∃ r < n, ∃ c < n, ∃ b, t = variableTrack n r c b := by
  simp only [variableTracks, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨r, hr, c, hc, h | h⟩
    · exact ⟨r, hr, c, hc, false, h⟩
    · exact ⟨r, hr, c, hc, true, h⟩
  · rintro ⟨r, hr, c, hc, b, rfl⟩
    exact ⟨r, hr, c, hc, by cases b <;> simp⟩

private theorem in_clauseSlots {n c s : ℕ} {active : ℕ → Bool} {lit : Slots} :
    s ∈ clauseSlots n active lit c ↔
      (active c = true ∧ ∃ r < n, ∃ b, lit c r = some b ∧ s = second (index n r c) (!b)) ∨
      (active c = false ∧ s = second (clause n c) false) := by
  cases h : active c <;> simp [clauseSlots, h, List.mem_filterMap, Option.map_eq_some_iff,
    eq_comm (a := s)]

private theorem in_allTracks {n : ℕ} {active : ℕ → Bool} {lit : Slots} {t : ℕ × ℕ × ℕ} :
    t ∈ allTracks n active lit ↔
      (∃ r < n, ∃ c < n, ∃ b, t = variableTrack n r c b) ∨
      (∃ c < n, ∃ s ∈ clauseSlots n active lit c, t = clauseTrack n c s) := by
  simp [allTracks, in_variableTracks, eq_comm (a := t)]

private theorem in_edges01 {n p a : ℕ} :
    edge01 p a ∈ edges01 n ↔
      (∃ r < n, ∃ c < n, ∃ b, p = index n r c ∧ a = first n r c b) ∨
      (∃ c < n, p = clause n c ∧ a = clause n c) := by
  simp only [edges01, List.mem_append, List.mem_map, in_variableTracks, List.mem_range]
  constructor
  · rintro (⟨_, ⟨r, hr, c, hc, b, rfl⟩, he⟩ | ⟨c, hc, he⟩)
    all_goals simp only [edge01, variableTrack, Prod.mk.injEq] at he
    · exact Or.inl ⟨r, hr, c, hc, b, (vertex_inj (by decide) (by decide) he.1).2.symm,
        (vertex_inj (by decide) (by decide) he.2).2.symm⟩
    · exact Or.inr ⟨c, hc, (vertex_inj (by decide) (by decide) he.1).2.symm,
        (vertex_inj (by decide) (by decide) he.2).2.symm⟩
  · rintro (⟨r, hr, c, hc, b, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩)
    · exact Or.inl ⟨_, ⟨r, hr, c, hc, b, rfl⟩, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩

private theorem endpoint_start (n : ℕ) (active : ℕ → Bool) (lit : Slots)
    (r : Fin (numRobots (instanceOf n active lit))) :
    start (instanceOf n active lit) r = vertex 0 r := by
  have hr : r.val < ((List.range (count n)).map endpoints).length := r.isLt
  change (((List.range (count n)).map endpoints)[r.val]'hr).1 = _
  rw [List.getElem_map, List.getElem_range]
  rfl

private theorem endpoint_goal (n : ℕ) (active : ℕ → Bool) (lit : Slots)
    (r : Fin (numRobots (instanceOf n active lit))) :
    goal (instanceOf n active lit) r = vertex 3 r := by
  have hr : r.val < ((List.range (count n)).map endpoints).length := r.isLt
  change (((List.range (count n)).map endpoints)[r.val]'hr).2 = _
  rw [List.getElem_map, List.getElem_range]
  rfl

private theorem numRobots_instanceOf (n : ℕ) (active : ℕ → Bool) (lit : Slots) :
    numRobots (instanceOf n active lit) = count n := by
  simp [numRobots, instanceOf]

private theorem first_choice {n r c : ℕ} (hn : 2 ≤ n) (hc : c < n)
    {b d : Bool} (h : first n r c b = first n r c d) : b = d := by
  have hne := next_ne hn hc
  cases b <;> cases d <;> simp [first, index] at h ⊢ <;> omega

private theorem variableTracks_nodup (n : ℕ) : (variableTracks n).Nodup := by
  let args := List.range n ×ˢ (List.range n ×ˢ [false, true])
  have ha : args.Nodup := List.nodup_range.product (List.nodup_range.product (by decide))
  have he : variableTracks n = args.map (fun a => variableTrack n a.1 a.2.1 a.2.2) := by
    simp [variableTracks, args, SProd.sprod, List.product, List.map_flatMap]
  rw [he]
  apply ha.map_on
  rintro ⟨r, c, b⟩ hx ⟨s, d, a⟩ hy h
  simp only [args, List.mem_product, List.mem_range] at hx hy
  have h' := second_inj (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h)
  obtain ⟨rfl, rfl⟩ := index_inj hx.2.1 hy.2.1 h'.1
  obtain rfl := h'.2
  rfl

private theorem variableTrack_eq_of_slot {n r c s d : ℕ} {b e : Bool}
    (hc : c < n) (hd : d < n)
    (h : (variableTrack n r c b).2.2 = (variableTrack n s d e).2.2) :
    r = s ∧ c = d ∧ b = e := by
  have ⟨hi, hb⟩ := second_inj h
  exact ⟨(index_inj hc hd hi).1, (index_inj hc hd hi).2, hb⟩

private theorem clauseSlots_nodup (n c : ℕ) (hc : c < n) (active : ℕ → Bool) (lit : Slots) :
    (clauseSlots n active lit c).Nodup := by
  unfold clauseSlots
  split
  · apply List.Nodup.filterMap
    · intro a b s ha hb
      obtain ⟨u, _, hu⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp ha)
      obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hb)
      exact (index_inj hc hc (second_inj (hu.trans hv.symm)).1).1
    · exact List.nodup_range
  · simp

private theorem allTracks_nodup (n : ℕ) (active : ℕ → Bool) (lit : Slots) :
    (allTracks n active lit).Nodup := by
  rw [allTracks, List.nodup_append]
  refine ⟨variableTracks_nodup n, ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨?_, (List.nodup_range : (List.range n).Nodup).pairwise_of_forall_ne ?_⟩
    · intro c hc
      exact (clauseSlots_nodup n c (List.mem_range.mp hc) active lit).map fun _ _ h =>
        congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
    · intro c _ d _ h t ht ht'
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨s', _, hs'⟩ := List.mem_map.mp ht'
      have he := congrArg (fun t : ℕ × ℕ × ℕ => t.1) hs'
      exact h (by simpa [clauseTrack, clause, eq_comm] using he)
  · intro t ht u hu h
    obtain ⟨r, hr, c, hc, b, rfl⟩ := in_variableTracks.mp ht
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hu
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hd
    have he : index n r c = clause n d := congrArg (fun t : ℕ × ℕ × ℕ => t.1) h
    have := index_lt hr hc
    unfold clause at he
    omega

private theorem track_bounds {n : ℕ} {active : ℕ → Bool} {lit : Slots} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ allTracks n active lit) :
    t.1 < count n ∧ t.2.1 < count n ∧ t.2.2 < 2 * count n + 1 := by
  have count_ge : n * n ≤ count n := Nat.le_add_right _ _
  have bound (p : ℕ) (b : Bool) (hp : p < count n) :
      second p b < 2 * count n + 1 := by cases b <;> simp [second, bit] <;> omega
  rcases in_allTracks.mp ht with ⟨r, hr, c, hc, b, rfl⟩ | ⟨c, hc, s, hs, rfl⟩
  · exact ⟨(index_lt hr hc).trans_le count_ge, (first_lt hr hc b).trans_le count_ge,
      bound _ _ ((index_lt hr hc).trans_le count_ge)⟩
  · have hp : clause n c < count n := Nat.add_lt_add_left hc _
    refine ⟨hp, hp, ?_⟩
    rcases in_clauseSlots.mp hs with ⟨_, r, hr, b, _, rfl⟩ | ⟨_, rfl⟩
    · exact bound _ _ ((index_lt hr hc).trans_le count_ge)
    · exact bound _ _ hp

private theorem track_eq_of_12 {n : ℕ} {active : ℕ → Bool} {lit : Slots} {t u : ℕ × ℕ × ℕ}
    (ht : t ∈ allTracks n active lit) (hu : u ∈ allTracks n active lit)
    (h₁ : t.2.1 = u.2.1) (h₂ : t.2.2 = u.2.2) : t = u := by
  rcases in_allTracks.mp ht with ⟨r, hr, c, hc, b, rfl⟩ | ⟨c, hc, s, hs, rfl⟩ <;>
    rcases in_allTracks.mp hu with ⟨q, hq, d, hd, a, rfl⟩ | ⟨d, hd, z, hz, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := variableTrack_eq_of_slot hc hd h₂
    rfl
  · change first n r c b = clause n d at h₁
    have := first_lt hr hc b
    unfold clause at h₁
    omega
  · change clause n c = first n q d a at h₁
    have := first_lt hq hd a
    unfold clause at h₁
    omega
  · simp only [clauseTrack, clause, Nat.add_right_inj] at h₁
    subst d
    cases h₂
    rfl

private theorem track_eq_of_23 {n : ℕ} {active : ℕ → Bool} {lit : Slots} {t u : ℕ × ℕ × ℕ}
    (ht : t ∈ allTracks n active lit) (hu : u ∈ allTracks n active lit)
    (h₁ : t.1 = u.1) (h₂ : t.2.2 = u.2.2) : t = u := by
  rcases in_allTracks.mp ht with ⟨r, hr, c, hc, b, rfl⟩ | ⟨c, hc, s, hs, rfl⟩ <;>
    rcases in_allTracks.mp hu with ⟨q, hq, d, hd, a, rfl⟩ | ⟨d, hd, z, hz, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := variableTrack_eq_of_slot hc hd h₂
    rfl
  · change index n r c = clause n d at h₁
    have := index_lt hr hc
    unfold clause at h₁
    omega
  · change clause n c = index n q d at h₁
    have := index_lt hq hd
    unfold clause at h₁
    omega
  · simp only [clauseTrack, clause, Nat.add_right_inj] at h₁
    subst d
    cases h₂
    rfl

private theorem edges01_nodup {n : ℕ} (hn : 2 ≤ n) : (edges01 n).Nodup := by
  rw [edges01, List.nodup_append]
  refine ⟨(variableTracks_nodup n).map_on ?_, List.nodup_range.map ?_, ?_⟩
  · intro t ht u hu h
    obtain ⟨r, hr, c, hc, b, rfl⟩ := in_variableTracks.mp ht
    obtain ⟨s, hs, d, hd, a, rfl⟩ := in_variableTracks.mp hu
    have hp := (vertex_inj (by decide) (by decide) (congrArg Prod.fst h)).2
    obtain ⟨rfl, rfl⟩ := index_inj hc hd hp
    have hf := (vertex_inj (by decide) (by decide) (congrArg Prod.snd h)).2
    obtain rfl := first_choice hn hc hf
    rfl
  · intro c d h
    have he := (vertex_inj (by decide) (by decide) (congrArg Prod.fst h)).2
    change clause n c = clause n d at he
    unfold clause at he
    omega
  · intro e he f hf h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨r, hr, c, hc, b, rfl⟩ := in_variableTracks.mp ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
    have he := (vertex_inj (by decide) (by decide) (congrArg Prod.fst h)).2
    change index n r c = clause n d at he
    have := index_lt hr hc
    unfold clause at he
    omega

private theorem edge_layers {n : ℕ} {active : ℕ → Bool} {lit : Slots} {e : ℕ × ℕ}
    (he : e ∈ edges n active lit) :
    ∃ k < 3, e.1 % 4 = k ∧ e.2 % 4 = k + 1 := by
  simp only [edges, List.mem_append] at he
  rcases he with (he | he) | he
  · simp only [edges01, List.mem_append] at he
    rcases he with he | he <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp he <;>
      exact ⟨0, by decide, by simp [edge01, vertex], by simp [edge01, vertex]⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact ⟨1, by decide, by simp [edge12, vertex], by simp [edge12, vertex]⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact ⟨2, by decide, by simp [edge23, vertex], by simp [edge23, vertex]⟩

private theorem edges_nodup {n : ℕ} (hn : 2 ≤ n) (active : ℕ → Bool) (lit : Slots) :
    (edges n active lit).Nodup := by
  unfold edges
  simp only [List.nodup_append]
  have ht := allTracks_nodup n active lit
  refine ⟨⟨edges01_nodup hn, ht.map_on ?_, ?_⟩, ht.map_on ?_, ?_⟩
  · intro a ha b hb h
    exact track_eq_of_12 ha hb
      (vertex_inj (by decide) (by decide) (congrArg Prod.fst h)).2
      (vertex_inj (by decide) (by decide) (congrArg Prod.snd h)).2
  · intro a ha b hb h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha <;>
      have he := congrArg Prod.fst h <;> simp [edge01, edge12, vertex] at he <;> omega
  · intro a ha b hb h
    exact track_eq_of_23 ha hb
      (vertex_inj (by decide) (by decide) (congrArg Prod.snd h)).2
      (vertex_inj (by decide) (by decide) (congrArg Prod.fst h)).2
  · intro a ha b hb h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    have he := congrArg Prod.fst h
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha <;>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha <;>
        simp [edge01, edge23, vertex] at he <;> omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      simp [edge12, edge23, vertex] at he
      omega

private theorem edge_bounds {n : ℕ} {active : ℕ → Bool} {lit : Slots} {e : ℕ × ℕ}
    (he : e ∈ edges n active lit) : e.1 < capacity n ∧ e.2 < capacity n := by
  simp only [edges, List.mem_append] at he
  rcases he with (he | he) | he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      have ⟨h₁, h₂, _⟩ := track_bounds (active := active) (lit := lit)
        (List.mem_append_left _ ht : t ∈ allTracks n active lit)
      exact ⟨vertex_lt (by decide) (by omega), vertex_lt (by decide) (by omega)⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      have h : clause n c < count n := Nat.add_lt_add_left (List.mem_range.mp hc) _
      exact ⟨vertex_lt (by decide) (by omega), vertex_lt (by decide) (by omega)⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have ⟨_, h₂, h₃⟩ := track_bounds ht
    exact ⟨vertex_lt (by decide) (by omega), vertex_lt (by decide) h₃⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have ⟨h₁, _, h₃⟩ := track_bounds ht
    exact ⟨vertex_lt (by decide) h₃, vertex_lt (by decide) (by omega)⟩

private theorem wellFormed_instanceOf {n : ℕ} (hn : 2 ≤ n)
    (active : ℕ → Bool) (lit : Slots) : WellFormed (instanceOf n active lit) := by
  refine ⟨⟨edges_nodup hn active lit, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    have ⟨h₁, h₂⟩ := edge_bounds he
    have ⟨k, hk, h₃, h₄⟩ := edge_layers he
    refine ⟨h₁, h₂, fun h => by rw [h] at h₃; omega, fun h => ?_⟩
    have ⟨j, hj, h₅, h₆⟩ := edge_layers h
    dsimp only at h₅ h₆
    omega
  · rintro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp ha
    exact ⟨vertex_lt (by decide) (by omega), vertex_lt (by decide) (by omega)⟩
  · simp only [instanceOf, List.map_map]
    exact List.nodup_range.map fun _ _ he => (vertex_inj (by decide) (by decide) he).2
  · simp only [instanceOf, List.map_map]
    exact List.nodup_range.map fun _ _ he => (vertex_inj (by decide) (by decide) he).2
  · rw [numRobots_instanceOf]
    change count n < capacity n
    unfold capacity
    omega

private def Satisfiable (n : ℕ) (active : ℕ → Bool) (lit : Slots) : Prop :=
  ∃ a : ℕ → Bool, ∀ c < n, active c = true →
    ∃ r < n, lit c r = some (a r)

private theorem edge_in {n : ℕ} {active : ℕ → Bool} {lit : Slots}
    {k p q : ℕ} (hk : k < 3) :
    (vertex k p, vertex (k + 1) q) ∈ edges n active lit ↔
      (k = 0 ∧ edge01 p q ∈ edges01 n) ∨
      (k = 1 ∧ ∃ t ∈ allTracks n active lit, t.2.1 = p ∧ t.2.2 = q) ∨
      (k = 2 ∧ ∃ t ∈ allTracks n active lit, t.2.2 = p ∧ t.1 = q) := by
  have byLayer (t u v w : ℕ) (ht : t < 4) (hu : u < 4)
      (h : vertex t v = vertex u w) := vertex_inj ht hu h
  constructor
  · intro h
    simp only [edges, List.mem_append] at h
    rcases h with (h | h) | h
    · have hzero : (vertex k p) % 4 = 0 := by
        rcases List.mem_append.mp h with hl | hr
        · obtain ⟨a, ha, he⟩ := List.mem_map.mp hl
          have hv := congrArg (fun e : ℕ × ℕ => e.1 % 4) he
          simpa [edge01, vertex] using hv.symm
        · obtain ⟨a, ha, he⟩ := List.mem_map.mp hr
          have hv := congrArg (fun e : ℕ × ℕ => e.1 % 4) he
          simpa [edge01, vertex] using hv.symm
      have hk' : k = 0 := by unfold vertex at hzero; omega
      subst k
      exact Or.inl ⟨rfl, h⟩
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
      have h₁ := byLayer _ _ _ _ (by decide) (by omega) (congrArg Prod.fst he)
      have h₂ := byLayer _ _ _ _ (by decide) (by omega) (congrArg Prod.snd he)
      exact Or.inr (Or.inl ⟨h₁.1.symm, t, ht, h₁.2, h₂.2⟩)
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
      have h₁ := byLayer _ _ _ _ (by decide) (by omega) (congrArg Prod.fst he)
      have h₂ := byLayer _ _ _ _ (by decide) (by omega) (congrArg Prod.snd he)
      exact Or.inr (Or.inr ⟨h₁.1.symm, t, ht, h₁.2, h₂.2⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, t, ht, rfl, rfl⟩ | ⟨rfl, t, ht, rfl, rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

private theorem track_of_walk {n p f s : ℕ} {active : ℕ → Bool} {lit : Slots}
    (h₀ : edge01 p f ∈ edges01 n)
    (h₁ : ∃ t ∈ allTracks n active lit, t.2.1 = f ∧ t.2.2 = s)
    (h₂ : ∃ t ∈ allTracks n active lit, t.2.2 = s ∧ t.1 = p) :
    (p, f, s) ∈ allTracks n active lit := by
  obtain ⟨u, hu, huf, hus⟩ := h₁
  obtain ⟨v, hv, hvs, hvp⟩ := h₂
  rcases in_edges01.mp h₀ with ⟨r, hr, c, hc, b, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩
  · have hsmall := index_lt hr hc
    have hf := first_lt hr hc b
    have uvar : ∃ x < n, ∃ y < n, ∃ d, u = variableTrack n x y d := by
      rcases in_allTracks.mp hu with h | ⟨z, hz, w, hw, rfl⟩
      · exact h
      · change clause n z = _ at huf
        unfold clause at huf
        omega
    have vvar : ∃ x < n, ∃ y < n, ∃ d, v = variableTrack n x y d := by
      rcases in_allTracks.mp hv with h | ⟨z, hz, w, hw, rfl⟩
      · exact h
      · change clause n z = _ at hvp
        unfold clause at hvp
        omega
    obtain ⟨x, hx, y, hy, d, rfl⟩ := uvar
    obtain ⟨x', hx', y', hy', d', rfl⟩ := vvar
    obtain ⟨rfl, rfl, rfl⟩ := variableTrack_eq_of_slot hy hy' (hus.trans hvs.symm)
    have hsnd : (variableTrack n x y d).2 = (first n r c b, s) :=
      Prod.ext huf hus
    have he : variableTrack n x y d = (index n r c, first n r c b, s) :=
      Prod.ext hvp hsnd
    exact he ▸ hu
  · rcases in_allTracks.mp hv with ⟨r, hr, d, hd, a, rfl⟩ | ⟨d, hd, w, hw, rfl⟩
    · change index n r d = clause n c at hvp
      have := index_lt hr hd
      unfold clause at hvp
      omega
    · change clause n d = clause n c at hvp
      have hd' : d = c := by simpa [clause] using hvp
      subst d
      change w = s at hvs
      subst w
      exact hv

private theorem slot_layer {t x : ℕ} (h : x % 4 = t) :
    vertex t (x / 4) = x := by
  unfold vertex
  omega

private theorem layers_of_plan {n : ℕ} {active : ℕ → Bool} {lit : Slots}
    {z : ℕ} (hz : z ≤ 3)
    {S : ℕ → Fin (numRobots (instanceOf n active lit)) → Fin (capacity n)}
    (hstart : ∀ r, (S 0 r : ℕ) = vertex 0 r)
    (hgoal : ∀ r, (S z r : ℕ) = vertex 3 r)
    (move : ∀ k < z, ∀ r,
      S (k + 1) r = S k r ∨ (Graph (instanceOf n active lit)).Adj (S k r) (S (k + 1) r))
    (r : Fin (numRobots (instanceOf n active lit))) :
    z = 3 ∧ ∀ k ≤ z, (S k r : ℕ) % 4 = k := by
  have step (k : ℕ) (hk : k < z) :
      (S (k + 1) r : ℕ) % 4 ≤ (S k r : ℕ) % 4 + 1 ∧
      (S k r : ℕ) % 4 ≤ (S (k + 1) r : ℕ) % 4 + 1 := by
    rcases move k hk r with he | he
    · rw [he]
      omega
    · change _ ∧ (_ ∈ edges n active lit ∨ _ ∈ edges n active lit) at he
      rcases he.2 with he | he <;> obtain ⟨j, hj, h₁, h₂⟩ := edge_layers he <;> dsimp only at h₁ h₂
      all_goals omega
  have hzero : (S 0 r : ℕ) % 4 = 0 := by simp [hstart, vertex]
  have hlast : (S z r : ℕ) % 4 = 3 := by simp [hgoal, vertex]
  have up (k : ℕ) (hk : k ≤ z) : (S k r : ℕ) % 4 ≤ k := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      have h := (step k (by omega)).1
      have h' := ih (by omega)
      omega
  have down (j : ℕ) (hj : j ≤ z) : 3 ≤ (S (z - j) r : ℕ) % 4 + j := by
    induction j with
    | zero => simp [hlast]
    | succ j ih =>
      have h := (step (z - (j + 1)) (by omega)).1
      have he : z - (j + 1) + 1 = z - j := by omega
      rw [he] at h
      have h' := ih (by omega)
      omega
  have h := up z le_rfl
  refine ⟨by omega, fun k hk => ?_⟩
  have h₁ := up k hk
  have h₂ := down (z - k) (by omega)
  have he : z - (z - k) = k := by omega
  rw [he] at h₂
  omega

private theorem collect_tracks {n : ℕ} (hn : 2 ≤ n) {active : ℕ → Bool} {lit : Slots}
    (h : MultiRobotPathPlanningMakespanFeasible (instanceOf n active lit)) :
    ∃ T : ℕ → ℕ × ℕ × ℕ, (∀ p < count n, (T p).1 = p ∧ T p ∈ allTracks n active lit) ∧
      (∀ p < count n, ∀ q < count n, (T p).2.1 = (T q).2.1 → p = q) ∧
      (∀ p < count n, ∀ q < count n, (T p).2.2 = (T q).2.2 → p = q) := by
  obtain ⟨z, hz, S, hs, hg, hi, hm⟩ := h
  have hcount := numRobots_instanceOf n active lit
  let robot (p : ℕ) (hp : p < count n) : Fin (numRobots (instanceOf n active lit)) :=
    ⟨p, by omega⟩
  have hs' r := (hs r).trans (endpoint_start n active lit r)
  have hg' r := (hg r).trans (endpoint_goal n active lit r)
  have hl r := layers_of_plan hz hs' hg' (fun k hk r => (hm k hk r).1) r
  have hz' := (hl (robot 0 (by unfold count clause; omega))).1
  subst z
  let pos (k : ℕ) (p : ℕ) := if hp : p < count n then (S k (robot p hp) : ℕ) / 4 else 0
  have hpv (k : ℕ) (hk : k ≤ 3) (p : ℕ) (hp : p < count n) :
      vertex k (pos k p) = (S k (robot p hp) : ℕ) := by
    simpa [pos, hp] using slot_layer ((hl (robot p hp)).2 k hk)
  have hi' (k : ℕ) (hk : k ≤ 3) (p q : ℕ) (hp : p < count n) (hq : q < count n)
      (he : pos k p = pos k q) : p = q := by
    have h' := congrArg (vertex k) he
    rw [hpv k hk p hp, hpv k hk q hq] at h'
    exact congrArg Fin.val (hi k hk (Fin.ext h'))
  refine ⟨fun p => (p, pos 1 p, pos 2 p), ?_, fun p hp q hq => hi' 1 (by decide) p q hp hq,
    fun p hp q hq => hi' 2 (by decide) p q hp hq⟩
  intro p hp
  have hf (k : ℕ) (hk : k < 3) :
      ((S k (robot p hp) : ℕ), (S (k + 1) (robot p hp) : ℕ)) ∈ edges n active lit := by
    have h₁ := (hl (robot p hp)).2 k (by omega)
    have h₂ := (hl (robot p hp)).2 (k + 1) (by omega)
    rcases (hm k hk (robot p hp)).1 with h | h
    · rw [h] at h₂
      omega
    · change _ ∧ (_ ∈ edges n active lit ∨ _ ∈ edges n active lit) at h
      rcases h.2 with h | h
      · exact h
      · obtain ⟨j, hj, he₁, he₂⟩ := edge_layers h
        dsimp only at he₁ he₂
        omega
  refine ⟨rfl, track_of_walk ?_ ?_ ?_⟩
  · have h := hf 0 (by decide)
    rw [hs', ← hpv 1 (by decide) p hp] at h
    exact ((edge_in (by decide : 0 < 3)).mp h).resolve_right (by simp) |>.2
  · have h := hf 1 (by decide)
    rw [← hpv 1 (by decide) p hp, ← hpv 2 (by decide) p hp] at h
    simpa using (edge_in (by decide : 1 < 3)).mp h
  · have h := hf 2 (by decide)
    rw [hg', ← hpv 2 (by decide) p hp] at h
    simpa using (edge_in (by decide : 2 < 3)).mp h

private theorem satisfy_of_feasible {n : ℕ} (hn : 2 ≤ n) {active : ℕ → Bool} {lit : Slots}
    (h : MultiRobotPathPlanningMakespanFeasible (instanceOf n active lit)) :
    Satisfiable n active lit := by
  classical
  obtain ⟨T, ht, hi₁, hi₂⟩ := collect_tracks hn h
  have bound {r c : ℕ} (hr : r < n) (hc : c < n) : index n r c < count n :=
    (index_lt hr hc).trans_le (Nat.le_add_right _ _)
  have var (r c : ℕ) (hr : r < n) (hc : c < n) :
      ∃ b, T (index n r c) = variableTrack n r c b := by
    obtain ⟨hp, hp'⟩ := ht _ (bound hr hc)
    rcases in_allTracks.mp hp' with ⟨x, hx, y, hy, b, h⟩ | ⟨y, hy, s, hys, h⟩
    · rw [h] at hp
      obtain ⟨rfl, rfl⟩ := index_inj hy hc hp
      exact ⟨b, h⟩
    · rw [h] at hp
      change clause n y = index n r c at hp
      have := index_lt hr hc
      unfold clause at hp
      omega
  let b (r c : ℕ) : Bool :=
    if h : r < n ∧ c < n then (var r c h.1 h.2).choose else false
  have hb (r c : ℕ) (hr : r < n) (hc : c < n) :
      T (index n r c) = variableTrack n r c (b r c) := by
    simpa [b, hr, hc] using (var r c hr hc).choose_spec
  have propagate (r c : ℕ) (hr : r < n) (hc : c < n) (htrue : b r c = true) :
      b r (next n c) = true := by
    by_contra! hfalse
    have hfalse : b r (next n c) = false := by simpa using hfalse
    have he := hi₁ _ (bound hr hc) _ (bound hr (next_lt hc))
      (by rw [hb _ _ hr hc, hb _ _ hr (next_lt hc), htrue, hfalse]; rfl)
    exact next_ne hn hc (index_inj hc (next_lt hc) he).2.symm
  have fixed (r c : ℕ) (hr : r < n) (hc : c < n) : b r c = b r 0 := by
    have up (j : ℕ) (hj : j < n) (h0 : b r 0 = true) : b r j = true := by
      induction j with
      | zero => exact h0
      | succ j ih =>
        have h := propagate r j hr (by omega) (ih (by omega))
        rwa [next, ite_eq_right (by omega)] at h
    have down (j : ℕ) (hj : j < n) (htrue : b r (n - 1 - j) = true) :
        b r 0 = true := by
      induction j with
      | zero =>
        have h := propagate r (n - 1) hr (by omega) (by simpa using htrue)
        rwa [next, ite_eq_left (by omega)] at h
      | succ j ih =>
        apply ih (by omega)
        have h := propagate r (n - 1 - (j + 1)) hr (by omega) htrue
        rwa [next, ite_eq_right (by omega), (by omega : n - 1 - (j + 1) + 1 = n - 1 - j)] at h
    have h₁ : b r c = true → b r 0 = true := fun h =>
      down (n - 1 - c) (by omega) (by rwa [(by omega : n - 1 - (n - 1 - c) = c)])
    exact Bool.eq_iff_iff.mpr ⟨h₁, up c hc⟩
  refine ⟨fun r => b r 0, fun c hc ha => ?_⟩
  have hc' : clause n c < count n := Nat.add_lt_add_left hc _
  obtain ⟨he, hm⟩ := ht _ hc'
  rcases in_allTracks.mp hm with ⟨r, hr, d, hd, v, hh⟩ | ⟨d, hd, s, hs, hh⟩
  · rw [hh] at he
    change index n r d = clause n c at he
    have := index_lt hr hd
    unfold clause at he
    omega
  · have hd' : d = c := by rw [hh] at he; simpa [clauseTrack, clause] using he
    subst d
    rcases in_clauseSlots.mp hs with ⟨_, r, hr, v, hv, rfl⟩ | ⟨ha', _⟩
    · refine ⟨r, hr, ?_⟩
      have hn' : b r c ≠ !v := by
        intro heq
        have h := hi₂ _ (bound hr hc) _ hc' (by rw [hb _ _ hr hc, hh, heq]; rfl)
        have := index_lt hr hc
        unfold clause at h
        omega
      have hb' : b r c = v := by cases v <;> cases hbc : b r c <;> simp_all
      change lit c r = some (b r 0)
      rwa [← fixed r c hr hc, hb']
    · simp [ha] at ha'

private def route (t : ℕ × ℕ × ℕ) (k : ℕ) : ℕ :=
  if k = 0 then vertex 0 t.1 else if k = 1 then vertex 1 t.2.1
  else if k = 2 then vertex 2 t.2.2 else vertex 3 t.1

private theorem feasible_of_tracks {n : ℕ} {active : ℕ → Bool} {lit : Slots}
    (T : ℕ → ℕ × ℕ × ℕ)
    (ht : ∀ p < count n, (T p).1 = p ∧ T p ∈ allTracks n active lit)
    (hi₁ : ∀ p < count n, ∀ q < count n, (T p).2.1 = (T q).2.1 → p = q)
    (hi₂ : ∀ p < count n, ∀ q < count n, (T p).2.2 = (T q).2.2 → p = q) :
    MultiRobotPathPlanningMakespanFeasible (instanceOf n active lit) := by
  have bound (r : Fin (numRobots (instanceOf n active lit))) : (r : ℕ) < count n := by
    simpa only [numRobots_instanceOf] using r.isLt
  let S (k : ℕ) (r : Fin (numRobots (instanceOf n active lit))) :
      Fin (capacity n) := ⟨route (T r) k, by
        obtain ⟨hp, ha, hs⟩ := track_bounds (ht r (bound r)).2
        unfold route
        split_ifs <;> exact vertex_lt (by decide) (by omega)⟩
  refine ⟨3, le_rfl, S, ?_, ?_, ?_, ?_⟩
  · intro r
    simp [S, route, endpoint_start, (ht r (bound r)).1]
  · intro r
    simp [S, route, endpoint_goal, (ht r (bound r)).1]
  · intro k hk r s he
    have h := congrArg Fin.val he
    change route (T r) k = route (T s) k at h
    have h' := (ht r (bound r)).1
    have h'' := (ht s (bound s)).1
    interval_cases k
    · exact Fin.ext (h'.symm.trans ((vertex_inj (by decide) (by decide) h).2.trans h''))
    · exact Fin.ext (hi₁ _ (bound r) _ (bound s) (vertex_inj (by decide) (by decide) h).2)
    · exact Fin.ext (hi₂ _ (bound r) _ (bound s) (vertex_inj (by decide) (by decide) h).2)
    · exact Fin.ext (h'.symm.trans ((vertex_inj (by decide) (by decide) h).2.trans h''))
  · intro k hk r
    have htrack := (ht r (bound r)).2
    have hstep : (route (T r) k, route (T r) (k + 1)) ∈ edges n active lit := by
      interval_cases k
      · apply (edge_in (by decide : 0 < 3)).mpr
        refine Or.inl ⟨rfl, in_edges01.mpr ?_⟩
        rcases in_allTracks.mp htrack with ⟨u, hu, c, hc, b, he⟩ | ⟨c, hc, s, hs, he⟩
        · rw [he]
          exact Or.inl ⟨u, hu, c, hc, b, rfl, rfl⟩
        · rw [he]
          exact Or.inr ⟨c, hc, rfl, rfl⟩
      · exact (edge_in (by decide : 1 < 3)).mpr (Or.inr (Or.inl ⟨rfl, T r, htrack, rfl, rfl⟩))
      · exact (edge_in (by decide : 2 < 3)).mpr (Or.inr (Or.inr ⟨rfl, T r, htrack, rfl, rfl⟩))
    have hne (s : Fin (numRobots (instanceOf n active lit))) : S k s ≠ S (k + 1) r := by
      intro h
      have hv := congrArg Fin.val h
      change route (T s) k = route (T r) (k + 1) at hv
      interval_cases k <;> have := (vertex_inj (by decide) (by decide) hv).1 <;> omega
    exact ⟨Or.inr ⟨hne r, Or.inl hstep⟩, fun _ => .free r (hne r) (fun s _ => hne s)⟩

private def GoodTrack (n : ℕ) (active : ℕ → Bool) (lit : Slots) (a : ℕ → Bool)
    (t : ℕ × ℕ × ℕ) : Prop :=
  (∃ r < n, ∃ c < n, t = variableTrack n r c (a r)) ∨
  (∃ c < n, (active c = true ∧ ∃ r < n, lit c r = some (a r) ∧
      t = clauseTrack n c (second (index n r c) (!(a r)))) ∨
    (active c = false ∧ t = clauseTrack n c (second (clause n c) false)))

private theorem good_mem {n : ℕ} {active : ℕ → Bool} {lit : Slots} {a : ℕ → Bool}
    {t : ℕ × ℕ × ℕ} (h : GoodTrack n active lit a t) : t ∈ allTracks n active lit := by
  apply in_allTracks.mpr
  rcases h with ⟨r, hr, c, hc, rfl⟩ | ⟨c, hc, ⟨ha, r, hr, hl, rfl⟩ | ⟨ha, rfl⟩⟩
  · exact Or.inl ⟨r, hr, c, hc, a r, rfl⟩
  · exact Or.inr ⟨c, hc, _, in_clauseSlots.mpr (Or.inl ⟨ha, r, hr, a r, hl, rfl⟩), rfl⟩
  · exact Or.inr ⟨c, hc, _, in_clauseSlots.mpr (Or.inr ⟨ha, rfl⟩), rfl⟩

private theorem good_first {n : ℕ} {active : ℕ → Bool} {lit : Slots} {a : ℕ → Bool}
    {t u : ℕ × ℕ × ℕ} (ht : GoodTrack n active lit a t) (hu : GoodTrack n active lit a u)
    (h : t.2.1 = u.2.1) : t.1 = u.1 := by
  rcases ht with ⟨r, hr, c, hc, rfl⟩ | ⟨c, hc, ht⟩ <;>
    rcases hu with ⟨s, hs, d, hd, rfl⟩ | ⟨d, hd, hu⟩
  · change first n r c (a r) = first n s d (a s) at h
    have bound (c : ℕ) (hc : c < n) (b : Bool) : (if b then next n c else c) < n := by
      split <;> first | assumption | exact next_lt hc
    obtain ⟨rfl, he⟩ := index_inj (bound c hc (a r)) (bound d hd (a s)) h
    have hcd : c = d := by
      cases ha : a r
      · simpa [ha] using he
      · exact next_inj hc hd (by simpa [ha] using he)
    subst d
    rfl
  · rcases hu with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
      change first n r c (a r) = clause n d at h <;>
      have := first_lt hr hc (a r) <;> unfold clause at h <;> omega
  · rcases ht with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
      change clause n c = first n s d (a s) at h <;>
      have := first_lt hs hd (a s) <;> unfold clause at h <;> omega
  · rcases ht with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hu with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact h

private theorem good_second {n : ℕ} {active : ℕ → Bool} {lit : Slots} {a : ℕ → Bool}
    {t u : ℕ × ℕ × ℕ} (ht : GoodTrack n active lit a t) (hu : GoodTrack n active lit a u)
    (h : t.2.2 = u.2.2) : t.1 = u.1 := by
  have apart {r c d : ℕ} (hr : r < n) (hc : c < n)
      (h : index n r c = clause n d) : False := by
    have := index_lt hr hc
    unfold clause at h
    omega
  have opposite (b : Bool) : b ≠ !b := by cases b <;> decide
  rcases ht with ⟨r, hr, c, hc, rfl⟩ | ⟨c, hc, ⟨ha, r, hr, hl, rfl⟩ | ⟨ha, rfl⟩⟩ <;>
    rcases hu with ⟨s, hs, d, hd, rfl⟩ | ⟨d, hd, ⟨hb, s, hs, hl', rfl⟩ | ⟨hb, rfl⟩⟩
  · exact (second_inj h).1
  · obtain ⟨rfl, _⟩ := index_inj hc hd (second_inj h).1
    exact (opposite _ (second_inj h).2).elim
  · exact (apart hr hc (second_inj h).1).elim
  · obtain ⟨rfl, _⟩ := index_inj hc hd (second_inj h).1
    exact (opposite _ (second_inj h).2.symm).elim
  · have hcd := (index_inj hc hd (second_inj h).1).2
    subst d
    rfl
  · exact (apart hr hc (second_inj h).1).elim
  · exact (apart hs hd (second_inj h).1.symm).elim
  · exact (apart hs hd (second_inj h).1.symm).elim
  · exact (second_inj h).1

private theorem feasible_of_satisfy {n : ℕ} {active : ℕ → Bool} {lit : Slots}
    (h : Satisfiable n active lit) :
    MultiRobotPathPlanningMakespanFeasible (instanceOf n active lit) := by
  classical
  obtain ⟨a, ha⟩ := h
  have track (p : ℕ) (hp : p < count n) :
      ∃ t, t.1 = p ∧ GoodTrack n active lit a t := by
    by_cases he : p < n * n
    · obtain ⟨r, hr, c, hc, rfl⟩ := index_surj he
      exact ⟨variableTrack n r c (a r), rfl, Or.inl ⟨r, hr, c, hc, rfl⟩⟩
    · let c := p - n * n
      have hc : c < n := by unfold c; change p < n * n + n at hp; omega
      have hp' : clause n c = p := by unfold clause c; omega
      cases h' : active c
      · exact ⟨clauseTrack n c (second (clause n c) false), hp',
          Or.inr ⟨c, hc, Or.inr ⟨h', rfl⟩⟩⟩
      · obtain ⟨r, hr, hl⟩ := ha c hc h'
        exact ⟨clauseTrack n c (second (index n r c) (!(a r))), hp',
          Or.inr ⟨c, hc, Or.inl ⟨h', r, hr, hl, rfl⟩⟩⟩
  let T (p : ℕ) : ℕ × ℕ × ℕ := if hp : p < count n then (track p hp).choose else (0, 0, 0)
  have hT (p : ℕ) (hp : p < count n) : (T p).1 = p ∧ GoodTrack n active lit a (T p) := by
    simpa [T, hp] using (track p hp).choose_spec
  refine feasible_of_tracks T (fun p hp => ⟨(hT p hp).1, good_mem (hT p hp).2⟩) ?_ ?_
  · intro p hp q hq h
    simpa only [(hT p hp).1, (hT q hq).1] using good_first (hT p hp).2 (hT q hq).2 h
  · intro p hp q hq h
    simpa only [(hT p hp).1, (hT q hq).1] using good_second (hT p hp).2 (hT q hq).2 h

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Computability (encodeNat decodeNat decode_encodeNat)
open Cslib.Complexity.DenseSAT (Clause decodeAux decodeCNF length_le_of_mem_decodeAux)

-- A counter with framed input length n reserves n * q(n) bits for future output.
-- Dropping one counter bit releases room for the entire next block.
private def rangeState (q : Polynomial ℕ) (todo x out : Bits) : Bits :=
  let n := (delimit todo ++ x).length
  delimit todo ++ (delimit x ++ (delimit (List.replicate (n * q.eval n) false) ++ out))

private theorem polyRangeState (q : Polynomial ℕ) {t x out : Bits → Bits}
    (ht : IsPolyTime t) (hx : IsPolyTime x) (ho : IsPolyTime out) :
    IsPolyTime fun s => rangeState q (t s) (x s) (out s) := by
  have pad := (polyPack ht hx).comp (polySize (Polynomial.X * q))
  simpa only [rangeState, Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] using
    polyPack ht (polyPack hx (polyPack pad ho))

private theorem polyRange {f : Bits → ℕ → Bits} {m : Bits → Bits}
    (hm : IsPolyTime m) (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (m s).length).flatMap (f s) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let emit (s : Bits) :=
    let tail := (firstFrame s).tail
    let x := firstFrame (afterFrame s)
    let out := afterFrame (afterFrame (afterFrame s))
    rangeState q tail x (f x tail.length ++ out)
  have ht := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have ho := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have block : IsPolyTime fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack ht hx).comp hf
  have hemit : IsPolyTime emit := polyRangeState q ht hx (polyAppend block ho)
  let step (s : Bits) := if decide (s.length ≤ (emit s).length) then s else emit s
  have ident : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hstep : IsPolyTime step :=
    polyIte ((polyPair hemit ident).comp polyLengthLe) ident hemit
  have hiter := hstep.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, step, decide_eq_true_eq]
    split <;> omega)
  have emit_state (t x out : Bits) : emit (rangeState q t x out) =
      rangeState q t.tail x (f x t.tail.length ++ out) := by simp [emit, rangeState]
  have run (t x out : Bits) (j : ℕ) (hj : t.length ≤ j) :
      step^[j] (rangeState q t x out) =
        rangeState q [] x ((List.range t.length).flatMap (f x) ++ out) := by
    induction t generalizing j out with
    | nil =>
      simp only [List.length_nil, List.range_zero, List.flatMap_nil, List.nil_append]
      apply Function.iterate_fixed
      have hle : (rangeState q [] x out).length ≤
          (rangeState q [] x (f x 0 ++ out)).length := by
        simp [rangeState, List.length_append, Nat.add_assoc]
      simp only [step, emit_state, List.tail_nil, List.length_nil, decide_eq_true_eq, hle, ite_true]
    | cons b t ih =>
      cases j with
      | zero => simp at hj
      | succ j =>
        let n := (delimit t ++ x).length
        let n' := (delimit (b :: t) ++ x).length
        have hd : n' = n + 2 := by simp [n', n, length_delimit]; omega
        have hb : (f x t.length).length ≤ q.eval n := by
          simpa only [afterFrame_delimit, firstFrame_delimit, n] using hq (delimit t ++ x)
        have paid : n * q.eval n + (f x t.length).length ≤ n' * q.eval n' := calc
          _ ≤ n * q.eval n + 2 * q.eval n := by omega
          _ = n' * q.eval n := by rw [hd, Nat.add_mul]
          _ ≤ n' * q.eval n' := Nat.mul_le_mul_left _ (TM2Composition.eval_mono q (by omega))
        have hlt : (rangeState q t x (f x t.length ++ out)).length <
            (rangeState q (b :: t) x out).length := by
          dsimp only [n, n'] at paid
          simp only [rangeState, List.length_append, length_delimit, List.length_cons,
            List.length_replicate] at paid ⊢
          omega
        have hs : step (rangeState q (b :: t) x out) =
            rangeState q t x (f x t.length ++ out) := by
          simp only [step, emit_state, List.tail_cons, decide_eq_true_eq, hlt.not_ge, ite_false]
        rw [Function.iterate_succ_apply, hs, ih _ _ (by simpa using hj)]
        simp [List.range_succ, List.flatMap_append, List.append_assoc]
  have hi := polyRangeState q hm ident (polyConst [])
  convert (hi.comp hiter).comp ho using 1
  funext x
  simp only [Function.comp_apply, id_eq]
  rw [run]
  · simp [rangeState]
  · simp only [length_bitEncode_bits, rangeState, List.length_append, length_delimit]
    omega

private def word (s : Option Bool) : Bits :=
  match s with
  | none => []
  | some b => [true, b]

private def slotWord (s : Option Bool) : Bits :=
  (delimit (word s)).flatMap fun b => [true, b]

private def denseStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, slotWord none)
  | some true, b => (none, slotWord (some (!b)))

-- The final delimiter closes a sentinel frame. The decoder ignores that frame, including
-- any slots after the last complete clause.
private def framed : Bits → Bits := scan denseStep (fun _ => [false]) none

private def clauseWord (c : Cslib.Complexity.DenseSAT.Clause) : Bits :=
  c.flatMap (delimit ∘ word)

private theorem delimit_end (s : Bits) :
    delimit s = s.flatMap (fun b => [true, b]) ++ [false] := by
  simpa only [List.append_nil, delimit] using FrameMap.delimit_append s []

private theorem framed_spec (x : Bits) :
    ∃ tail : Cslib.Complexity.DenseSAT.Clause,
      framed x = (Cslib.Complexity.DenseSAT.decodeCNF x ++ [tail]).flatMap
        (delimit ∘ clauseWord) := by
  have scanSpec (x : Bits) (c : Clause) : ∃ tail : Clause,
      (clauseWord c.reverse).flatMap (fun b => [true, b]) ++ framed x =
        (decodeAux x c ++ [tail]).flatMap (delimit ∘ clauseWord) := by
    induction x, c using decodeAux.induct with
    | case1 x c ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t, ?_⟩
      have ht' : framed x = (decodeAux x [] ++ [t]).flatMap (delimit ∘ clauseWord) := by
        simpa [clauseWord] using ht
      rw [decodeAux, List.cons_append, List.flatMap_cons]
      change (clauseWord c.reverse).flatMap (fun b => [true, b]) ++ false :: framed x =
        delimit (clauseWord c.reverse) ++ _
      rw [delimit_end, List.append_assoc, List.singleton_append, ht']
    | case2 x c ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t, ?_⟩
      simpa [framed, scan, denseStep, slotWord, clauseWord, List.flatMap_append, List.append_assoc,
        decodeAux] using ht
    | case3 b x c ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t, ?_⟩
      simpa [framed, scan, denseStep, slotWord, clauseWord, List.flatMap_append, List.append_assoc,
        decodeAux] using ht
    | case4 x c h₁ h₂ h₃ =>
      refine ⟨c.reverse, ?_⟩
      rw [decodeAux.eq_4 x c h₁ h₂ h₃]
      match x with
      | [] => simp [framed, scan, delimit_end]
      | [b] => simp [framed, scan, denseStep, delimit_end]
      | a :: b :: x => cases a <;> cases b <;> simp_all
  simpa [clauseWord, Cslib.Complexity.DenseSAT.decodeCNF] using scanSpec x []

private def hasClause (x : Bits) (c : ℕ) : Bool := frameLt (encodeNat (c + 1)) (framed x)

private def readSlot (x : Bits) (c r : ℕ) : Bits :=
  frameAt (encodeNat r) (frameAt (encodeNat c) (framed x))

private def literal (x : Bits) (c r : ℕ) : Option Bool :=
  if (readSlot x c r).headD false then some ((readSlot x c r).tail.headD false) else none

private theorem frameFlat {α : Type} (f : α → Bits) (xs : List α) :
    undelimitBlocks (xs.flatMap (delimit ∘ f)) = some (xs.map f) := by
  simpa only [List.flatMap_def, List.map_map, Function.comp_def] using
    undelimitBlocks_flatten_delimit (xs.map f)

private theorem hasClause_spec (x : Bits) (c : ℕ) :
    hasClause x c = decide (c < (Cslib.Complexity.DenseSAT.decodeCNF x).length) := by
  obtain ⟨t, ht⟩ := framed_spec x
  unfold hasClause frameLt
  rw [ht, frameFlat]
  simp [decode_encodeNat]

private theorem literal_spec (x : Bits) (c r : ℕ)
    (hc : c < (Cslib.Complexity.DenseSAT.decodeCNF x).length) :
    literal x c r = (Cslib.Complexity.DenseSAT.decodeCNF x)[c][r]?.join := by
  obtain ⟨t, ht⟩ := framed_spec x
  have hf : frameAt (encodeNat c) (framed x) =
      clauseWord (Cslib.Complexity.DenseSAT.decodeCNF x)[c] := by
    rw [frameAt, ht, frameFlat]
    have hi : c < ((decodeCNF x).map clauseWord).length := by simpa using hc
    simp only [decode_encodeNat, List.map_append, List.map_cons, List.map_nil,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hi]
    simp [hc]
  unfold literal readSlot
  rw [hf]
  simp only [frameAt, clauseWord, frameFlat, decode_encodeNat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (Cslib.Complexity.DenseSAT.decodeCNF x)[c][r]? with
  | none => rfl
  | some a => cases a <;> rfl

private def dimension (x : Bits) := x.length + 2

private theorem sat_iff_slots (x : Bits) :
    Cslib.Complexity.DenseSAT.SAT x ↔ Satisfiable (dimension x) (hasClause x) (literal x) := by
  have hclauses (r : Bits) (c : Clause) : (decodeAux r c).length ≤ r.length := by
    induction r, c using decodeAux.induct <;> simp [decodeAux] at * <;> omega
  have hlen (c : ℕ) (hc : c < (decodeCNF x).length) : (decodeCNF x)[c].length ≤ x.length := by
    simpa using length_le_of_mem_decodeAux x [] _ (List.getElem_mem hc)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun r => a.getD r false, fun c hc hactive => ?_⟩
    rw [hasClause_spec, decide_eq_true_eq] at hactive
    obtain ⟨r, b, hr, hr'⟩ := ha _ (List.getElem_mem hactive)
    have hh := (List.getElem?_eq_some_iff.mp hr).1
    refine ⟨r, by have := hlen c hactive; unfold dimension; omega, ?_⟩
    simp [literal_spec x c r hactive, hr, List.getD_eq_getElem?_getD, hr']
  · rintro ⟨a, ha⟩
    refine ⟨(List.range (dimension x)).map a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj' : j < dimension x := by
      have := hclauses x []
      unfold decodeCNF at hj
      unfold dimension
      omega
    obtain ⟨r, hr, he⟩ := ha j hj' (by simp [hasClause_spec, hj])
    rw [literal_spec x j r hj] at he
    refine ⟨r, a r, ?_, by simp [hr]⟩
    cases h : (decodeCNF x)[j][r]? <;> simp_all

private theorem polyBinaryLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro input
  let initial := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (input.map fun _ => EmitSS.U)
  have hcount : initial .A = TM2Program.cnt EmitSS.U input.length := by
    simp [initial, TM2Program.cnt]
  obtain ⟨v, U, hrun, hout, _⟩ := UnaryNat.run_raw input.length [] false initial
    hcount (by simp [initial]) (by simp [initial]) (by simp [initial]) (by simp [initial])
  exact ⟨v, U, by simpa [UnaryNat.component, initial] using hrun,
    by change U .O = List.map id _; simpa using hout⟩

private abbrev PolyNat (f : Bits → ℕ) := IsPolyTime fun x => encodeNat (f x)

private theorem polyNConst (n : ℕ) : PolyNat (fun _ => n) := polyConst _
private theorem polyNAdd {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun x => f x + g x := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem polyNMul {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun x => f x * g x := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem polyDim {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyNat fun s => dimension (f s) :=
  polyNAdd (hf.comp polyBinaryLength) (polyNConst 2)

private theorem polyIndex {n r c : Bits → ℕ} (hn : PolyNat n) (hr : PolyNat r)
    (hc : PolyNat c) : PolyNat fun x => index (n x) (r x) (c x) :=
  polyNAdd (polyNMul hr hn) hc

private theorem polyClause {n c : Bits → ℕ} (hn : PolyNat n) (hc : PolyNat c) :
    PolyNat fun s => clause (n s) (c s) := polyIndex hn hn hc

private theorem polyNext {n c : Bits → ℕ} (hn : PolyNat n) (hc : PolyNat c) :
    PolyNat fun s => next (n s) (c s) := by
  have hs := polyNAdd hc (polyNConst 1)
  have he : IsPolyTime fun s => decide (c s + 1 = n s) := by
    simpa only [decode_encodeNat] using polyNatEq hs hn
  simpa only [next, decide_eq_true_eq, ← apply_ite encodeNat] using polyIte he (polyNConst 0) hs

private theorem polySecond {p : Bits → ℕ} (hp : PolyNat p) (b : Bool) :
    PolyNat fun s => second (p s) b :=
  polyNAdd (polyNMul (polyNConst 2) hp) (polyNConst (bit b))

private theorem polyVertex {p : Bits → ℕ} (hp : PolyNat p) (t : ℕ) :
    PolyNat fun s => vertex t (p s) := polyNAdd (polyNMul (polyNConst 4) hp) (polyNConst t)

private def emitPair (e : ℕ × ℕ) : Bits := delimit (bitEncode e)

private theorem polyEmit {p q : Bits → ℕ} (hp : PolyNat p) (hq : PolyNat q) :
    IsPolyTime fun s => emitPair (p s, q s) :=
  (polyPack hp hq).comp polyDelimit

private def trackEdge (k : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if k = 0 then edge01 t.1 t.2.1 else if k = 1 then edge12 t else edge23 t

private theorem polyTrack {p a b : Bits → ℕ} (hp : PolyNat p) (ha : PolyNat a)
    (hb : PolyNat b) (k : Fin 3) :
    IsPolyTime fun s => emitPair (trackEdge k (p s, a s, b s)) := by
  fin_cases k
  · exact polyEmit (polyVertex hp 0) (polyVertex ha 1)
  · exact polyEmit (polyVertex ha 1) (polyVertex hb 2)
  · exact polyEmit (polyVertex hb 2) (polyVertex hp 3)

private theorem polyVar {n r c : Bits → ℕ} (hn : PolyNat n) (hr : PolyNat r)
    (hc : PolyNat c) (b : Bool) (k : Fin 3) :
    IsPolyTime fun s => emitPair (trackEdge k (variableTrack (n s) (r s) (c s) b)) :=
  polyTrack (polyIndex hn hr hc) (polyIndex hn hr (by cases b; exacts [hc, polyNext hn hc]))
    (polySecond (polyIndex hn hr hc) b) k

private theorem polyClauseTrack {n c b : Bits → ℕ} (hn : PolyNat n) (hc : PolyNat c)
    (hb : PolyNat b) (k : Fin 3) :
    IsPolyTime fun s => emitPair (trackEdge k (clauseTrack (n s) (c s) (b s))) :=
  polyTrack (polyClause hn hc) (polyClause hn hc) hb k

private theorem polyHasClause {x : Bits → Bits} {c : Bits → ℕ}
    (hx : IsPolyTime x) (hc : PolyNat c) :
    IsPolyTime fun s => hasClause (x s) (c s) :=
  polyFrameLt (polyNAdd hc (polyNConst 1)) (hx.comp (polyScan denseStep _ none))

private theorem polyReadSlot {x : Bits → Bits} {c r : Bits → ℕ}
    (hx : IsPolyTime x) (hc : PolyNat c) (hr : PolyNat r) :
    IsPolyTime fun s => readSlot (x s) (c s) (r s) :=
  polyFrameAt hr (polyFrameAt hc (hx.comp (polyScan denseStep _ none)))

private theorem polyRangeDim {f : Bits → ℕ → Bits} {g : Bits → Bits} (hg : IsPolyTime g)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (dimension (g s))).flatMap (f s) := by
  have h := hg.comp (polySize (Polynomial.X + Polynomial.C 2))
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Function.comp_def, List.length_replicate, dimension] using polyRange h hf

private theorem polyDoubleRange {f : Bits → ℕ → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length) :
    IsPolyTime fun s => (List.range (dimension s)).flatMap fun i =>
      (List.range (dimension s)).flatMap (f s i) := by
  have inner := polyRangeDim (f := fun s j => f (afterFrame s) (firstFrame s).length j)
    polyAfterFrame hf
  exact polyRangeDim (g := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ inner

private theorem polyVariables (k : Fin 3) : IsPolyTime fun x : Bits =>
    ((variableTracks (dimension x)).map (trackEdge k)).flatMap emitPair := by
  have hn := polyDim (polyAfterFrame.comp polyAfterFrame)
  have hr := (polyAfterFrame.comp polyFirstFrame).comp polyBinaryLength
  have hc := polyFirstFrame.comp polyBinaryLength
  simpa only [variableTracks, List.flatMap_map, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using
    polyDoubleRange (polyAppend (polyVar hn hr hc false k) (polyVar hn hr hc true k))

private theorem polyClauseStarts : IsPolyTime fun x : Bits =>
    ((List.range (dimension x)).map fun c =>
      edge01 (clause (dimension x) c) (clause (dimension x) c)).flatMap emitPair := by
  have h := polyClause (polyDim polyAfterFrame) (polyFirstFrame.comp polyBinaryLength)
  simpa only [List.flatMap_map, Function.comp_def, edge01, id_eq] using
    polyRangeDim (g := id) ⟨Turing.idComputableInPolyTime bitEncode⟩
      (polyEmit (polyVertex h 0) (polyVertex h 1))

private theorem polyLiteralBlock {x : Bits → Bits} {r c : Bits → ℕ}
    (hx : IsPolyTime x) (hr : PolyNat r) (hc : PolyNat c) (k : Fin 3) :
    IsPolyTime fun s => ((literal (x s) (c s) (r s)).toList.map fun b =>
      trackEdge k (clauseTrack (dimension (x s)) (c s)
        (second (index (dimension (x s)) (r s) (c s)) (!b)))).flatMap emitPair := by
  have hv := polyReadSlot hx hc hr
  have hn := polyDim hx
  have hi := polyIndex hn hr hc
  have ht := polyClauseTrack hn hc (polySecond hi false) k
  have hf := polyClauseTrack hn hc (polySecond hi true) k
  have h := polyIte (polyHead hv) (polyIte (polyHead (hv.comp polyTail)) ht hf) (polyConst [])
  convert h using 1
  funext s
  unfold literal
  split <;> simp_all
  cases hb : ((readSlot (x s) (c s) (r s)).tail.headD false) <;> simp_all

private theorem polyClauseBlock (k : Fin 3) : IsPolyTime fun s =>
    (clauseSlots (dimension (afterFrame s)) (hasClause (afterFrame s)) (literal (afterFrame s))
      (firstFrame s).length).flatMap (emitPair ∘ trackEdge k ∘ clauseTrack
        (dimension (afterFrame s)) (firstFrame s).length) := by
  let x := afterFrame
  let c (s : Bits) := (firstFrame s).length
  have hc : PolyNat c := polyFirstFrame.comp polyBinaryLength
  have hx : IsPolyTime x := polyAfterFrame
  have hn := polyDim hx
  have hrow := polyLiteralBlock (polyAfterFrame.comp hx)
    (polyFirstFrame.comp polyBinaryLength) (polyAfterFrame.comp hc) k
  have hsum := polyRangeDim (f := fun s r => ((literal (x s) (c s) r).toList.map fun b =>
    trackEdge k (clauseTrack (dimension (x s)) (c s)
      (second (index (dimension (x s)) r (c s)) (!b)))).flatMap emitPair) hx hrow
  have hd := polyClauseTrack hn hc (polySecond (polyClause hn hc) false) k
  have h := polyIte (polyHasClause hx hc) hsum hd
  convert h using 1
  funext s
  unfold clauseSlots
  split
  · rw [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
    congr 1
    funext r
    cases literal (afterFrame s) (firstFrame s).length r <;> rfl
  · simp [x, c]

private theorem polyClauses (k : Fin 3) : IsPolyTime fun x : Bits =>
    (((List.range (dimension x)).flatMap fun c =>
      (clauseSlots (dimension x) (hasClause x) (literal x) c).map
        (clauseTrack (dimension x) c)).map (trackEdge k)).flatMap emitPair := by
  simpa only [List.flatMap_map, List.flatMap_assoc, Function.comp_def, id_eq] using
    polyRangeDim (g := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ (polyClauseBlock k)

private theorem polyEdgeList : IsPolyTime fun x : Bits =>
    bitEncode (edges (dimension x) (hasClause x) (literal x)) := by
  rw [show (fun x : Bits => bitEncode (edges (dimension x) (hasClause x) (literal x))) =
      (fun x : Bits => (edges (dimension x) (hasClause x) (literal x)).flatMap emitPair) from
    funext fun x => Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap _]
  have h₀ : trackEdge 0 = fun t => edge01 t.1 t.2.1 := rfl
  have h₁ : trackEdge 1 = edge12 := rfl
  have h₂ : trackEdge 2 = edge23 := rfl
  simpa only [edges, edges01, allTracks, List.map_append, List.flatMap_append, h₀, h₁, h₂]
    using
    polyAppend (polyAppend (polyAppend (polyVariables 0) polyClauseStarts)
      (polyAppend (polyVariables 1) (polyClauses 1)))
      (polyAppend (polyVariables 2) (polyClauses 2))

private theorem polyEndpoints : IsPolyTime fun x : Bits =>
    bitEncode ((List.range (count (dimension x))).map endpoints) := by
  let p : Polynomial ℕ := (Polynomial.X + 2) ^ 2 + (Polynomial.X + 2)
  have hn : IsPolyTime fun s : Bits => List.replicate (count (dimension s)) false := by
    simpa [p, count, clause, dimension, pow_two] using polySize p
  have hi := polyFirstFrame.comp polyBinaryLength
  have hh := polyRange (f := fun _ i => emitPair (endpoints i)) hn
    (polyEmit (polyVertex hi 0) (polyVertex hi 3))
  simpa only [List.length_replicate,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map, Function.comp_def,
    emitPair]
    using hh

private def reduce (x : Bits) : Bits :=
  bitEncode (instanceOf (dimension x) (hasClause x) (literal x))

private theorem reduce_correct (x : Bits) :
    Cslib.Complexity.DenseSAT.denseSatDec x = multiRobotPathPlanningMakespanDec (reduce x) := by
  classical
  have hn : 2 ≤ dimension x := by unfold dimension; omega
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_eq, sat_iff_slots]
  simp only [reduce, multiRobotPathPlanningMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instanceOf hn, true_and]
  exact ⟨feasible_of_satisfy, satisfy_of_feasible hn⟩

/-- **SAT reduces to MULTI-ROBOT PATH PLANNING with bounded makespan.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Surynek (2010), Theorem 1 and the membership argument that
follows it. -/
public theorem satDec_polyManyOneRed_multiRobotPathPlanningMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiRobotPathPlanningMakespanDec := by
  obtain ⟨f, hf, he⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1
  refine ⟨reduce ∘ f, hf.comp ?_, fun x => (he x).trans (reduce_correct (f x))⟩
  have n := polyDim (f := id) ⟨Turing.idComputableInPolyTime bitEncode⟩
  have vertices := polyNAdd (polyNMul (polyNConst 8) (polyClause n n)) (polyNConst 4)
  exact polyPack vertices (polyPack polyEdgeList (polyPack polyEndpoints (polyNConst 3)))

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
