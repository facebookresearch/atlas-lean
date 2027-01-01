/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets

/-!
# The Boolean cell as a subcubic graph

Each wire has a ring of alternate phases. The other vertices are the alternatives
of the three clauses of each gate, and two guards.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

open DominatingSetPartialGrid.Gadgets (nbhdOf listAdj mem_nbhdOf_iff)

/-- Starting position and number of pairs in each of the fourteen wire rings. -/
def rings : List (ℕ × ℕ) :=
  [(0, 9), (18, 9), (36, 4), (44, 4), (52, 11), (74, 7), (88, 5),
   (98, 5), (108, 7), (122, 5), (132, 5), (142, 7), (156, 5), (166, 5)]

/-- For each gate, the two occurrences of each input followed by the three occurrences
of the output. Each index points to the phase making that literal false. The flag `f`
selects the polarity of the two inputs to the first gate of the east network. -/
def contacts (f : Bool) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 1, 30, 33, 84, 74, 87), (6, 5, 80, 83, 94, 88, 97),
   (26, 29, 78, 77, 98, 104, 107), (92, 91, 100, 103, 68, 72, 71),
   (22, 25, 54, 53, 118, 114, 117), (18, 21, 108, 121, 130, 126, 129),
   (58, 57, 110, 113, 136, 140, 139), (122, 125, 134, 133, 42, 38, 41),
   (if f then (11, 8, 65, 66, 152, 142, 155) else (10, 9, 64, 67, 152, 142, 155)),
   (14, 13, 148, 151, 162, 156, 165), (60, 63, 146, 145, 166, 172, 175),
   (160, 159, 168, 171, 46, 50, 49)]

/-- The ring, literal and clause edges of the cell, before connecting the guards.
The first gate of the east network is an OR gate exactly when `f` is true. -/
def cellEdges (f : Bool) : List (ℕ × ℕ) :=
  let ringEdges (s r : ℕ) :=
    (List.range (2 * r)).map fun j => (s + j, s + (j + 1) % (2 * r))
  -- Three cliques and their seven contacts with the falsifying phases.
  let clauseEdges (s a b c d e g h : ℕ) :=
    [(a, s), (e, s + 1), (s, s + 1), (c, s + 2), (g, s + 3), (s + 2, s + 3),
     (b, s + 4), (d, s + 5), (h, s + 6), (s + 4, s + 5), (s + 4, s + 6), (s + 5, s + 6)]
  (rings.flatMap fun ⟨s, r⟩ => ringEdges s r) ++
    ((contacts f).zipIdx.flatMap fun ⟨⟨a, b, c, d, e, g, h⟩, i⟩ =>
      clauseEdges (176 + 7 * i) a b c d e g h)

/-- One cell with its two initially isolated guard vertices. -/
def cell (f : Bool) : SimpleGraph (Fin 262) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ cellEdges f


private def pairs (s r : ℕ) : List (List ℕ) :=
  (List.range r).map fun j => [s + 2 * j, s + 2 * j + 1]

private def choices (k : ℕ) : List (List ℕ) :=
  let s := 176 + 7 * k
  [[s, s + 1], [s + 2, s + 3], [s + 4, s + 5, s + 6]]

private def blocks :=
  (rings.flatMap fun ⟨s, r⟩ => pairs s r) ++ (List.range 12).flatMap choices ++ [[260], [261]]

-- A selected phase propagates forwards or backwards round the ring. Two passes in
-- each direction suffice no matter which contact was forced by the preceding gate.
private def sweep (i : ℕ) : List (List ℕ) :=
  let (s, r) := rings.getD i (0, 0)
  let pass := pairs s r ++ (pairs s r).reverse
  pass ++ pass

private def order := sweep 0 ++ sweep 1 ++
  ([5, 6, 7, 4, 8, 9, 10, 2, 11, 12, 13, 3] : List ℕ).zipIdx.flatMap
    fun ⟨i, k⟩ => choices k ++ sweep i

private def viable (f : Bool) (known : List ℕ) (g : List ℕ) : List ℕ :=
  g.filter fun v => !((nbhdOf (cellEdges f) v).any fun u => known.contains u)

private def force (f : Bool) (known : List ℕ) (g : List ℕ) : List ℕ :=
  match viable f known g with
  | [v] => v :: known
  | _ => known

private def forced (f x y : Bool) :=
  order.foldl (force f) [if x then 17 else 16, if y then 35 else 34]

private def model (f x y : Bool) :=
  let s := forced f x y
  blocks.map fun g => (viable f s g).headD 262

private def outputs (f x y : Bool) : Bool :=
  let s := forced f x y
  (s.contains (if x then 37 else 36)) && (s.contains (if y || (f && x) then 45 else 44))

private def valid (f x y : Bool) : Bool :=
  let s := model f x y
  (s.all fun v => decide (v < 262)) && decide s.Nodup && (s.contains 17 == x) &&
    (s.contains 35 == y) && ((cellEdges f).all fun e => !(s.contains e.1 && s.contains e.2))

private theorem shape (f : Bool) :
    blocks.length = 126 ∧ ((List.range 262).all fun v => blocks.flatten.contains v) = true ∧
    ((cellEdges f).all fun e => e.1 != e.2) = true ∧
    (blocks.all fun g => g.all fun v => g.all fun w => v == w || listAdj (cellEdges f) v w) = true ∧
    (order.all fun g => blocks.contains g) = true := by
  cases f <;> decide +kernel

-- The cover need not be disjoint: removing a block costs at most one selected
-- vertex, by `Finset.card_sdiff`. Equality forces a hit in every block.
private theorem packing (bs : List (List ℕ)) (s : Finset ℕ)
    (cov : ∀ v ∈ s, v ∈ bs.flatten)
    (one : ∀ g ∈ bs, ∀ v ∈ g, ∀ w ∈ g, v ∈ s → w ∈ s → v = w) :
    s.card ≤ bs.length ∧ (s.card = bs.length → ∀ g ∈ bs, ∃ v ∈ g, v ∈ s) := by
  induction bs generalizing s with
  | nil =>
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      simpa using cov v hv
    simp [hs]
  | cons g bs ih =>
    have hle : (g.toFinset ∩ s).card ≤ 1 := by
      rw [Finset.card_le_one]
      simp only [Finset.mem_inter, List.mem_toFinset]
      exact fun v hv w hw => one g (by simp) v hv.1 w hw.1 hv.2 hw.2
    obtain ⟨hi, hit⟩ := ih (s \ g.toFinset) (by
      intro v hv
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hv
      exact (List.mem_append.mp (List.flatten_cons ▸ cov v hs)).resolve_left
        (fun hg => hn (List.mem_toFinset.mpr hg))) (by
      intro b hb v hv w hw hv' hw'
      exact one b (List.mem_cons_of_mem _ hb) v hv w hw (Finset.mem_sdiff.mp hv').1
        (Finset.mem_sdiff.mp hw').1)
    have hsub : (s \ g.toFinset).card = s.card - (g.toFinset ∩ s).card := Finset.card_sdiff
    rw [List.length_cons]
    refine ⟨by omega, fun h b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · have hpos : 0 < (b.toFinset ∩ s).card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, List.mem_toFinset.mp (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    obtain ⟨v, hv, hv'⟩ := hit (by omega) b hb
    exact ⟨v, hv, (Finset.mem_sdiff.mp hv').1⟩

private def Free (f : Bool) (s : Finset ℕ) :=
  ∀ v ∈ s, ∀ u ∈ s, listAdj (cellEdges f) v u ≠ true

private theorem free_image {f : Bool} {s : Finset (Fin 262)} (hs : (cell f).IsIndepSet s) :
    Free f (s.image Fin.val) := by
  intro v hv u hu adj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨a, b⟩, he, hd⟩ := List.any_eq_true.mp adj
  have hn : a ≠ b := bne_iff_ne.mp (List.all_eq_true.mp (shape f).2.2.1 (a, b) he)
  simp only [decide_eq_true_eq] at hd
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hne : i ≠ j := fun h => hn (congrArg Fin.val h)
    exact hs hi hj hne ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, .inl he⟩)
  · have hne : j ≠ i := fun h => hn (congrArg Fin.val h)
    exact hs hj hi hne ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, .inl he⟩)

private theorem capacity {f : Bool} {s : Finset (Fin 262)} (hs : (cell f).IsIndepSet s) :
    s.card ≤ 126 ∧ (s.card = 126 → ∀ g ∈ blocks, ∃ v ∈ g, v ∈ s.image Fin.val) := by
  obtain ⟨hlen, hc, _, ha, _⟩ := shape f
  have h := packing blocks (s.image Fin.val) (by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr i.isLt))) (by
    intro g hg v hv w hw hv' hw'
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ha g hg) v hv) w hw
    exact beq_iff_eq.mp ((Bool.or_eq_true _ _).mp h |>.resolve_right (free_image hs v hv' w hw')))
  rwa [hlen, Finset.card_image_of_injective _ Fin.val_injective] at h

-- Reduce the propagation and witness checks together to share the neighbor lists.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- Reduce all ring passes and check the witness edges.
private theorem local_checks (f : Bool) : ∀ x y : Bool, outputs f x y && valid f x y := by
  cases f <;> decide +kernel

private theorem forced_mem {f : Bool} {s : Finset ℕ} (hs : Free f s)
    (hit : ∀ g ∈ blocks, ∃ v ∈ g, v ∈ s) (x y : Bool)
    (hx : (if x then 17 else 16) ∈ s) (hy : (if y then 35 else 34) ∈ s) :
    ∀ v ∈ forced f x y, v ∈ s := by
  have scan (gs : List (List ℕ)) (hgs : ∀ g ∈ gs, g ∈ blocks) (l : List ℕ)
      (hl : ∀ v ∈ l, v ∈ s) : ∀ v ∈ gs.foldl (force f) l, v ∈ s := by
    induction gs generalizing l with
    | nil => exact hl
    | cons g gs ih =>
      apply ih (fun a ha => hgs a (List.mem_cons_of_mem _ ha))
      obtain ⟨u, hu, hs'⟩ := hit g (hgs g (by simp))
      have hm : u ∈ viable f l g := by
        refine List.mem_filter.mpr ⟨hu, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro h
        obtain ⟨v, hv, hv'⟩ := List.any_eq_true.mp h
        exact hs u hs' v (hl v (List.contains_iff_mem.mp hv')) (mem_nbhdOf_iff.mp hv)
      unfold force
      split
      · rename_i v he
        rw [he, List.mem_singleton] at hm
        subst v
        intro a ha
        exact (List.mem_cons.mp ha).elim (fun h => h.symm ▸ hs') (hl a)
      · exact hl
  apply scan order (fun g hg => List.contains_iff_mem.mp
    (List.all_eq_true.mp (shape f).2.2.2.2 g hg))
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact hx
  · exact hy

/-- An independent set of one cell has at most 126 vertices. -/
theorem cell_bound (f : Bool) (s : Finset (Fin 262)) (hs : (cell f).IsIndepSet s) :
    s.card ≤ 126 := (capacity hs).1

/-- For an independent set of size 126, both guards are selected. If `x` and `y` indicate
selection at the north and west inputs, the south and east contacts are selected exactly
when `¬x` and `¬(y ∨ (f ∧ x))`, respectively. -/
theorem cell_read (f : Bool) (s : Finset (Fin 262)) (hs : (cell f).IsIndepSet s)
    (hc : s.card = 126) : 260 ∈ s ∧ 261 ∈ s ∧ (36 ∈ s ↔ 17 ∉ s) ∧
    (44 ∈ s ↔ ¬(35 ∈ s ∨ (f ∧ 17 ∈ s))) := by
  let t := s.image Fin.val
  have hit : ∀ g ∈ blocks, ∃ v ∈ g, v ∈ t := (capacity hs).2 hc
  have mem (i : Fin 262) : i.val ∈ t ↔ i ∈ s := by
    rw [show t = s.image Fin.val from rfl, Finset.mem_image]
    exact ⟨fun ⟨j, hj, h⟩ => Fin.ext h ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  have guard (i : Fin 262) (hi : [i.val] ∈ blocks) : i ∈ s := by
    obtain ⟨v, hv, h⟩ := hit _ hi
    rw [List.mem_singleton] at hv
    exact (mem i).mp (hv ▸ h)
  refine ⟨guard 260 (by decide +kernel), guard 261 (by decide +kernel), ?_⟩
  let x := decide (17 ∈ t)
  let y := decide (35 ∈ t)
  have seed (i j : ℕ) (h : [i, j] ∈ blocks) : (if decide (j ∈ t) then j else i) ∈ t := by
    obtain ⟨v, hv, hv'⟩ := hit _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    split
    · exact of_decide_eq_true ‹_›
    · rcases hv with rfl | rfl <;> simp_all only [decide_true, not_true_eq_false]
  have hforce := forced_mem (free_image hs) hit x y (seed 16 17 (by decide +kernel))
    (seed 34 35 (by decide +kernel))
  have ho := (Bool.and_eq_true_iff.mp (local_checks f x y)).1
  simp only [outputs, Bool.and_eq_true, List.contains_iff_mem] at ho
  have v := hforce _ ho.1
  have w := hforce _ ho.2
  have hcase (i j : ℕ) (b : Bool) (he : listAdj (cellEdges f) i j)
      (h : (if b then j else i) ∈ t) : i ∈ t ↔ ¬b := by
    cases b
    · exact iff_of_true h (by decide)
    · exact iff_of_false (fun hi => free_image hs i hi j h he) (by simp)
  rw [← mem 36, ← mem 17, ← mem 44, ← mem 35]
  change (36 ∈ t ↔ 17 ∉ t) ∧ (44 ∈ t ↔ ¬(35 ∈ t ∨ (f ∧ 17 ∈ t)))
  rw [hcase 36 37 x (by cases f <;> decide +kernel) v,
    hcase 44 45 (y || (f && x)) (by cases f <;> decide +kernel) w]
  simp only [x, y, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_self]

/-- Either choice of each of the two inputs extends to an independent set of size 126,
for either value of the incidence flag. -/
theorem cell_write (f x y : Bool) :
    ∃ s : Finset (Fin 262), (cell f).IsIndepSet s ∧ s.card = 126 ∧
      (17 ∈ s ↔ x) ∧ (35 ∈ s ↔ y) := by
  have h := (Bool.and_eq_true_iff.mp (local_checks f x y)).2
  let l := model f x y
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hbound, hn⟩, hx⟩, hy⟩, hfree⟩ := h
  let s := Finset.univ.filter (fun i : Fin 262 => i.val ∈ l)
  have mem (v : Fin 262) : v ∈ s ↔ v.val ∈ l := by simp [s]
  have him : s.image Fin.val = l.toFinset := by
    ext i
    rw [Finset.mem_image, List.mem_toFinset]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact (mem v).mp hv, fun hi =>
      ⟨⟨i, hbound i hi⟩, (mem _).mpr hi, rfl⟩⟩
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj _ he
    have ok (u v : Fin 262) (hu : u ∈ s) (hv : v ∈ s) (h : (u.val, v.val) ∈ cellEdges f) :
        False := by
      have bad := hfree (u.val, v.val) h
      simp [show u.val ∈ model f x y from (mem u).mp hu,
        show v.val ∈ model f x y from (mem v).mp hv] at bad
    rcases (SimpleGraph.fromRel_adj _ _ _).mp he with ⟨_, h | h⟩
    · exact ok i j hi hj h
    · exact ok j i hj hi h
  · rw [← Finset.card_image_of_injective s Fin.val_injective, him, List.toFinset_card_of_nodup hn]
    simpa only [l, model, List.length_map] using (shape f).1
  · rw [mem, ← hx]; exact List.contains_iff_mem.symm
  · rw [mem, ← hy]; exact List.contains_iff_mem.symm

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
