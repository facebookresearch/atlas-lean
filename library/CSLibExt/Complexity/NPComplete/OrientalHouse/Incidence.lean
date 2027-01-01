/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Leads

/-!
# Actual port colorings of the instruction layers

Index a geometric port by its position and the next point along its cable.
Each ordered pair occurs once, so any assignment of the signed names can be
written at the ports. Conversely a consistent port coloring factors through
these same names. This proves the layer relation in both directions without
imposing an equality between disconnected wires.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

/-- The directed run underlying an occurrence of a literal. -/
def key (p : Point × Point × Literal) := (p.1, p.2.1)

/-- Every directed occurrence is unique. The literals of each constraint
occur exactly once, independently of their order around the junction. -/
def Incidences (k : ℕ) (op : Option Logic.Op) :=
  let cs := cables k op
  ((cs.flatMap Cable.ends).map key).Nodup ∧
    (∀ e ∈ equations k op, (touches cs e.1).Perm e.2) ∧
    (outputs k op).length = width k op

variable {k : ℕ} {op : Option Logic.Op}

theorem incidences (h : legal k op) : Incidences k op := by
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have ok : ∀ a : Fin 6, legal a.val none → Incidences a.val none := by
      unfold Incidences
      decide +kernel
    exact ok ⟨k, by simp [legal] at h; omega⟩ h
  · have ok : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        Incidences a.val (some (.dup b.val)) := by unfold Incidences; decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have ok : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        Incidences a.val (some (.nand b.val)) := by unfold Incidences; decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h

/-- Assign every oriented end of every cable its signed signal. -/
theorem realize (h : legal k op) (f : ℕ → Bool) :
    ∃ a : Coloring, Agrees ((equations k op).map Prod.fst) (cables k op) a ∧
      ∀ p, readings (cables k op) a p = (touches (cables k op) p).map (value f) := by
  classical
  let cs := cables k op
  let ends := cs.flatMap Cable.ends
  let name (p : { t // t ∈ ends }) := key p.val
  have nd : (ends.map key).Nodup := (incidences h).1
  have inj : Function.Injective name := fun p q e => Subtype.ext
    ((List.nodup_map_iff_inj_on (List.Nodup.of_map key nd)).mp nd _ p.property _ q.property e)
  let val (p : { t // t ∈ ends }) := value f p.val.2.2
  let a : Coloring := fun p q => Function.extend name val (fun _ => false) (p, q)
  have entry (d) (hd : d ∈ ends) : a d.1 d.2.1 = value f d.2.2 :=
    inj.extend_apply val (fun _ => false) ⟨d, hd⟩
  have wire (c : Cable) (hc : c ∈ cs) (x : Bool) :
      c.read a x = value f (c.pin x).2 := by
    cases x
    · exact entry (c.edge.a, c.edge.b, c.src) (List.mem_flatMap.mpr ⟨c, hc, by simp [Cable.ends]⟩)
    · exact entry (c.edge.b, c.edge.a, c.dst) (List.mem_flatMap.mpr ⟨c, hc, by simp [Cable.ends]⟩)
  have label := labeled_ok h
  simp only [labeled, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    beq_iff_eq] at label
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    rw [wire c hc, wire c hc]
    simp only [Cable.pin, value, ite_true, Bool.false_eq_true, ite_false,
      same_name (span_ok h) c hc, ← Bool.xor_assoc]
    rw [Bool.xor_assoc (f c.dst.1) c.src.2 c.src.2, Bool.xor_self, Bool.xor_false]
  · intro c hc d hd x y he hn
    have occ (r : Cable) (hr : r ∈ cs) (b) :
        ((r.pin b).1, (r.pin (!b)).1, (r.pin b).2) ∈ ends := by
      apply List.mem_flatMap.mpr
      exact ⟨r, hr, by cases b <;> simp [Cable.ends, Cable.pin]⟩
    have pass := ((label.1.1.2 _ (occ c hc x)).resolve_left hn).2
    have mem : (d.pin y).2 ∈ touches cs (c.pin x).1 := by
      apply List.mem_map.mpr
      exact ⟨_, List.mem_filter.mpr ⟨occ d hd y, beq_iff_eq.mpr he.symm⟩, rfl⟩
    rw [wire c hc, wire d hd, pass _ mem]
  intro p
  rw [readings, touches, List.map_map]
  apply List.map_congr_left
  intro t ht
  obtain ⟨ht, e⟩ := List.mem_filter.mp ht
  rw [← beq_iff_eq.mp e]
  exact entry t ht

/-- Read the sole port on each seam, in increasing lane order. -/
def rimBits (cs : List Cable) (a : Coloring) (n : ℕ) (y : ℤ) :=
  (List.range n).map fun j => (readings cs a (lane j, y)).headD false

/-- Port coloring satisfying all physical cable and junction equations with
the two prescribed rim lists. -/
def Physical (k : ℕ) (op : Option Logic.Op) (u v : List Bool) : Prop :=
  let cs := cables k op
  ∃ a, Agrees ((equations k op).map Prod.fst) cs a ∧
    u = rimBits cs a k 0 ∧ v = rimBits cs a (width k op) 32 ∧
    ∀ e ∈ equations k op, (readings cs a e.1).count true = 1

private theorem interface (h : legal k op) (f : ℕ → Bool) (a : Coloring)
    (ha : ∀ p, readings (cables k op) a p = (touches (cables k op) p).map (value f)) :
    let cs := cables k op
    rimBits cs a k 0 = (inputs k).map (value f) ∧
    rimBits cs a (width k op) 32 = (outputs k op).map (value f) ∧
    ((∀ e ∈ equations k op, (readings cs a e.1).count true = 1) ↔
      ∀ e ∈ equations k op, Test f e.2) := by
  intro cs
  have label := labeled_ok h
  simp only [labeled, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at label
  obtain ⟨-, gates, len⟩ := incidences h
  refine ⟨?_, ?_, ?_⟩
  · rw [rimBits, inputs, List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [ha, label.1.2 j hj]
    rfl
  · unfold rimBits
    apply List.ext_getElem (by simp [len])
    intro j hj hj'
    have lt : j < (outputs k op).length := by simpa using hj'
    have hz := label.2 ((outputs k op)[j], j)
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt))
    dsimp only at hz
    rw [List.getElem_map, List.getElem_range, ha, hz, List.getElem_map]
    rfl
  · apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    rw [ha, ((gates e he).map (value f)).count_eq]
    have three : e.2.length = 3 := by
      rcases op with _ | ⟨j⟩ | ⟨j⟩ <;>
        simp only [equations, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
    generalize e.2 = l at three ⊢
    match l with
    | [x, y, z] =>
      simp only [Test, List.map_cons, List.map_nil, Logic.One]
      cases value f x <;> cases value f y <;> cases value f z <;> decide
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at three

/-- For a legal layer, eliminating the internal ports gives the ordered stage equations. -/
theorem physical_iff (h : legal k op) (u v : List Bool) :
    Physical k op u v ↔ Stage (k, op) u v := by
  rw [← assign_iff h]
  constructor
  · rintro ⟨a, ha, hu, hv, he⟩
    obtain ⟨f, hf⟩ := readings_factor h ha
    obtain ⟨i, o, g⟩ := interface h f a hf
    exact ⟨f, hu.trans i, hv.trans o, g.mp he⟩
  rintro ⟨f, hu, hv, he⟩
  obtain ⟨a, ha, hf⟩ := realize h f
  obtain ⟨i, o, g⟩ := interface h f a hf
  exact ⟨a, ha, hu.trans i.symm, hv.trans o.symm, g.mpr he⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
