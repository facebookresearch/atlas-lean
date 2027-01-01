/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Paths

/-!
# Closing a based loop on a single face

Start with a based loop spelling one in the free product, with values invariant
under the factors. Take distinct darts indexed by the positions in the closed
reading. The product before changes determines a potential around that face. The
colors are valid for both labelings. Pairing the original boundary and applying
the changes would give an offending mosaic if the changed values formed a list of
length one or two without repetitions.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite Monoid

variable {D : Type} {G C L : Type*} [Group G] {F : Perm D} {w : D → G}
  {xs : List D} {a b : D}

private theorem suffix_potential (e : Segment F a xs b) (hn : (a :: xs).Nodup) (hb : b ∉ xs)
    (w : D → G) : ∃ z : D → G, z (F a) * (xs.map w).prod = z b ∧
      ∀ x ∈ xs, z x * w x = z (F x) := by
  classical
  induction xs generalizing a with
  | nil => exact ⟨fun _ => 1, by simp⟩
  | cons d xs ih =>
    obtain ⟨ad, e⟩ := e
    obtain ⟨z, hz, step⟩ := ih e hn.of_cons (fun k => hb (List.mem_cons_of_mem _ k))
    have bd : b ≠ d := fun h => hb (by simp [h])
    have da : d ≠ a := fun h => hn.notMem (by simp [h])
    have nd (x) (hx : x ∈ xs) : x ≠ d := fun h => hn.of_cons.notMem (h ▸ hx)
    have fd : F d ≠ d := fun e => da (F.injective (e.trans ad.symm))
    refine ⟨Function.update z d (z (F d) * (w d)⁻¹), ?_, ?_⟩
    · rw [ad, Function.update_self, Function.update_of_ne bd, List.map_cons, List.prod_cons,
        mul_assoc, inv_mul_cancel_left, hz]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Function.update_self, Function.update_of_ne fd, inv_mul_cancel_right]
    have xa : x ≠ a := fun h => hn.notMem (List.mem_cons_of_mem _ (h ▸ hx))
    rw [Function.update_of_ne (nd x hx),
      Function.update_of_ne (show F x ≠ d from ad ▸ F.injective.ne xa), step _ hx]

/-- On a finite dart type a circuit reading with identity product is balanced. -/
theorem Circuit.balanced [Finite D] (c : Circuit F a xs)
    (e : w a * (xs.map w).prod = 1) : Balanced F w a := by
  obtain ⟨z, hz, step⟩ := suffix_potential c.route c.nodup c.nodup.notMem w
  refine ⟨z, fun d hd => ?_⟩
  rcases List.mem_cons.mp (c.mem_iff.mpr hd) with rfl | h
  · rw [← hz, mul_assoc, mul_eq_one_comm.mp e, mul_one]
  exact step _ h

variable [MulAction Gᵐᵒᵖ C] {U : Bool → Subgroup G} {i k : Bool} {p q : C}

private theorem read_cons {d : Turn G C} {l : List (Turn G C)}
    (trip : Trip U i p (d :: l) k q) :
    d.side = i ∧ d.old ∈ U d.side ∧ op d.old • p = d.color ∧ op d.new • p = d.color ∧
      Trip U (!d.side) d.color l k q := by
  cases trip with
  | cons hx e h => exact ⟨rfl, hx, rfl, e.symm, h⟩

private theorem follow (u : D → Turn G C) (e : Segment F a xs b)
    (trip : Trip U (!(u a).side) (u a).color (xs.map u) (u b).side q)
    (typed : (u b).old ∈ U (u b).side)
    (old : op (u b).old • q = (u b).color) (new : op (u b).new • q = (u b).color) :
    ∀ d ∈ a :: xs, (u (F d)).side ≠ (u d).side ∧ (u (F d)).old ∈ U (u (F d)).side ∧
      op (u (F d)).old • (u d).color = (u (F d)).color ∧
      op (u (F d)).new • (u d).color = (u (F d)).color := by
  induction xs generalizing a with
  | nil =>
    have eq : (u b).side = !(u a).side ∧ q = (u a).color := by
      generalize (!(u a).side) = t, (u a).color = p, (u b).side = k at *
      cases trip
      exact ⟨rfl, rfl⟩
    intro d hd
    rw [List.mem_singleton.mp hd, show F a = b from e, ← eq.2]
    exact ⟨by simp [eq.1], typed, old, new⟩
  | cons x xs ih =>
    obtain ⟨ax, e⟩ := e
    obtain ⟨tx, hx, ox, nx, k⟩ := read_cons (by simpa only [List.map_cons] using trip)
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [ax]
      exact ⟨by simp [tx], hx, ox, nx⟩
    exact ih e k _ hd

omit [Group G] [MulAction Gᵐᵒᵖ C] in
private theorem changed [Fintype D] {v : Bool → C → L} (u : D → Turn G C)
    (all : ∀ d, d ∈ xs) (m : List L) (ch : changes v (xs.map u) = m)
    (pos : m ≠ []) (nd : m.Nodup) (len : m.length ≤ 2) :
    Offending Finset.univ ⊥ (fun d => (u d).old ≠ (u d).new)
      (values v (Turn.side ∘ u) (Turn.color ∘ u)) := by
  classical
  let l := xs.filter fun d => (u d).old ≠ (u d).new
  let f := values v (Turn.side ∘ u) (Turn.color ∘ u)
  have e : l.map f = m := by
    unfold changes at ch
    rw [List.filter_map, List.map_map] at ch
    exact ch
  have mem (d) : d ∈ l ↔ (u d).old ≠ (u d).new := by simp [l, all]
  rw [← e] at nd pos len
  refine ⟨?_, fun x _ hx y _ hy =>
    List.inj_on_of_nodup_map nd ((mem x).mpr hx) ((mem y).mpr hy), ?_⟩
  · obtain ⟨x, hx⟩ := l.exists_mem_of_ne_nil (by intro h; simp [h] at pos)
    exact ⟨x, Finset.mem_univ _, (mem x).mp hx⟩
  intro x _ hx y _ hy z _ hz
  change x = y ∨ x = z ∨ y = z
  by_contra! ne
  have three : [x, y, z].Nodup := by simp [ne.1, ne.2.1, ne.2.2]
  have sub : [x, y, z] ⊆ l := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> rw [mem] <;> assumption
  have hle := three.length_le_of_subset sub
  rw [List.length_map] at len
  exact (show ¬(3 ≤ 2) by decide) (hle.trans len)

section Close

variable {K : Bool → Type} [∀ i, Group (K i)] [MulAction (CoprodI K)ᵐᵒᵖ C]
  {H : Type*} [Group H] {j : Bool → H →* CoprodI K}
  {S : Bool → CoprodI K → CoprodI K → CoprodI K → CoprodI K → Prop}
  {A : CoprodI K → ℕ} {v : Bool → C → L} {m : List L}

private theorem close [Finite D] (rules : Rules j S A)
    (ok : Compatible j S v) (fold : FoldCondition S v) (inv : Invariant (factor K) v)
    (u : D → Turn (CoprodI K) C) (c : Circuit F a xs) (all : ∀ d, d ∈ a :: xs)
    (trip : Trip (factor K) (!(u a).side) (u a).color (xs.map u) (u a).side q)
    (typed : (u a).old ∈ factor K (u a).side) (last : op (u a).old • q = (u a).color)
    (unch : (u a).old = (u a).new)
    (prod : (u a).old * ((xs.map u).map Turn.old).prod = 1)
    (tile : Mosaic (Tile j S) v (u a).side (u a).new ((xs.map u).map Turn.new))
    (ch : changes v (xs.map u) = m) (pos : m ≠ []) (nd : m.Nodup) (len : m.length ≤ 2) :
    False := by
  classical
  let := Fintype.ofFinite D
  have facts (d) := follow u c.route trip typed last (unch ▸ last) d (all d)
  let w := Turn.old ∘ u
  have bal : Balanced F w a := c.balanced (by rwa [List.map_map] at prod)
  have boundary : Boundary (factor K) Finset.univ F (Turn.side ∘ u) (Turn.color ∘ u) w := by
    refine ⟨⟨a, Finset.mem_univ _⟩, by simp, ?_, fun d _ => (facts d).1, ?_,
      fun d _ => (facts d).2.2.1, ?_⟩
    · exact fun x _ y _ => (c.mem_iff.mp (all x)).symm.trans (c.mem_iff.mp (all y))
    · intro x _
      simpa only [F.apply_symm_apply, w, Function.comp_apply] using
        (facts (F.symm x)).2.1
    intro x _
    obtain ⟨z, hz⟩ := bal
    exact ⟨z, fun d hd => hz d ((c.mem_iff.mp (all x)).trans hd)⟩
  have ch' : changes v ((a :: xs).map u) = m := by
    classical
    simpa [changes, unch] using ch
  obtain ⟨J, pair⟩ := boundary.pair_factor
  have diagram := boundary.mark (u := Turn.new ∘ u) pair inv (changed u all m ch' pos nd len)
    (fun d => (facts d).2.2.2)
  apply diagram.no_mosaic rules ok fold
  intro d _
  rw [List.map_map] at tile
  exact ⟨a, xs, c, (c.mem_iff.mp (all d)).symm, tile⟩

omit [MulAction (CoprodI K)ᵐᵒᵖ C] in
private theorem positions (l : List (Turn (CoprodI K) C)) (d : Turn (CoprodI K) C) :
    ∃ (D : Type) (_ : Fintype D) (F : Perm D) (a : D) (xs : List D)
      (u : D → Turn (CoprodI K) C), Circuit F a xs ∧ (∀ e, e ∈ a :: xs) ∧ u a = d ∧
        xs.map u = l := by
  let r := d :: l
  let s := List.finRange r.length
  have nd : s.Nodup := List.nodup_finRange _
  have mem : ∀ i, i ∈ s := List.mem_finRange
  have eq : s.map r.get = d :: l := List.map_get_finRange r
  obtain ⟨a, xs, se, hd, hl⟩ := List.map_eq_cons_iff.mp eq
  rw [se] at nd mem
  exact ⟨Fin r.length, inferInstance, _, a, xs, r.get, circuit_formPerm nd, mem, hd, hl⟩

/-- Under the square rules, compatibility, fold condition and invariance
under the factors, a based loop spelling one in the free product cannot
change one turn or two turns of distinct values. -/
theorem Loop.obstruction (rules : Rules j S A) (ok : Compatible j S v)
    (fold : FoldCondition S v) (inv : Invariant (factor K) v)
    (h : Loop (factor K) (Tile j S) v i p 1 m)
    (pos : m ≠ []) (nd : m.Nodup) (len : m.length ≤ 2) : False := by
  obtain ⟨x, y, l, hx, hy, _, trip, ch, prod, _, tile⟩ := h
  let d : Turn (CoprodI K) C := ⟨i, op x • p, y * x, y * x⟩
  obtain ⟨D, inst, F, a, xs, u, c, all, hd, hl⟩ := positions l d
  refine close (q := op y⁻¹ • p) rules ok fold inv u c all ?_ ?_ ?_ ?_ ?_ ?_ ?_ pos nd len
  · rw [hd, hl]
    exact trip
  · rw [hd]
    exact (factor K i).mul_mem hy hx
  · simp [hd, d, mul_smul]
  · rw [hd]
  · rw [hd, hl]
    change y * x * _ = 1
    rw [mul_assoc, mul_eq_one_comm]
    exact prod
  · rw [hd, hl]
    exact tile
  rwa [hl]

end Close

end MathlibExt.GroupTheory.PeriodicStabilizer
