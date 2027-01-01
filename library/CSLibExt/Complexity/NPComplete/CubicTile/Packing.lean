/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.CubicCycle

/-!
# Independent sets on the cycle with matching chords

A chosen site contributes one more than the neutral score in its group.
When reading a selection, count a site only if its score exceeds the
neutral score. Such a group uses all three even path positions, so two
sites joined by a bridge cannot both contribute the extra vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Finset Book Contact

variable {m n : ℕ} {bits : List Bool} {r : Coord m n → Finset ℕ} {S : Finset (Site m n)}
  {t : Site m n → Finset ℕ} {g : Site m n} {a : ℕ}

private theorem pos_bound (odd : Bool) {v : ℕ} (hv : v < 471) : pos odd v < 471 := by
  by_cases hb : v < 469
  · have := (pos_lt odd v).mpr hb
    omega
  · have hl := (ranks_perm odd).length_eq.trans List.length_range
    rw [pos, List.getD_eq_default _ _ (by omega)]
    exact hv

private theorem pos_onto (odd : Bool) (i : Fin 471) : ∃ v < 471, pos odd v = i.val := by
  let f (j : Fin 471) : Fin 471 := ⟨pos odd j, pos_bound odd j.isLt⟩
  have hf : Function.Injective f :=
    fun _ _ h => Fin.ext (pos_injective odd (congrArg Fin.val h))
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hf i
  exact ⟨j, j.isLt, congrArg Fin.val hj⟩

private def sites (r : Coord m n → Finset ℕ) : Finset (Site m n) :=
  univ.filter fun g => g.2.val ∈ (r g.1).image (pos (oddRow g.1))

private theorem sites_card (hr : ∀ x, r x ⊆ range 471) :
    (sites r).card = ∑ x, (r x).card := by
  rw [sites, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  let f := pos (oddRow x)
  change (∑ i : Fin 471, if i.val ∈ (r x).image f then 1 else 0) = _
  rw [← card_filter]
  symm
  refine card_bij (fun a ha => ⟨f a, pos_bound _ (mem_range.mp (hr x ha))⟩) ?_ ?_ ?_
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ ha⟩
  · exact fun _ _ _ _ he => pos_injective _ (congrArg Fin.val he)
  · intro i hi
    obtain ⟨a, ha, he⟩ := mem_image.mp (mem_filter.mp hi).2
    exact ⟨a, ha, Fin.ext he⟩

private theorem sites_onto (S : Finset (Site m n)) :
    ∃ r, (∀ x, r x ⊆ range 471) ∧ sites (m := m) (n := n) r = S := by
  let r (x : Coord m n) := (range 471).filter fun v =>
    ∃ i : Fin 471, (x, i) ∈ S ∧ pos (oddRow x) v = i.val
  refine ⟨r, fun _ => filter_subset .., ?_⟩
  ext ⟨x, i⟩
  simp only [sites, r, mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · rintro ⟨v, ⟨_, j, hj, he⟩, hv⟩
    exact Fin.ext (he.symm.trans hv) ▸ hj
  · intro hi
    obtain ⟨v, hv, he⟩ := pos_onto (oddRow x) i
    exact ⟨v, ⟨hv, i, hi, he⟩, he⟩

private theorem hit_sites (r : Coord m n → Finset ℕ) (x : Contact m n) :
    Hit (oddRow x.1.1) (r x.1.1) (slot x) ↔ x.1 ∈ sites r := by
  simp [Hit, sites, (decode x).1]

/-- A set of sites avoids all bridges in the output cycle. -/
def Clear (bits : List Bool) (S : Finset (Site m n)) : Prop :=
  ∀ p x y, Bridge bits p x y → x.1 ∈ S → y.1 ∉ S

private theorem avoids_iff_clear : AvoidsMatch bits r ↔ Clear bits (sites r) := by
  constructor
  · intro h p x y he hx hy
    exact h p _ _ _ _ he ((hit_sites r x).mpr hx) ((hit_sites r y).mpr hy)
  · intro h p x a y b he hx hy
    obtain ⟨u, rfl, rfl⟩ := exists_slot x he.used.bounds.1
    obtain ⟨v, rfl, rfl⟩ := exists_slot y he.symm.used.bounds.1
    exact h p u v he ((hit_sites r u).mp hx) ((hit_sites r v).mp hy)

/-- For a positive width, satisfiability is equivalent to choosing at least
230 sites per block on average without selecting both ends of a bridge. -/
theorem clear_iff (m n : ℕ) (hn : 0 < n) (bits : List Bool) :
    (∃ S : Finset (Site m n), Clear bits S ∧ m * n * 230 ≤ S.card) ↔ GridSat m n bits := by
  rw [← match_iff m n hn bits]
  constructor
  · rintro ⟨S, h, hc⟩
    obtain ⟨r, hr, rfl⟩ := sites_onto S
    exact ⟨r, hr, avoids_iff_clear.mpr h, (sites_card hr) ▸ hc⟩
  · rintro ⟨r, hr, h, hc⟩
    exact ⟨sites r, avoids_iff_clear.mp h, hc.trans_eq (sites_card hr).symm⟩

/-- A set of vertex numbers lies in the grid's range and avoids all cycle
edges and chords. -/
def Independent (m n : ℕ) (bits : List Bool) (s : Finset ℕ) : Prop :=
  s ⊆ range (order m n) ∧ ∀ a ∈ s, ∀ b ∈ s, ¬Adj m n bits a b

private theorem gather_iff (ht : ∀ g, (groupShape bits g).Free (t g))
    (ha : a < (groupShape bits g).size) :
    vertex bits g a ∈ gather bits t ↔ a ∈ t g := by
  rw [mem_gather]
  constructor
  · rintro ⟨h, b, hb, he⟩
    obtain ⟨rfl, rfl⟩ := vertex_inj ((ht h).1 b hb).1 ha he
    exact hb
  · exact fun h => ⟨g, a, h, rfl⟩

private theorem between_groups (ht : ∀ g, (groupShape bits g).Free (t g))
    (ho : ∀ g a, a ∈ t g → 0 < a ∧ a + 1 < (groupShape bits g).size)
    {a b : ℕ} (ha : a ∈ gather bits t) (hb : b ∈ gather bits t) :
    ¬Consecutive (order m n) a b := by
  have step (v : ℕ) (hv : v ∈ gather bits t) :
      v ≠ 0 ∧ v + 1 ∉ gather bits t := by
    obtain ⟨g, i, hi, rfl⟩ := mem_gather.mp hv
    obtain ⟨h₀, h₁⟩ := ho g i hi
    refine ⟨by unfold vertex; omega, fun h => (ht g).1 i hi |>.2 ?_⟩
    exact (gather_iff ht h₁).mp h
  obtain ⟨h₁, h₂⟩ := step a ha
  obtain ⟨h₃, h₄⟩ := step b hb
  rintro (rfl | rfl | ⟨he, _⟩ | ⟨he, _⟩)
  · exact h₂ hb
  · exact h₄ ha
  · exact h₁ he
  · exact h₃ he

private theorem inside_groups (ht : ∀ g, (groupShape bits g).Free (t g))
    (hc : Clear bits S)
    (hp : ∀ g, ∀ i < 3, (groupShape bits g).contact i ∈ t g ↔ g ∈ S)
    {a b : ℕ} {p : Bool} (ha : a ∈ gather bits t) (hb : b ∈ gather bits t)
    (he : Chord m n bits p a b) : False := by
  cases he with
  | @inner g p i j h =>
    rcases h with h | h
    · obtain ⟨h₁, h₂, _⟩ := Shape.chord_bounds h
      exact (ht g).2 _ _ _ h ((gather_iff ht (by omega)).mp ha) ((gather_iff ht h₂).mp hb)
    · obtain ⟨h₁, h₂, _⟩ := Shape.chord_bounds h
      exact (ht g).2 _ _ _ h ((gather_iff ht (by omega)).mp hb) ((gather_iff ht h₂).mp ha)
  | @outer x y p h =>
    have hx := (gather_iff ht (valid bits x)).mp ha
    have hy := (gather_iff ht (valid bits y)).mp hb
    exact hc _ _ _ h ((hp _ _ x.2.isLt).mp hx) ((hp _ _ y.2.isLt).mp hy)

private theorem sum_sites (S : Finset (Site m n)) :
    (∑ g, (decide (g ∈ S)).toNat) = S.card := by
  have he (g : Site m n) : (decide (g ∈ S)).toNat = if g ∈ S then 1 else 0 := by
    by_cases h : g ∈ S <;> simp [h]
  simp [he]

/-- Realize each bridge-free set of sites by an independent set on the full
cycle. Its size is the neutral score plus one for each chosen site. -/
theorem Clear.realize (h : Clear bits S) :
    ∃ s, Independent m n bits s ∧ s.card = m * n * 8949 + S.card := by
  choose t ht using fun g => (groupShape bits g).realize (decide (g ∈ S))
  have hf := fun g => (ht g).1
  have hv (g) a (ha : a ∈ t g) := ((hf g).1 a ha).1
  have ho := fun g => (ht g).2.2.1
  have hp (g) i (hi : i < 3) : (groupShape bits g).contact i ∈ t g ↔ g ∈ S := by
    simpa only [decide_eq_true_eq] using (ht g).2.2.2 i hi
  refine ⟨gather bits t, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨g, b, hb, rfl⟩ := mem_gather.mp ha
    exact mem_range.mpr (vertex_lt (hv g b hb))
  · rintro a ha b hb (hc | ⟨p, he⟩)
    · exact between_groups hf ho ha hb hc
    · exact inside_groups hf h hp ha hb he
  · rw [card_gather hv, ← total_score m n bits, ← sum_sites S, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => (ht g).2.1

/-- From any independent set of vertices, recover bridge-free sites whose number plus the
neutral score of 8949 per cell bounds the size of that set from above. -/
theorem Independent.project {s : Finset ℕ} (h : Independent m n bits s) :
    ∃ S : Finset (Site m n), Clear bits S ∧ s.card ≤ m * n * 8949 + S.card := by
  let t := fun g : Site m n =>
    (range (groupShape bits g).size).filter fun a => vertex bits g a ∈ s
  have hv (g) (a) (ha : a ∈ t g) := mem_range.mp (mem_filter.mp ha).1
  have hs (g) (a) (ha : a ∈ t g) : vertex bits g a ∈ s := (mem_filter.mp ha).2
  have ht (g) : (groupShape bits g).Free (t g) := by
    constructor
    · intro a ha
      refine ⟨hv g a ha, fun hb => ?_⟩
      exact h.2 _ (hs g a ha) _ (hs g _ hb) (.inl (.inl rfl))
    · intro a b p he ha hb
      exact h.2 _ (hs g a ha) _ (hs g b hb) (.inr ⟨p, .inner (.inl he)⟩)
  have heq : s = gather bits t := by
    ext a
    rw [mem_gather]
    constructor
    · intro ha
      obtain ⟨g, b, hb, rfl⟩ := exists_vertex bits (mem_range.mp (h.1 ha))
      exact ⟨g, b, mem_filter.mpr ⟨mem_range.mpr hb, ha⟩, rfl⟩
    · rintro ⟨g, b, hb, rfl⟩
      exact hs g b hb
  let S := univ.filter fun g => (groupShape bits g).score < (t g).card
  have hc (x : Contact m n) (hx : x.1 ∈ S) : atVertex bits x ∈ s := by
    apply hs
    by_contra hn
    exact (mem_filter.mp hx).2.not_ge ((ht x.1).missing x.2.isLt hn)
  refine ⟨S, ?_, ?_⟩
  · intro p x y hxy hx hy
    exact h.2 _ (hc x hx) _ (hc y hy) (.inr ⟨p, .outer hxy⟩)
  · rw [heq, card_gather hv, ← total_score m n bits, ← sum_sites S, ← sum_add_distrib]
    refine sum_le_sum (fun g _ => ?_)
    by_cases hg : g ∈ S
    · simpa [hg] using (ht g).bound
    · have hb : ¬ (groupShape bits g).score < (t g).card := fun hh =>
        hg (mem_filter.mpr ⟨mem_univ _, hh⟩)
      exact (not_lt.mp hb).trans (Nat.le_add_right ..)

/-- For positive width, an independent set of at least `m * n * 9179` vertices on the cycle
with its chords exists exactly when the grid is satisfiable. -/
theorem independent_iff (m n : ℕ) (hn : 0 < n) (bits : List Bool) :
    (∃ s, Independent m n bits s ∧ m * n * 9179 ≤ s.card) ↔ GridSat m n bits := by
  rw [← clear_iff m n hn bits]
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain ⟨S, he, hb⟩ := hs.project
    exact ⟨S, he, by omega⟩
  · rintro ⟨S, he, hb⟩
    obtain ⟨s, hs, hc⟩ := he.realize
    exact ⟨s, hs, by omega⟩

end MetaMathlibExt.Complexity.NPComplete.CubicTile
