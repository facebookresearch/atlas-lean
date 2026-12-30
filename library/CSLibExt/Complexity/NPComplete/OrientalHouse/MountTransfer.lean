/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Unfold
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Weld
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Slots

/-!
# Mounting the switches on a rectangular grid

A hub occupies a row of blocks inside its core. Its slots partition the corners
of that row into receivers and senders. The margin around the row prevents a
receiver from touching a sender on a different hub.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Block Net Switch

variable {A : Type} [DecidableEq A] (N : Net A) (i : OrientalHouseInstance)
  (S : Sewing) (mark : A × Track → S.White × Fin 4) (cut : S.White × Fin 4)
  (U : Point → ℕ × ℕ)

namespace MountTransfer

/-- Disjoint rotated cores fit the board in two-by-two blocks. The hubs have width one to six
blocks, with white complement. Their slots biject with the tracks, advance in network order,
face the given marks, and carry the prescribed clues in region six under `U`. -/
def Rectangles : Prop :=
  ∃ (R C : ℕ) (H : Type) (w : H → ℕ) (o : H → Point) (d : H → Fin 4)
    (slot : (Σ a : H, Fin (2 * w a)) ≃ A × Track),
    let atB := fun a p => o a + Tile.spin (d a) p
    let inside := fun p : Point => 0 ≤ p.1 ∧ p.1 < C ∧ 0 ≤ p.2 ∧ p.2 < R
    rows i = 2 * R ∧ cols i = 2 * C ∧
    (∀ a, 1 ≤ w a ∧ w a ≤ 6) ∧
    (∀ a p, Core.Inside (w a) p → inside (atB a p)) ∧
    (∀ a b p q, Core.Inside (w a) p → Core.Inside (w b) q → atB a p = atB b q → a = b) ∧
    (∀ p, S.white p ↔ inside p ∧ ¬ ∃ a, ∃ k : Fin (w a), p = atB a (k.val, 0)) ∧
    (∀ a (j : Fin (2 * w a)), slot ⟨a, finRotate _ j⟩ = N.advance (slot ⟨a, j⟩)) ∧
    (∀ a (j : Fin (2 * w a)), let x := mark (slot ⟨a, j⟩)
      x.1.val = atB a (Core.track j 1) ∧ x.2 = d a + (face j + 2)) ∧
    (∀ a (j : Fin (2 * w a)),
      U (place (o a) (d a) ((sink j).2, (sink j).1)) = (6, sinkClue (frame (d a)) j) ∧
      U (place (o a) (d a) ((source j).2, (source j).1)) = (6, sourceClue (frame (d a)) j))

private theorem rectangleCells {R C : ℕ} (hr : rows i = 2 * R) (hc : cols i = 2 * C)
    {J : Type} (f : J → Point) (inj : Function.Injective f)
    (cover : ∀ p e, corner p e ∈ Set.range f ↔ 0 ≤ p.1 ∧ p.1 < C ∧ 0 ≤ p.2 ∧ p.2 < R) :
    ∃ cells : J ≃ Cell i, ∀ x, pos (cells x) = f x := by
  have same (p : Point) : p ∈ Set.range f ↔ p ∈ Set.range (@pos i) := by
    obtain ⟨⟨b, e⟩, he, -⟩ := Tile.cell_split p
    change corner b e = p at he
    subst p
    rw [cover]
    have bounds : 0 ≤ b.1 ∧ b.1 < C ∧ 0 ≤ b.2 ∧ b.2 < R ↔
        0 ≤ (corner b e).1 ∧ (corner b e).1 < cols i ∧
        0 ≤ (corner b e).2 ∧ (corner b e).2 < rows i := by
      fin_cases e <;> simp [corner, hr, hc] <;> omega
    rw [bounds]
    constructor
    · intro h
      exact ⟨(⟨(corner b e).2.toNat, by omega⟩, ⟨(corner b e).1.toNat, by omega⟩),
        Prod.ext (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2.2.1)⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      simp [pos]
  have hp : Function.Injective (@pos i) := fun _ _ h => pos_inj h
  let e : Set.range f ≃ Set.range (@pos i) := Equiv.subtypeEquivRight same
  exact ⟨((Equiv.ofInjective f inj).trans e).trans (Equiv.ofInjective pos hp).symm,
    fun x => Equiv.apply_ofInjective_symm hp (e (Equiv.ofInjective f inj x))⟩

private theorem neighbor_inside {w : ℕ} {c : ℤ} (lo : 0 ≤ c) (hi : c < w) (o : Point)
    (d : Fin 4) {p : Point} {e k : Fin 4}
    (h : Neighbor (corner (o + Tile.spin d (c, 0)) e) (corner p k)) :
    ∃ q, Core.Inside w q ∧ o + Tile.spin d q = p := by
  let b := o + Tile.spin d (c, 0)
  have near : b.1 - 1 ≤ p.1 ∧ p.1 ≤ b.1 + 1 ∧ b.2 - 1 ≤ p.2 ∧ p.2 ≤ b.2 + 1 := by
    change Neighbor (corner b e) (corner p k) at h
    fin_cases e <;> fin_cases k <;> simp [Neighbor, corner] at h <;> omega
  refine ⟨Tile.spin (-d) (p - o), ?_⟩
  fin_cases d <;> simp [b, Tile.spin, Core.Inside, Prod.ext_iff] at near ⊢ <;> omega

private theorem spokes (x : S.White × Fin 4) (b : Point) (t : Fin 4)
    (hp : x.1.val = b + delta t) (hd : x.2 = t + 2) (hub : ¬S.white b) :
    S.atCorner x = corner b (t + 1) + delta t ∧
    S.atCorner (S.seams.contour x) = corner b t + delta t := by
  have neg : delta x.2 = -delta t := by rw [hd]; fin_cases t <;> rfl
  have back : x.1.val + delta x.2 = b := by rw [hp, neg, add_neg_cancel_right]
  have fixed : S.exchange x = x := S.fixed fun u => hub (back ▸ u.1)
  constructor
  · have h := across x.1.val x.2
    rw [back, show x.2 + 2 = t by rw [hd]; omega, neg, ← sub_eq_add_neg] at h
    exact sub_eq_iff_eq_add.mp h.symm
  · change corner (S.exchange x).1.val (finRotate 4 (S.exchange x).2) = _
    rw [fixed, finRotate_apply, hp, hd, across]

open scoped Classical in
/-- Given `Rectangles`, a rooted seam forest with the specified order labels, and an unmarked
cut whose successor and source give the board endpoints, suppose the board reads `U` and
white corners avoid region six. Then the network embeds with those seams, marks, cut, and
white positions. Both cells across each marked side lie in region six. -/
theorem assemble (forest : S.seams.Forest) (rooted : S.seams.Rooted mark)
    (labels : Orbit.OrderLabels S.seams.contour mark N.circles)
    (free : ∀ j, cut ≠ mark j) (first : Stamp.rc (S.atCorner (S.seams.contour cut)) = i.1)
    (last : Stamp.rc (S.atCorner cut) = i.2.1)
    (read : ∀ x : Cell i, entry i x = U (pos x)) (plain : ∀ x, (U (S.atCorner x)).1 ≠ 6)
    (h : Rectangles N i S mark U) :
    ∃ E : N.Embedding S.White i, E.seams = S.seams ∧ E.mark = mark ∧ E.cut = cut ∧
      (∀ x, pos (E.cells (.inl x)) = S.atCorner x) ∧
      ∀ j, let x := mark j
        pos (E.cells (.inr (.inl j))) = S.atCorner x + delta x.2 ∧
        pos (E.cells (.inr (.inr j))) = S.atCorner (S.seams.contour x) + delta x.2 ∧
        (U (pos (E.cells (.inr (.inl j))))).1 = 6 ∧ (U (pos (E.cells (.inr (.inr j))))).1 = 6 := by
  obtain ⟨R, C, H, w, o, d, slot, h⟩ := h
  dsimp only at h
  obtain ⟨hr, hc, size, fits, disjoint, white, next, marks, paint⟩ := h
  let hub (a : H) (j : Fin (2 * w a)) := o a + Tile.spin (d a) (Core.column j, 0)
  have col (a : H) (j : Fin (2 * w a)) : 0 ≤ Core.column j ∧ Core.column j < w a := by
    unfold Core.column
    split <;> omega
  have member (a : H) (j : Fin (2 * w a)) : Core.Inside (w a) (Core.column j, 0) := by
    have := col a j
    simp only [Core.Inside]
    omega
  have dark (a : H) (j : Fin (2 * w a)) : ¬S.white (hub a j) := by
    obtain ⟨lo, hi⟩ := col a j
    intro hw
    exact ((white _).mp hw).2 ⟨a, ⟨(Core.column j).toNat, by omega⟩,
      by simp only [hub, Int.toNat_of_nonneg lo]⟩
  -- Offset one is the receiver, offset zero the sender, in clockwise order.
  let addr (r : Fin 4) (j : A × Track) :=
    let z := slot.symm j
    corner (hub z.1 z.2) (d z.1 + (face z.2 + r))
  have loc (a : H) (j : Fin (2 * w a)) (r) :
      addr r (slot ⟨a, j⟩) = corner (hub a j) (d a + (face j + r)) := by
    unfold addr
    rw [slot.symm_apply_apply]
  have unique {r s : Fin 4} (h₁ : r = 0 ∨ r = 1) (h₂ : s = 0 ∨ s = 1)
      {u v} (eq : addr r u = addr s v) : u = v ∧ r = s := by
    obtain ⟨⟨a, j⟩, rfl⟩ := slot.surjective u
    obtain ⟨⟨b, k⟩, rfl⟩ := slot.surjective v
    rw [loc, loc] at eq
    obtain ⟨hp, hd⟩ := corner_inj eq
    obtain rfl := disjoint a b _ _ (member a j) (member b k) hp
    have he : Core.column j = Core.column k := by
      have e := add_left_cancel hp
      generalize d a = t at e
      fin_cases t <;> simpa [Tile.spin] using e
    have hf := add_left_cancel hd
    have hj : j = k := (slots _ (col a j).1 (col a j).2 (face j + r)).unique
      ⟨rfl, by rcases h₁ with rfl | rfl <;> simp⟩
      ⟨he.symm, by rw [hf]; rcases h₂ with rfl | rfl <;> simp⟩
    subst k
    exact ⟨rfl, add_left_cancel hf⟩
  let f := Sum.elim S.atCorner (Sum.elim (addr 1) (addr 0))
  have inj : Function.Injective f := by
    refine Sum.elim_injective.mpr ⟨S.injective, Sum.elim_injective.mpr
      ⟨fun _ _ h => (unique (.inr rfl) (.inr rfl) h).1,
       fun _ _ h => (unique (.inl rfl) (.inl rfl) h).1,
       fun _ _ h => absurd (unique (.inr rfl) (.inl rfl) h).2 (by decide)⟩, ?_⟩
    rintro x (j | j) e <;> exact dark _ _ ((corner_inj e).1 ▸ x.1.property)
  have cover (p : Point) (e : Fin 4) : corner p e ∈ Set.range f ↔
      0 ≤ p.1 ∧ p.1 < C ∧ 0 ≤ p.2 ∧ p.2 < R := by
    constructor
    · rintro ⟨x | j | j, eq⟩ <;> obtain rfl := (corner_inj eq).1
      · exact ((white _).mp x.1.property).1
      · exact fits _ _ (member (slot.symm j).1 (slot.symm j).2)
      · exact fits _ _ (member (slot.symm j).1 (slot.symm j).2)
    · intro hp
      by_cases hw : S.white p
      · exact ⟨.inl (⟨p, hw⟩, e), rfl⟩
      obtain ⟨a, k, rfl⟩ := not_not.mp fun hn => hw ((white p).mpr ⟨hp, hn⟩)
      obtain ⟨j, ⟨hj, hside⟩, -⟩ := slots (w := w a) k.val (by omega) (by omega) (e - d a)
      rcases hside with sender | receiver
      · refine ⟨.inr (.inr (slot ⟨a, j⟩)), ?_⟩
        change addr 0 _ = _
        rw [loc]
        unfold hub
        rw [hj, add_zero, sender, add_comm (d a), sub_add_cancel]
      · refine ⟨.inr (.inl (slot ⟨a, j⟩)), ?_⟩
        change addr 1 _ = _
        rw [loc]
        unfold hub
        rw [hj, receiver, add_comm (d a), sub_add_cancel]
  obtain ⟨cells, position⟩ := rectangleCells i hr hc f inj cover
  let recv (j) := cells (.inr (.inl j))
  let send (j) := cells (.inr (.inr j))
  have light (x) : pos (cells (.inl x)) = S.atCorner x := position _
  have rc (x) : coords (cells (.inl x)) = Stamp.rc (S.atCorner x) := by
    rw [← light]
    simp [Stamp.rc, coords, pos]
  have pairAt (a : H) (j : Fin (2 * w a)) :
      pos (recv (slot ⟨a, j⟩)) = corner (hub a j) (d a + face j + 1) ∧
      pos (send (slot ⟨a, j⟩)) = corner (hub a j) (d a + face j) := by
    simp only [recv, send, position, f, Sum.elim_inl, Sum.elim_inr, loc, add_zero, add_assoc,
      and_self]
  have placed (a : H) (j : Fin (2 * w a)) :
      pos (recv (slot ⟨a, j⟩)) = place (o a) (d a) ((sink j).2, (sink j).1) ∧
      pos (send (slot ⟨a, j⟩)) = place (o a) (d a) ((source j).2, (source j).1) := by
    rw [← (Block.pair j).2, ← (Block.pair j).1, tile, tile, ← add_assoc]
    exact pairAt a j
  have ink (a : H) (j : Fin (2 * w a)) :
      U (pos (recv (slot ⟨a, j⟩))) = (6, sinkClue (frame (d a)) j) ∧
      U (pos (send (slot ⟨a, j⟩))) = (6, sourceClue (frame (d a)) j) := by
    rw [(placed a j).1, (placed a j).2]
    exact paint a j
  have wire (a : H) (j : Fin (2 * w a)) :
      S.atCorner (mark (slot ⟨a, j⟩)) = pos (recv (slot ⟨a, j⟩)) + delta (d a + face j) ∧
      S.atCorner (S.seams.contour (mark (slot ⟨a, j⟩))) =
        pos (send (slot ⟨a, j⟩)) + delta (d a + face j) := by
    rw [(pairAt a j).1, (pairAt a j).2]
    refine spokes S _ _ _ ?_ ((marks a j).2.trans (add_assoc _ _ _).symm) (dark a j)
    have step : Core.track j 1 = (Core.column j, 0) + delta (face j) := by
      rw [(Core.ends (size a).2 j).2.1]
      unfold face
      split <;> simp [delta]
    have shift := Tile.step 0 (Core.column j, 0) (d a) (face j)
    rw [Tile.put, Tile.put, add_assoc] at shift
    rw [(marks a j).1, step, add_left_cancel shift, ← add_assoc]
  have mount (v) : ∃ M : N.Mounted i (labels.reference cells) recv send, v ∈ Set.range M.slot := by
    obtain ⟨⟨a, j⟩, rfl⟩ := slot.surjective v
    refine ⟨{ origin := o a
              dir := d a
              width := w a
              slot := fun k => slot ⟨a, k⟩
              inj := slot.injective.comp sigma_mk_injective
              next := next a
              label := 6
              inPos := fun k => (placed a k).1
              outPos := fun k => (placed a k).2
              inside := ?_
              marks := fun k => by rw [read, read]; exact ink a k
              inWire := ?_
              outWire := ?_
              isolated := ?_ }, ⟨j, rfl⟩⟩
    · intro k he
      have hxy := he.trans ((rc cut).trans last).symm
      have eq : recv (slot ⟨a, k⟩) = cells (.inl cut) :=
        Prod.ext (Fin.ext (congrArg Prod.fst hxy)) (Fin.ext (congrArg Prod.snd hxy))
      simp [recv] at eq
    · intro k
      have back : (labels.reference cells).symm (recv (slot ⟨a, k⟩)) =
          cells (.inl (mark (slot ⟨a, k⟩))) :=
        (Equiv.symm_apply_eq _).mpr ((labels.detours cells).enter _).symm
      rw [back, read, light]
      exact ⟨plain _, (wire a k).1⟩
    · intro k
      have leave : labels.reference cells (send (slot ⟨a, k⟩)) =
          cells (.inl (S.seams.contour (mark (slot ⟨a, k⟩)))) := (labels.detours cells).leave _
      rw [leave, read, light]
      exact ⟨plain _, (wire a k).2⟩
    · intro k u hn
      obtain ⟨⟨b, l⟩, rfl⟩ := slot.surjective u
      rw [(pairAt a k).1, (pairAt b l).2] at hn
      obtain ⟨q, hq, eq⟩ := neighbor_inside (col a k).1 (col a k).2 (o a) (d a) hn
      obtain rfl := disjoint a b _ _ hq (member b l) eq
      exact ⟨l, rfl⟩
  refine ⟨⟨S.seams, forest, mark, rooted, labels, cells, cut, free,
    (rc _).trans first, (rc _).trans last, mount⟩, rfl, rfl, rfl, light, ?_⟩
  intro v
  obtain ⟨⟨a, j⟩, rfl⟩ := slot.surjective v
  have rev : delta (mark (slot ⟨a, j⟩)).2 = -delta (d a + face j) := by
    rw [(marks a j).2, ← add_assoc]
    exact (by decide : ∀ t : Fin 4, delta (t + 2) = -delta t) _
  dsimp only
  rw [(wire a j).1, (wire a j).2, rev, add_neg_cancel_right, add_neg_cancel_right]
  exact ⟨rfl, rfl, congrArg Prod.fst (ink a j).1, congrArg Prod.fst (ink a j).2⟩

end MountTransfer

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
