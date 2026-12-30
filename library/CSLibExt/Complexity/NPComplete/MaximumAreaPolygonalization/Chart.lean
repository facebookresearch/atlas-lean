/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Lanes

/-!
# Assigning coordinates to the shares of a square

Place the centers at integer multiples of 20000. Use a half-open
square for counting points, so a horizontal joint belongs to the
square on the left and a vertical joint to the lower square. For
edges use closed segments in both squares. At a common location
the shares must agree on the choice and rotation of the template.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Tiles Spin

/-- Square address, in row and column order, and orientation. -/
structure Pose where
  addr : Z
  spin : Spin
  deriving DecidableEq

/-- Translation for a given address measured from the first center. -/
def vector (a : Z) : Z := (20000 * a.2, -(20000 * a.1))

/-- The world coordinate of a relative point in the square. -/
def Pose.put (p : Pose) (v x : Z) : Z := v + vector p.addr + rot p.spin x

/-- A translation by a whole number of squares. -/
def Pose.shift (p : Pose) (a : Z) : Pose := ⟨a + p.addr, p.spin⟩

/-- Placement commutes with moving the origin by any lattice vector. -/
theorem Pose.put_shift (p : Pose) (a v x : Z) :
    (p.shift a).put v x = p.put (v + vector a) x := by
  simp [put, shift, vector, Prod.ext_iff]
  omega

/-- For a point of the closed square, test the two strict lower
bounds of the half-open convention. -/
def Pose.keeps (p : Pose) (x : Z) : Bool :=
  decide (-10000 < (rot p.spin x).1 ∧ -10000 < (rot p.spin x).2)

private theorem rot_inj (r : Spin) : Function.Injective (rot r) := by
  intro x y h
  cases r <;> simpa [rot, Prod.ext_iff, and_comm] using h

/-- The placement of points in a single square is injective. -/
theorem Pose.injective (p : Pose) (v : Z) : Function.Injective (p.put v) :=
  fun _ _ h => rot_inj _ (add_left_cancel h)

/-- A corner's exterior test is preserved by the four allowed rotations
and arbitrary translation. -/
theorem Pose.outward (p : Pose) (v : Z) {x a c r : Z} (h : outward x a c r) :
    Lanes.outward (p.put v x) (p.put v a) (p.put v c) (p.put v r) := by
  have ht (y z : Z) : tri (p.put v x) (p.put v y) (p.put v z) = tri x y z := by
    unfold put
    cases p.spin <;> simp [tri_eq_det, det, rot] <;> ring
  simpa only [Lanes.outward, ht] using h

/-- A share assigned to an oriented square. -/
structure Stamp where
  pose : Pose
  part : Share
  deriving DecidableEq

/-- The glyph specified at this address. -/
def Stamp.glyph (a : Stamp) : Glyph := (a.part.shape, a.pose.spin)

/-- The coordinates of a share counted on its half-open square. -/
def Stamp.stock (v : Z) (a : Stamp) : Multiset Z :=
  ↑((a.part.pile.filter a.pose.keeps).map (a.pose.put v))

/-- A collection has no repeated share, and all shares at the same
address specify the same glyph. -/
structure Compatible (l : Multiset Stamp) : Prop where
  distinct : l.Nodup
  agree : ∀ a ∈ l, ∀ b ∈ l, a.pose.addr = b.pose.addr → a.glyph = b.glyph

variable {v x y : Z} {a b : Stamp} {l : Multiset Stamp}

/-- The half-open bounds in world coordinates. -/
theorem Stamp.in_square (h : x ∈ stock v a) :
    let c := v + vector a.pose.addr
    c.1 - 10000 < x.1 ∧ x.1 ≤ c.1 + 10000 ∧ c.2 - 10000 < x.2 ∧ x.2 ≤ c.2 + 10000 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (show x ∈ _ from Multiset.mem_coe.mp h)
  obtain ⟨hz, hk⟩ := List.mem_filter.mp hz
  have hb := (Share.bounds a.part.shape).2.1 z
    (List.mem_flatMap.mpr ⟨a.part, a.part.mem, hz⟩)
  have hr : |(rot a.pose.spin z).1| ≤ 10000 ∧ |(rot a.pose.spin z).2| ≤ 10000 := by
    cases a.pose.spin <;> simpa [rot, and_comm] using hb
  simp only [abs_le] at hr
  simp only [Pose.keeps, decide_eq_true_eq] at hk
  simp only [Pose.put, Prod.fst_add, Prod.snd_add]
  omega

private theorem address (ha : x ∈ Stamp.stock v a) (hb : x ∈ Stamp.stock v b) :
    a.pose.addr = b.pose.addr := by
  have h := Stamp.in_square ha
  have h' := Stamp.in_square hb
  simp only [vector, Prod.fst_add, Prod.snd_add] at h h'
  ext <;> omega

/-- On a compatible collection, every coordinate counted by the
half-open convention belongs to a unique share. -/
theorem Compatible.unique (h : Compatible l) (ha : a ∈ l) (hb : b ∈ l)
    (h₁ : x ∈ Stamp.stock v a) (h₂ : x ∈ Stamp.stock v b) : a = b := by
  have hd := address h₁ h₂
  have hg := h.agree a ha b hb hd
  rcases a with ⟨⟨i, r⟩, a⟩
  rcases b with ⟨⟨j, s⟩, b⟩
  change i = j at hd
  change (a.shape, r) = (b.shape, s) at hg
  obtain rfl := hd
  obtain ⟨he, rfl⟩ := Prod.mk.inj hg
  simp only [Stamp.stock, Multiset.mem_coe, List.mem_map, List.mem_filter] at h₁ h₂
  obtain ⟨z, ⟨hz, _⟩, rfl⟩ := h₁
  obtain ⟨w, ⟨hw, _⟩, he'⟩ := h₂
  obtain rfl := Pose.injective _ _ he'
  rw [Share.unique he hz hw]

/-- On a compatible collection, the full stock has no repetition. -/
theorem Compatible.nodup (h : Compatible l) (v : Z) :
    (l.bind (Stamp.stock v)).Nodup := by
  apply Multiset.nodup_bind.mpr
  constructor
  · exact fun a _ => Multiset.coe_nodup.mpr
      ((a.part.nodup.filter _).map (a.pose.injective _))
  · refine Multiset.Nodup.pairwise ?_ h.distinct
    intro a ha b hb hn
    exact Multiset.disjoint_left.mpr (fun {_} h₁ h₂ => hn (h.unique ha hb h₁ h₂))

private theorem rotated (g : Shape) (r : Spin) :
    ∀ e ∈ arcs (piece g), (rot r e.1, rot r e.2) ∈ arcs (tile (g, r)) := by
  cases g <;> cases r <;> decide +kernel

/-- A segment in either direction of any of the placed templates. -/
def Ink (l : Multiset Stamp) (v x y : Z) :=
  ∃ a ∈ l, ∃ u w, segmentIn a.part.shape u w ∧ a.pose.put v u = x ∧ a.pose.put v w = y

/-- Reversing a segment preserves membership in the placed templates. -/
theorem Ink.symm (h : Ink l v x y) : Ink l v y x := by
  obtain ⟨a, ha, u, w, he, rfl, rfl⟩ := h
  exact ⟨a, ha, w, u, he.symm, rfl, rfl⟩

/-- A segment of a share's unrotated template belongs to the drawing
after placement. -/
theorem Stamp.draw {u w : Z} (ha : a ∈ l) (he : segmentIn a.part.shape u w) :
    Ink l v (a.pose.put v u) (a.pose.put v w) := ⟨a, ha, u, w, he, rfl, rfl⟩

private theorem as_pattern {o : Z} {p : Pattern}
    (h : ∀ t ∈ l, o.1 ≤ t.pose.addr.1 ∧ o.2 ≤ t.pose.addr.2 ∧
      p (t.pose.addr.1 - o.1).toNat (t.pose.addr.2 - o.2).toNat = t.glyph)
    (ha : a ∈ l) (he : segmentIn a.part.shape x y) :
    ∃ e, Drawn p (v + vector o) e ∧ trace e = trace (a.pose.put v x, a.pose.put v y) ∧
      (e = (a.pose.put v x, a.pose.put v y) ∨ e = (a.pose.put v y, a.pose.put v x)) := by
  obtain ⟨h₁, h₂, hp⟩ := h a ha
  have hv : base (v + vector o) (a.pose.addr.1 - o.1).toNat (a.pose.addr.2 - o.2).toNat =
      v + vector a.pose.addr := by
    simp only [vector, base, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  have hd (u w : Z) (huw : (u, w) ∈ arcs (piece a.part.shape)) :
      Drawn p (v + vector o) (a.pose.put v u, a.pose.put v w) := by
    refine ⟨(a.pose.addr.1 - o.1).toNat, (a.pose.addr.2 - o.2).toNat,
      (rot a.pose.spin u, rot a.pose.spin w), ?_, ?_⟩
    · rw [hp]
      exact rotated _ _ _ huw
    · rw [hv]
      rfl
  cases he with
  | inl h => exact ⟨_, hd _ _ h, rfl, Or.inl rfl⟩
  | inr h => exact ⟨_, hd _ _ h, segment_symm ℝ _ _, Or.inr rfl⟩

/-- Two template segments without common endpoints in a compatible
collection have disjoint closed traces. -/
theorem Compatible.apart {z w : Z} (h : Compatible l) (ha : Ink l v x y)
    (hb : Ink l v z w) (hsep : Separate (x, y) (z, w)) :
    Disjoint (trace (x, y)) (trace (z, w)) := by
  classical
  obtain ⟨a, ha, x, y, hx, rfl, rfl⟩ := ha
  obtain ⟨b, hb, z, w, hz, rfl, rfl⟩ := hb
  let o : Z := (min a.pose.addr.1 b.pose.addr.1, min a.pose.addr.2 b.pose.addr.2)
  let p : Pattern := fun i j =>
    if (o.1 + i, o.2 + j) = a.pose.addr then a.glyph else b.glyph
  let k : Multiset Stamp := {a, b}
  have hp : ∀ t ∈ k, o.1 ≤ t.pose.addr.1 ∧ o.2 ≤ t.pose.addr.2 ∧
      p (t.pose.addr.1 - o.1).toNat (t.pose.addr.2 - o.2).toNat = t.glyph := by
    intro t ht
    have ht' : t = a ∨ t = b := by simpa [k] using ht
    have ho : o.1 ≤ t.pose.addr.1 ∧ o.2 ≤ t.pose.addr.2 := by
      rcases ht' with rfl | rfl <;> simp [o]
    refine ⟨ho.1, ho.2, ?_⟩
    unfold p
    rw [show (o.1 + (t.pose.addr.1 - o.1).toNat, o.2 + (t.pose.addr.2 - o.2).toNat) =
      t.pose.addr by ext <;> simp only <;> omega]
    split
    · rename_i he
      exact h.agree _ ha _ (ht'.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) he.symm
    · grind
  obtain ⟨e, he, tr₁, e₁⟩ := as_pattern (v := v) hp (a := a) (by simp [k]) hx
  obtain ⟨f, hf, tr₂, e₂⟩ := as_pattern (v := v) hp (a := b) (by simp [k]) hz
  rw [← tr₁, ← tr₂]
  apply Tiles.apart he hf
  rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;>
    simp only [Separate] at * <;> tauto

/-- A bundle mouth after placement, retaining the local frame of the square. -/
structure Socket where
  pose : Pose
  mouth : Mouth
  deriving DecidableEq

/-- Rotation of an individual side along with the square. -/
def facing (p r : Spin) := back (back p east) r

/-- Movement across a side, in row and column order. -/
def hop : Spin → Z
  | east => (0, 1)
  | west => (0, -1)
  | north => (-1, 0)
  | south => (1, 0)

/-- The world direction of a placed mouth. -/
def Socket.side (a : Socket) := facing a.pose.spin a.mouth.side

/-- Two adjacent sockets use opposite sides and opposite signed offsets. -/
def Meets (a b : Socket) : Prop :=
  b.pose.addr = a.pose.addr + hop a.side ∧ b.side = back west a.side ∧
    b.mouth.offset = -a.mouth.offset

/-- Decide whether socket `b` is one hop from `a` in the direction of `a.side`, with the
opposite side and negated mouth offset. -/
instance instDecidableMeets (a b : Socket) : Decidable (Meets a b) := by
  unfold Meets
  infer_instance

/-- The owner is the square on the left of a horizontal joint or
below a vertical one. -/
def Socket.owns (a : Socket) : Bool := a.side == east || a.side == north

/-- The support of a socket translated and rotated into its global frame. -/
def Socket.point (a : Socket) (v : Z) (t : ℤ) :=
  v + vector a.pose.addr + rot a.side (10000, a.mouth.offset + t)

private theorem twice (p r : Spin) (q : Z) : rot p (rot r q) = rot (facing p r) q := by
  cases p <;> cases r <;> simp [rot, facing, back]

/-- Coordinates of an outgoing track. -/
theorem Socket.send (a : Socket) (v : Z) (i : Fin 6) :
    a.pose.put v (a.mouth.send i) = a.point v (pitch i) := by
  simp [Pose.put, Mouth.send, twice, point, side]

/-- Coordinates of an incoming track. -/
theorem Socket.take (a : Socket) (v : Z) (i : Fin 6) :
    a.pose.put v (a.mouth.take i) = a.point v (-pitch i) := by
  simp [Pose.put, Mouth.take, twice, point, side, sub_eq_add_neg]

/-- Matching sockets put track endpoints at the same coordinates.
Exactly one of the two squares owns the joint. -/
theorem Meets.joint {a b : Socket} (h : Meets a b) (v : Z) (i : Fin 6) :
    a.pose.put v (a.mouth.send i) = b.pose.put v (b.mouth.take i) ∧
      b.owns = !a.owns := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [Socket.send, Socket.take]
  simp only [Socket.point, Socket.owns, h₁, h₂, h₃]
  cases a.side <;> simp [hop, rot, back, vector, Prod.ext_iff] <;> omega

private theorem half (a : Socket) (h : |a.mouth.offset| ≤ 5000)
    (t : ℤ) (ht : |t| ≤ 2500) :
    a.pose.keeps (rot a.mouth.side (10000, a.mouth.offset + t)) = a.owns := by
  simp only [abs_le] at h ht
  simp only [Pose.keeps, twice, Socket.owns, Socket.side]
  cases facing a.pose.spin a.mouth.side <;> simp [rot] <;> omega

/-- For absolute mouth offset at most 5000, the square keeps the
outgoing joint exactly when the socket owns it. -/
theorem Socket.out_iff (a : Socket) (h : |a.mouth.offset| ≤ 5000) (i : Fin 6) :
    a.pose.keeps (a.mouth.send i) = a.owns := by
  exact half a h _ (by unfold pitch; rw [abs_le]; omega)

/-- For absolute mouth offset at most 5000, the square keeps the
incoming joint exactly when the socket owns it. -/
theorem Socket.in_iff (a : Socket) (h : |a.mouth.offset| ≤ 5000) (i : Fin 6) :
    a.pose.keeps (a.mouth.take i) = a.owns := by
  rw [Mouth.take, sub_eq_add_neg]
  exact half a h _ (by unfold pitch; rw [abs_le]; omega)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
