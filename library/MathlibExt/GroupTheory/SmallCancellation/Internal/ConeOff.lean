/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.HyperbolicGraph

/-!
# The cone-off of a space over a family of axes

Let `S : GSpace Γ δ` have base point `x₀`, and let `Rel` be a set of elements of `Γ`. This file
defines the cone-off over the translates of the axes `⟨R⟩ x₀`, `R ∈ Rel`: a combinatorial horoball
over each axis, cut off at level `r₀` and closed by an apex. At any level `1 ≤ i ≤ r₀` of a single
cone, two distinct vertices are adjacent if their feet are at distance at most `2 ^ i`. All
statements on distances in the cone-off assume `r₀ ≥ 1`. In this case the file proves that the
cone-off graph is connected, bounds distances in it, and shows that different apices are at distance
at least `2 (r₀ + 1)`.

## References

* D. Groves, J. F. Manning, *Dehn filling in relatively hyperbolic groups*, Israel J. Math. 168
  (2008), arXiv:math/0601311
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

-- For the action `S.mulAction`, this is `MulAction.orbit (zpowers R) x₀`.
/-- The axis of `R` through `x₀`: the orbit of `x₀` under the powers of `R`. -/
def axisOf (x₀ : S.V) (R : Γ) : Set S.V := Set.range (fun j : ℤ => S.act (R ^ j) x₀)

/-- The translates `g ⟨R⟩ x₀` of the axes of the elements `R` of `Rel`. -/
def axes (x₀ : S.V) (Rel : Set Γ) : Set (Set S.V) :=
  {Y | ∃ g : Γ, ∃ R ∈ Rel, Y = S.act g '' S.axisOf x₀ R}

/-- Raw vertices of the cone-off: the points of the space (`base`), a point `(Y, y, i)` at level `i`
above `y` in the cone over a set `Y` (`cone`), and the apex of this cone (`apex`). -/
inductive CVraw
  | base (v : S.V)
  | cone (Y : Set S.V) (y : S.V) (i : ℕ)
  | apex (Y : Set S.V)

/-- The vertices of the cone-off with cone height `r₀`: the base points, the cone points `(Y, y, i)`
with `Y` an axis, `y ∈ Y` and `1 ≤ i ≤ r₀`, and the apices of the axes. -/
def CVvalid (x₀ : S.V) (Rel : Set Γ) (r₀ : ℕ) : S.CVraw → Prop
  | .base _ => True
  | .cone Y y i => Y ∈ S.axes x₀ Rel ∧ y ∈ Y ∧ 1 ≤ i ∧ i ≤ r₀
  | .apex Y => Y ∈ S.axes x₀ Rel

/-- Raw adjacency of the cone-off, in one direction. Base points are adjacent at distance at most
`1`; a base point is adjacent to the cone points above it at level `1`. Within one cone, points are
adjacent above the same point at consecutive levels, or at the same level `i` above different points
at distance at most `2 ^ i`; points at level `r₀` are adjacent to that cone's apex. -/
def CVadj₀ (r₀ : ℕ) : S.CVraw → S.CVraw → Prop
  | .base u, .base v => S.d u v ≤ 1
  | .base u, .cone _ y i => u = y ∧ i = 1
  | .cone Y y i, .cone Y' y' i' =>
      Y = Y' ∧ ((y = y' ∧ i' = i + 1) ∨ (i = i' ∧ y ≠ y' ∧ S.d y y' ≤ 2 ^ i))
  | .cone Y _ i, .apex Y' => Y = Y' ∧ i = r₀
  | _, _ => False

/-- The cone-off graph. For `r₀ ≥ 1` each axis carries a combinatorial horoball (compare
Groves–Manning, Definition 3.1) cut off at level `r₀` and closed by an apex. -/
def coneGraph (x₀ : S.V) (Rel : Set Γ) (r₀ : ℕ) : SimpleGraph {v // S.CVvalid x₀ Rel r₀ v} :=
  SimpleGraph.fromRel fun a b => S.CVadj₀ r₀ a.1 b.1

/-- The action of `Γ` on raw vertices. -/
def CVact (g : Γ) : S.CVraw → S.CVraw
  | .base v => .base (S.act g v)
  | .cone Y y i => .cone (S.act g '' Y) (S.act g y) i
  | .apex Y => .apex (S.act g '' Y)

/-- The image of a set under `g h` is the image under `g` of its image under `h`: this is
`Set.image_comp` for the action on the points. -/
theorem image_act_mul (g h : Γ) (Y : Set S.V) : S.act (g * h) '' Y = S.act g '' (S.act h '' Y) := by
  simpa only [Function.comp_def, S.act_mul] using Set.image_comp (S.act g) (S.act h) Y

/-- Translates of axes are axes. -/
private theorem act_mem_axes {x₀ : S.V} {Rel : Set Γ} (g : Γ) {Y : Set S.V}
    (hY : Y ∈ S.axes x₀ Rel) : S.act g '' Y ∈ S.axes x₀ Rel := by
  obtain ⟨h, R, hR, rfl⟩ := hY
  exact ⟨g * h, R, hR, by rw [image_act_mul]⟩

/-- The action maps vertices of the cone-off to vertices of the cone-off. -/
theorem CVact_valid {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (g : Γ) (v : S.CVraw)
    (hv : S.CVvalid x₀ Rel r₀ v) : S.CVvalid x₀ Rel r₀ (S.CVact g v) := by
  cases v with
  | base v => trivial
  | cone Y y i =>
    obtain ⟨hY, hy, hi⟩ := hv
    exact ⟨S.act_mem_axes g hY, ⟨y, hy, rfl⟩, hi⟩
  | apex Y => exact S.act_mem_axes g hv

private theorem act_injective (g : Γ) : Function.Injective (S.act g) := by
  intro u v h
  have := congrArg (S.act g⁻¹) h
  rwa [← S.act_mul, ← S.act_mul, inv_mul_cancel, S.act_one, S.act_one] at this

/-- The action preserves the raw adjacency. -/
private theorem CVadj₀_act {r₀ : ℕ} (g : Γ) (a b : S.CVraw) (h : S.CVadj₀ r₀ a b) :
    S.CVadj₀ r₀ (S.CVact g a) (S.CVact g b) := by
  cases a <;> cases b <;> simp only [CVadj₀, CVact] at h ⊢
  · rw [S.act_iso]; exact h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, h | ⟨rfl, hne, hd⟩⟩ := h
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, fun e => hne (S.act_injective g e), by rw [S.act_iso]; exact hd⟩⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- The identity acts trivially on raw vertices. -/
private theorem CVact_one (v : S.CVraw) : S.CVact 1 v = v := by
  cases v <;> simp [CVact, S.act_one]

/-- On raw vertices, `g h` acts as `h` followed by `g`. -/
theorem CVact_mul (g h : Γ) (v : S.CVraw) : S.CVact (g * h) v = S.CVact g (S.CVact h v) := by
  cases v <;> simp [CVact, S.act_mul, Set.image_image]

/-- Every element acts injectively on raw vertices. -/
private theorem CVact_injective (g : Γ) : Function.Injective (S.CVact g) := by
  intro a b h
  have := congrArg (S.CVact g⁻¹) h
  rwa [← CVact_mul, ← CVact_mul, inv_mul_cancel, CVact_one, CVact_one] at this

/-- Any two base points are joined by a walk in the cone-off graph. -/
private theorem base_reach {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (u : S.V) :
    ∀ k, ∀ v, S.d u v = k →
      (S.coneGraph x₀ Rel r₀).Reachable ⟨.base u, trivial⟩ ⟨.base v, trivial⟩ := by
  have step : ∀ p v : S.V, S.d p v ≤ 1 →
      (S.coneGraph x₀ Rel r₀).Reachable ⟨.base p, trivial⟩ ⟨.base v, trivial⟩ := by
    intro p v hpv
    by_cases hpe : p = v
    · subst hpe; rfl
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun e => hpe (by cases e; rfl), Or.inl hpv⟩)
  intro k
  induction k with
  | zero => intro v h; exact step u v (by omega)
  | succ k ih =>
    intro v h
    obtain ⟨p, hp1, hp2⟩ := S.d_geod u v k (by omega)
    exact (ih p hp1).trans (step p v (by omega))

private theorem cone_reach {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (Y : Set S.V) (y : S.V)
    (hv : ∀ i, 1 ≤ i → i ≤ r₀ → S.CVvalid x₀ Rel r₀ (.cone Y y i)) :
    ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ r₀), (S.coneGraph x₀ Rel r₀).Reachable ⟨.base y, trivial⟩
      ⟨.cone Y y i, hv i hi1 hi2⟩ := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro hi1 hi2
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun e => by have h := congrArg Subtype.val e; simp at h, Or.inl ⟨rfl, rfl⟩⟩)
    · refine (ih hpos (by omega)).trans ?_
      exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun e => by have h := congrArg Subtype.val e; simp at h,
          Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)

private theorem axes_nonempty {x₀ : S.V} {Rel : Set Γ} {Y : Set S.V} (hY : Y ∈ S.axes x₀ Rel) :
    ∃ y, y ∈ Y := by
  obtain ⟨g, R, _, rfl⟩ := hY
  exact ⟨S.act g x₀, ⟨x₀, ⟨0, by simp [S.act_one]⟩, rfl⟩⟩

/-- The cone-off graph is connected if `r₀ ≥ 1`. -/
theorem coneGraph_connected {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    (S.coneGraph x₀ Rel r₀).Connected := by
  have hbase : ∀ v : {v // S.CVvalid x₀ Rel r₀ v},
      (S.coneGraph x₀ Rel r₀).Reachable ⟨.base x₀, trivial⟩ v := by
    rintro ⟨v, hv⟩
    cases v with
    | base u => exact S.base_reach x₀ _ u rfl
    | cone Y y i =>
      obtain ⟨hY, hy, hi1, hi2⟩ := hv
      refine (S.base_reach x₀ _ y rfl).trans ?_
      exact S.cone_reach Y y (fun j h1 h2 => ⟨hY, hy, h1, h2⟩) i hi1 hi2
    | apex Y =>
      obtain ⟨y, hy⟩ := S.axes_nonempty hv
      refine ((S.base_reach x₀ _ y rfl).trans
        (S.cone_reach Y y (fun j h1 h2 => ⟨hv, hy, h1, h2⟩) r₀ hr₀ le_rfl)).trans ?_
      exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun e => by have h := congrArg Subtype.val e; simp at h, Or.inl ⟨rfl, rfl⟩⟩)
  have : Nonempty {v // S.CVvalid x₀ Rel r₀ v} := ⟨⟨.base x₀, trivial⟩⟩
  exact SimpleGraph.Connected.mk (fun u v => (hbase u).symm.trans (hbase v))

/-- The action of `Γ` on the vertices of the cone-off. -/
def CVactV {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (g : Γ) (v : {v // S.CVvalid x₀ Rel r₀ v}) :
    {v // S.CVvalid x₀ Rel r₀ v} :=
  ⟨S.CVact g v.1, S.CVact_valid g v.1 v.2⟩

/-- **The cone-off** of a space over the axes, with cone height `r₀ ≥ 1`: the cone-off graph with
its path metric and the action of `Γ`. -/
noncomputable def coneOff (x₀ : S.V) (Rel : Set Γ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀) : PGSpace Γ :=
  PGSpace.ofGraph (S.coneGraph x₀ Rel r₀) (S.coneGraph_connected hr₀) S.CVactV
    (fun v => by exact Subtype.ext (S.CVact_one v.1))
    (fun g h v => Subtype.ext (S.CVact_mul g h v.1))
    (fun g a b hab => by
      change (SimpleGraph.fromRel _).Adj _ _ at hab ⊢
      rw [SimpleGraph.fromRel_adj] at hab ⊢
      obtain ⟨hne, h | h⟩ := hab
      · exact ⟨fun e => hne (Subtype.ext (S.CVact_injective g (congrArg Subtype.val e))),
          Or.inl (S.CVadj₀_act g _ _ h)⟩
      · exact ⟨fun e => hne (Subtype.ext (S.CVact_injective g (congrArg Subtype.val e))),
          Or.inr (S.CVadj₀_act g _ _ h)⟩)

/-- Points at distance `k ≥ 1` are at distance at most `k` in the cone-off. -/
private theorem coneOff_d_base_le {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∀ k, 1 ≤ k → ∀ u v : S.V, S.d u v = k →
      (S.coneOff x₀ Rel r₀ hr₀).d ⟨.base u, trivial⟩ ⟨.base v, trivial⟩ ≤ k := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have one : ∀ p v : S.V, S.d p v ≤ 1 →
      (S.coneGraph x₀ Rel r₀).dist ⟨.base p, trivial⟩ ⟨.base v, trivial⟩ ≤ 1 := by
    intro p v hpv
    by_cases hpe : p = v
    · subst hpe; simp
    · have hadj : (S.coneGraph x₀ Rel r₀).Adj ⟨.base p, trivial⟩ ⟨.base v, trivial⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hpe (by cases e; rfl), Or.inl hpv⟩
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      simpa using this
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ u v h
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; exact one u v (by omega)
    · obtain ⟨p, hp1, hp2⟩ := S.d_geod u v k (by omega)
      have t := hc.dist_triangle (u := (⟨.base u, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
        (v := ⟨.base p, trivial⟩) (w := ⟨.base v, trivial⟩)
      have a := ih hpos u p hp1
      have b := one p v (by omega)
      change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _
      change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _ at a
      omega

end GSpace

/-- Distinct vertices related by the raw adjacency are at distance at most `1`. -/
private theorem GSpace.coneOff_d_adj {δ : ℕ} (S : GSpace Γ δ) {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) {a b : (S.coneOff x₀ Rel r₀ hr₀).V} (h : S.CVadj₀ r₀ a.1 b.1) (hne : a ≠ b) :
    (S.coneOff x₀ Rel r₀ hr₀).d a b ≤ 1 := by
  have hadj : (S.coneGraph x₀ Rel r₀).Adj a b :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  change (S.coneGraph x₀ Rel r₀).dist a b ≤ 1
  exact this

/-- Vertices related by the raw adjacency are at distance at most `1`. -/
theorem GSpace.coneOff_d_le_adj {δ : ℕ} (S : GSpace Γ δ) {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) {a b : (S.coneOff x₀ Rel r₀ hr₀).V} (h : S.CVadj₀ r₀ a.1 b.1) :
    (S.coneOff x₀ Rel r₀ hr₀).d a b ≤ 1 := by
  by_cases hne : a = b
  · subst hne; rw [(S.coneOff x₀ Rel r₀ hr₀).d_self]; omega
  · exact S.coneOff_d_adj hr₀ h hne

/-- A cone point at level `i` is within `i` of the base point below it. -/
theorem GSpace.coneOff_d_cone_base {δ : ℕ} (S : GSpace Γ δ) {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (Y : Set S.V) (y : S.V) :
    ∀ i (hv : S.CVvalid x₀ Rel r₀ (.cone Y y i)),
      (S.coneOff x₀ Rel r₀ hr₀).d ⟨.cone Y y i, hv⟩ ⟨.base y, trivial⟩ ≤ i := by
  intro i hv
  have hi1 : 1 ≤ i := hv.2.2.1
  induction i, hi1 using Nat.le_induction with
  | base =>
    have h := S.coneOff_d_le_adj hr₀ (a := ⟨.base y, trivial⟩) (b := ⟨.cone Y y 1, hv⟩)
      (by exact ⟨rfl, rfl⟩)
    have e := (S.coneOff x₀ Rel r₀ hr₀).d_comm ⟨.cone Y y 1, hv⟩ ⟨.base y, trivial⟩
    omega
  | succ i hi ih =>
    have hv' : S.CVvalid x₀ Rel r₀ (.cone Y y i) :=
      ⟨hv.1, hv.2.1, hi, by have := hv.2.2.2; omega⟩
    have h1 := ih hv'
    have h2 := S.coneOff_d_le_adj hr₀ (a := ⟨.cone Y y i, hv'⟩) (b := ⟨.cone Y y (i + 1), hv⟩)
      (by exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    have e := (S.coneOff x₀ Rel r₀ hr₀).d_comm ⟨.cone Y y (i + 1), hv⟩ ⟨.cone Y y i, hv'⟩
    have t := (S.coneOff x₀ Rel r₀ hr₀).d_tri ⟨.cone Y y (i + 1), hv⟩ ⟨.cone Y y i, hv'⟩
      ⟨.base y, trivial⟩
    omega

/-- Every vertex of the cone-off is within `r₀ + 1` of a base point. -/
theorem GSpace.coneOff_near_base {δ : ℕ} (S : GSpace Γ δ) {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (w : (S.coneOff x₀ Rel r₀ hr₀).V) :
    ∃ y : S.V, (S.coneOff x₀ Rel r₀ hr₀).d w ⟨.base y, trivial⟩ ≤ r₀ + 1 := by
  obtain ⟨w, hw⟩ := w
  cases w with
  | base u =>
    exact ⟨u, le_of_eq_of_le ((S.coneOff x₀ Rel r₀ hr₀).d_self _) (Nat.zero_le _)⟩
  | cone Y y i =>
    exact ⟨y, by have := S.coneOff_d_cone_base hr₀ Y y i hw; have := hw.2.2.2; omega⟩
  | apex Y =>
    obtain ⟨y, hy⟩ := S.axes_nonempty hw
    have hv : S.CVvalid x₀ Rel r₀ (.cone Y y r₀) := ⟨hw, hy, hr₀, le_rfl⟩
    have h1 := S.coneOff_d_cone_base hr₀ Y y r₀ hv
    have h2 := S.coneOff_d_le_adj hr₀ (a := ⟨.cone Y y r₀, hv⟩) (b := ⟨.apex Y, hw⟩)
      (by exact ⟨rfl, rfl⟩)
    have e := (S.coneOff x₀ Rel r₀ hr₀).d_comm ⟨.apex Y, hw⟩ ⟨.cone Y y r₀, hv⟩
    have t := (S.coneOff x₀ Rel r₀ hr₀).d_tri ⟨.apex Y, hw⟩ ⟨.cone Y y r₀, hv⟩ ⟨.base y, trivial⟩
    exact ⟨y, by omega⟩

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- The level of a vertex: `0` for a base point, `i` for a cone point at level `i`, and `r₀ + 1` for
an apex. -/
def lvl (r₀ : ℕ) : S.CVraw → ℕ
  | .base _ => 0
  | .cone _ _ i => i
  | .apex _ => r₀ + 1

/-- The set labelling a raw cone point or apex, or `none` at a base point. For a valid non-base
vertex this set is its axis. -/
def coneOf : S.CVraw → Option (Set S.V)
  | .base _ => none
  | .cone Y _ _ => some Y
  | .apex Y => some Y

/-- The levels of adjacent vertices differ by at most `1`. -/
theorem lvl_adj {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {a b : {v // S.CVvalid x₀ Rel r₀ v}}
    (h : (S.coneGraph x₀ Rel r₀).Adj a b) :
    S.lvl r₀ a.1 ≤ S.lvl r₀ b.1 + 1 ∧ S.lvl r₀ b.1 ≤ S.lvl r₀ a.1 + 1 := by
  obtain ⟨-, h⟩ := h
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  cases a <;> cases b <;> rcases h with h | h <;>
    simp only [CVadj₀, lvl] at h ⊢ <;> omega

private theorem coneOf_adj {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {a b : {v // S.CVvalid x₀ Rel r₀ v}}
    (h : (S.coneGraph x₀ Rel r₀).Adj a b) (ha : 1 ≤ S.lvl r₀ a.1) (hb : 1 ≤ S.lvl r₀ b.1) :
    S.coneOf a.1 = S.coneOf b.1 := by
  obtain ⟨-, h⟩ := h
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb'⟩ := b
  cases a <;> cases b <;> rcases h with h | h <;>
    simp only [CVadj₀, lvl, coneOf] at h ha hb ⊢ <;>
    first
    | omega
    | (obtain ⟨rfl, -⟩ := h; rfl)

/-- The levels of the two ends of a walk differ by at most its length. -/
theorem lvl_walk {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {u v : {v // S.CVvalid x₀ Rel r₀ v}}
    (p : (S.coneGraph x₀ Rel r₀).Walk u v) :
    S.lvl r₀ u.1 ≤ S.lvl r₀ v.1 + p.length ∧ S.lvl r₀ v.1 ≤ S.lvl r₀ u.1 + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := S.lvl_adj h
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The two ends of a walk without base points lie in the same cone. -/
theorem coneOf_walk {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {u v : {v // S.CVvalid x₀ Rel r₀ v}}
    (p : (S.coneGraph x₀ Rel r₀).Walk u v) (hp : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1) :
    S.coneOf u.1 = S.coneOf v.1 := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [S.coneOf_adj h (hp _ (by simp)) (hp _ (by simp [SimpleGraph.Walk.support_cons]))]
    exact ih (fun w hw => hp w (by simp [SimpleGraph.Walk.support_cons, hw]))

/-- For `r₀ ≥ 1`, the levels of two vertices differ by at most their distance. -/
theorem lvl_dist {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (u v : {v // S.CVvalid x₀ Rel r₀ v}) :
    S.lvl r₀ u.1 ≤ S.lvl r₀ v.1 + (S.coneGraph x₀ Rel r₀).dist u v := by
  obtain ⟨p, hp⟩ := (S.coneGraph_connected hr₀).exists_walk_length_eq_dist u v
  have := S.lvl_walk p
  omega

/-- **Separation of the apices**: for `r₀ ≥ 1`, distinct apices of the cone-off are at distance at
least `2 (r₀ + 1)`. -/
theorem apex_sep {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Y Y' : Set S.V}
    (hY : S.CVvalid x₀ Rel r₀ (.apex Y)) (hY' : S.CVvalid x₀ Rel r₀ (.apex Y')) (hne : Y ≠ Y') :
    2 * (r₀ + 1) ≤ (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ ⟨.apex Y', hY'⟩ := by
  classical
  obtain ⟨p, hp⟩ := (S.coneGraph_connected hr₀).exists_walk_length_eq_dist
    (⟨.apex Y, hY⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.apex Y', hY'⟩
  -- the walk passes through a base point
  have hbase : ∃ w ∈ p.support, S.lvl r₀ w.1 = 0 := by
    by_contra hcon
    push Not at hcon
    have := S.coneOf_walk p (fun w hw => Nat.one_le_iff_ne_zero.2 (hcon w hw))
    simp only [coneOf, Option.some.injEq] at this
    exact hne this
  obtain ⟨w, hw, hw0⟩ := hbase
  have hsplit := p.take_spec hw
  have hlen : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, hsplit]
  have h1 := S.lvl_walk (p.takeUntil w hw)
  have h2 := S.lvl_walk (p.dropUntil w hw)
  rw [hw0] at h1 h2
  dsimp only [lvl] at h1 h2
  omega

/-- The point of the space below a vertex; an apex has the default value `x₀`. -/
def foot (x₀ : S.V) : S.CVraw → S.V
  | .base u => u
  | .cone _ y _ => y
  | .apex _ => x₀

/-- The vertex is an apex. -/
def isApex : S.CVraw → Prop
  | .apex _ => True
  | _ => False

end GSpace

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ}

/-- For `r₀ ≥ 1`, two base points at distance `d` are at distance at most `max 1 d` in the
cone-off. -/
theorem cd_base_max {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (u v : S.V) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.base u, trivial⟩ ⟨.base v, trivial⟩ ≤ max 1 (S.d u v) := by
  rcases Nat.eq_zero_or_pos (S.d u v) with h | h
  · exact le_max_of_le_left (S.coneOff_d_le_adj hr₀ (a := ⟨.base u, trivial⟩)
      (b := ⟨.base v, trivial⟩) (by change S.d u v ≤ 1; omega))
  · exact le_max_of_le_right (S.coneOff_d_base_le hr₀ _ h u v rfl)

/-- For `r₀ ≥ 1`, two base points at distance `d` are at distance at most `d + 1` in the
cone-off. -/
theorem cd_base {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (u v : S.V) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.base u, trivial⟩ ⟨.base v, trivial⟩ ≤ S.d u v + 1 :=
  (cd_base_max hr₀ u v).trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end GSpace

/-- An element that acts trivially on a space acts trivially on its cone-off. -/
theorem coneOff_act_triv {δ : ℕ} (S : GSpace Γ δ) {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) {g : Γ} (hg : ∀ x, S.act g x = x) (v : (S.coneOff x₀ Rel r₀ hr₀).V) :
    (S.coneOff x₀ Rel r₀ hr₀).act g v = v := by
  obtain ⟨v, hv⟩ := v
  apply Subtype.ext
  change S.CVact g v = v
  cases v <;> simp [GSpace.CVact, hg]

end MathlibExt.GroupTheory.SmallCancellation.Internal
