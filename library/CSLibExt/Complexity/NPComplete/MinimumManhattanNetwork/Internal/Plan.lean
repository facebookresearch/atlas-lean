/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Routes
import Mathlib.Tactic.Linarith

/-!
# Plans of gadgets and the routes between their terminals

A `Plan` records where the gadgets of the reduction lie in a box around them and which of them are
joined by strips. It does not depend on the shapes of the gadgets. `Plan.Net` lists conditions on a
set: some lines that it contains, and routes between the points of every gadget and between the two
ends of every strip. A set with `Plan.Net` joins any two terminals whose rectangle contains no third
terminal, if the box has `L ≤ R` and `B ≤ T` (`Plan.Net.route`). For a plan with finitely many
terminals, `shortestRoute_of_emptyRect` then gives all pairs of terminals.
-/

/-!
## Plans of gadgets and their routes

A `Plan` records the positions of the gadgets of the reduction in a box around them: the box of each
gadget, its two white points, its grey points, and which gadgets are joined by a vertical or a
horizontal strip. Two different gadgets not joined by a vertical (horizontal) strip have disjoint
projections to the horizontal (vertical) axis, and a strip meets the two gadgets it joins away from
their white points.

`Plan.Net` collects what a set has to contain so that it joins the terminals: the sides of the box
around the plan, the lines from the black and white points to these sides, the lines across the box
along the sides of gadgets without a strip, and shortest routes between any two points of one gadget
and between the two ends of every strip.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-! ### Lines in a set -/

/-- The set `U` contains the horizontal line at height `y` from `a` to `b`: all points `(x, y)` with
`a ≤ x ≤ b`. -/
@[expose] public def HLine (U : Set (ℝ × ℝ)) (y a b : ℝ) : Prop := ∀ x, a ≤ x → x ≤ b → (x, y) ∈ U

/-- The set `U` contains the vertical line at abscissa `x` from `c` to `d`: all points `(x, y)` with
`c ≤ y ≤ d`. -/
@[expose] public def VLine (U : Set (ℝ × ℝ)) (x c d : ℝ) : Prop := ∀ y, c ≤ y → y ≤ d → (x, y) ∈ U

/-- If `U` contains the horizontal line at height `y` from `a` to `b`, it contains the segment
between any two points of this line. -/
public theorem HLine.segment {U : Set (ℝ × ℝ)} {y a b p q : ℝ} (h : HLine U y a b)
    (hp : a ≤ p ∧ p ≤ b) (hq : a ≤ q ∧ q ≤ b) : segment ℝ (p, y) (q, y) ⊆ U := by
  rw [← Prod.image_mk_segment_left, image_subset_iff]
  exact ((convex_Icc a b).segment_subset hp hq).trans fun x hx => h x hx.1 hx.2

/-- If `U` contains the vertical line at abscissa `x` from `c` to `d`, it contains the segment
between any two points of this line. -/
public theorem VLine.segment {U : Set (ℝ × ℝ)} {x c d p q : ℝ} (h : VLine U x c d)
    (hp : c ≤ p ∧ p ≤ d) (hq : c ≤ q ∧ q ≤ d) : segment ℝ (x, p) (x, q) ⊆ U := by
  rw [← Prod.image_mk_segment_right, image_subset_iff]
  exact ((convex_Icc c d).segment_subset hp hq).trans fun y hy => h y hy.1 hy.2

/-- The segment of a horizontal line that is given by its ordinate and the abscissae of its two
ends. -/
@[expose] public def hSeg (l : ℝ × ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((l.2.1, l.1), (l.2.2, l.1))

/-- The segment of a vertical line that is given by its abscissa and the ordinates of its two
ends. -/
@[expose] public def vSeg (l : ℝ × ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((l.1, l.2.1), (l.1, l.2.2))

/-- If a network contains the segment of a horizontal line, its union contains this line. -/
public theorem hline_of_mem {N : List ((ℝ × ℝ) × (ℝ × ℝ))} {l : ℝ × ℝ × ℝ} (h : hSeg l ∈ N) :
    HLine (netUnion N) l.1 l.2.1 l.2.2 := by
  intro x h₁ h₂
  refine segment_subset_netUnion h ?_
  exact (mem_segment_of_snd_eq (show (hSeg l).1.2 = (hSeg l).2.2 from rfl)).mpr
    ⟨rfl, Set.mem_uIcc.mpr (Or.inl ⟨h₁, h₂⟩)⟩

/-- If a network contains the segment of a vertical line, its union contains this line. -/
public theorem vline_of_mem {N : List ((ℝ × ℝ) × (ℝ × ℝ))} {l : ℝ × ℝ × ℝ} (h : vSeg l ∈ N) :
    VLine (netUnion N) l.1 l.2.1 l.2.2 := by
  intro y h₁ h₂
  refine segment_subset_netUnion h ?_
  exact (mem_segment_of_fst_eq (show (vSeg l).1.1 = (vSeg l).2.1 from rfl)).mpr
    ⟨rfl, Set.mem_uIcc.mpr (Or.inl ⟨h₁, h₂⟩)⟩

/-- If `U` contains the horizontal line at height `y` from `a` to `b`, it contains a shortest route
between any two points of this line. -/
public theorem HLine.route {U : Set (ℝ × ℝ)} {y a b p q : ℝ} (h : HLine U y a b)
    (hp : a ≤ p ∧ p ≤ b) (hq : a ≤ q ∧ q ≤ b) : ShortestRoute U (p, y) (q, y) :=
  ShortestRoute.of_segment (Or.inr rfl) (h.segment hp hq)

/-- If `U` contains the vertical line at abscissa `x` from `c` to `d`, it contains a shortest route
between any two points of this line. -/
public theorem VLine.route {U : Set (ℝ × ℝ)} {x c d p q : ℝ} (h : VLine U x c d)
    (hp : c ≤ p ∧ p ≤ d) (hq : c ≤ q ∧ q ≤ d) : ShortestRoute U (x, p) (x, q) :=
  ShortestRoute.of_segment (Or.inl rfl) (h.segment hp hq)

/-- If `U` contains a horizontal line and a vertical line that cross, it contains a shortest route
from any point of the horizontal line to any point of the vertical one. -/
public theorem HLine.route_v {U : Set (ℝ × ℝ)} {y a b x c d p q : ℝ} (h : HLine U y a b)
    (h' : VLine U x c d) (hp : a ≤ p ∧ p ≤ b) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hq : c ≤ q ∧ q ≤ d) : ShortestRoute U (p, y) (x, q) :=
  ShortestRoute.of_hv (h.segment hp hx) (h'.segment hy hq)

/-- If `U` contains a vertical line and a horizontal line that cross, it contains a shortest route
from any point of the vertical line to any point of the horizontal one. -/
public theorem VLine.route_h {U : Set (ℝ × ℝ)} {y a b x c d p q : ℝ} (h' : VLine U x c d)
    (h : HLine U y a b) (hp : c ≤ p ∧ p ≤ d) (hy : c ≤ y ∧ y ≤ d) (hx : a ≤ x ∧ x ≤ b)
    (hq : a ≤ q ∧ q ≤ b) : ShortestRoute U (x, p) (q, y) :=
  ShortestRoute.of_vh (h'.segment hp hy) (h.segment hx hq)

/-! ### Plans -/

/-- A plan of gadgets, indexed by `ι`, in the box `[L, R] × [B, T]`. The gadget `α` has a box
`[x₀ α, x₁ α] × [y₀ α, y₁ α]`, a first white point `(u₁ α, v₁ α)`, a second white point
`(u₂ α, v₂ α)` below and to the right of the first, and grey points in the open rectangle of the two
white points. Everything lies strictly inside the box around it (`bounds_x`, `bounds_y`,
`bounds_grey`).

The relation `V α β` says that a vertical strip leads from the lower gadget `α` to the upper gadget
`β`: the box of `β` lies above that of `α`, and the strip consists of the abscissae from `x₀ α` to
`x₁ β`, to the left of the white points of `α` and to the right of those of `β` (`V_spec`). In the
same way, `Hs α β` says that a horizontal strip with the ordinates from `y₀ α` to `y₁ β` leads from
`α` to the gadget `β` on its right, below the white points of `α` and above those of `β`
(`Hs_spec`). Every gadget is the lower, upper, left and right gadget of at most one strip each. The
boxes of two different gadgets have disjoint ranges of abscissae unless a vertical strip joins them,
and disjoint ranges of ordinates unless a horizontal strip does (`sep_x`, `sep_y`). -/
public structure Plan (ι : Type) where
  /-- The abscissa of the left side of the box around all gadgets. -/
  L : ℝ
  /-- The abscissa of the right side of the box around all gadgets. -/
  R : ℝ
  /-- The ordinate of the lower side of the box around all gadgets. -/
  B : ℝ
  /-- The ordinate of the upper side of the box around all gadgets. -/
  T : ℝ
  /-- The abscissa of the left side of the box of a gadget. -/
  x₀ : ι → ℝ
  /-- The abscissa of the right side of the box of a gadget. -/
  x₁ : ι → ℝ
  /-- The ordinate of the lower side of the box of a gadget. -/
  y₀ : ι → ℝ
  /-- The ordinate of the upper side of the box of a gadget. -/
  y₁ : ι → ℝ
  /-- The abscissa of the first white point of a gadget. -/
  u₁ : ι → ℝ
  /-- The abscissa of the second white point of a gadget. -/
  u₂ : ι → ℝ
  /-- The ordinate of the first white point of a gadget. -/
  v₁ : ι → ℝ
  /-- The ordinate of the second white point of a gadget. -/
  v₂ : ι → ℝ
  /-- The grey points of a gadget. -/
  grey : ι → Set (ℝ × ℝ)
  /-- A vertical strip leads from the first gadget up to the second one. -/
  V : ι → ι → Prop
  /-- A horizontal strip leads from the first gadget to the second one on its right. -/
  Hs : ι → ι → Prop
  bounds_x : ∀ α, L < x₀ α ∧ x₀ α < u₁ α ∧ u₁ α < u₂ α ∧ u₂ α < x₁ α ∧ x₁ α < R
  bounds_y : ∀ α, B < y₀ α ∧ y₀ α < v₂ α ∧ v₂ α < v₁ α ∧ v₁ α < y₁ α ∧ y₁ α < T
  bounds_grey : ∀ α, ∀ g ∈ grey α, u₁ α < g.1 ∧ g.1 < u₂ α ∧ v₂ α < g.2 ∧ g.2 < v₁ α
  V_spec : ∀ {α β}, V α β → x₀ α < x₁ β ∧ x₁ β < u₁ α ∧ u₂ β < x₀ α ∧ y₁ α < y₀ β
  Hs_spec : ∀ {α β}, Hs α β → y₀ α < y₁ β ∧ y₁ β < v₂ α ∧ v₁ β < y₀ α ∧ x₁ α < x₀ β
  V_inj : ∀ {α α' β}, V α β → V α' β → α = α'
  Hs_inj : ∀ {α α' β}, Hs α β → Hs α' β → α = α'
  V_fun : ∀ {α β β'}, V α β → V α β' → β = β'
  Hs_fun : ∀ {α β β'}, Hs α β → Hs α β' → β = β'
  sep_x : ∀ {α β}, α ≠ β → ¬ V α β → ¬ V β α → x₁ α < x₀ β ∨ x₁ β < x₀ α
  sep_y : ∀ {α β}, α ≠ β → ¬ Hs α β → ¬ Hs β α → y₁ α < y₀ β ∨ y₁ β < y₀ α

namespace Plan

variable {ι : Type} (P : Plan ι)

/-- The point `(x, y)` is a point of the gadget `α`: the lower left or the upper right corner of its
box (its black points), a white point or a grey point. -/
public inductive Gad (α : ι) : ℝ → ℝ → Prop
  | b₁ : Gad α (P.x₀ α) (P.y₀ α)
  | b₂ : Gad α (P.x₁ α) (P.y₁ α)
  | w₁ : Gad α (P.u₁ α) (P.v₁ α)
  | w₂ : Gad α (P.u₂ α) (P.v₂ α)
  | grey (g : ℝ × ℝ) (hg : g ∈ P.grey α) : Gad α g.1 g.2

/-- The ordinates at which lines of the plan end on the left border of the box: `y₀ α` and `v₁ α`
for every gadget `α`, and `y₁ α` if no horizontal strip leads to `α`. -/
@[expose] public def LeftOrd (y : ℝ) : Prop :=
  ∃ α, y = P.y₀ α ∨ y = P.v₁ α ∨ (y = P.y₁ α ∧ ∀ β, ¬ P.Hs β α)

/-- The ordinates at which lines of the plan end on the right border of the box: `y₁ α` and `v₂ α`
for every gadget `α`, and `y₀ α` if no horizontal strip starts at `α`. -/
@[expose] public def RightOrd (y : ℝ) : Prop :=
  ∃ α, y = P.y₁ α ∨ y = P.v₂ α ∨ (y = P.y₀ α ∧ ∀ β, ¬ P.Hs α β)

/-- The abscissae at which lines of the plan end on the lower border of the box: `x₀ α` and `u₂ α`
for every gadget `α`, and `x₁ α` if no vertical strip leads to `α`. -/
@[expose] public def BotAbs (x : ℝ) : Prop :=
  ∃ α, x = P.x₀ α ∨ x = P.u₂ α ∨ (x = P.x₁ α ∧ ∀ β, ¬ P.V β α)

/-- The abscissae at which lines of the plan end on the upper border of the box: `x₁ α` and `u₁ α`
for every gadget `α`, and `x₀ α` if no vertical strip starts at `α`. -/
@[expose] public def TopAbs (x : ℝ) : Prop :=
  ∃ α, x = P.x₁ α ∨ x = P.u₁ α ∨ (x = P.x₀ α ∧ ∀ β, ¬ P.V α β)

/-- The point `(x, y)` is a terminal of the plan: a point of a gadget, the end of a line of the plan
on a side of the box (`LeftOrd`, `RightOrd`, `BotAbs`, `TopAbs`), or a corner of the box. -/
@[expose] public def Terminal (x y : ℝ) : Prop :=
  (∃ α, P.Gad α x y) ∨ (x = P.L ∧ P.LeftOrd y) ∨ (x = P.R ∧ P.RightOrd y) ∨
    (y = P.B ∧ P.BotAbs x) ∨ (y = P.T ∧ P.TopAbs x) ∨
    ((x = P.L ∨ x = P.R) ∧ (y = P.B ∨ y = P.T))

/-- The set `U` contains the lines of the plan and joins what lies close together: it contains the
four sides of the box, the segments from the lower left corner of every gadget to the left and lower
side of the box, from its upper right corner to the right and upper side, from its first white point
to the left and upper side and from its second one to the right and lower side, and the whole line
across the box along every side of a gadget without a strip, and it has shortest routes between any
two points of one gadget and, for every strip, from the lower left corner of its lower or left
gadget to the upper right corner of its upper or right gadget. -/
public structure Net (U : Set (ℝ × ℝ)) : Prop where
  frameB : HLine U P.B P.L P.R
  frameT : HLine U P.T P.L P.R
  frameL : VLine U P.L P.B P.T
  frameR : VLine U P.R P.B P.T
  b₁l : ∀ α, HLine U (P.y₀ α) P.L (P.x₀ α)
  b₁d : ∀ α, VLine U (P.x₀ α) P.B (P.y₀ α)
  b₂r : ∀ α, HLine U (P.y₁ α) (P.x₁ α) P.R
  b₂u : ∀ α, VLine U (P.x₁ α) (P.y₁ α) P.T
  w₁l : ∀ α, HLine U (P.v₁ α) P.L (P.u₁ α)
  w₁u : ∀ α, VLine U (P.u₁ α) (P.v₁ α) P.T
  w₂r : ∀ α, HLine U (P.v₂ α) (P.u₂ α) P.R
  w₂d : ∀ α, VLine U (P.u₂ α) P.B (P.v₂ α)
  fullB : ∀ α, (∀ β, ¬ P.Hs α β) → HLine U (P.y₀ α) P.L P.R
  fullT : ∀ α, (∀ β, ¬ P.Hs β α) → HLine U (P.y₁ α) P.L P.R
  fullL : ∀ α, (∀ β, ¬ P.V α β) → VLine U (P.x₀ α) P.B P.T
  fullR : ∀ α, (∀ β, ¬ P.V β α) → VLine U (P.x₁ α) P.B P.T
  internal : ∀ {α a b c d}, P.Gad α a b → P.Gad α c d → ShortestRoute U (a, b) (c, d)
  stripV : ∀ {α β}, P.V α β → ShortestRoute U (P.x₀ α, P.y₀ α) (P.x₁ β, P.y₁ β)
  stripH : ∀ {α β}, P.Hs α β → ShortestRoute U (P.x₀ α, P.y₀ α) (P.x₁ β, P.y₁ β)

/-- Every terminal of the plan in the closed rectangle with opposite corners `(a, b)` and `(c, d)`
is one of these two points. -/
@[expose] public def Empty (a b c d : ℝ) : Prop :=
  ∀ x y, P.Terminal x y → (a ≤ x ∧ x ≤ c ∨ c ≤ x ∧ x ≤ a) → (b ≤ y ∧ y ≤ d ∨ d ≤ y ∧ y ≤ b) →
    (x = a ∧ y = b) ∨ (x = c ∧ y = d)

variable {P}

theorem Empty.symm {a b c d : ℝ} (h : P.Empty a b c d) : P.Empty c d a b :=
  fun x y ht hx hy => (h x y ht hx.symm hy.symm).symm

/-- Every point of a gadget lies in its box. -/
public theorem Gad.bounds {α : ι} {a b : ℝ} (h : P.Gad α a b) :
    P.x₀ α ≤ a ∧ a ≤ P.x₁ α ∧ P.y₀ α ≤ b ∧ b ≤ P.y₁ α := by
  obtain ⟨-, h₁, h₂, h₃, -⟩ := P.bounds_x α
  obtain ⟨-, k₁, k₂, k₃, -⟩ := P.bounds_y α
  cases h with
  | grey g hg =>
    obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey α g hg
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | _ => exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every point of a gadget is a terminal of the plan. -/
public theorem Gad.terminal {α : ι} {a b : ℝ} (h : P.Gad α a b) : P.Terminal a b := Or.inl ⟨α, h⟩

-- `β` lies up and to the right of `α`.
def NE (P : Plan ι) (α β : ι) : Prop := P.x₁ α < P.x₀ β ∧ P.y₁ α < P.y₀ β

-- `β` lies down and to the right of `α`, except that a strip may join the two, whose ranges of
-- abscissae or of ordinates then overlap.
def SE (P : Plan ι) (α β : ι) : Prop :=
  P.x₀ α < P.x₀ β ∧ P.x₁ α < P.x₁ β ∧ P.u₂ α < P.x₀ β ∧ P.x₁ α < P.u₁ β ∧
    P.y₀ β < P.y₀ α ∧ P.y₁ β < P.y₁ α ∧ P.v₁ β < P.y₀ α ∧ P.y₁ β < P.v₂ α ∧
    (P.x₁ α < P.x₀ β ∨ P.V β α) ∧ (P.y₁ β < P.y₀ α ∨ P.Hs α β)

theorem SE_of_V {α β : ι} (h : P.V β α) : P.SE α β := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := P.V_spec h
  obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_x α
  obtain ⟨-, b₁, b₂, b₃, -⟩ := P.bounds_x β
  obtain ⟨-, c₁, c₂, c₃, -⟩ := P.bounds_y α
  obtain ⟨-, d₁, d₂, d₃, -⟩ := P.bounds_y β
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, Or.inr h, Or.inl h₄⟩

theorem SE_of_Hs {α β : ι} (h : P.Hs α β) : P.SE α β := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := P.Hs_spec h
  obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_x α
  obtain ⟨-, b₁, b₂, b₃, -⟩ := P.bounds_x β
  obtain ⟨-, c₁, c₂, c₃, -⟩ := P.bounds_y α
  obtain ⟨-, d₁, d₂, d₃, -⟩ := P.bounds_y β
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, Or.inl h₄, Or.inr h⟩

theorem SE_of_sep {α β : ι} (h : P.x₁ α < P.x₀ β) (h' : P.y₁ β < P.y₀ α) : P.SE α β := by
  obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_x α
  obtain ⟨-, b₁, b₂, b₃, -⟩ := P.bounds_x β
  obtain ⟨-, c₁, c₂, c₃, -⟩ := P.bounds_y α
  obtain ⟨-, d₁, d₂, d₃, -⟩ := P.bounds_y β
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, Or.inl h, Or.inl h'⟩

-- Two different gadgets lie diagonally to each other, in the sense of `NE` or `SE`.
theorem relation {α β : ι} (h : α ≠ β) : P.NE α β ∨ P.NE β α ∨ P.SE α β ∨ P.SE β α := by
  by_cases h₁ : P.V α β
  · exact Or.inr (Or.inr (Or.inr (SE_of_V h₁)))
  by_cases h₂ : P.V β α
  · exact Or.inr (Or.inr (Or.inl (SE_of_V h₂)))
  by_cases h₃ : P.Hs α β
  · exact Or.inr (Or.inr (Or.inl (SE_of_Hs h₃)))
  by_cases h₄ : P.Hs β α
  · exact Or.inr (Or.inr (Or.inr (SE_of_Hs h₄)))
  rcases P.sep_x h h₁ h₂ with hx | hx <;> rcases P.sep_y h h₃ h₄ with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr (Or.inr (Or.inl (SE_of_sep hx hy)))
  · exact Or.inr (Or.inr (Or.inr (SE_of_sep hx hy)))
  · exact Or.inr (Or.inl ⟨hx, hy⟩)

end Plan

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Routes between the terminals of a plan

`Plan.Net.route` joins two terminals of a plan whose rectangle contains no third terminal, for a set
with `Plan.Net` and a box with `L ≤ R` and `B ≤ T`.

Two different gadgets lie diagonally to each other (`relation`). A point of one and a point of the
other have a third terminal in their rectangle in most cases. In the others, a line through the
first point meets a line through the second one, or the two points are the ends of a strip, or a
line through a white point of a third gadget completes the route. A terminal on a side of the box,
other than a corner, is the end of a line in the set that starts at another terminal
(`Net.left_spec` and its three companions). It is joined to the other terminal along the box, along
this line, or along both.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan

open Set

variable {ι : Type} {P : Plan ι} {U : Set (ℝ × ℝ)}

/-! ### Two gadgets -/

theorem Net.route_NE (hN : P.Net U) {α β : ι} (h : P.NE α β) {a b c d : ℝ} (hp : P.Gad α a b)
    (hq : P.Gad β c d) (he : P.Empty a b c d) : ShortestRoute U (a, b) (c, d) := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := hp.bounds
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hq.bounds
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y α
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  rcases he _ _ (Gad.b₂ (P := P) (α := α)).terminal (Or.inl ⟨p₂, by linarith⟩)
    (Or.inl ⟨p₄, by linarith⟩) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rcases he _ _ (Gad.b₁ (P := P) (α := β)).terminal (Or.inl ⟨by linarith, q₁⟩)
      (Or.inl ⟨by linarith, q₃⟩) with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
    · linarith
    · subst e₁ e₂ f₁ f₂
      exact (hN.b₂r α).route_v (hN.b₁d β) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  · linarith

theorem Net.route_SE (hN : P.Net U) {α β : ι} (hne : α ≠ β) (h : P.SE α β) {a b c d : ℝ}
    (hp : P.Gad α a b) (hq : P.Gad β c d) (he : P.Empty a b c d) :
    ShortestRoute U (a, b) (c, d) := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := hp.bounds
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hq.bounds
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y α
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  -- The point `w₂ α` or `w₁ β` lies in the rectangle, except in nine cases.
  have key₁ : a ≤ P.u₂ α → P.v₂ α ≤ b → P.u₂ α = a := by
    intro k₁ k₂
    rcases he _ _ (Gad.w₂ (P := P) (α := α)).terminal (Or.inl ⟨k₁, by linarith⟩)
      (Or.inr ⟨by linarith, k₂⟩) with ⟨e₁, -⟩ | ⟨e₁, -⟩
    · exact e₁
    · linarith
  have key₂ : P.u₁ β ≤ c → d ≤ P.v₁ β → P.u₁ β = c := by
    intro k₁ k₂
    rcases he _ _ (Gad.w₁ (P := P) (α := β)).terminal (Or.inl ⟨by linarith, k₁⟩)
      (Or.inr ⟨k₂, by linarith⟩) with ⟨e₁, -⟩ | ⟨e₁, -⟩
    · linarith
    · exact e₁
  cases hp with
  | w₁ => have := key₁ (by linarith) (by linarith); linarith
  | grey g hg =>
    obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey α g hg
    have := key₁ (by linarith) (by linarith); linarith
  | w₂ =>
    cases hq with
    | w₂ => have := key₂ (by linarith) (by linarith); linarith
    | grey g hg =>
      obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey β g hg
      have := key₂ (by linarith) (by linarith); linarith
    | b₁ =>
      exact (hN.w₂d α).route_h (hN.b₁l β) ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    | b₂ =>
      exact (hN.w₂r α).route_v (hN.b₂u β) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
    | w₁ =>
      exact (hN.w₂r α).route_v (hN.w₁u β) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  | b₁ =>
    cases hq with
    | w₂ => have := key₂ (by linarith) (by linarith); linarith
    | grey g hg =>
      obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey β g hg
      have := key₂ (by linarith) (by linarith); linarith
    | b₁ =>
      exact (hN.b₁d α).route_h (hN.b₁l β) ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    | w₁ =>
      exact (hN.b₁d α).route_h (hN.w₁l β) ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    | b₂ =>
      by_cases hs : P.Hs α β
      · exact hN.stripH hs
      have h₁₁ := h₁₀.resolve_right hs
      by_cases hγ : ∃ γ, P.Hs α γ
      · obtain ⟨γ, hγ⟩ := hγ
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec hγ
        obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := P.bounds_x γ
        obtain ⟨n₀, n₁, n₂, n₃, n₄⟩ := P.bounds_y γ
        have hγβ : γ ≠ β := by rintro rfl; exact hs hγ
        have low : P.y₁ β < P.v₁ γ := by
          by_cases s₁ : P.Hs γ β
          · have := (P.Hs_spec s₁).2.1; linarith
          by_cases s₂ : P.Hs β γ
          · exact absurd (P.Hs_inj hγ s₂) hne
          rcases P.sep_y hγβ s₁ s₂ with s | s <;> linarith
        rcases le_or_gt (P.u₁ γ) (P.x₁ β) with hu | hu
        · rcases he _ _ (Gad.w₁ (P := P) (α := γ)).terminal (Or.inl ⟨by linarith, hu⟩)
            (Or.inr ⟨low.le, by linarith⟩) with ⟨e₁, -⟩ | ⟨-, e₂⟩ <;> linarith
        · have r₁ : ShortestRoute U (P.x₀ α, P.y₀ α) (P.x₁ β, P.v₁ γ) :=
            (hN.b₁d α).route_h (hN.w₁l γ) ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
              ⟨by linarith, by linarith⟩ ⟨by linarith, hu.le⟩
          have r₂ : ShortestRoute U (P.x₁ β, P.v₁ γ) (P.x₁ β, P.y₁ β) :=
            (hN.b₂u β).route ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
          exact r₁.trans r₂ ⟨right_mem_uIcc, mem_uIcc.mpr (Or.inr ⟨low.le, by linarith⟩)⟩
      · exact (hN.fullB α (not_exists.mp hγ)).route_v (hN.b₂u β) ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  | b₂ =>
    cases hq with
    | w₂ => have := key₂ (by linarith) (by linarith); linarith
    | grey g hg =>
      obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey β g hg
      have := key₂ (by linarith) (by linarith); linarith
    | b₂ =>
      exact (hN.b₂r α).route_v (hN.b₂u β) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
    | w₁ =>
      exact (hN.b₂r α).route_v (hN.w₁u β) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
    | b₁ =>
      by_cases hs : P.V β α
      · exact (hN.stripV hs).symm
      have h₁₁ := h₉.resolve_right hs
      by_cases hγ : ∃ γ, P.V β γ
      · obtain ⟨γ, hγ⟩ := hγ
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec hγ
        obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := P.bounds_x γ
        obtain ⟨n₀, n₁, n₂, n₃, n₄⟩ := P.bounds_y γ
        have hγα : γ ≠ α := by rintro rfl; exact hs hγ
        have low : P.x₁ α < P.u₂ γ := by
          by_cases s₁ : P.V γ α
          · have := (P.V_spec s₁).2.1; linarith
          by_cases s₂ : P.V α γ
          · exact absurd (P.V_inj s₂ hγ) hne
          rcases P.sep_x hγα s₁ s₂ with s | s <;> linarith
        rcases le_or_gt (P.v₂ γ) (P.y₁ α) with hv | hv
        · rcases he _ _ (Gad.w₂ (P := P) (α := γ)).terminal (Or.inl ⟨low.le, by linarith⟩)
            (Or.inr ⟨by linarith, hv⟩) with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> linarith
        · have r₁ : ShortestRoute U (P.x₁ α, P.y₁ α) (P.u₂ γ, P.y₀ β) :=
            (hN.b₂r α).route_v (hN.w₂d γ) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
              ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          have r₂ : ShortestRoute U (P.u₂ γ, P.y₀ β) (P.x₀ β, P.y₀ β) :=
            (hN.b₁l β).route ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
          exact r₁.trans r₂ ⟨mem_uIcc.mpr (Or.inl ⟨low.le, by linarith⟩), right_mem_uIcc⟩
      · exact (hN.b₂r α).route_v (hN.fullL β (not_exists.mp hγ)) ⟨le_rfl, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

-- Two points of gadgets whose rectangle contains no third terminal are joined.
theorem Net.route_gad (hN : P.Net U) {α β : ι} {a b c d : ℝ} (hp : P.Gad α a b)
    (hq : P.Gad β c d) (he : P.Empty a b c d) : ShortestRoute U (a, b) (c, d) := by
  by_cases h : α = β
  · subst h; exact hN.internal hp hq
  rcases relation (P := P) h with r | r | r | r
  · exact hN.route_NE r hp hq he
  · exact (hN.route_NE r hq hp he.symm).symm
  · exact hN.route_SE h r hp hq he
  · exact (hN.route_SE (Ne.symm h) r hq hp he.symm).symm

/-! ### Terminals on the box -/

-- A terminal on the left side, other than a corner, is the left end of a horizontal line in `U`
-- whose right end is a terminal `(c, y)`. For every gadget `β`, the height of the line is not
-- strictly between the lower side of `β` and its first white point, and if it is strictly between
-- the lower and the upper side of `β`, the line ends at most as far right as the right side of `β`.
theorem Net.left_spec (hN : P.Net U) {y : ℝ} (h : P.LeftOrd y) :
    ∃ c, P.L < c ∧ c < P.R ∧ P.Terminal c y ∧ HLine U y P.L c ∧ P.B < y ∧ y < P.T ∧
      ∀ β, (y ≤ P.y₀ β ∨ P.v₁ β ≤ y) ∧ (y ≤ P.y₀ β ∨ P.y₁ β ≤ y ∨ c ≤ P.x₁ β) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y α
  have geo : ∀ β, α ≠ β → (P.y₁ α < P.y₀ β ∨ P.y₁ β < P.y₀ α) ∨ P.Hs α β ∨ P.Hs β α := by
    intro β hne
    by_cases s₁ : P.Hs α β
    · exact Or.inr (Or.inl s₁)
    by_cases s₂ : P.Hs β α
    · exact Or.inr (Or.inr s₂)
    exact Or.inl (P.sep_y hne s₁ s₂)
  rcases hα with rfl | rfl | ⟨rfl, hno⟩
  · refine ⟨P.x₀ α, a₀, by linarith, Gad.b₁.terminal, hN.b₁l α, by linarith, by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inl le_rfl, Or.inl le_rfl⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inr (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  · refine ⟨P.u₁ α, by linarith, by linarith, Gad.w₁.terminal, hN.w₁l α, by linarith,
      by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr le_rfl, Or.inr (Or.inr (by linarith))⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  · refine ⟨P.x₁ α, by linarith, a₄, Gad.b₂.terminal, fun x h₁ h₂ => hN.fullT α hno x h₁
      (by linarith), by linarith, c₄, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr (by linarith), Or.inr (Or.inl le_rfl)⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact absurd s (hno β)

theorem Net.route_left (hN : P.Net U) {β : ι} {y c d : ℝ} (hy : P.LeftOrd y)
    (hq : P.Gad β c d) (he : P.Empty P.L y c d) : ShortestRoute U (P.L, y) (c, d) := by
  obtain ⟨s, hs₁, hs₂, hst, hline, hyB, hyT, hgeo⟩ := hN.left_spec hy
  obtain ⟨g₁, g₂⟩ := hgeo β
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  -- The source of the line is the terminal itself or lies strictly to the right.
  have src : s ≤ c → s = c ∧ y = d := fun h => by
    rcases he _ _ hst (Or.inl ⟨hs₁.le, h⟩) (by rcases le_total y d with k | k <;> simp [k]) with
      ⟨e₁, -⟩ | e₁
    · linarith
    · exact e₁
  have hb₁ : P.x₀ β < c → (y ≤ P.y₀ β ∧ P.y₀ β ≤ d ∨ d ≤ P.y₀ β ∧ P.y₀ β ≤ y) → False :=
    fun h k => by
      rcases he _ _ (Gad.b₁ (P := P) (α := β)).terminal (Or.inl ⟨by linarith, h.le⟩) k with
        ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> linarith
  have hw₁ : P.u₁ β < c → (y ≤ P.v₁ β ∧ P.v₁ β ≤ d ∨ d ≤ P.v₁ β ∧ P.v₁ β ≤ y) → False :=
    fun h k => by
      rcases he _ _ (Gad.w₁ (P := P) (α := β)).terminal (Or.inl ⟨by linarith, h.le⟩) k with
        ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> linarith
  cases hq with
  | b₁ =>
    exact hN.frameL.route_h (hN.b₁l β) ⟨hyB.le, hyT.le⟩ ⟨by linarith, by linarith⟩
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  | w₁ =>
    exact hN.frameL.route_h (hN.w₁l β) ⟨hyB.le, hyT.le⟩ ⟨by linarith, by linarith⟩
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  | b₂ =>
    rcases le_or_gt s (P.x₁ β) with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      subst e₁ e₂
      exact hline.route ⟨le_rfl, hs₁.le⟩ ⟨hs₁.le, le_rfl⟩
    · rcases g₂ with k | k | k
      · exact (hb₁ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim
      · exact hline.route_v (hN.b₂u β) ⟨le_rfl, hs₁.le⟩ ⟨by linarith, h.le⟩ ⟨k, hyT.le⟩
          ⟨le_rfl, by linarith⟩
      · linarith
  | w₂ =>
    rcases le_or_gt s (P.u₂ β) with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      rw [← e₁, ← e₂]
      exact hline.route ⟨le_rfl, hs₁.le⟩ ⟨hs₁.le, le_rfl⟩
    · rcases g₁ with k | k
      · exact hline.route_v (hN.w₂d β) ⟨le_rfl, hs₁.le⟩ ⟨by linarith, h.le⟩
          ⟨hyB.le, by linarith⟩ ⟨by linarith, le_rfl⟩
      · exact (hw₁ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim
  | grey g hg =>
    obtain ⟨t₁, t₂, t₃, t₄⟩ := P.bounds_grey β g hg
    rcases g₁ with k | k
    · exact (hb₁ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim
    · exact (hw₁ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim

-- A terminal on the right side, other than a corner, is the right end of a horizontal line in `U`
-- whose left end is a terminal `(c, y)`. For every gadget `β`, the height of the line is not
-- strictly between the second white point of `β` and its upper side, and if it is strictly between
-- the lower and the upper side of `β`, the line starts at least as far right as the left side of
-- `β`.
theorem Net.right_spec (hN : P.Net U) {y : ℝ} (h : P.RightOrd y) :
    ∃ c, P.L < c ∧ c < P.R ∧ P.Terminal c y ∧ HLine U y c P.R ∧ P.B < y ∧ y < P.T ∧
      ∀ β, (P.y₁ β ≤ y ∨ y ≤ P.v₂ β) ∧ (P.y₁ β ≤ y ∨ y ≤ P.y₀ β ∨ P.x₀ β ≤ c) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y α
  have geo : ∀ β, α ≠ β → (P.y₁ α < P.y₀ β ∨ P.y₁ β < P.y₀ α) ∨ P.Hs α β ∨ P.Hs β α := by
    intro β hne
    by_cases s₁ : P.Hs α β
    · exact Or.inr (Or.inl s₁)
    by_cases s₂ : P.Hs β α
    · exact Or.inr (Or.inr s₂)
    exact Or.inl (P.sep_y hne s₁ s₂)
  rcases hα with rfl | rfl | ⟨rfl, hno⟩
  · refine ⟨P.x₁ α, by linarith, a₄, Gad.b₂.terminal, hN.b₂r α, by linarith, by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inl le_rfl, Or.inl le_rfl⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inr (by linarith))⟩
  · refine ⟨P.u₂ α, by linarith, by linarith, Gad.w₂.terminal, hN.w₂r α, by linarith,
      by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr le_rfl, Or.inr (Or.inr (by linarith))⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
  · refine ⟨P.x₀ α, a₀, by linarith, Gad.b₁.terminal, fun x h₁ h₂ => hN.fullB α hno x
      (by linarith) h₂, c₀, by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr (by linarith), Or.inr (Or.inl le_rfl)⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact absurd s (hno β)
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩

theorem Net.route_right (hN : P.Net U) {β : ι} {y c d : ℝ} (hy : P.RightOrd y)
    (hq : P.Gad β c d) (he : P.Empty P.R y c d) : ShortestRoute U (P.R, y) (c, d) := by
  obtain ⟨s, hs₁, hs₂, hst, hline, hyB, hyT, hgeo⟩ := hN.right_spec hy
  obtain ⟨g₁, g₂⟩ := hgeo β
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  have src : c ≤ s → s = c ∧ y = d := fun h => by
    rcases he _ _ hst (Or.inr ⟨h, hs₂.le⟩) (by rcases le_total y d with k | k <;> simp [k]) with
      ⟨e₁, -⟩ | e₁
    · linarith
    · exact e₁
  have hb₂ : c < P.x₁ β → (y ≤ P.y₁ β ∧ P.y₁ β ≤ d ∨ d ≤ P.y₁ β ∧ P.y₁ β ≤ y) → False :=
    fun h k => by
      rcases he _ _ (Gad.b₂ (P := P) (α := β)).terminal (Or.inr ⟨h.le, by linarith⟩) k with
        ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> linarith
  have hw₂ : c < P.u₂ β → (y ≤ P.v₂ β ∧ P.v₂ β ≤ d ∨ d ≤ P.v₂ β ∧ P.v₂ β ≤ y) → False :=
    fun h k => by
      rcases he _ _ (Gad.w₂ (P := P) (α := β)).terminal (Or.inr ⟨h.le, by linarith⟩) k with
        ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> linarith
  cases hq with
  | b₂ =>
    exact hN.frameR.route_h (hN.b₂r β) ⟨hyB.le, hyT.le⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  | w₂ =>
    exact hN.frameR.route_h (hN.w₂r β) ⟨hyB.le, hyT.le⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  | b₁ =>
    rcases le_or_gt (P.x₀ β) s with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      subst e₁ e₂
      exact hline.route ⟨hs₂.le, le_rfl⟩ ⟨le_rfl, hs₂.le⟩
    · rcases g₂ with k | k | k
      · exact (hb₂ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim
      · exact hline.route_v (hN.b₁d β) ⟨hs₂.le, le_rfl⟩ ⟨h.le, by linarith⟩ ⟨hyB.le, k⟩
          ⟨by linarith, le_rfl⟩
      · linarith
  | w₁ =>
    rcases le_or_gt (P.u₁ β) s with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      rw [← e₁, ← e₂]
      exact hline.route ⟨hs₂.le, le_rfl⟩ ⟨le_rfl, hs₂.le⟩
    · rcases g₁ with k | k
      · exact hline.route_v (hN.w₁u β) ⟨hs₂.le, le_rfl⟩ ⟨h.le, by linarith⟩
          ⟨by linarith, hyT.le⟩ ⟨le_rfl, by linarith⟩
      · exact (hw₂ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim
  | grey g hg =>
    obtain ⟨t₁, t₂, t₃, t₄⟩ := P.bounds_grey β g hg
    rcases g₁ with k | k
    · exact (hb₂ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim
    · exact (hw₂ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim

-- A terminal on the lower side, other than a corner, is the lower end of a vertical line in `U`
-- whose upper end is a terminal `(x, c)`. For every gadget `β`, the abscissa of the line is not
-- strictly between the left side of `β` and its second white point, and if it is strictly between
-- the left and the right side of `β`, the line ends at most as high as the upper side of `β`.
theorem Net.bot_spec (hN : P.Net U) {x : ℝ} (h : P.BotAbs x) :
    ∃ c, P.B < c ∧ c < P.T ∧ P.Terminal x c ∧ VLine U x P.B c ∧ P.L < x ∧ x < P.R ∧
      ∀ β, (x ≤ P.x₀ β ∨ P.u₂ β ≤ x) ∧ (x ≤ P.x₀ β ∨ P.x₁ β ≤ x ∨ c ≤ P.y₁ β) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y α
  have geo : ∀ β, α ≠ β → (P.x₁ α < P.x₀ β ∨ P.x₁ β < P.x₀ α) ∨ P.V α β ∨ P.V β α := by
    intro β hne
    by_cases s₁ : P.V α β
    · exact Or.inr (Or.inl s₁)
    by_cases s₂ : P.V β α
    · exact Or.inr (Or.inr s₂)
    exact Or.inl (P.sep_x hne s₁ s₂)
  rcases hα with rfl | rfl | ⟨rfl, hno⟩
  · refine ⟨P.y₀ α, c₀, by linarith, Gad.b₁.terminal, hN.b₁d α, by linarith, by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inl le_rfl, Or.inl le_rfl⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inr (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  · refine ⟨P.v₂ α, by linarith, by linarith, Gad.w₂.terminal, hN.w₂d α, by linarith,
      by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr le_rfl, Or.inr (Or.inr (by linarith))⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  · refine ⟨P.y₁ α, by linarith, c₄, Gad.b₂.terminal, fun y h₁ h₂ => hN.fullR α hno y h₁
      (by linarith), by linarith, a₄, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr (by linarith), Or.inr (Or.inl le_rfl)⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact absurd s (hno β)

theorem Net.route_bot (hN : P.Net U) {β : ι} {x c d : ℝ} (hx : P.BotAbs x)
    (hq : P.Gad β c d) (he : P.Empty x P.B c d) : ShortestRoute U (x, P.B) (c, d) := by
  obtain ⟨s, hs₁, hs₂, hst, hline, hxL, hxR, hgeo⟩ := hN.bot_spec hx
  obtain ⟨g₁, g₂⟩ := hgeo β
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  have src : s ≤ d → x = c ∧ s = d := fun h => by
    rcases he _ _ hst (by rcases le_total x c with k | k <;> simp [k]) (Or.inl ⟨hs₁.le, h⟩) with
      ⟨-, e₁⟩ | e₁
    · linarith
    · exact e₁
  have hb₁ : P.y₀ β < d → (x ≤ P.x₀ β ∧ P.x₀ β ≤ c ∨ c ≤ P.x₀ β ∧ P.x₀ β ≤ x) → False :=
    fun h k => by
      rcases he _ _ (Gad.b₁ (P := P) (α := β)).terminal k (Or.inl ⟨by linarith, h.le⟩) with
        ⟨-, e₁⟩ | ⟨-, e₁⟩ <;> linarith
  have hw₂ : P.v₂ β < d → (x ≤ P.u₂ β ∧ P.u₂ β ≤ c ∨ c ≤ P.u₂ β ∧ P.u₂ β ≤ x) → False :=
    fun h k => by
      rcases he _ _ (Gad.w₂ (P := P) (α := β)).terminal k (Or.inl ⟨by linarith, h.le⟩) with
        ⟨-, e₁⟩ | ⟨-, e₁⟩ <;> linarith
  cases hq with
  | b₁ =>
    exact hN.frameB.route_v (hN.b₁d β) ⟨hxL.le, hxR.le⟩ ⟨by linarith, by linarith⟩
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  | w₂ =>
    exact hN.frameB.route_v (hN.w₂d β) ⟨hxL.le, hxR.le⟩ ⟨by linarith, by linarith⟩
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  | b₂ =>
    rcases le_or_gt s (P.y₁ β) with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      subst e₁ e₂
      exact hline.route ⟨le_rfl, hs₁.le⟩ ⟨hs₁.le, le_rfl⟩
    · rcases g₂ with k | k | k
      · exact (hb₁ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim
      · exact hline.route_h (hN.b₂r β) ⟨le_rfl, hs₁.le⟩ ⟨by linarith, h.le⟩ ⟨k, hxR.le⟩
          ⟨le_rfl, by linarith⟩
      · linarith
  | w₁ =>
    rcases le_or_gt s (P.v₁ β) with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      rw [← e₁, ← e₂]
      exact hline.route ⟨le_rfl, hs₁.le⟩ ⟨hs₁.le, le_rfl⟩
    · rcases g₁ with k | k
      · exact hline.route_h (hN.w₁l β) ⟨le_rfl, hs₁.le⟩ ⟨by linarith, h.le⟩
          ⟨hxL.le, by linarith⟩ ⟨by linarith, le_rfl⟩
      · exact (hw₂ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim
  | grey g hg =>
    obtain ⟨t₁, t₂, t₃, t₄⟩ := P.bounds_grey β g hg
    rcases g₁ with k | k
    · exact (hb₁ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim
    · exact (hw₂ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim

-- A terminal on the upper side, other than a corner, is the upper end of a vertical line in `U`
-- whose lower end is a terminal `(x, c)`. For every gadget `β`, the abscissa of the line is not
-- strictly between the first white point of `β` and its right side, and if it is strictly between
-- the left and the right side of `β`, the line starts at least as high as the lower side of `β`.
theorem Net.top_spec (hN : P.Net U) {x : ℝ} (h : P.TopAbs x) :
    ∃ c, P.B < c ∧ c < P.T ∧ P.Terminal x c ∧ VLine U x c P.T ∧ P.L < x ∧ x < P.R ∧
      ∀ β, (P.x₁ β ≤ x ∨ x ≤ P.u₁ β) ∧ (P.x₁ β ≤ x ∨ x ≤ P.x₀ β ∨ P.y₀ β ≤ c) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y α
  have geo : ∀ β, α ≠ β → (P.x₁ α < P.x₀ β ∨ P.x₁ β < P.x₀ α) ∨ P.V α β ∨ P.V β α := by
    intro β hne
    by_cases s₁ : P.V α β
    · exact Or.inr (Or.inl s₁)
    by_cases s₂ : P.V β α
    · exact Or.inr (Or.inr s₂)
    exact Or.inl (P.sep_x hne s₁ s₂)
  rcases hα with rfl | rfl | ⟨rfl, hno⟩
  · refine ⟨P.y₁ α, by linarith, c₄, Gad.b₂.terminal, hN.b₂u α, by linarith, by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inl le_rfl, Or.inl le_rfl⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inr (by linarith))⟩
  · refine ⟨P.v₁ α, by linarith, by linarith, Gad.w₁.terminal, hN.w₁u α, by linarith,
      by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr le_rfl, Or.inr (Or.inr (by linarith))⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
  · refine ⟨P.y₀ α, c₀, by linarith, Gad.b₁.terminal, fun y h₁ h₂ => hN.fullL α hno y
      (by linarith) h₂, a₀, by linarith, ?_⟩
    intro β
    by_cases hne : α = β
    · subst hne; exact ⟨Or.inr (by linarith), Or.inr (Or.inl le_rfl)⟩
    obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
    rcases geo β hne with (s | s) | s | s
    · exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact absurd s (hno β)
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec s
      exact ⟨Or.inr (by linarith), Or.inr (Or.inl (by linarith))⟩

theorem Net.route_top (hN : P.Net U) {β : ι} {x c d : ℝ} (hx : P.TopAbs x)
    (hq : P.Gad β c d) (he : P.Empty x P.T c d) : ShortestRoute U (x, P.T) (c, d) := by
  obtain ⟨s, hs₁, hs₂, hst, hline, hxL, hxR, hgeo⟩ := hN.top_spec hx
  obtain ⟨g₁, g₂⟩ := hgeo β
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  have src : d ≤ s → x = c ∧ s = d := fun h => by
    rcases he _ _ hst (by rcases le_total x c with k | k <;> simp [k]) (Or.inr ⟨h, hs₂.le⟩) with
      ⟨-, e₁⟩ | e₁
    · linarith
    · exact e₁
  have hb₂ : d < P.y₁ β → (x ≤ P.x₁ β ∧ P.x₁ β ≤ c ∨ c ≤ P.x₁ β ∧ P.x₁ β ≤ x) → False :=
    fun h k => by
      rcases he _ _ (Gad.b₂ (P := P) (α := β)).terminal k (Or.inr ⟨h.le, by linarith⟩) with
        ⟨-, e₁⟩ | ⟨-, e₁⟩ <;> linarith
  have hw₁ : d < P.v₁ β → (x ≤ P.u₁ β ∧ P.u₁ β ≤ c ∨ c ≤ P.u₁ β ∧ P.u₁ β ≤ x) → False :=
    fun h k => by
      rcases he _ _ (Gad.w₁ (P := P) (α := β)).terminal k (Or.inr ⟨h.le, by linarith⟩) with
        ⟨-, e₁⟩ | ⟨-, e₁⟩ <;> linarith
  cases hq with
  | b₂ =>
    exact hN.frameT.route_v (hN.b₂u β) ⟨hxL.le, hxR.le⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  | w₁ =>
    exact hN.frameT.route_v (hN.w₁u β) ⟨hxL.le, hxR.le⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  | b₁ =>
    rcases le_or_gt (P.y₀ β) s with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      subst e₁ e₂
      exact hline.route ⟨hs₂.le, le_rfl⟩ ⟨le_rfl, hs₂.le⟩
    · rcases g₂ with k | k | k
      · exact (hb₂ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim
      · exact hline.route_h (hN.b₁l β) ⟨hs₂.le, le_rfl⟩ ⟨h.le, by linarith⟩ ⟨hxL.le, k⟩
          ⟨by linarith, le_rfl⟩
      · linarith
  | w₂ =>
    rcases le_or_gt (P.v₂ β) s with h | h
    · obtain ⟨e₁, e₂⟩ := src h
      rw [← e₁, ← e₂]
      exact hline.route ⟨hs₂.le, le_rfl⟩ ⟨le_rfl, hs₂.le⟩
    · rcases g₁ with k | k
      · exact hline.route_h (hN.w₂r β) ⟨hs₂.le, le_rfl⟩ ⟨h.le, by linarith⟩
          ⟨by linarith, hxR.le⟩ ⟨le_rfl, by linarith⟩
      · exact (hw₁ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim
  | grey g hg =>
    obtain ⟨t₁, t₂, t₃, t₄⟩ := P.bounds_grey β g hg
    rcases g₁ with k | k
    · exact (hb₂ (by linarith) (Or.inr ⟨by linarith, k⟩)).elim
    · exact (hw₁ (by linarith) (Or.inl ⟨k, by linarith⟩)).elim

/-! ### Corners and pairs on the box -/

-- The rectangle of a corner of the box and a point of a gadget contains a third terminal.
theorem not_empty_corner {β : ι} {a b c d : ℝ} (ha : a = P.L ∨ a = P.R) (hb : b = P.B ∨ b = P.T)
    (hq : P.Gad β c d) : ¬ P.Empty a b c d := by
  intro he
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hq.bounds
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := P.bounds_y β
  -- Either the point is `b₂`, or it lies to the left of `w₂` and below `w₁`.
  have split : (c = P.x₁ β ∧ d = P.y₁ β) ∨ (c ≤ P.u₂ β ∧ d ≤ P.v₁ β) := by
    cases hq with
    | b₂ => exact Or.inl ⟨rfl, rfl⟩
    | grey g hg =>
      obtain ⟨t₁, t₂, t₃, t₄⟩ := P.bounds_grey β g hg
      exact Or.inr ⟨by linarith, by linarith⟩
    | _ => exact Or.inr ⟨by linarith, by linarith⟩
  have tL : P.Terminal P.L (P.y₀ β) := Or.inr (Or.inl ⟨rfl, β, Or.inl rfl⟩)
  have tL' : P.Terminal P.L (P.v₁ β) := Or.inr (Or.inl ⟨rfl, β, Or.inr (Or.inl rfl)⟩)
  have tR : P.Terminal P.R (P.y₁ β) := Or.inr (Or.inr (Or.inl ⟨rfl, β, Or.inl rfl⟩))
  have tB : P.Terminal (P.u₂ β) P.B :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, β, Or.inr (Or.inl rfl)⟩)))
  have tT : P.Terminal (P.x₁ β) P.T :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, β, Or.inl rfl⟩))))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases he _ _ tL (Or.inl ⟨le_rfl, by linarith⟩) (Or.inl ⟨by linarith, q₃⟩) with
      ⟨-, e⟩ | ⟨e, -⟩ <;> linarith
  · rcases split with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases he _ _ tT (Or.inl ⟨by linarith, h₁.ge⟩) (Or.inr ⟨by linarith, le_rfl⟩) with
        ⟨e, -⟩ | ⟨-, e⟩ <;> linarith
    · rcases he _ _ tL' (Or.inl ⟨le_rfl, by linarith⟩) (Or.inr ⟨h₂, by linarith⟩) with
        ⟨-, e⟩ | ⟨e, -⟩ <;> linarith
  · rcases split with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases he _ _ tR (Or.inr ⟨by linarith, le_rfl⟩) (Or.inl ⟨by linarith, h₂.ge⟩) with
        ⟨-, e⟩ | ⟨e, -⟩ <;> linarith
    · rcases he _ _ tB (Or.inr ⟨h₁, by linarith⟩) (Or.inl ⟨le_rfl, by linarith⟩) with
        ⟨e, -⟩ | ⟨-, e⟩ <;> linarith
  · rcases he _ _ tR (Or.inr ⟨by linarith, le_rfl⟩) (Or.inr ⟨q₄, by linarith⟩) with
      ⟨-, e⟩ | ⟨e, -⟩ <;> linarith

-- A terminal is a point of a gadget or a point of one of the four sides of the box, where it is a
-- corner or one of the terminals of that side.
theorem Terminal.cases {x y : ℝ} (h : P.Terminal x y) : (∃ α, P.Gad α x y) ∨
    (x = P.L ∧ (P.LeftOrd y ∨ y = P.B ∨ y = P.T)) ∨
    (x = P.R ∧ (P.RightOrd y ∨ y = P.B ∨ y = P.T)) ∨ (y = P.B ∧ P.BotAbs x) ∨
    (y = P.T ∧ P.TopAbs x) := by
  rcases h with h | h | h | h | h | ⟨h | h, h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, Or.inl h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl ⟨h, Or.inr h'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inr h'⟩))

-- A point of a gadget and a terminal on the box are joined if their rectangle contains no third
-- terminal.
theorem Net.route_box_gad (hN : P.Net U) {β : ι} {a b c d : ℝ}
    (hp : (a = P.L ∧ (P.LeftOrd b ∨ b = P.B ∨ b = P.T)) ∨
      (a = P.R ∧ (P.RightOrd b ∨ b = P.B ∨ b = P.T)) ∨ (b = P.B ∧ P.BotAbs a) ∨
      (b = P.T ∧ P.TopAbs a)) (hq : P.Gad β c d) (he : P.Empty a b c d) :
    ShortestRoute U (a, b) (c, d) := by
  rcases hp with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact hN.route_left h hq he
  · exact (not_empty_corner (Or.inl rfl) h hq he).elim
  · exact hN.route_right h hq he
  · exact (not_empty_corner (Or.inr rfl) h hq he).elim
  · exact hN.route_bot h hq he
  · exact hN.route_top h hq he

-- Two terminals on the box are joined if their rectangle contains no third terminal.
theorem Net.route_box_box (hN : P.Net U) (hLR : P.L ≤ P.R) (hBT : P.B ≤ P.T) {a b c d : ℝ}
    (hp : (a = P.L ∧ (P.LeftOrd b ∨ b = P.B ∨ b = P.T)) ∨
      (a = P.R ∧ (P.RightOrd b ∨ b = P.B ∨ b = P.T)) ∨ (b = P.B ∧ P.BotAbs a) ∨
      (b = P.T ∧ P.TopAbs a))
    (hq : (c = P.L ∧ (P.LeftOrd d ∨ d = P.B ∨ d = P.T)) ∨
      (c = P.R ∧ (P.RightOrd d ∨ d = P.B ∨ d = P.T)) ∨ (d = P.B ∧ P.BotAbs c) ∨
      (d = P.T ∧ P.TopAbs c)) (he : P.Empty a b c d) :
    ShortestRoute U (a, b) (c, d) := by
  have bL : ∀ {y}, (P.LeftOrd y ∨ y = P.B ∨ y = P.T) → P.B ≤ y ∧ y ≤ P.T := by
    rintro y (h | rfl | rfl)
    · obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := hN.left_spec h; exact ⟨h₁.le, h₂.le⟩
    · exact ⟨le_rfl, hBT⟩
    · exact ⟨hBT, le_rfl⟩
  have bR : ∀ {y}, (P.RightOrd y ∨ y = P.B ∨ y = P.T) → P.B ≤ y ∧ y ≤ P.T := by
    rintro y (h | rfl | rfl)
    · obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := hN.right_spec h; exact ⟨h₁.le, h₂.le⟩
    · exact ⟨le_rfl, hBT⟩
    · exact ⟨hBT, le_rfl⟩
  have bB : ∀ {x}, P.BotAbs x → P.L ≤ x ∧ x ≤ P.R := fun h => by
    obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := hN.bot_spec h; exact ⟨h₁.le, h₂.le⟩
  have bT : ∀ {x}, P.TopAbs x → P.L ≤ x ∧ x ≤ P.R := fun h => by
    obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := hN.top_spec h; exact ⟨h₁.le, h₂.le⟩
  -- Opposite sides: a corner is joined along the box, and a line starts inside the rectangle.
  have LR : ∀ {y y'}, (P.LeftOrd y ∨ y = P.B ∨ y = P.T) → (P.RightOrd y' ∨ y' = P.B ∨ y' = P.T) →
      P.Empty P.L y P.R y' → ShortestRoute U (P.L, y) (P.R, y') := by
    intro y y' h h' he
    rcases h with h | rfl | rfl
    · obtain ⟨s, hs₁, hs₂, hst, -⟩ := hN.left_spec h
      rcases he _ _ hst (Or.inl ⟨hs₁.le, hs₂.le⟩)
        (by rcases le_total y y' with k | k <;> simp [k]) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
    · exact hN.frameB.route_v hN.frameR ⟨le_rfl, hLR⟩ ⟨hLR, le_rfl⟩ ⟨le_rfl, hBT⟩ (bR h')
    · exact hN.frameT.route_v hN.frameR ⟨le_rfl, hLR⟩ ⟨hLR, le_rfl⟩ ⟨hBT, le_rfl⟩ (bR h')
  have BT : ∀ {x x'}, P.BotAbs x → P.TopAbs x' → P.Empty x P.B x' P.T →
      ShortestRoute U (x, P.B) (x', P.T) := by
    intro x x' h h' he
    obtain ⟨s, hs₁, hs₂, hst, -⟩ := hN.bot_spec h
    rcases he _ _ hst (by rcases le_total x x' with k | k <;> simp [k])
      (Or.inl ⟨hs₁.le, hs₂.le⟩) with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith
  rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases hq with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact hN.frameL.route (bL h) (bL h')
  · exact LR h h' he
  · exact hN.frameL.route_h hN.frameB (bL h) ⟨le_rfl, hBT⟩ ⟨le_rfl, hLR⟩ (bB h')
  · exact hN.frameL.route_h hN.frameT (bL h) ⟨hBT, le_rfl⟩ ⟨le_rfl, hLR⟩ (bT h')
  · exact (LR h' h he.symm).symm
  · exact hN.frameR.route (bR h) (bR h')
  · exact hN.frameR.route_h hN.frameB (bR h) ⟨le_rfl, hBT⟩ ⟨hLR, le_rfl⟩ (bB h')
  · exact hN.frameR.route_h hN.frameT (bR h) ⟨hBT, le_rfl⟩ ⟨hLR, le_rfl⟩ (bT h')
  · exact hN.frameB.route_v hN.frameL (bB h) ⟨le_rfl, hLR⟩ ⟨le_rfl, hBT⟩ (bL h')
  · exact hN.frameB.route_v hN.frameR (bB h) ⟨hLR, le_rfl⟩ ⟨le_rfl, hBT⟩ (bR h')
  · exact hN.frameB.route (bB h) (bB h')
  · exact BT h h' he
  · exact hN.frameT.route_v hN.frameL (bT h) ⟨le_rfl, hLR⟩ ⟨hBT, le_rfl⟩ (bL h')
  · exact hN.frameT.route_v hN.frameR (bT h) ⟨hLR, le_rfl⟩ ⟨hBT, le_rfl⟩ (bR h')
  · exact (BT h' h he.symm).symm
  · exact hN.frameT.route (bT h) (bT h')

/-- If `L ≤ R`, `B ≤ T` and `U` contains the lines of the plan and joins what lies close together
(`Plan.Net`), then `U` contains a shortest route between any two terminals whose closed rectangle
contains no third terminal. -/
public theorem Net.route (hN : P.Net U) (hLR : P.L ≤ P.R) (hBT : P.B ≤ P.T) {a b c d : ℝ}
    (hp : P.Terminal a b) (hq : P.Terminal c d) (he : P.Empty a b c d) :
    ShortestRoute U (a, b) (c, d) := by
  rcases hp.cases with ⟨α, h⟩ | h <;> rcases hq.cases with ⟨β, h'⟩ | h'
  · exact hN.route_gad h h' he
  · exact (hN.route_box_gad h' h he.symm).symm
  · exact hN.route_box_gad h h' he
  · exact hN.route_box_box hLR hBT h h' he

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan
