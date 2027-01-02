/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.GridNetwork
public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.PlanSwitch
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The lines of a plan in a grid network

Let a network on the grid of the coordinates of the terminals of a plan join all terminals by
shortest routes (`Plan.GridJoin`).

* It contains the lines of all gadgets for some switches of the strips
  (`Plan.GridJoin.exists_switch`).
* `Plan.Switch.rest` lists the unit edges it has in the box of a gadget besides these lines. For a
  plan with finitely many gadgets and `L < R`, `B < T`, the lengths of the sides of the box around
  the plan, of the lines of all gadgets and of these unit edges add up to at most the length of the
  network (`Plan.GridJoin.pack`).
-/

/-!
## The lines of a grid network that joins a plan

A network on the grid of the coordinates of the terminals of a plan that joins the terminals by
shortest routes (`Plan.GridJoin`) contains the lines of all gadgets for some switches of the strips
(`GridJoin.exists_switch`). No abscissa of a terminal lies strictly inside a vertical strip and no
ordinate strictly inside a horizontal one (`gap_x`, `gap_y`), so the two borders of a strip are
neighbouring lines of the grid. Hence a walk along unit edges between the two ends of a strip gives
a place up to which the network contains the first border and from which on it contains the second
one (`exists_hSwitch`, `exists_kSwitch`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-! ### Unit edges and lines -/

theorem HLine.append {U : Set (ℝ × ℝ)} {y a b c : ℝ} (h₁ : HLine U y a b) (h₂ : HLine U y b c) :
    HLine U y a c := fun x h h' => by
  rcases le_total x b with k | k
  · exact h₁ x h k
  · exact h₂ x k h'

theorem VLine.append {U : Set (ℝ × ℝ)} {x a b c : ℝ} (h₁ : VLine U x a b) (h₂ : VLine U x b c) :
    VLine U x a c := fun y h h' => by
  rcases le_total y b with k | k
  · exact h₁ y h k
  · exact h₂ y k h'

theorem hline_of_covered {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {a b y : ℝ}
    (hc : Consecutive Sx a b) (hm : ((a + b) / 2, y) ∈ netUnion N) : HLine (netUnion N) y a b := by
  obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp hm
  have hlt := hc.2.2.1
  obtain ⟨h₁, h₂, h₃⟩ := GridNet.horizontal_of_mem hN hG hc
    (show (a + b) / 2 ∈ Ioo a b from ⟨by linarith, by linarith⟩) hs hms
  exact fun x k₁ k₂ => segment_subset_netUnion hs
    ((mem_segment_of_snd_eq h₁).mpr ⟨h₂.symm, h₃ ⟨k₁, k₂⟩⟩)

theorem vline_of_covered {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {a b x : ℝ}
    (hc : Consecutive Sy a b) (hm : (x, (a + b) / 2) ∈ netUnion N) : VLine (netUnion N) x a b := by
  obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp hm
  have hlt := hc.2.2.1
  obtain ⟨h₁, h₂, h₃⟩ := GridNet.vertical_of_mem hN hG hc
    (show (a + b) / 2 ∈ Ioo a b from ⟨by linarith, by linarith⟩) hs hms
  exact fun y k₁ k₂ => segment_subset_netUnion hs
    ((mem_segment_of_fst_eq h₁).mpr ⟨h₂.symm, h₃ ⟨k₁, k₂⟩⟩)

-- If a unit walk in a grid network has both ends in one column, the network contains the column
-- between them.
theorem UpWalk.vline {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy (netUnion N) p q Eh Ev) (h : p.1 = q.1)
    (hp : p ∈ netUnion N) : VLine (netUnion N) p.1 p.2 q.2 := by
  induction w with
  | refl p => intro y h₁ h₂; rw [le_antisymm h₂ h₁]; exact hp
  | right b hb _ w' _ =>
    have h₁ : b ≤ _ := (UpWalk.le w').1
    have h₂ := hb.2.2.1
    linarith
  | up b hb hm _ ih =>
    have e := vline_of_covered hN hG hb hm
    exact e.append (ih h (e b hb.2.2.1.le le_rfl))

-- If a unit walk in a grid network has both ends in one row, the network contains the row between
-- them.
theorem UpWalk.hline {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy (netUnion N) p q Eh Ev) (h : p.2 = q.2)
    (hp : p ∈ netUnion N) : HLine (netUnion N) p.2 p.1 q.1 := by
  induction w with
  | refl p => intro y h₁ h₂; rw [le_antisymm h₂ h₁]; exact hp
  | up b hb _ w' _ =>
    have h₁ : b ≤ _ := (UpWalk.le w').2
    have h₂ := hb.2.2.1
    linarith
  | right b hb hm _ ih =>
    have e := hline_of_covered hN hG hb hm
    exact e.append (ih h (e b hb.2.2.1.le le_rfl))

-- Let a unit walk in a grid network lead from a column of the grid to the next one. Then there is a
-- height `h` of the grid between its ends such that the network contains the first column from the
-- start of the walk to `h` and the second column from `h` to the end of the walk.
theorem UpWalk.switchV {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy (netUnion N) p q Eh Ev)
    (hc : Consecutive Sx p.1 q.1) (hy : p.2 ∈ Sy) (hp : p ∈ netUnion N) :
    ∃ h ∈ Sy, p.2 ≤ h ∧ h ≤ q.2 ∧ VLine (netUnion N) p.1 p.2 h ∧ VLine (netUnion N) q.1 h q.2 := by
  induction w with
  | refl p => exact absurd hc.2.2.1 (lt_irrefl _)
  | @right p q _ _ b hb hm w' _ =>
    have e := hline_of_covered hN hG hb hm
    have hbq : b = q.1 := hb.unique hc
    refine ⟨p.2, hy, le_rfl, (UpWalk.le w').2, fun y h₁ h₂ => ?_, ?_⟩
    · rw [le_antisymm h₂ h₁]; exact hp
    · have := UpWalk.vline hN hG w' hbq (e b hb.2.2.1.le le_rfl)
      rwa [hbq] at this
  | up b hb hm _ ih =>
    have e := vline_of_covered hN hG hb hm
    obtain ⟨h, h₁, h₂, h₃, h₄, h₅⟩ := ih hc hb.2.1 (e b hb.2.2.1.le le_rfl)
    exact ⟨h, h₁, hb.2.2.1.le.trans h₂, h₃, e.append h₄, h₅⟩

-- The same for a unit walk from a row of the grid to the next one: the network contains the first
-- row from the start of the walk to an abscissa `k` of the grid and the second row from `k` to the
-- end.
theorem UpWalk.switchH {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy (netUnion N) p q Eh Ev)
    (hc : Consecutive Sy p.2 q.2) (hx : p.1 ∈ Sx) (hp : p ∈ netUnion N) :
    ∃ k ∈ Sx, p.1 ≤ k ∧ k ≤ q.1 ∧ HLine (netUnion N) p.2 p.1 k ∧ HLine (netUnion N) q.2 k q.1 := by
  induction w with
  | refl p => exact absurd hc.2.2.1 (lt_irrefl _)
  | @up p q _ _ b hb hm w' _ =>
    have e := vline_of_covered hN hG hb hm
    have hbq : b = q.2 := hb.unique hc
    refine ⟨p.1, hx, le_rfl, (UpWalk.le w').1, fun y h₁ h₂ => ?_, ?_⟩
    · rw [le_antisymm h₂ h₁]; exact hp
    · have := UpWalk.hline hN hG w' hbq (e b hb.2.2.1.le le_rfl)
      rwa [hbq] at this
  | right b hb hm _ ih =>
    have e := hline_of_covered hN hG hb hm
    obtain ⟨h, h₁, h₂, h₃, h₄, h₅⟩ := ih hc hb.2.1 (e b hb.2.2.1.le le_rfl)
    exact ⟨h, h₁, hb.2.2.1.le.trans h₂, h₃, e.append h₄, h₅⟩

namespace Plan

variable {ι : Type} {P : Plan ι}

-- The abscissa of a terminal is that of the left or the right side of the box or of a point of a
-- gadget.
theorem Terminal.abs {x y : ℝ} (h : P.Terminal x y) :
    x = P.L ∨ x = P.R ∨ ∃ γ y', P.Gad γ x y' := by
  rcases h with ⟨γ, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, γ, h⟩ | ⟨-, γ, h⟩ | ⟨h, -⟩
  · exact Or.inr (Or.inr ⟨γ, y, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases h with rfl | rfl | ⟨rfl, -⟩
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₁⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.w₂⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₂⟩)
  · rcases h with rfl | rfl | ⟨rfl, -⟩
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₂⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.w₁⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₁⟩)
  · exact h.imp id Or.inl

-- The ordinate of a terminal is that of the lower or the upper side of the box or of a point of a
-- gadget.
theorem Terminal.ord {x y : ℝ} (h : P.Terminal x y) :
    y = P.B ∨ y = P.T ∨ ∃ γ x', P.Gad γ x' y := by
  rcases h with ⟨γ, h⟩ | ⟨-, γ, h⟩ | ⟨-, γ, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inr (Or.inr ⟨γ, x, h⟩)
  · rcases h with rfl | rfl | ⟨rfl, -⟩
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₁⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.w₁⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₂⟩)
  · rcases h with rfl | rfl | ⟨rfl, -⟩
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₂⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.w₂⟩)
    · exact Or.inr (Or.inr ⟨γ, _, Gad.b₁⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact h.imp id Or.inl

-- The abscissa of a point of a gadget is that of `b₁` or `b₂` or lies between the white points.
theorem Gad.abs_cases {α : ι} {x y : ℝ} (h : P.Gad α x y) :
    x = P.x₀ α ∨ x = P.x₁ α ∨ (P.u₁ α ≤ x ∧ x ≤ P.u₂ α) := by
  obtain ⟨-, h₁, h₂, h₃, -⟩ := P.bounds_x α
  cases h with
  | b₁ => exact Or.inl rfl
  | b₂ => exact Or.inr (Or.inl rfl)
  | w₁ => exact Or.inr (Or.inr ⟨le_rfl, h₂.le⟩)
  | w₂ => exact Or.inr (Or.inr ⟨h₂.le, le_rfl⟩)
  | grey g hg =>
    obtain ⟨g₁, g₂, -, -⟩ := P.bounds_grey α g hg
    exact Or.inr (Or.inr ⟨g₁.le, g₂.le⟩)

-- The ordinate of a point of a gadget is that of `b₁` or `b₂` or lies between the white points.
theorem Gad.ord_cases {α : ι} {x y : ℝ} (h : P.Gad α x y) :
    y = P.y₀ α ∨ y = P.y₁ α ∨ (P.v₂ α ≤ y ∧ y ≤ P.v₁ α) := by
  obtain ⟨-, h₁, h₂, h₃, -⟩ := P.bounds_y α
  cases h with
  | b₁ => exact Or.inl rfl
  | b₂ => exact Or.inr (Or.inl rfl)
  | w₁ => exact Or.inr (Or.inr ⟨h₂.le, le_rfl⟩)
  | w₂ => exact Or.inr (Or.inr ⟨le_rfl, h₂.le⟩)
  | grey g hg =>
    obtain ⟨-, -, g₁, g₂⟩ := P.bounds_grey α g hg
    exact Or.inr (Or.inr ⟨g₁.le, g₂.le⟩)

-- No abscissa of a terminal lies strictly inside a vertical strip.
theorem gap_x {α β : ι} (h : P.V α β) {x y : ℝ} (ht : P.Terminal x y) :
    x ≤ P.x₀ α ∨ P.x₁ β ≤ x := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  rcases ht.abs with rfl | rfl | ⟨γ, y', hg⟩
  · exact Or.inl a₀.le
  · exact Or.inr b₄.le
  obtain ⟨g₁, g₂, -, -⟩ := hg.bounds
  by_cases hα : γ = α
  · subst hα
    rcases hg.abs_cases with rfl | rfl | ⟨e, -⟩
    · exact Or.inl le_rfl
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)
  by_cases hβ : γ = β
  · subst hβ
    rcases hg.abs_cases with rfl | rfl | ⟨-, e⟩
    · exact Or.inl (by linarith)
    · exact Or.inr le_rfl
    · exact Or.inl (by linarith)
  by_cases h₁ : P.V γ α
  · have := (P.V_spec h₁).2.2.1
    exact Or.inr (by linarith)
  by_cases h₂ : P.V α γ
  · exact absurd (P.V_fun h₂ h) hβ
  rcases P.sep_x hα h₁ h₂ with e | e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

-- No ordinate of a terminal lies strictly inside a horizontal strip.
theorem gap_y {α β : ι} (h : P.Hs α β) {x y : ℝ} (ht : P.Terminal x y) :
    y ≤ P.y₀ α ∨ P.y₁ β ≤ y := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_y β
  rcases ht.ord with rfl | rfl | ⟨γ, x', hg⟩
  · exact Or.inl a₀.le
  · exact Or.inr b₄.le
  obtain ⟨-, -, g₁, g₂⟩ := hg.bounds
  by_cases hα : γ = α
  · subst hα
    rcases hg.ord_cases with rfl | rfl | ⟨e, -⟩
    · exact Or.inl le_rfl
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)
  by_cases hβ : γ = β
  · subst hβ
    rcases hg.ord_cases with rfl | rfl | ⟨-, e⟩
    · exact Or.inl (by linarith)
    · exact Or.inr le_rfl
    · exact Or.inl (by linarith)
  by_cases h₁ : P.Hs γ α
  · have := (P.Hs_spec h₁).2.2.1
    exact Or.inr (by linarith)
  by_cases h₂ : P.Hs α γ
  · exact absurd (P.Hs_fun h₂ h) hβ
  rcases P.sep_y hα h₁ h₂ with e | e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The network `N` joins the terminals of the plan on their own grid: its segments are
axis-parallel, `Sx` is the set of the abscissae and `Sy` the set of the ordinates of the terminals,
`N` lies on the grid `Sx × Sy`, and its union has a shortest route between any two terminals. -/
public structure GridJoin (P : Plan ι) (Sx Sy : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    Prop where
  axis : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2
  grid : GridNet Sx Sy N
  mem : ∀ {x y}, P.Terminal x y → x ∈ Sx ∧ y ∈ Sy
  abs : ∀ x ∈ Sx, ∃ y, P.Terminal x y
  ord : ∀ y ∈ Sy, ∃ x, P.Terminal x y
  join : ∀ {a b c d}, P.Terminal a b → P.Terminal c d →
    ShortestRoute (netUnion N) (a, b) (c, d)

namespace GridJoin

variable {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (J : GridJoin P Sx Sy N)

include J

theorem consecutive_V {α β : ι} (h : P.V α β) : Consecutive Sx (P.x₀ α) (P.x₁ β) :=
  ⟨(J.mem Gad.b₁.terminal).1, (J.mem Gad.b₂.terminal).1, (P.V_spec h).1, fun c hc => by
    obtain ⟨y, hy⟩ := J.abs c hc
    exact gap_x h hy⟩

theorem consecutive_Hs {α β : ι} (h : P.Hs α β) : Consecutive Sy (P.y₀ α) (P.y₁ β) :=
  ⟨(J.mem Gad.b₁.terminal).2, (J.mem Gad.b₂.terminal).2, (P.Hs_spec h).1, fun c hc => by
    obtain ⟨x, hx⟩ := J.ord c hc
    exact gap_y h hx⟩

-- The network contains the segment between two different terminals of the same ordinate.
theorem hline {a c y : ℝ} (h₁ : P.Terminal a y) (h₂ : P.Terminal c y) (h : a < c) :
    HLine (netUnion N) y a c := by
  intro x k₁ k₂
  refine (J.join h₁ h₂).segment_subset_of_snd_eq rfl
    (fun e => absurd (congrArg Prod.fst e) (ne_of_lt h)) ?_
  exact (mem_segment_of_snd_eq (show ((a, y) : ℝ × ℝ).2 = ((c, y) : ℝ × ℝ).2 from rfl)).mpr
    ⟨rfl, mem_uIcc.mpr (Or.inl ⟨k₁, k₂⟩)⟩

-- The network contains the segment between two different terminals of the same abscissa.
theorem vline {a c x : ℝ} (h₁ : P.Terminal x a) (h₂ : P.Terminal x c) (h : a < c) :
    VLine (netUnion N) x a c := by
  intro y k₁ k₂
  refine (J.join h₁ h₂).segment_subset_of_fst_eq rfl
    (fun e => absurd (congrArg Prod.snd e) (ne_of_lt h)) ?_
  exact (mem_segment_of_fst_eq (show ((x, a) : ℝ × ℝ).1 = ((x, c) : ℝ × ℝ).1 from rfl)).mpr
    ⟨rfl, mem_uIcc.mpr (Or.inl ⟨k₁, k₂⟩)⟩

omit J in
theorem tL₀ (α : ι) : P.Terminal P.L (P.y₀ α) := Or.inr (Or.inl ⟨rfl, α, Or.inl rfl⟩)

omit J in
theorem tL₁ (α : ι) : P.Terminal P.L (P.v₁ α) := Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inl rfl)⟩)

omit J in
theorem tL₂ {α : ι} (h : ∀ β, ¬ P.Hs β α) : P.Terminal P.L (P.y₁ α) :=
  Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inr ⟨rfl, h⟩)⟩)

omit J in
theorem tR₀ (α : ι) : P.Terminal P.R (P.y₁ α) := Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inl rfl⟩))

omit J in
theorem tR₁ (α : ι) : P.Terminal P.R (P.v₂ α) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inl rfl)⟩))

omit J in
theorem tR₂ {α : ι} (h : ∀ β, ¬ P.Hs α β) : P.Terminal P.R (P.y₀ α) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inr ⟨rfl, h⟩)⟩))

omit J in
theorem tB₀ (α : ι) : P.Terminal (P.x₀ α) P.B :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inl rfl⟩)))

omit J in
theorem tB₁ (α : ι) : P.Terminal (P.u₂ α) P.B :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inl rfl)⟩)))

omit J in
theorem tB₂ {α : ι} (h : ∀ β, ¬ P.V β α) : P.Terminal (P.x₁ α) P.B :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inr ⟨rfl, h⟩)⟩)))

omit J in
theorem tT₀ (α : ι) : P.Terminal (P.x₁ α) P.T :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inl rfl⟩))))

omit J in
theorem tT₁ (α : ι) : P.Terminal (P.u₁ α) P.T :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inl rfl)⟩))))

omit J in
theorem tT₂ {α : ι} (h : ∀ β, ¬ P.V α β) : P.Terminal (P.x₀ α) P.T :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, α, Or.inr (Or.inr ⟨rfl, h⟩)⟩))))

-- For a vertical strip from `α` to `β`, there is a height `c` of the grid between the lower left
-- corner of `α` and the upper right corner of `β` such that the network contains the left border of
-- the strip from this lower corner to `c` and its right border from `c` to this upper corner.
theorem exists_hSwitch {α β : ι} (h : P.V α β) : ∃ c ∈ Sy, P.y₀ α ≤ c ∧ c ≤ P.y₁ β ∧
    VLine (netUnion N) (P.x₀ α) (P.y₀ α) c ∧ VLine (netUnion N) (P.x₁ β) c (P.y₁ β) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_y β
  have m₁ := J.mem (Gad.b₁ (P := P) (α := α)).terminal
  have m₂ := J.mem (Gad.b₂ (P := P) (α := β)).terminal
  obtain ⟨Eh, Ev, w⟩ := (J.join (Gad.b₁ (P := P) (α := α)).terminal
    (Gad.b₂ (P := P) (α := β)).terminal).upWalk J.axis J.grid _ _ _ le_rfl m₁ m₂
    ⟨k₁.le, by dsimp only; linarith⟩
  exact w.switchV J.axis J.grid (J.consecutive_V h) m₁.2
    (J.hline (tL₀ α) Gad.b₁.terminal (P.bounds_x α).1 _ (P.bounds_x α).1.le le_rfl)

-- The same for a horizontal strip from `α` to `β`: the network contains its lower border from the
-- lower left corner of `α` to an abscissa `c` of the grid and its upper border from `c` to the
-- upper right corner of `β`.
theorem exists_kSwitch {α β : ι} (h : P.Hs α β) : ∃ c ∈ Sx, P.x₀ α ≤ c ∧ c ≤ P.x₁ β ∧
    HLine (netUnion N) (P.y₀ α) (P.x₀ α) c ∧ HLine (netUnion N) (P.y₁ β) c (P.x₁ β) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := P.bounds_x β
  have m₁ := J.mem (Gad.b₁ (P := P) (α := α)).terminal
  have m₂ := J.mem (Gad.b₂ (P := P) (α := β)).terminal
  obtain ⟨Eh, Ev, w⟩ := (J.join (Gad.b₁ (P := P) (α := α)).terminal
    (Gad.b₂ (P := P) (α := β)).terminal).upWalk J.axis J.grid _ _ _ le_rfl m₁ m₂
    ⟨by dsimp only; linarith, k₁.le⟩
  exact w.switchH J.axis J.grid (J.consecutive_Hs h) m₁.1
    (J.hline (tL₀ α) Gad.b₁.terminal (P.bounds_x α).1 _ (P.bounds_x α).1.le le_rfl)

/-- A network that joins the terminals of a plan on their own grid contains the lines of all gadgets
for some switches of the strips, and the ends of these lines lie on the grid. -/
public theorem exists_switch : ∃ S : P.Switch,
    (∀ α, ∀ l ∈ S.hLines α, HLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sx ∧ l.2.2 ∈ Sx) ∧
    (∀ α, ∀ l ∈ S.vLines α, VLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sy ∧ l.2.2 ∈ Sy) := by
  have eh : ∀ α, ∃ c, ∀ β, P.V α β → c ∈ Sy ∧ P.y₀ α ≤ c ∧ c ≤ P.y₁ β ∧
      VLine (netUnion N) (P.x₀ α) (P.y₀ α) c ∧ VLine (netUnion N) (P.x₁ β) c (P.y₁ β) := by
    intro α
    by_cases h : ∃ β, P.V α β
    · obtain ⟨β, h⟩ := h
      obtain ⟨c, hc⟩ := J.exists_hSwitch h
      exact ⟨c, fun β' h' => by rw [P.V_fun h' h]; exact hc⟩
    · exact ⟨0, fun β h' => absurd ⟨β, h'⟩ h⟩
  have ek : ∀ α, ∃ c, ∀ β, P.Hs α β → c ∈ Sx ∧ P.x₀ α ≤ c ∧ c ≤ P.x₁ β ∧
      HLine (netUnion N) (P.y₀ α) (P.x₀ α) c ∧ HLine (netUnion N) (P.y₁ β) c (P.x₁ β) := by
    intro α
    by_cases h : ∃ β, P.Hs α β
    · obtain ⟨β, h⟩ := h
      obtain ⟨c, hc⟩ := J.exists_kSwitch h
      exact ⟨c, fun β' h' => by rw [P.Hs_fun h' h]; exact hc⟩
    · exact ⟨0, fun β h' => absurd ⟨β, h'⟩ h⟩
  choose h hh using eh
  choose k hk using ek
  have hk' : ∀ {α β}, P.Hs α β → P.x₀ α ≤ k α ∧ k α ≤ P.x₁ β :=
    fun r => ⟨(hk _ _ r).2.1, (hk _ _ r).2.2.1⟩
  have hh' : ∀ {α β}, P.V α β → P.y₀ α ≤ h α ∧ h α ≤ P.y₁ β :=
    fun r => ⟨(hh _ _ r).2.1, (hh _ _ r).2.2.1⟩
  have mL : P.L ∈ Sx := (J.mem (x := P.L) (y := P.B)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)))))).1
  have mR : P.R ∈ Sx := (J.mem (x := P.R) (y := P.B)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)))))).1
  have mB : P.B ∈ Sy := (J.mem (x := P.L) (y := P.B)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)))))).2
  have mT : P.T ∈ Sy := (J.mem (x := P.L) (y := P.T)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)))))).2
  refine ⟨Switch.ofLower P k h hk' hh', fun α l hl => ?_, fun α l hl => ?_⟩
  · obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
    simp only [Switch.hLines, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> dsimp only
    · by_cases r : ∃ β, P.Hs α β
      · obtain ⟨β, r⟩ := r
        rw [Switch.ofLower_kB hk' hh' r]
        exact ⟨(J.hline (tL₀ α) Gad.b₁.terminal a₀).append (hk _ _ r).2.2.2.1, mL, (hk _ _ r).1⟩
      · rw [(Switch.ofLower P k h hk' hh').kB_none (not_exists.mp r)]
        exact ⟨J.hline (tL₀ α) (tR₂ (not_exists.mp r)) (by linarith), mL, mR⟩
    · by_cases r : ∃ β, P.Hs β α
      · obtain ⟨β, r⟩ := r
        rw [← (Switch.ofLower P k h hk' hh').kB_eq r, Switch.ofLower_kB hk' hh' r]
        exact ⟨(hk _ _ r).2.2.2.2.append (J.hline Gad.b₂.terminal (tR₀ α) a₄), (hk _ _ r).1, mR⟩
      · rw [(Switch.ofLower P k h hk' hh').kT_none (not_exists.mp r)]
        exact ⟨J.hline (tL₂ (not_exists.mp r)) (tR₀ α) (by linarith), mL, mR⟩
    · exact ⟨J.hline (tL₁ α) Gad.w₁.terminal (by linarith), mL, (J.mem Gad.w₁.terminal).1⟩
    · exact ⟨J.hline Gad.w₂.terminal (tR₁ α) (by linarith), (J.mem Gad.w₂.terminal).1, mR⟩
  · obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
    simp only [Switch.vLines, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> dsimp only
    · by_cases r : ∃ β, P.V α β
      · obtain ⟨β, r⟩ := r
        rw [Switch.ofLower_hL hk' hh' r]
        exact ⟨(J.vline (tB₀ α) Gad.b₁.terminal a₀).append (hh _ _ r).2.2.2.1, mB, (hh _ _ r).1⟩
      · rw [(Switch.ofLower P k h hk' hh').hL_none (not_exists.mp r)]
        exact ⟨J.vline (tB₀ α) (tT₂ (not_exists.mp r)) (by linarith), mB, mT⟩
    · by_cases r : ∃ β, P.V β α
      · obtain ⟨β, r⟩ := r
        rw [← (Switch.ofLower P k h hk' hh').hL_eq r, Switch.ofLower_hL hk' hh' r]
        exact ⟨(hh _ _ r).2.2.2.2.append (J.vline Gad.b₂.terminal (tT₀ α) a₄), (hh _ _ r).1, mT⟩
      · rw [(Switch.ofLower P k h hk' hh').hR_none (not_exists.mp r)]
        exact ⟨J.vline (tB₂ (not_exists.mp r)) (tT₀ α) (by linarith), mB, mT⟩
    · exact ⟨J.vline Gad.w₁.terminal (tT₁ α) (by linarith), (J.mem Gad.w₁.terminal).2, mT⟩
    · exact ⟨J.vline (tB₁ α) Gad.w₂.terminal (by linarith), mB, (J.mem Gad.w₂.terminal).2⟩

end GridJoin

end Plan

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Packing the lines and the local parts into a network

`Plan.Switch.rest` lists the unit edges of a network in the box of a gadget whose midpoints lie on
no line of the same direction. Let a network join the terminals of a plan on their own grid and
contain the lines of all gadgets for given switches, with their ends on the grid. For finitely many
gadgets and a box with `L < R` and `B < T`, the lengths of the sides of the box, of the lines of all
gadgets and of these unit edges then add up to at most the length of the network (`GridJoin.pack`).
This is a statement about lengths: a horizontal and a vertical one of these segments may cross.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

-- Packing. Horizontal segments that overlap in no interval, and vertical segments that overlap in
-- no interval, all contained in an axis-parallel network, have total length at most the length of
-- the network.
theorem sum_family_le_netLength {κ κ' : Type} [Fintype κ] [Fintype κ']
    {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)
    (a b y : κ → ℝ) (c d x : κ' → ℝ)
    (hd : ∀ i j, i ≠ j → y i = y j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hd' : ∀ i j, i ≠ j → x i = x j → Disjoint (Ioo (c i) (d i)) (Ioo (c j) (d j)))
    (hc : ∀ i, HLine (netUnion N) (y i) (a i) (b i))
    (hc' : ∀ i, VLine (netUnion N) (x i) (c i) (d i)) :
    ∑ i, (b i - a i) + ∑ i, (d i - c i) ≤ netLength N := by
  have key := sum_cells_le_netLength N
    ((Finset.univ : Finset κ).toList.map fun i => ((a i, b i), ({y i} : Set ℝ)))
    ((Finset.univ : Finset κ').toList.map fun i => ((c i, d i), ({x i} : Set ℝ)))
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i j} hne => ?_) (Finset.nodup_toList _)
      by_cases h : y i = y j
      · exact Or.inl (hd i j hne h)
      · exact Or.inr (Set.disjoint_singleton.mpr h))
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i j} hne => ?_) (Finset.nodup_toList _)
      by_cases h : x i = x j
      · exact Or.inl (hd' i j hne h)
      · exact Or.inr (Set.disjoint_singleton.mpr h))
    (by
      intro e he t ht htv
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
      obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp (hc i t ht.1.le ht.2.le)
      rcases hN s hs with h | h
      · obtain ⟨h₁, -⟩ := (mem_segment_of_fst_eq h).mp hms
        exact absurd ⟨s, hs, h, h₁.symm⟩ htv
      · obtain ⟨h₁, h₂⟩ := (mem_segment_of_snd_eq h).mp hms
        exact ⟨s, hs, h, h₁.symm, h₂⟩)
    (by
      intro e he t ht htv
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
      obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp (hc' i t ht.1.le ht.2.le)
      rcases hN s hs with h | h
      · obtain ⟨h₁, h₂⟩ := (mem_segment_of_fst_eq h).mp hms
        exact ⟨s, hs, h, h₁.symm, h₂⟩
      · obtain ⟨h₁, -⟩ := (mem_segment_of_snd_eq h).mp hms
        exact absurd ⟨s, hs, h, h₁.symm⟩ htv)
  simpa [List.map_map, Function.comp_def, Finset.sum_map_toList] using key

namespace Plan

variable {ι : Type} {P : Plan ι}

-- The boxes of two different gadgets are apart.
theorem box_apart {α β : ι} (h : α ≠ β) : P.x₁ α < P.x₀ β ∨ P.x₁ β < P.x₀ α ∨ P.y₁ α < P.y₀ β ∨
    P.y₁ β < P.y₀ α := by
  by_cases h₁ : P.V α β
  · exact Or.inr (Or.inr (Or.inl (P.V_spec h₁).2.2.2))
  by_cases h₂ : P.V β α
  · exact Or.inr (Or.inr (Or.inr (P.V_spec h₂).2.2.2))
  rcases P.sep_x h h₁ h₂ with e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

-- The ordinates of the horizontal lines of two different gadgets are different.
theorem ord_ne {α β : ι} (h : α ≠ β) {y y' : ℝ}
    (hy : y = P.y₀ α ∨ y = P.y₁ α ∨ y = P.v₁ α ∨ y = P.v₂ α)
    (hy' : y' = P.y₀ β ∨ y' = P.y₁ β ∨ y' = P.v₁ β ∨ y' = P.v₂ β) : y ≠ y' := by
  obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_y α
  obtain ⟨-, b₁, b₂, b₃, -⟩ := P.bounds_y β
  by_cases h₁ : P.Hs α β
  · obtain ⟨k₁, k₂, k₃, -⟩ := P.Hs_spec h₁
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
      intro e <;> linarith
  by_cases h₂ : P.Hs β α
  · obtain ⟨k₁, k₂, k₃, -⟩ := P.Hs_spec h₂
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
      intro e <;> linarith
  rcases P.sep_y h h₁ h₂ with k | k <;>
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
      intro e <;> linarith

-- The abscissae of the vertical lines of two different gadgets are different.
theorem abs_ne {α β : ι} (h : α ≠ β) {x x' : ℝ}
    (hx : x = P.x₀ α ∨ x = P.x₁ α ∨ x = P.u₁ α ∨ x = P.u₂ α)
    (hx' : x' = P.x₀ β ∨ x' = P.x₁ β ∨ x' = P.u₁ β ∨ x' = P.u₂ β) : x ≠ x' := by
  obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_x α
  obtain ⟨-, b₁, b₂, b₃, -⟩ := P.bounds_x β
  by_cases h₁ : P.V α β
  · obtain ⟨k₁, k₂, k₃, -⟩ := P.V_spec h₁
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;>
      intro e <;> linarith
  by_cases h₂ : P.V β α
  · obtain ⟨k₁, k₂, k₃, -⟩ := P.V_spec h₂
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;>
      intro e <;> linarith
  rcases P.sep_x h h₁ h₂ with k | k <;>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;>
      intro e <;> linarith

namespace Switch

variable (S : P.Switch)

/-- The point `(x, y)` lies on a horizontal line of some gadget for the given switches. -/
@[expose] public def OnH (x y : ℝ) : Prop :=
  ∃ γ, ∃ l ∈ S.hLines γ, l.1 = y ∧ l.2.1 ≤ x ∧ x ≤ l.2.2

/-- The point `(x, y)` lies on a vertical line of some gadget for the given switches. -/
@[expose] public def OnV (x y : ℝ) : Prop :=
  ∃ γ, ∃ l ∈ S.vLines γ, l.1 = x ∧ l.2.1 ≤ y ∧ y ≤ l.2.2

/-- The horizontal edges `((a, b), y)` between neighbouring points of the grid `Sx × Sy` in the box
of the gadget `α` whose midpoints lie in the union of the network `N`, but on no horizontal line of
a gadget. -/
@[expose] public noncomputable def restH (Sx Sy : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (α : ι) : Finset ((ℝ × ℝ) × ℝ) :=
  @Finset.filter _ (fun e => Consecutive Sx e.1.1 e.1.2 ∧
    (P.x₀ α ≤ e.1.1 ∧ e.1.2 ≤ P.x₁ α ∧ P.y₀ α ≤ e.2 ∧ e.2 ≤ P.y₁ α) ∧
    ((e.1.1 + e.1.2) / 2, e.2) ∈ netUnion N ∧ ¬ S.OnH ((e.1.1 + e.1.2) / 2) e.2)
    (Classical.decPred _) ((Sx ×ˢ Sx) ×ˢ Sy)

/-- The vertical edges `((c, d), x)` between neighbouring points of the grid `Sx × Sy` in the box of
the gadget `α` whose midpoints lie in the union of the network `N`, but on no vertical line of a
gadget. -/
@[expose] public noncomputable def restV (Sx Sy : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (α : ι) : Finset ((ℝ × ℝ) × ℝ) :=
  @Finset.filter _ (fun e => Consecutive Sy e.1.1 e.1.2 ∧
    (P.x₀ α ≤ e.2 ∧ e.2 ≤ P.x₁ α ∧ P.y₀ α ≤ e.1.1 ∧ e.1.2 ≤ P.y₁ α) ∧
    (e.2, (e.1.1 + e.1.2) / 2) ∈ netUnion N ∧ ¬ S.OnV e.2 ((e.1.1 + e.1.2) / 2))
    (Classical.decPred _) ((Sy ×ˢ Sy) ×ˢ Sx)

/-- What the network `N` has inside the box of the gadget `α` besides the lines for the given
switches: the segments between neighbouring points of the grid `Sx × Sy` in this box whose midpoint
lies in the union of `N`, but on no line of a gadget that runs in the same direction. -/
@[expose] public noncomputable def rest (Sx Sy : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) (α : ι) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((S.restH Sx Sy N α).toList.map fun e => ((e.1.1, e.2), (e.1.2, e.2))) ++
    (S.restV Sx Sy N α).toList.map fun e => ((e.2, e.1.1), (e.2, e.1.2))

variable {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}

/-- A triple `((a, b), y)` is in `restH` exactly when `y` is in `Sy`, `a < b` are consecutive
elements of `Sx`, the edge from `(a, y)` to `(b, y)` lies in the box of `α`, and its midpoint lies
in the union of `N` but on no horizontal line of a gadget. -/
public theorem mem_restH {α : ι} {e : (ℝ × ℝ) × ℝ} : e ∈ S.restH Sx Sy N α ↔ e.2 ∈ Sy ∧
    Consecutive Sx e.1.1 e.1.2 ∧
    (P.x₀ α ≤ e.1.1 ∧ e.1.2 ≤ P.x₁ α ∧ P.y₀ α ≤ e.2 ∧ e.2 ≤ P.y₁ α) ∧
    ((e.1.1 + e.1.2) / 2, e.2) ∈ netUnion N ∧ ¬ S.OnH ((e.1.1 + e.1.2) / 2) e.2 := by
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans ?_
  rw [Finset.mem_product, Finset.mem_product]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂⟩; exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨⟨⟨h₂.1.1, h₂.1.2.1⟩, h₁⟩, h₂⟩

/-- A triple `((c, d), x)` is in `restV` exactly when `x` is in `Sx`, `c < d` are consecutive
elements of `Sy`, the edge from `(x, c)` to `(x, d)` lies in the box of `α`, and its midpoint lies
in the union of `N` but on no vertical line of a gadget. -/
public theorem mem_restV {α : ι} {e : (ℝ × ℝ) × ℝ} : e ∈ S.restV Sx Sy N α ↔ e.2 ∈ Sx ∧
    Consecutive Sy e.1.1 e.1.2 ∧
    (P.x₀ α ≤ e.2 ∧ e.2 ≤ P.x₁ α ∧ P.y₀ α ≤ e.1.1 ∧ e.1.2 ≤ P.y₁ α) ∧
    (e.2, (e.1.1 + e.1.2) / 2) ∈ netUnion N ∧ ¬ S.OnV e.2 ((e.1.1 + e.1.2) / 2) := by
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans ?_
  rw [Finset.mem_product, Finset.mem_product]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂⟩; exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨⟨⟨h₂.1.1, h₂.1.2.1⟩, h₁⟩, h₂⟩

theorem netLength_rest (α : ι) : netLength (S.rest Sx Sy N α) =
    ∑ e ∈ S.restH Sx Sy N α, (e.1.2 - e.1.1) + ∑ e ∈ S.restV Sx Sy N α, (e.1.2 - e.1.1) := by
  rw [rest, netLength_append]
  unfold netLength
  rw [List.map_map, List.map_map, ← Finset.sum_map_toList, ← Finset.sum_map_toList]
  congr 2
  · refine List.map_congr_left fun e he => ?_
    have h := (S.mem_restH.mp (Finset.mem_toList.mp he)).2.1.2.2.1
    simp only [Function.comp_apply, l1Dist, sub_self, abs_zero, add_zero]
    rw [abs_sub_comm, abs_of_pos (by linarith)]
  · refine List.map_congr_left fun e he => ?_
    have h := (S.mem_restV.mp (Finset.mem_toList.mp he)).2.1.2.2.1
    simp only [Function.comp_apply, l1Dist, sub_self, abs_zero, zero_add]
    rw [abs_sub_comm, abs_of_pos (by linarith)]

/-- The segments of `Switch.rest` are axis-parallel. -/
public theorem rest_axis (α : ι) : ∀ t ∈ S.rest Sx Sy N α, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h; exact Or.inr rfl
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h; exact Or.inl rfl

-- The four horizontal lines of a gadget, indexed.
def hl (α : ι) : Fin 4 → ℝ × ℝ × ℝ
  | 0 => (P.y₀ α, P.L, S.kB α)
  | 1 => (P.y₁ α, S.kT α, P.R)
  | 2 => (P.v₁ α, P.L, P.u₁ α)
  | 3 => (P.v₂ α, P.u₂ α, P.R)

-- The four vertical lines of a gadget, indexed.
def vl (α : ι) : Fin 4 → ℝ × ℝ × ℝ
  | 0 => (P.x₀ α, P.B, S.hL α)
  | 1 => (P.x₁ α, S.hR α, P.T)
  | 2 => (P.u₁ α, P.v₁ α, P.T)
  | 3 => (P.u₂ α, P.B, P.v₂ α)

theorem hl_mem (α : ι) (i : Fin 4) : S.hl α i ∈ S.hLines α := by
  fin_cases i <;> simp [hl, hLines]

theorem vl_mem (α : ι) (i : Fin 4) : S.vl α i ∈ S.vLines α := by
  fin_cases i <;> simp [vl, vLines]

theorem hl_ord (α : ι) (i : Fin 4) : (S.hl α i).1 = P.y₀ α ∨ (S.hl α i).1 = P.y₁ α ∨
    (S.hl α i).1 = P.v₁ α ∨ (S.hl α i).1 = P.v₂ α := by
  fin_cases i <;> simp [hl]

theorem vl_abs (α : ι) (i : Fin 4) : (S.vl α i).1 = P.x₀ α ∨ (S.vl α i).1 = P.x₁ α ∨
    (S.vl α i).1 = P.u₁ α ∨ (S.vl α i).1 = P.u₂ α := by
  fin_cases i <;> simp [vl]

theorem hl_inj {α β : ι} {i j : Fin 4} (h : (S.hl α i).1 = (S.hl β j).1) : α = β ∧ i = j := by
  by_cases hne : α = β
  · subst hne
    refine ⟨rfl, ?_⟩
    obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_y α
    fin_cases i <;> fin_cases j <;> first | rfl | (simp only [hl] at h; linarith)
  · exact absurd h (ord_ne hne (S.hl_ord α i) (S.hl_ord β j))

theorem vl_inj {α β : ι} {i j : Fin 4} (h : (S.vl α i).1 = (S.vl β j).1) : α = β ∧ i = j := by
  by_cases hne : α = β
  · subst hne
    refine ⟨rfl, ?_⟩
    obtain ⟨-, a₁, a₂, a₃, -⟩ := P.bounds_x α
    fin_cases i <;> fin_cases j <;> first | rfl | (simp only [vl] at h; linarith)
  · exact absurd h (abs_ne hne (S.vl_abs α i) (S.vl_abs β j))

theorem len_eq (α : ι) : S.len α = ∑ i, ((S.hl α i).2.2 - (S.hl α i).2.1) +
    ∑ i, ((S.vl α i).2.2 - (S.vl α i).2.1) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [len, hl, vl, hLines, vLines, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

end Switch

-- Let `a < b` be consecutive elements of `S`. An interval with ends in `S` that does not contain
-- the midpoint of `a` and `b` is disjoint from the open interval `(a, b)`.
theorem disjoint_gap {S : Finset ℝ} {a b c d : ℝ} (h : Consecutive S a b) (hc : c ∈ S)
    (hd : d ∈ S) (hm : ¬ (c ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ d)) : Disjoint (Ioo c d) (Ioo a b) := by
  obtain ⟨-, -, hab, hgap⟩ := h
  rw [Set.disjoint_left]
  rintro x ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
  rcases hgap c hc with e | e
  · rcases hgap d hd with f | f
    · linarith
    · exact hm ⟨by linarith, by linarith⟩
  · linarith

/-- In a plan with finitely many gadgets and with `L < R` and `B < T`, if the network `N` joins the
terminals on their own grid (`GridJoin`) and contains the lines of all gadgets for given switches,
with their ends on the grid, then the lengths of the four sides of the box, of the lines of all
gadgets and of the networks `Switch.rest` of all gadgets add up to at most the length of `N`. -/
public theorem GridJoin.pack [Fintype ι] {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (J : GridJoin P Sx Sy N) (hLR : P.L < P.R) (hBT : P.B < P.T) (S : P.Switch)
    (hH : ∀ α, ∀ l ∈ S.hLines α, HLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sx ∧ l.2.2 ∈ Sx)
    (hV : ∀ α, ∀ l ∈ S.vLines α, VLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sy ∧ l.2.2 ∈ Sy) :
    2 * (P.R - P.L) + 2 * (P.T - P.B) + ∑ α, S.len α + ∑ α, netLength (S.rest Sx Sy N α) ≤
      netLength N := by
  classical
  have corner : ∀ {x y : ℝ}, (x = P.L ∨ x = P.R) → (y = P.B ∨ y = P.T) → P.Terminal x y :=
    fun h h' => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))
  have ordIn : ∀ α i, P.B < (S.hl α i).1 ∧ (S.hl α i).1 < P.T := by
    intro α i
    obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
    rcases S.hl_ord α i with h | h | h | h <;> rw [h] <;> constructor <;> linarith
  have absIn : ∀ α i, P.L < (S.vl α i).1 ∧ (S.vl α i).1 < P.R := by
    intro α i
    obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
    rcases S.vl_abs α i with h | h | h | h <;> rw [h] <;> constructor <;> linarith
  have key := sum_family_le_netLength
    (κ := Bool ⊕ (ι × Fin 4) ⊕ (Σ α, {e // e ∈ S.restH Sx Sy N α}))
    (κ' := Bool ⊕ (ι × Fin 4) ⊕ (Σ α, {e // e ∈ S.restV Sx Sy N α})) J.axis
    (Sum.elim (fun _ => P.L) (Sum.elim (fun p => (S.hl p.1 p.2).2.1) fun e => e.2.1.1.1))
    (Sum.elim (fun _ => P.R) (Sum.elim (fun p => (S.hl p.1 p.2).2.2) fun e => e.2.1.1.2))
    (Sum.elim (fun b => if b then P.T else P.B)
      (Sum.elim (fun p => (S.hl p.1 p.2).1) fun e => e.2.1.2))
    (Sum.elim (fun _ => P.B) (Sum.elim (fun p => (S.vl p.1 p.2).2.1) fun e => e.2.1.1.1))
    (Sum.elim (fun _ => P.T) (Sum.elim (fun p => (S.vl p.1 p.2).2.2) fun e => e.2.1.1.2))
    (Sum.elim (fun b => if b then P.R else P.L)
      (Sum.elim (fun p => (S.vl p.1 p.2).1) fun e => e.2.1.2))
    ?_ ?_ ?_ ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul] at key
    have e₁ : ∀ α, netLength (S.rest Sx Sy N α) =
        ∑ e : {e // e ∈ S.restH Sx Sy N α}, (e.1.1.2 - e.1.1.1) +
        ∑ e : {e // e ∈ S.restV Sx Sy N α}, (e.1.1.2 - e.1.1.1) := by
      intro α
      rw [S.netLength_rest α]
      congr 1
      · exact (Finset.sum_coe_sort (S.restH Sx Sy N α) fun e => e.1.2 - e.1.1).symm
      · exact (Finset.sum_coe_sort (S.restV Sx Sy N α) fun e => e.1.2 - e.1.1).symm
    rw [Finset.sum_congr rfl fun α _ => S.len_eq α, Finset.sum_congr rfl fun α _ => e₁ α,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    push_cast at key
    linarith
  · -- Horizontal pieces do not overlap.
    have lineRest : ∀ (p : ι × Fin 4) (e : Σ α, {e // e ∈ S.restH Sx Sy N α}),
        (S.hl p.1 p.2).1 = e.2.1.2 → Disjoint (Ioo (S.hl p.1 p.2).2.1 (S.hl p.1 p.2).2.2)
          (Ioo e.2.1.1.1 e.2.1.1.2) := by
      rintro ⟨γ, i⟩ ⟨α, e, he⟩ hy
      obtain ⟨-, h₁, -, -, h₂⟩ := S.mem_restH.mp he
      exact disjoint_gap h₁ (hH γ _ (S.hl_mem γ i)).2.1 (hH γ _ (S.hl_mem γ i)).2.2
        fun h => h₂ ⟨γ, _, S.hl_mem γ i, hy, h⟩
    have restIn : ∀ e : Σ α, {e // e ∈ S.restH Sx Sy N α}, P.B < e.2.1.2 ∧ e.2.1.2 < P.T := by
      rintro ⟨α, e, he⟩
      obtain ⟨-, -, ⟨-, -, h₁, h₂⟩, -⟩ := S.mem_restH.mp he
      obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
      exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
    rintro (b | p | e) (b' | p' | e') hne hy <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hy ⊢
    · exfalso
      cases b <;> cases b' <;> simp at hne hy <;> linarith
    · exfalso
      have := ordIn p'.1 p'.2
      cases b <;> simp at hy <;> linarith [this.1, this.2]
    · exfalso
      have := restIn e'
      cases b <;> simp at hy <;> linarith [this.1, this.2]
    · exfalso
      have := ordIn p.1 p.2
      cases b' <;> simp at hy <;> linarith [this.1, this.2]
    · obtain ⟨h₁, h₂⟩ := S.hl_inj hy
      exact absurd (congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h₁ h₂ : p = p')) hne
    · exact lineRest p e' hy
    · exfalso
      have := restIn e
      cases b' <;> simp at hy <;> linarith [this.1, this.2]
    · exact (lineRest p' e hy.symm).symm
    · obtain ⟨α, e, he⟩ := e
      obtain ⟨β, e', he'⟩ := e'
      dsimp only at hy ⊢
      obtain ⟨-, h₁, ⟨h₂, h₃, h₄, h₅⟩, -⟩ := S.mem_restH.mp he
      obtain ⟨-, k₁, ⟨k₂, k₃, k₄, k₅⟩, -⟩ := S.mem_restH.mp he'
      by_cases hαβ : α = β
      · subst hαβ
        rcases h₁.disjoint_or_eq k₁ with ⟨e₁, e₂⟩ | h
        · have : e = e' := Prod.ext (Prod.ext e₁ e₂) hy
          subst this
          exact absurd rfl hne
        · exact h
      · rcases box_apart (P := P) hαβ with h | h | h | h
        · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.2, hx'.1]
        · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.1, hx'.2]
        · linarith
        · linarith
  · -- Vertical pieces do not overlap.
    have lineRest : ∀ (p : ι × Fin 4) (e : Σ α, {e // e ∈ S.restV Sx Sy N α}),
        (S.vl p.1 p.2).1 = e.2.1.2 → Disjoint (Ioo (S.vl p.1 p.2).2.1 (S.vl p.1 p.2).2.2)
          (Ioo e.2.1.1.1 e.2.1.1.2) := by
      rintro ⟨γ, i⟩ ⟨α, e, he⟩ hy
      obtain ⟨-, h₁, -, -, h₂⟩ := S.mem_restV.mp he
      exact disjoint_gap h₁ (hV γ _ (S.vl_mem γ i)).2.1 (hV γ _ (S.vl_mem γ i)).2.2
        fun h => h₂ ⟨γ, _, S.vl_mem γ i, hy, h⟩
    have restIn : ∀ e : Σ α, {e // e ∈ S.restV Sx Sy N α}, P.L < e.2.1.2 ∧ e.2.1.2 < P.R := by
      rintro ⟨α, e, he⟩
      obtain ⟨-, -, ⟨h₁, h₂, -, -⟩, -⟩ := S.mem_restV.mp he
      obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
      exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
    rintro (b | p | e) (b' | p' | e') hne hy <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hy ⊢
    · exfalso
      cases b <;> cases b' <;> simp at hne hy <;> linarith
    · exfalso
      have := absIn p'.1 p'.2
      cases b <;> simp at hy <;> linarith [this.1, this.2]
    · exfalso
      have := restIn e'
      cases b <;> simp at hy <;> linarith [this.1, this.2]
    · exfalso
      have := absIn p.1 p.2
      cases b' <;> simp at hy <;> linarith [this.1, this.2]
    · obtain ⟨h₁, h₂⟩ := S.vl_inj hy
      exact absurd (congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h₁ h₂ : p = p')) hne
    · exact lineRest p e' hy
    · exfalso
      have := restIn e
      cases b' <;> simp at hy <;> linarith [this.1, this.2]
    · exact (lineRest p' e hy.symm).symm
    · obtain ⟨α, e, he⟩ := e
      obtain ⟨β, e', he'⟩ := e'
      dsimp only at hy ⊢
      obtain ⟨-, h₁, ⟨h₂, h₃, h₄, h₅⟩, -⟩ := S.mem_restV.mp he
      obtain ⟨-, k₁, ⟨k₂, k₃, k₄, k₅⟩, -⟩ := S.mem_restV.mp he'
      by_cases hαβ : α = β
      · subst hαβ
        rcases h₁.disjoint_or_eq k₁ with ⟨e₁, e₂⟩ | h
        · have : e = e' := Prod.ext (Prod.ext e₁ e₂) hy
          subst this
          exact absurd rfl hne
        · exact h
      · rcases box_apart (P := P) hαβ with h | h | h | h
        · linarith
        · linarith
        · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.2, hx'.1]
        · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.1, hx'.2]
  · -- Horizontal pieces lie in the network.
    rintro (b | p | ⟨α, e, he⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · cases b
      · exact J.hline (corner (Or.inl rfl) (Or.inl rfl)) (corner (Or.inr rfl) (Or.inl rfl)) hLR
      · exact J.hline (corner (Or.inl rfl) (Or.inr rfl)) (corner (Or.inr rfl) (Or.inr rfl)) hLR
    · exact (hH p.1 _ (S.hl_mem p.1 p.2)).1
    · obtain ⟨-, h₁, -, h₂, -⟩ := S.mem_restH.mp he
      exact hline_of_covered J.axis J.grid h₁ h₂
  · -- Vertical pieces lie in the network.
    rintro (b | p | ⟨α, e, he⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · cases b
      · exact J.vline (corner (Or.inl rfl) (Or.inl rfl)) (corner (Or.inl rfl) (Or.inr rfl)) hBT
      · exact J.vline (corner (Or.inr rfl) (Or.inl rfl)) (corner (Or.inr rfl) (Or.inr rfl)) hBT
    · exact (hV p.1 _ (S.vl_mem p.1 p.2)).1
    · obtain ⟨-, h₁, -, h₂, -⟩ := S.mem_restV.mp he
      exact vline_of_covered J.axis J.grid h₁ h₂

end Plan

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal
