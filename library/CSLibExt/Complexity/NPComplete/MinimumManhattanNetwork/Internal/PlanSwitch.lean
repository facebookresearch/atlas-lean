/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The lines of a plan and the switches of its strips

Two lines of a plan run along every strip, one on each border. A `Plan.Switch` fixes where the first
one ends and the second one starts. The total length of the lines of all gadgets of a finite plan
does not depend on this choice (`Plan.Switch.sum_len`). `Plan.Switch.net` gives conditions, on the
lines, on the segments across the strips and on a few routes inside each gadget, under which a set
satisfies `Plan.Net`.
-/

/-!
## The lines of a plan

Along a vertical strip from `α` to `β` run two lines: at abscissa `x₀ α`, from the lower side of the
box up to some height, and at abscissa `x₁ β`, from this height to the upper side. Along a
horizontal strip from `α` to `β` they are the line at height `y₀ α`, from the left side of the box
to some abscissa, and the line at height `y₁ β`, from this abscissa to the right side. A
`Plan.Switch` records these heights and abscissae, the switches of the strips. The segment across a
strip at its switch is not one of the lines.

The lines through the black and white points of a gadget are the four segments of `Switch.hLines`
and the four of `Switch.vLines`. In a plan with finitely many gadgets, their total length over all
gadgets does not depend on the switches (`Switch.sum_len`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan

open Finset

variable {ι : Type}

/-- Switches for the strips of a plan: numbers that say where the lines through the black points of
the gadgets end or start, such that of the two lines along a strip the second one starts where the
first one ends (`kB_eq`, `hL_eq`), between the lower left corner of the first gadget of the strip
and the upper right corner of its second one (`kB_mem`, `hL_mem`), and a line along a side without a
strip runs across the whole box. -/
public structure Switch (P : Plan ι) where
  /-- The abscissa where the line at height `y₀ α` ends. -/
  kB : ι → ℝ
  /-- The abscissa where the line at height `y₁ α` starts. -/
  kT : ι → ℝ
  /-- The height where the line at abscissa `x₀ α` ends. -/
  hL : ι → ℝ
  /-- The height where the line at abscissa `x₁ α` starts. -/
  hR : ι → ℝ
  kB_eq : ∀ {α β}, P.Hs α β → kB α = kT β
  hL_eq : ∀ {α β}, P.V α β → hL α = hR β
  kB_none : ∀ {α}, (∀ β, ¬ P.Hs α β) → kB α = P.R
  kT_none : ∀ {α}, (∀ β, ¬ P.Hs β α) → kT α = P.L
  hL_none : ∀ {α}, (∀ β, ¬ P.V α β) → hL α = P.T
  hR_none : ∀ {α}, (∀ β, ¬ P.V β α) → hR α = P.B
  kB_mem : ∀ {α β}, P.Hs α β → P.x₀ α ≤ kB α ∧ kB α ≤ P.x₁ β
  hL_mem : ∀ {α β}, P.V α β → P.y₀ α ≤ hL α ∧ hL α ≤ P.y₁ β

open Classical in
/-- The number `a` if the proposition `p` holds, and `b` otherwise: `ite` with the classical
decision of `p`, so that all terms use the same instance. -/
@[expose] public noncomputable def pick (p : Prop) (a b : ℝ) : ℝ := if p then a else b

theorem sum_pick [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    ∑ α, pick (p α) (f α) 0 = ∑ α ∈ univ.filter p, f α := by
  rw [sum_filter]
  refine sum_congr rfl fun α _ => ?_
  by_cases h : p α <;> simp only [pick, h, ↓reduceIte]

/-- If a relation `r` on a finite type relates every element on either side to at most one element
on the other side, and `f α = g β` whenever `r α β`, then the sum of `f α` over all `α` with `r α β`
for some `β` is the sum of `g β` over all `β` with `r α β` for some `α`. -/
public theorem sum_reindex [Fintype ι] {r : ι → ι → Prop}
    (hinj : ∀ {α α' β}, r α β → r α' β → α = α')
    (hfun : ∀ {α β β'}, r α β → r α β' → β = β') {f g : ι → ℝ}
    (h : ∀ {α β}, r α β → f α = g β) :
    ∑ α, pick (∃ β, r α β) (f α) 0 = ∑ β, pick (∃ α, r α β) (g β) 0 := by
  classical
  rw [sum_pick, sum_pick]
  refine sum_bij (fun α hα => ((mem_filter.mp hα).2).choose) ?_ ?_ ?_ ?_
  · intro α hα
    exact mem_filter.mpr ⟨mem_univ _, α, ((mem_filter.mp hα).2).choose_spec⟩
  · intro α hα α' hα' he
    have h₁ := ((mem_filter.mp hα).2).choose_spec
    have h₂ := ((mem_filter.mp hα').2).choose_spec
    rw [he] at h₁
    exact hinj h₁ h₂
  · intro β hβ
    obtain ⟨α, hα⟩ := (mem_filter.mp hβ).2
    have hm : α ∈ univ.filter fun α => ∃ β, r α β := mem_filter.mpr ⟨mem_univ _, β, hα⟩
    exact ⟨α, hm, hfun ((mem_filter.mp hm).2).choose_spec hα⟩
  · intro α hα
    exact h ((mem_filter.mp hα).2).choose_spec

namespace Switch

variable {P : Plan ι} (S : P.Switch)

theorem kB_bounds (α : ι) : P.x₀ α ≤ S.kB α ∧ S.kB α ≤ P.R := by
  by_cases h : ∃ β, P.Hs α β
  · obtain ⟨β, h⟩ := h
    exact ⟨(S.kB_mem h).1, (S.kB_mem h).2.trans (P.bounds_x β).2.2.2.2.le⟩
  · obtain ⟨-, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
    rw [S.kB_none (not_exists.mp h)]
    exact ⟨by linarith, le_rfl⟩

theorem kT_bounds (α : ι) : P.L ≤ S.kT α ∧ S.kT α ≤ P.x₁ α := by
  by_cases h : ∃ β, P.Hs β α
  · obtain ⟨β, h⟩ := h
    rw [← S.kB_eq h]
    exact ⟨(P.bounds_x β).1.le.trans (S.kB_mem h).1, (S.kB_mem h).2⟩
  · obtain ⟨a₀, a₁, a₂, a₃, -⟩ := P.bounds_x α
    rw [S.kT_none (not_exists.mp h)]
    exact ⟨le_rfl, by linarith⟩

theorem hL_bounds (α : ι) : P.y₀ α ≤ S.hL α ∧ S.hL α ≤ P.T := by
  by_cases h : ∃ β, P.V α β
  · obtain ⟨β, h⟩ := h
    exact ⟨(S.hL_mem h).1, (S.hL_mem h).2.trans (P.bounds_y β).2.2.2.2.le⟩
  · obtain ⟨-, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
    rw [S.hL_none (not_exists.mp h)]
    exact ⟨by linarith, le_rfl⟩

theorem hR_bounds (α : ι) : P.B ≤ S.hR α ∧ S.hR α ≤ P.y₁ α := by
  by_cases h : ∃ β, P.V β α
  · obtain ⟨β, h⟩ := h
    rw [← S.hL_eq h]
    exact ⟨(P.bounds_y β).1.le.trans (S.hL_mem h).1, (S.hL_mem h).2⟩
  · obtain ⟨a₀, a₁, a₂, a₃, -⟩ := P.bounds_y α
    rw [S.hR_none (not_exists.mp h)]
    exact ⟨le_rfl, by linarith⟩

/-- The four horizontal lines of the gadget `α` for given switches, as triples of the ordinate, the
left end and the right end: at `y₀ α` from the left side of the box to `kB α`, at `y₁ α` from `kT α`
to the right side, at `v₁ α` from the left side to the first white point, and at `v₂ α` from the
second white point to the right side. -/
@[expose] public def hLines (α : ι) : List (ℝ × ℝ × ℝ) :=
  [(P.y₀ α, P.L, S.kB α), (P.y₁ α, S.kT α, P.R), (P.v₁ α, P.L, P.u₁ α), (P.v₂ α, P.u₂ α, P.R)]

/-- The four vertical lines of the gadget `α` for given switches, as triples of the abscissa, the
lower end and the upper end: at `x₀ α` from the lower side of the box to `hL α`, at `x₁ α` from
`hR α` to the upper side, at `u₁ α` from the first white point to the upper side, and at `u₂ α` from
the lower side to the second white point. -/
@[expose] public def vLines (α : ι) : List (ℝ × ℝ × ℝ) :=
  [(P.x₀ α, P.B, S.hL α), (P.x₁ α, S.hR α, P.T), (P.u₁ α, P.v₁ α, P.T), (P.u₂ α, P.B, P.v₂ α)]

/-- The line at height `y₀ α` from the left side of the box to `kB α` is a horizontal line of
`α`. -/
public theorem mem_y₀ (α : ι) : (P.y₀ α, P.L, S.kB α) ∈ S.hLines α := by simp [hLines]

/-- The line at height `y₁ α` from `kT α` to the right side of the box is a horizontal line of
`α`. -/
public theorem mem_y₁ (α : ι) : (P.y₁ α, S.kT α, P.R) ∈ S.hLines α := by simp [hLines]

/-- The line at abscissa `x₀ α` from the lower side of the box to `hL α` is a vertical line of
`α`. -/
public theorem mem_x₀ (α : ι) : (P.x₀ α, P.B, S.hL α) ∈ S.vLines α := by simp [vLines]

/-- The line at abscissa `x₁ α` from `hR α` to the upper side of the box is a vertical line of
`α`. -/
public theorem mem_x₁ (α : ι) : (P.x₁ α, S.hR α, P.T) ∈ S.vLines α := by simp [vLines]

/-- The left end of a horizontal line of a gadget is at most its right end. -/
public theorem hLines_le {α : ι} : ∀ l ∈ S.hLines α, l.2.1 ≤ l.2.2 := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  have h₁ := S.kB_bounds α
  have h₂ := S.kT_bounds α
  intro l hl
  simp only [hLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The lower end of a vertical line of a gadget is at most its upper end. -/
public theorem vLines_le {α : ι} : ∀ l ∈ S.vLines α, l.2.1 ≤ l.2.2 := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
  have h₁ := S.hL_bounds α
  have h₂ := S.hR_bounds α
  intro l hl
  simp only [vLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The total length of the four horizontal and the four vertical lines of the gadget `α` for given
switches. -/
@[expose] public noncomputable def len (α : ι) : ℝ :=
  ((S.hLines α).map fun l => l.2.2 - l.2.1).sum + ((S.vLines α).map fun l => l.2.2 - l.2.1).sum

/-- The total length of the lines of the gadget `α` without the terms for the switches of its
strips, which cancel when the lengths of all gadgets are added (`Switch.sum_len`). -/
@[expose] public noncomputable def
    _root_.MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan.baseLen
    (P : Plan ι) (α : ι) : ℝ :=
  pick (∃ β, P.Hs α β) 0 P.R + (P.R - P.L) + (P.u₁ α - P.L) + (P.R - P.u₂ α) +
    pick (∃ β, P.V α β) 0 P.T + (P.T - P.B) + (P.T - P.v₁ α) + (P.v₂ α - P.B) -
    pick (∃ β, P.Hs β α) 0 P.L - pick (∃ β, P.V β α) 0 P.B

theorem split_pick {p : Prop} {a b : ℝ} (h : ¬ p → a = b) : a = pick p a 0 + pick p 0 b := by
  unfold pick
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, add_zero]
  · rw [ite_eq_right hp, ite_eq_right hp, zero_add, h hp]

/-- In a plan with finitely many gadgets, the total length of the lines of all gadgets is the sum of
`baseLen` over all gadgets, whatever the switches are. -/
public theorem sum_len [Fintype ι] : ∑ α, S.len α = ∑ α, P.baseLen α := by
  have h₁ : ∑ α, pick (∃ β, P.Hs α β) (S.kB α) 0 = ∑ β, pick (∃ α, P.Hs α β) (S.kT β) 0 :=
    sum_reindex (r := P.Hs) P.Hs_inj P.Hs_fun S.kB_eq
  have h₂ : ∑ α, pick (∃ β, P.V α β) (S.hL α) 0 = ∑ β, pick (∃ α, P.V α β) (S.hR β) 0 :=
    sum_reindex (r := P.V) P.V_inj P.V_fun S.hL_eq
  have key : ∀ α, S.len α = P.baseLen α + pick (∃ β, P.Hs α β) (S.kB α) 0 -
      pick (∃ β, P.Hs β α) (S.kT α) 0 + pick (∃ β, P.V α β) (S.hL α) 0 -
      pick (∃ β, P.V β α) (S.hR α) 0 := by
    intro α
    have e₁ := split_pick (p := ∃ β, P.Hs α β) fun h => S.kB_none (not_exists.mp h)
    have e₂ := split_pick (p := ∃ β, P.Hs β α) fun h => S.kT_none (not_exists.mp h)
    have e₃ := split_pick (p := ∃ β, P.V α β) fun h => S.hL_none (not_exists.mp h)
    have e₄ := split_pick (p := ∃ β, P.V β α) fun h => S.hR_none (not_exists.mp h)
    unfold len baseLen
    simp only [hLines, vLines, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  rw [sum_congr rfl fun α _ => key α]
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, h₁, h₂]
  ring

end Switch

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan

/-!
## From switches to a network of a plan

`Switch.ofLower` builds the switches of a plan from the switch of each strip, given at the gadget
where the strip starts. `Switch.net` gives conditions under which a set satisfies `Plan.Net`. The
grey points of every gadget are two points `g₁` and `g₂`, which may coincide, and `g₂` is neither to
the left of nor above `g₁`. The set contains the sides of the box, the lines for some switches and
the segment across every strip at its switch. Every vertical strip has its switch at one of its two
ends, and every horizontal strip from `α` to `β` has it at `x₀ α` or not to the left of `u₂ β`. The
set has shortest routes from the two grey points of every gadget to both black points and to each
other, and from each white point to the grey point next to it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan

open Set

variable {ι : Type}

open Classical in
/-- The switches of a plan that are the given numbers `k α` and `h α` for the horizontal and for the
vertical strip that starts at `α`, if there is one, where these numbers have to lie between the
lower left corner of `α` and the upper right corner of the other gadget of the strip. -/
@[expose] public noncomputable def Switch.ofLower (P : Plan ι) (k h : ι → ℝ)
    (hk : ∀ {α β}, P.Hs α β → P.x₀ α ≤ k α ∧ k α ≤ P.x₁ β)
    (hh : ∀ {α β}, P.V α β → P.y₀ α ≤ h α ∧ h α ≤ P.y₁ β) : P.Switch where
  kB α := if ∃ β, P.Hs α β then k α else P.R
  kT β := if e : ∃ α, P.Hs α β then k e.choose else P.L
  hL α := if ∃ β, P.V α β then h α else P.T
  hR β := if e : ∃ α, P.V α β then h e.choose else P.B
  kB_eq := by
    intro α β r
    have e : ∃ α, P.Hs α β := ⟨α, r⟩
    have e' : ∃ β, P.Hs α β := ⟨β, r⟩
    simp only [e, e', ↓reduceIte, ↓reduceDIte]
    rw [P.Hs_inj r e.choose_spec]
  hL_eq := by
    intro α β r
    have e : ∃ α, P.V α β := ⟨α, r⟩
    have e' : ∃ β, P.V α β := ⟨β, r⟩
    simp only [e, e', ↓reduceIte, ↓reduceDIte]
    rw [P.V_inj r e.choose_spec]
  kB_none := by intro α r; simp [r]
  kT_none := by intro α r; simp [r]
  hL_none := by intro α r; simp [r]
  hR_none := by intro α r; simp [r]
  kB_mem := by
    intro α β r
    have e' : ∃ β, P.Hs α β := ⟨β, r⟩
    simp only [e', ↓reduceIte]
    exact hk r
  hL_mem := by
    intro α β r
    have e' : ∃ β, P.V α β := ⟨β, r⟩
    simp only [e', ↓reduceIte]
    exact hh r

/-- If a horizontal strip starts at `α`, the switch `kB α` of `Switch.ofLower` is the given number
`k α`. -/
public theorem Switch.ofLower_kB {P : Plan ι} {k h : ι → ℝ}
    (hk : ∀ {α β}, P.Hs α β → P.x₀ α ≤ k α ∧ k α ≤ P.x₁ β)
    (hh : ∀ {α β}, P.V α β → P.y₀ α ≤ h α ∧ h α ≤ P.y₁ β) {α β : ι} (r : P.Hs α β) :
    (Switch.ofLower P k h hk hh).kB α = k α := by
  have e' : ∃ β, P.Hs α β := ⟨β, r⟩
  simp [Switch.ofLower, e']

/-- If a vertical strip starts at `α`, the switch `hL α` of `Switch.ofLower` is the given number
`h α`. -/
public theorem Switch.ofLower_hL {P : Plan ι} {k h : ι → ℝ}
    (hk : ∀ {α β}, P.Hs α β → P.x₀ α ≤ k α ∧ k α ≤ P.x₁ β)
    (hh : ∀ {α β}, P.V α β → P.y₀ α ≤ h α ∧ h α ≤ P.y₁ β) {α β : ι} (r : P.V α β) :
    (Switch.ofLower P k h hk hh).hL α = h α := by
  have e' : ∃ β, P.V α β := ⟨β, r⟩
  simp [Switch.ofLower, e']

-- The points of one gadget. Let the gadget `α` have the grey points `(a₁, c₁)` and `(a₂, c₂)`, the
-- second one neither to the left of nor above the first one. Let `U` contain the lines from its
-- white points to the sides of the box around the plan and have shortest routes from each grey
-- point to both black points, between the two grey points, from each white point to the grey point
-- next to it, and from some point of each of these four lines inside the box of `α` to a black
-- point (`t₁` to `t₄`). Then `U` has shortest routes between any two points of `α`.
theorem internal_of {P : Plan ι} {U : Set (ℝ × ℝ)} {α : ι} {a₁ c₁ a₂ c₂ : ℝ}
    (hg : P.grey α = {(a₁, c₁), (a₂, c₂)}) (h₁ : a₁ ≤ a₂) (h₂ : c₂ ≤ c₁)
    (r₁ : ShortestRoute U (a₁, c₁) (P.x₀ α, P.y₀ α))
    (r₂ : ShortestRoute U (a₁, c₁) (P.x₁ α, P.y₁ α))
    (r₃ : ShortestRoute U (a₂, c₂) (P.x₀ α, P.y₀ α))
    (r₄ : ShortestRoute U (a₂, c₂) (P.x₁ α, P.y₁ α))
    (r₅ : ShortestRoute U (a₁, c₁) (a₂, c₂))
    (s₁ : ShortestRoute U (P.u₁ α, P.v₁ α) (a₁, c₁))
    (s₂ : ShortestRoute U (P.u₂ α, P.v₂ α) (a₂, c₂))
    (wl : HLine U (P.v₁ α) P.L (P.u₁ α)) (wu : VLine U (P.u₁ α) (P.v₁ α) P.T)
    (wr : HLine U (P.v₂ α) (P.u₂ α) P.R) (wd : VLine U (P.u₂ α) P.B (P.v₂ α))
    (t₁ : ∃ c, P.x₀ α ≤ c ∧ c ≤ P.u₁ α ∧ ShortestRoute U (c, P.v₁ α) (P.x₀ α, P.y₀ α))
    (t₂ : ∃ c, P.y₀ α ≤ c ∧ c ≤ P.v₂ α ∧ ShortestRoute U (P.u₂ α, c) (P.x₀ α, P.y₀ α))
    (t₃ : ∃ c, P.v₁ α ≤ c ∧ c ≤ P.y₁ α ∧ ShortestRoute U (P.u₁ α, c) (P.x₁ α, P.y₁ α))
    (t₄ : ∃ c, P.u₂ α ≤ c ∧ c ≤ P.x₁ α ∧ ShortestRoute U (c, P.v₂ α) (P.x₁ α, P.y₁ α))
    {a b c d : ℝ} (hp : P.Gad α a b) (hq : P.Gad α c d) : ShortestRoute U (a, b) (c, d) := by
  obtain ⟨x₀, x₁, x₂, x₃, x₄⟩ := P.bounds_x α
  obtain ⟨y₀, y₁, y₂, y₃, y₄⟩ := P.bounds_y α
  obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey α (a₁, c₁) (by rw [hg]; simp)
  obtain ⟨k₁, k₂, k₃, k₄⟩ := P.bounds_grey α (a₂, c₂) (by rw [hg]; simp)
  dsimp only at g₁ g₂ g₃ g₄ k₁ k₂ k₃ k₄
  have up : ∀ {p q r : ℝ}, p ≤ q → q ≤ r → q ∈ uIcc p r := fun h h' =>
    mem_uIcc.mpr (Or.inl ⟨h, h'⟩)
  have dn : ∀ {p q r : ℝ}, r ≤ q → q ≤ p → q ∈ uIcc p r := fun h h' =>
    mem_uIcc.mpr (Or.inr ⟨h, h'⟩)
  -- The remaining routes.
  have b₁b₂ : ShortestRoute U (P.x₀ α, P.y₀ α) (P.x₁ α, P.y₁ α) :=
    r₁.symm.trans r₂ ⟨up (by linarith) (by linarith), up (by linarith) (by linarith)⟩
  have w₁g₂ : ShortestRoute U (P.u₁ α, P.v₁ α) (a₂, c₂) :=
    s₁.trans r₅ ⟨up (by linarith) (by linarith), dn (by linarith) (by linarith)⟩
  have g₁w₂ : ShortestRoute U (a₁, c₁) (P.u₂ α, P.v₂ α) :=
    r₅.trans s₂.symm ⟨up (by linarith) (by linarith), dn (by linarith) (by linarith)⟩
  have w₁w₂ : ShortestRoute U (P.u₁ α, P.v₁ α) (P.u₂ α, P.v₂ α) :=
    s₁.trans g₁w₂ ⟨up (by linarith) (by linarith), dn (by linarith) (by linarith)⟩
  have w₁b₁ : ShortestRoute U (P.u₁ α, P.v₁ α) (P.x₀ α, P.y₀ α) := by
    obtain ⟨c, e₁, e₂, e₃⟩ := t₁
    exact (wl.route ⟨by linarith, le_rfl⟩ ⟨by linarith, e₂⟩).trans e₃
      ⟨dn e₁ e₂, dn (by linarith) (by linarith)⟩
  have w₂b₁ : ShortestRoute U (P.u₂ α, P.v₂ α) (P.x₀ α, P.y₀ α) := by
    obtain ⟨c, e₁, e₂, e₃⟩ := t₂
    exact (wd.route ⟨by linarith, le_rfl⟩ ⟨by linarith, e₂⟩).trans e₃
      ⟨dn (by linarith) (by linarith), dn e₁ e₂⟩
  have w₁b₂ : ShortestRoute U (P.u₁ α, P.v₁ α) (P.x₁ α, P.y₁ α) := by
    obtain ⟨c, e₁, e₂, e₃⟩ := t₃
    exact (wu.route ⟨le_rfl, by linarith⟩ ⟨e₁, by linarith⟩).trans e₃
      ⟨up (by linarith) (by linarith), up e₁ e₂⟩
  have w₂b₂ : ShortestRoute U (P.u₂ α, P.v₂ α) (P.x₁ α, P.y₁ α) := by
    obtain ⟨c, e₁, e₂, e₃⟩ := t₄
    exact (wr.route ⟨le_rfl, by linarith⟩ ⟨e₁, by linarith⟩).trans e₃
      ⟨up e₁ e₂, up (by linarith) (by linarith)⟩
  have grey : ∀ g ∈ P.grey α, g = (a₁, c₁) ∨ g = (a₂, c₂) := by
    intro g h; rw [hg] at h; simpa using h
  have cls : ∀ {a b : ℝ}, P.Gad α a b → (a, b) = (P.x₀ α, P.y₀ α) ∨ (a, b) = (P.x₁ α, P.y₁ α) ∨
      (a, b) = (P.u₁ α, P.v₁ α) ∨ (a, b) = (P.u₂ α, P.v₂ α) ∨ (a, b) = (a₁, c₁) ∨
      (a, b) = (a₂, c₂) := by
    intro a b h
    cases h with
    | b₁ => simp
    | b₂ => simp
    | w₁ => simp
    | w₂ => simp
    | grey g hg => rcases grey g hg with h | h <;> simp [h]
  rcases cls hp with h | h | h | h | h | h <;> rcases cls hq with h' | h' | h' | h' | h' | h' <;>
    rw [h, h'] <;>
    first
    | exact ShortestRoute.refl U _
    | assumption
    | (apply ShortestRoute.symm; assumption)

/-- Let `U` contain the four sides of the box and the lines of all gadgets for given switches.
Suppose that every vertical strip has its switch at one of its two ends, that every horizontal strip
from `α` to `β` has its switch at `x₀ α`, or at `u₂ β` or to the right of it, and that `U` contains
the segment across every strip at its switch. Let every gadget have the two grey points `g₁` and
`g₂`, where `g₂` is neither to the left of nor above `g₁`, and suppose that `U` has shortest routes
from each of them to both black points, from `g₁` to `g₂`, from the first white point to `g₁` and
from the second one to `g₂`. Then `U` contains the lines of the plan and joins what lies close
together (`Plan.Net`). -/
public theorem Switch.net {P : Plan ι} (S : P.Switch) {U : Set (ℝ × ℝ)}
    (fB : HLine U P.B P.L P.R) (fT : HLine U P.T P.L P.R) (fL : VLine U P.L P.B P.T)
    (fR : VLine U P.R P.B P.T) (hH : ∀ α, ∀ l ∈ S.hLines α, HLine U l.1 l.2.1 l.2.2)
    (hV : ∀ α, ∀ l ∈ S.vLines α, VLine U l.1 l.2.1 l.2.2)
    (endV : ∀ {α β}, P.V α β → S.hL α = P.y₀ α ∨ S.hL α = P.y₁ β)
    (endH : ∀ {α β}, P.Hs α β → S.kB α = P.x₀ α ∨ P.u₂ β ≤ S.kB α)
    (crossV : ∀ {α β}, P.V α β → HLine U (S.hL α) (P.x₀ α) (P.x₁ β))
    (crossH : ∀ {α β}, P.Hs α β → VLine U (S.kB α) (P.y₀ α) (P.y₁ β))
    (g₁ g₂ : ι → ℝ × ℝ) (hg : ∀ α, P.grey α = {g₁ α, g₂ α})
    (hle : ∀ α, (g₁ α).1 ≤ (g₂ α).1 ∧ (g₂ α).2 ≤ (g₁ α).2)
    (r₁ : ∀ α, ShortestRoute U (g₁ α) (P.x₀ α, P.y₀ α))
    (r₂ : ∀ α, ShortestRoute U (g₁ α) (P.x₁ α, P.y₁ α))
    (r₃ : ∀ α, ShortestRoute U (g₂ α) (P.x₀ α, P.y₀ α))
    (r₄ : ∀ α, ShortestRoute U (g₂ α) (P.x₁ α, P.y₁ α))
    (r₅ : ∀ α, ShortestRoute U (g₁ α) (g₂ α))
    (s₁ : ∀ α, ShortestRoute U (P.u₁ α, P.v₁ α) (g₁ α))
    (s₂ : ∀ α, ShortestRoute U (P.u₂ α, P.v₂ α) (g₂ α)) : P.Net U := by
  have l₁ : ∀ α, HLine U (P.y₀ α) P.L (S.kB α) := fun α => hH α (P.y₀ α, _, _) (by simp [hLines])
  have l₂ : ∀ α, HLine U (P.y₁ α) (S.kT α) P.R := fun α => hH α (P.y₁ α, _, _) (by simp [hLines])
  have l₃ : ∀ α, HLine U (P.v₁ α) P.L (P.u₁ α) := fun α => hH α (P.v₁ α, _, _) (by simp [hLines])
  have l₄ : ∀ α, HLine U (P.v₂ α) (P.u₂ α) P.R := fun α => hH α (P.v₂ α, _, _) (by simp [hLines])
  have l₅ : ∀ α, VLine U (P.x₀ α) P.B (S.hL α) := fun α => hV α (P.x₀ α, _, _) (by simp [vLines])
  have l₆ : ∀ α, VLine U (P.x₁ α) (S.hR α) P.T := fun α => hV α (P.x₁ α, _, _) (by simp [vLines])
  have l₇ : ∀ α, VLine U (P.u₁ α) (P.v₁ α) P.T := fun α => hV α (P.u₁ α, _, _) (by simp [vLines])
  have l₈ : ∀ α, VLine U (P.u₂ α) P.B (P.v₂ α) := fun α => hV α (P.u₂ α, _, _) (by simp [vLines])
  have up : ∀ {p q r : ℝ}, p ≤ q → q ≤ r → q ∈ uIcc p r := fun h h' =>
    mem_uIcc.mpr (Or.inl ⟨h, h'⟩)
  refine
    { frameB := fB, frameT := fT, frameL := fL, frameR := fR
      b₁l := fun α x h h' => l₁ α x h (h'.trans (S.kB_bounds α).1)
      b₁d := fun α y h h' => l₅ α y h (h'.trans (S.hL_bounds α).1)
      b₂r := fun α x h h' => l₂ α x ((S.kT_bounds α).2.trans h) h'
      b₂u := fun α y h h' => l₆ α y ((S.hR_bounds α).2.trans h) h'
      w₁l := l₃, w₁u := l₇, w₂r := l₄, w₂d := l₈
      fullB := fun α h => by have := l₁ α; rwa [S.kB_none h] at this
      fullT := fun α h => by have := l₂ α; rwa [S.kT_none h] at this
      fullL := fun α h => by have := l₅ α; rwa [S.hL_none h] at this
      fullR := fun α h => by have := l₆ α; rwa [S.hR_none h] at this
      internal := fun {α a b c d} hp hq => ?_
      stripV := fun {α β} h => ?_
      stripH := fun {α β} h => ?_ }
  · -- The points of one gadget.
    obtain ⟨x₀, x₁, x₂, x₃, x₄⟩ := P.bounds_x α
    obtain ⟨y₀, y₁, y₂, y₃, y₄⟩ := P.bounds_y α
    refine internal_of (hg α) (hle α).1 (hle α).2 (r₁ α) (r₂ α) (r₃ α) (r₄ α) (r₅ α) (s₁ α) (s₂ α)
      (l₃ α) (l₇ α) (l₄ α) (l₈ α) ?_ ?_ ?_ ?_ hp hq
    · by_cases h : ∃ β, P.V α β
      · obtain ⟨β, h⟩ := h
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec h
        obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := P.bounds_y β
        rcases endV h with e | e
        · have hc := crossV h
          have hv := l₆ β
          rw [← S.hL_eq h, e] at hv
          rw [e] at hc
          exact ⟨P.x₁ β, k₁.le, k₂.le, hv.route_h hc ⟨by linarith, by linarith⟩
            ⟨le_rfl, by linarith⟩ ⟨k₁.le, le_rfl⟩ ⟨le_rfl, k₁.le⟩⟩
        · have hv := l₅ α
          rw [e] at hv
          exact ⟨P.x₀ α, le_rfl, by linarith, hv.route ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩⟩
      · have hv := l₅ α
        rw [S.hL_none (not_exists.mp h)] at hv
        exact ⟨P.x₀ α, le_rfl, by linarith, hv.route ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩⟩
    · by_cases h : ∃ β, P.Hs α β
      · obtain ⟨β, h⟩ := h
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec h
        obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := P.bounds_x β
        rcases endH h with e | e
        · have hc := crossH h
          have hv := l₂ β
          rw [← S.kB_eq h, e] at hv
          rw [e] at hc
          exact ⟨P.y₁ β, k₁.le, k₂.le, hv.route_v hc ⟨by linarith, by linarith⟩
            ⟨le_rfl, by linarith⟩ ⟨k₁.le, le_rfl⟩ ⟨le_rfl, k₁.le⟩⟩
        · exact ⟨P.y₀ α, le_rfl, by linarith, (l₁ α).route ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩⟩
      · have hv := l₁ α
        rw [S.kB_none (not_exists.mp h)] at hv
        exact ⟨P.y₀ α, le_rfl, by linarith, hv.route ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩⟩
    · by_cases h : ∃ β, P.Hs β α
      · obtain ⟨β, h⟩ := h
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec h
        obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := P.bounds_x β
        have hT := l₂ α
        rw [← S.kB_eq h] at hT
        have hk := (S.kB_mem h).2
        rcases endH h with e | e
        · exact ⟨P.y₁ α, by linarith, le_rfl, hT.route ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩⟩
        · refine ⟨P.y₀ β, k₃.le, k₁.le, ?_⟩
          have q₁ : ShortestRoute U (P.u₁ α, P.y₀ β) (S.kB β, P.y₁ α) :=
            (l₁ β).route_v (crossH h) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
              ⟨le_rfl, k₁.le⟩ ⟨k₁.le, le_rfl⟩
          exact q₁.trans (hT.route ⟨le_rfl, by linarith⟩ ⟨hk, by linarith⟩)
            ⟨up (by linarith) hk, right_mem_uIcc⟩
      · have hv := l₂ α
        rw [S.kT_none (not_exists.mp h)] at hv
        exact ⟨P.y₁ α, by linarith, le_rfl, hv.route ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩⟩
    · by_cases h : ∃ β, P.V β α
      · obtain ⟨β, h⟩ := h
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec h
        obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := P.bounds_y β
        have hR := l₆ α
        rw [← S.hL_eq h] at hR
        rcases endV h with e | e
        · exact ⟨P.x₁ α, by linarith, le_rfl, hR.route ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩⟩
        · have hc := crossV h
          have hv := l₅ β
          rw [e] at hc hv
          exact ⟨P.x₀ β, k₃.le, k₁.le, hv.route_h hc ⟨by linarith, by linarith⟩
            ⟨by linarith, le_rfl⟩ ⟨le_rfl, k₁.le⟩ ⟨k₁.le, le_rfl⟩⟩
      · have hv := l₆ α
        rw [S.hR_none (not_exists.mp h)] at hv
        exact ⟨P.x₁ α, by linarith, le_rfl, hv.route ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩⟩
  · -- A vertical strip.
    obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec h
    obtain ⟨m₁, m₂⟩ := S.hL_mem h
    have b₀ := (P.bounds_y α).1
    have b₁ := (P.bounds_y β).2.2.2.2
    have hR := l₆ β
    rw [← S.hL_eq h] at hR
    have q₁ : ShortestRoute U (P.x₀ α, P.y₀ α) (P.x₁ β, S.hL α) :=
      (l₅ α).route_h (crossV h) ⟨by linarith, m₁⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, k₁.le⟩
        ⟨k₁.le, le_rfl⟩
    exact q₁.trans (hR.route ⟨le_rfl, by linarith⟩ ⟨m₂, by linarith⟩) ⟨right_mem_uIcc, up m₁ m₂⟩
  · -- A horizontal strip.
    obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec h
    obtain ⟨m₁, m₂⟩ := S.kB_mem h
    have b₀ := (P.bounds_x α).1
    have b₁ := (P.bounds_x β).2.2.2.2
    have hT := l₂ β
    rw [← S.kB_eq h] at hT
    have q₁ : ShortestRoute U (P.x₀ α, P.y₀ α) (S.kB α, P.y₁ β) :=
      (l₁ α).route_v (crossH h) ⟨by linarith, m₁⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, k₁.le⟩
        ⟨k₁.le, le_rfl⟩
    exact q₁.trans (hT.route ⟨le_rfl, by linarith⟩ ⟨m₂, by linarith⟩) ⟨up m₁ m₂, right_mem_uIcc⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan
