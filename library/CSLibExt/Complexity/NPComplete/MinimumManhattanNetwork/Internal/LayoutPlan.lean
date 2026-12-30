/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.PlanSwitch
import Mathlib.Tactic.Linarith

/-!
# The layout of a formula as a plan

* The scaled layout is a `Plan` (`Layout.plan`), whose terminals are those of the instance
  (`Layout.terminal_of_mem`, `Layout.mem_of_terminal`).
* The bound of the instance in terms of this plan (`Layout.bound_eq`).
* An assignment of the lines gives every strip a value. If it gives opposite values to each pair of
  lines `2 v` and `2 v + 1`, unused pairs included, and makes one of the three lines of every clause
  true, every gadget has its least cost (`Layout.cost_assign`).
-/

/-!
## The plan of the layout

The layout of a formula, scaled by `scale m`, is a plan (`plan`): its gadgets are the valid
addresses, `up` gives the vertical strips and `rt` the horizontal ones. The terminals of the plan
are the terminals of the instance (`terminal_of_mem`, `mem_of_terminal`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget

/-! ### Grey points and strips -/

/-- In every gadget of the layout, the second grey point is neither to the left of nor above the
first one, and both are more than one unit away from the sides of the box that their white points
face. -/
public theorem shape_grey (α : Addr) : 1 < (shape α).g₁.1 ∧ (shape α).g₁.1 ≤ (shape α).g₂.1 ∧
    (shape α).g₂.1 + 1 < (shape α).W ∧ 1 < (shape α).g₂.2 ∧ (shape α).g₂.2 ≤ (shape α).g₁.2 ∧
    (shape α).g₁.2 + 1 < (shape α).H := by
  cases α <;> simp only [shape] <;> (try split_ifs) <;> decide

/-- A vertical strip runs to the left of the grey points of its lower gadget and to the right of
those of its upper gadget. -/
public theorem up_width_lt {m : ℕ} {lit : ℕ → ℕ} {α β : Addr} (h : up m lit α = some β) :
    upWidth α < (shape α).g₁.1 ∧ (shape β).g₂.1 + upWidth α < (shape β).W := by
  cases α with
  | dum t => simp [up] at h
  | spl p =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit (lit p) p <;> rw [hp] at h <;> subst h <;>
      simp [shape, upWidth, splitter, dummy]
  | bot t =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit t (3 * m) <;> rw [hp] at h <;> subst h <;>
      simp only [shape, upWidth] <;> split_ifs <;> simp [turnB, negator, dummy, splitter]
  | trn j => simp [up] at h
  | adb j => simp [up] at h
  | cls j => simp only [up, Option.some.injEq] at h; subst h; simp [shape, upWidth, clause, turnA]
  | ada j =>
    simp only [up, Option.some.injEq] at h; subst h; simp [shape, upWidth, clause, adaptorA]
  | neg j =>
    simp only [up, Option.some.injEq] at h; subst h; simp [shape, upWidth, negator, adaptorA]

/-- A horizontal strip runs below the grey points of its left gadget and above those of its right
gadget. -/
public theorem rt_width_lt {α β : Addr} (h : rt α = some β) :
    rtWidth α < (shape α).g₂.2 ∧ (shape β).g₁.2 + rtWidth α < (shape β).H := by
  cases α with
  | dum t => simp [rt] at h
  | spl p =>
    simp only [rt, Option.some.injEq] at h
    split_ifs at h <;> subst h <;> simp [shape, rtWidth, splitter, turnA, adaptorB, negator]
  | bot t =>
    simp only [rt] at h
    split_ifs at h with h₁
    simp only [Option.some.injEq] at h
    subst h
    have h₂ : ¬ (t + 1) % 2 = 0 := by omega
    simp [shape, rtWidth, h₁, h₂, turnB, negator]
  | trn j => simp [rt] at h
  | adb j =>
    simp only [rt, Option.some.injEq] at h; subst h; simp [shape, rtWidth, adaptorB, clause]
  | cls j => simp [rt] at h
  | ada j => simp [rt] at h
  | neg j => simp [rt] at h

-- The upper gadget of a vertical strip has a strip on its right side.
theorem has_right_of_up {m : ℕ} {lit : ℕ → ℕ} {α β : Addr} (h : up m lit α = some β) :
    has (shape β) .right = true := by
  cases α with
  | dum t => simp [up] at h
  | spl p =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit (lit p) p <;> rw [hp] at h <;> subst h <;> rfl
  | bot t =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit t (3 * m) <;> rw [hp] at h <;> subst h <;> rfl
  | trn j => simp [up] at h
  | adb j => simp [up] at h
  | cls j => simp only [up, Option.some.injEq] at h; subst h; rfl
  | ada j => simp only [up, Option.some.injEq] at h; subst h; rfl
  | neg j => simp only [up, Option.some.injEq] at h; subst h; rfl

-- The right gadget of a horizontal strip has a strip on its top side.
theorem has_top_of_rt {α β : Addr} (h : rt α = some β) : has (shape β) .top = true := by
  cases α with
  | dum t => simp [rt] at h
  | spl p =>
    simp only [rt, Option.some.injEq] at h
    split_ifs at h <;> subst h <;> rfl
  | bot t =>
    simp only [rt] at h
    split_ifs at h with h₁
    simp only [Option.some.injEq] at h
    subst h
    have h₂ : ¬ (t + 1) % 2 = 0 := by omega
    simp only [shape, h₂, ↓reduceIte]; rfl
  | trn j => simp [rt] at h
  | adb j => simp only [rt, Option.some.injEq] at h; subst h; rfl
  | cls j => simp [rt] at h
  | ada j => simp [rt] at h
  | neg j => simp [rt] at h

/-! ### Scaling -/

-- With a scale above `2`, a strict inequality of naturals leaves room for two units.
theorem scaled_lt {σ : ℝ} (hσ : 2 < σ) {a b : ℕ} (h : a < b) : σ * a + 2 < σ * b := by
  have h₁ : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  nlinarith

/-- Multiplication by a real number `σ > 2` preserves the order of natural numbers. -/
public theorem scaled_le {σ : ℝ} (hσ : 2 < σ) {a b : ℕ} (h : a ≤ b) : σ * a ≤ σ * b := by
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by linarith)

/-- The scale is above `2` if the formula has at least one clause. -/
public theorem two_lt_scale {m : ℕ} (hm : 0 < m) : (2 : ℝ) < scale m := by
  have : 2 < scale m := by unfold scale; omega
  exact_mod_cast this

/-- If some gadget belongs to the layout, the formula has at least one clause. -/
public theorem Valid.pos {m : ℕ} {α : Addr} (h : Valid m α) : 0 < m := by
  cases α <;> simp only [Valid] at h <;> omega

/-! ### The plan -/

/-- The type of the gadgets of the layout of a formula with `m` clauses. -/
public abbrev Gadgets (m : ℕ) : Type := {α : Addr // Valid m α}

/-- The plan of the layout scaled by `scale m`, for `3 m` literal positions on lines below `6 m`. -/
@[expose] public noncomputable def plan (m : ℕ) (lit : ℕ → ℕ) (hlit : ∀ p < 3 * m, lit p < 6 * m) :
    Plan (Gadgets m) where
  L := 0
  R := scale m * (boxW m : ℕ)
  B := 0
  T := scale m * (boxH m : ℕ)
  x₀ α := scale m * (X m lit α.1 : ℕ)
  x₁ α := scale m * (X m lit α.1 + (shape α.1).W : ℕ)
  y₀ α := scale m * (Y m α.1 : ℕ)
  y₁ α := scale m * (Y m α.1 + (shape α.1).H : ℕ)
  u₁ α := scale m * (X m lit α.1 + (shape α.1).g₁.1 : ℕ) - 1
  u₂ α := scale m * (X m lit α.1 + (shape α.1).g₂.1 : ℕ) + 1
  v₁ α := scale m * (Y m α.1 + (shape α.1).g₁.2 : ℕ) + 1
  v₂ α := scale m * (Y m α.1 + (shape α.1).g₂.2 : ℕ) - 1
  grey α := {((scale m * (X m lit α.1 + (shape α.1).g₁.1 : ℕ) : ℝ),
      (scale m * (Y m α.1 + (shape α.1).g₁.2 : ℕ) : ℝ)),
    ((scale m * (X m lit α.1 + (shape α.1).g₂.1 : ℕ) : ℝ),
      (scale m * (Y m α.1 + (shape α.1).g₂.2 : ℕ) : ℝ))}
  V α β := up m lit α.1 = some β.1
  Hs α β := rt α.1 = some β.1
  bounds_x α := by
    have hσ := two_lt_scale α.2.pos
    obtain ⟨b₁, b₂, -, -⟩ := box_margin hlit α.2
    obtain ⟨g₁, g₂, g₃, -, -, -⟩ := shape_grey α.1
    have e₁ := scaled_lt hσ (show 0 < X m lit α.1 by omega)
    have e₂ := scaled_lt hσ (show X m lit α.1 < X m lit α.1 + (shape α.1).g₁.1 by omega)
    have e₃ := scaled_le hσ (show X m lit α.1 + (shape α.1).g₁.1 ≤
      X m lit α.1 + (shape α.1).g₂.1 by omega)
    have e₄ := scaled_lt hσ (show X m lit α.1 + (shape α.1).g₂.1 <
      X m lit α.1 + (shape α.1).W by omega)
    have e₅ := scaled_lt hσ (show X m lit α.1 + (shape α.1).W < boxW m by omega)
    rw [Nat.cast_zero, mul_zero] at e₁
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  bounds_y α := by
    have hσ := two_lt_scale α.2.pos
    obtain ⟨-, -, b₁, b₂⟩ := box_margin hlit α.2
    obtain ⟨-, -, -, g₁, g₂, g₃⟩ := shape_grey α.1
    have e₁ := scaled_lt hσ (show 0 < Y m α.1 by omega)
    have e₂ := scaled_lt hσ (show Y m α.1 < Y m α.1 + (shape α.1).g₂.2 by omega)
    have e₃ := scaled_le hσ (show Y m α.1 + (shape α.1).g₂.2 ≤
      Y m α.1 + (shape α.1).g₁.2 by omega)
    have e₄ := scaled_lt hσ (show Y m α.1 + (shape α.1).g₁.2 < Y m α.1 + (shape α.1).H by omega)
    have e₅ := scaled_lt hσ (show Y m α.1 + (shape α.1).H < boxH m by omega)
    rw [Nat.cast_zero, mul_zero] at e₁
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  bounds_grey α g hg := by
    have hσ := two_lt_scale α.2.pos
    obtain ⟨-, g₂, -, -, g₅, -⟩ := shape_grey α.1
    have e₁ := scaled_le hσ (show X m lit α.1 + (shape α.1).g₁.1 ≤
      X m lit α.1 + (shape α.1).g₂.1 by omega)
    have e₂ := scaled_le hσ (show Y m α.1 + (shape α.1).g₂.2 ≤
      Y m α.1 + (shape α.1).g₁.2 by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  V_spec := by
    intro α β h
    have hσ := two_lt_scale α.2.pos
    have h₁ := X_up h
    have h₂ := Y_up hlit α.2 h
    obtain ⟨w₁, w₂⟩ := up_width_lt h
    have w₃ := (width_bounds α.1).1
    have e₁ := scaled_lt hσ (show X m lit α.1 < X m lit β.1 + (shape β.1).W by omega)
    have e₂ := scaled_lt hσ (show X m lit β.1 + (shape β.1).W <
      X m lit α.1 + (shape α.1).g₁.1 by omega)
    have e₃ := scaled_lt hσ (show X m lit β.1 + (shape β.1).g₂.1 < X m lit α.1 by omega)
    have e₄ := scaled_lt hσ h₂
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  Hs_spec := by
    intro α β h
    have hσ := two_lt_scale α.2.pos
    have h₁ := Y_rt (m := m) h
    have h₂ := X_rt hlit α.2 h
    obtain ⟨w₁, w₂⟩ := rt_width_lt h
    have w₃ := (width_bounds α.1).2.2.1
    have e₁ := scaled_lt hσ (show Y m α.1 < Y m β.1 + (shape β.1).H by omega)
    have e₂ := scaled_lt hσ (show Y m β.1 + (shape β.1).H <
      Y m α.1 + (shape α.1).g₂.2 by omega)
    have e₃ := scaled_lt hσ (show Y m β.1 + (shape β.1).g₁.2 < Y m α.1 by omega)
    have e₄ := scaled_lt hσ h₂
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  V_inj := fun {α α' β} h h' => Subtype.ext (up_injective hlit α.2 α'.2 h h')
  Hs_inj := fun {α α' β} h h' => Subtype.ext (rt_injective hlit α.2 α'.2 h h')
  V_fun := fun h h' => Subtype.ext (Option.some.inj (h.symm.trans h'))
  Hs_fun := fun h h' => Subtype.ext (Option.some.inj (h.symm.trans h'))
  sep_x := by
    intro α β hne h₁ h₂
    have hσ := two_lt_scale α.2.pos
    rcases X_separated hlit α.2 β.2 (fun h => hne (Subtype.ext h)) h₁ h₂ with h | h
    · have := scaled_lt hσ h; left; linarith
    · have := scaled_lt hσ h; right; linarith
  sep_y := by
    intro α β hne h₁ h₂
    have hσ := two_lt_scale α.2.pos
    rcases Y_separated α.2 β.2 (fun h => hne (Subtype.ext h)) h₁ h₂ with h | h
    · have := scaled_lt hσ h; left; linarith
    · have := scaled_lt hσ h; right; linarith

/-! ### Terminals -/

theorem cast_scaled_add (m a b : ℕ) :
    ((scale m * a + scale m * b : ℕ) : ℝ) = scale m * ((a + b : ℕ) : ℝ) := by
  push_cast; ring

theorem cast_scaled_add_one (m a b : ℕ) :
    ((scale m * a + scale m * b + 1 : ℕ) : ℝ) = scale m * ((a + b : ℕ) : ℝ) + 1 := by
  push_cast; ring

theorem cast_scaled_sub_one (m a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((scale m * a + scale m * b - 1 : ℕ) : ℝ) = scale m * ((a + b : ℕ) : ℝ) - 1 := by
  have h : 1 ≤ scale m * a + scale m * b := by
    have : 1 * 1 ≤ scale m * b := Nat.mul_le_mul (by unfold scale; omega) hb
    omega
  rw [Nat.cast_sub h]
  push_cast; ring

theorem fst_mem_terminals {m : ℕ} {lit : ℕ → ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ allForced m lit) : t.1 ∈ terminals m lit :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)

theorem snd_mem_terminals {m : ℕ} {lit : ℕ → ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ allForced m lit) : t.2 ∈ terminals m lit :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)

theorem addrSegs_subset {m : ℕ} {lit : ℕ → ℕ} {α : Addr} (hα : Valid m α)
    {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ addrSegs m lit α) : t ∈ allForced m lit :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨α, mem_addrs.mpr hα, ht⟩)

theorem frameSegs_subset {m : ℕ} {lit : ℕ → ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ frameSegs (scale m * boxW m) (scale m * boxH m)) : t ∈ allForced m lit :=
  List.mem_append_left _ ht

theorem addrPoints_subset {m : ℕ} {lit : ℕ → ℕ} {α : Addr} (hα : Valid m α) {q : ℕ × ℕ}
    (hq : q ∈ addrPoints m lit α) : q ∈ terminals m lit :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨α, mem_addrs.mpr hα, hq⟩)

section Terminals

variable {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)

/-- A gadget has a strip on its top exactly when a horizontal strip of the plan leads to it. -/
public theorem has_top_eq (α : Gadgets m) :
    has (shape α.1) .top = true ↔ ∃ β, (plan m lit hlit).Hs β α := by
  constructor
  · intro h
    obtain ⟨β, hβ, h'⟩ := exists_rt α.2 h
    exact ⟨⟨β, hβ⟩, h'⟩
  · rintro ⟨β, h⟩
    exact has_top_of_rt h

/-- A gadget has a strip on its right exactly when a vertical strip of the plan leads to it. -/
public theorem has_right_eq (α : Gadgets m) :
    has (shape α.1) .right = true ↔ ∃ β, (plan m lit hlit).V β α := by
  constructor
  · intro h
    obtain ⟨β, hβ, h'⟩ := exists_up hlit α.2 h
    exact ⟨⟨β, hβ⟩, h'⟩
  · rintro ⟨β, h⟩
    exact has_right_of_up h

/-- A gadget has a strip on its left exactly when a vertical strip of the plan starts at it. -/
public theorem has_left_eq (α : Gadgets m) :
    has (shape α.1) .left = true ↔ ∃ β, (plan m lit hlit).V α β := by
  rw [has_left (m := m) (lit := lit), Option.isSome_iff_exists]
  constructor
  · rintro ⟨β, h⟩
    exact ⟨⟨β, Addr.up_valid hlit α.2 h⟩, h⟩
  · rintro ⟨β, h⟩
    exact ⟨β.1, h⟩

/-- A gadget has a strip at its bottom exactly when a horizontal strip of the plan starts at it. -/
public theorem has_bottom_eq (α : Gadgets m) :
    has (shape α.1) .bottom = true ↔ ∃ β, (plan m lit hlit).Hs α β := by
  rw [has_bottom, Option.isSome_iff_exists]
  constructor
  · rintro ⟨β, h⟩
    exact ⟨⟨β, Addr.rt_valid α.2 h⟩, h⟩
  · rintro ⟨β, h⟩
    exact ⟨β.1, h⟩

/-- The abscissa of the right side of a gadget of the plan is that of its left side plus the scaled
width of its shape. -/
public theorem x₁_eq (α : Gadgets m) : (plan m lit hlit).x₁ α =
    (plan m lit hlit).x₀ α + scale m * ((shape α.1).W : ℝ) := by
  simp only [plan]; push_cast; ring

/-- The ordinate of the upper side of a gadget of the plan is that of its lower side plus the scaled
height of its shape. -/
public theorem y₁_eq (α : Gadgets m) : (plan m lit hlit).y₁ α =
    (plan m lit hlit).y₀ α + scale m * ((shape α.1).H : ℝ) := by
  simp only [plan]; push_cast; ring

/-- The abscissa of the right side of the upper gadget of a vertical strip is that of the left side
of the lower one plus the scaled width of the strip. -/
public theorem x₁_eq_of_V {α β : Gadgets m} (h : (plan m lit hlit).V α β) :
    (plan m lit hlit).x₁ β = (plan m lit hlit).x₀ α + scale m * (upWidth α.1 : ℝ) := by
  have e : ((X m lit α.1 + upWidth α.1 : ℕ) : ℝ) = ((X m lit β.1 + (shape β.1).W : ℕ) : ℝ) := by
    exact_mod_cast X_up h
  simp only [plan]; rw [← e]; push_cast; ring

/-- The ordinate of the upper side of the right gadget of a horizontal strip is that of the lower
side of the left one plus the scaled width of the strip. -/
public theorem y₁_eq_of_Hs {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) :
    (plan m lit hlit).y₁ β = (plan m lit hlit).y₀ α + scale m * (rtWidth α.1 : ℝ) := by
  have e : ((Y m α.1 + rtWidth α.1 : ℕ) : ℝ) = ((Y m β.1 + (shape β.1).H : ℕ) : ℝ) := by
    exact_mod_cast Y_rt (m := m) h
  simp only [plan]; rw [← e]; push_cast; ring

/-- The first grey point of a gadget of the plan. -/
@[expose] public noncomputable def greyPt₁ (α : Gadgets m) : ℝ × ℝ :=
  (scale m * (X m lit α.1 + (shape α.1).g₁.1 : ℕ), scale m * (Y m α.1 + (shape α.1).g₁.2 : ℕ))

/-- The second grey point of a gadget of the plan. -/
@[expose] public noncomputable def greyPt₂ (α : Gadgets m) : ℝ × ℝ :=
  (scale m * (X m lit α.1 + (shape α.1).g₂.1 : ℕ), scale m * (Y m α.1 + (shape α.1).g₂.2 : ℕ))

theorem
    _root_.MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan.Terminal.congr
    {ι : Type} {P : Plan ι} {x y x' y' : ℝ} (h : P.Terminal x y) (hx : x' = x) (hy : y' = y) :
    P.Terminal x' y' := by
  subst hx hy; exact h

/-- Every terminal of the instance is a terminal of the plan. -/
public theorem terminal_of_mem {q : ℕ × ℕ} (h : q ∈ terminals m lit) :
    (plan m lit hlit).Terminal (q.1 : ℝ) (q.2 : ℝ) := by
  have z : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have sc : ∀ a : ℕ, ((scale m * a : ℕ) : ℝ) = scale m * (a : ℝ) := fun a => Nat.cast_mul _ _
  rcases List.mem_append.mp h with h | h
  · obtain ⟨α, hα, hq⟩ := List.mem_flatMap.mp h
    have hv := mem_addrs.mp hα
    obtain ⟨s₁, -, -, s₄, -, -⟩ := shape_grey α
    simp only [addrPoints, gadgetPoints, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Plan.Gad.b₁ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr (sc _) (sc _)
    · exact (Plan.Gad.b₂ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
        (cast_scaled_add _ _ _) (cast_scaled_add _ _ _)
    · exact (Plan.Gad.w₁ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
        (cast_scaled_sub_one _ _ (by omega)) (cast_scaled_add_one _ _ _)
    · exact (Plan.Gad.w₂ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
        (cast_scaled_add_one _ _ _) (cast_scaled_sub_one _ _ (by omega))
    · exact (Plan.Gad.grey (P := plan m lit hlit) (α := ⟨α, hv⟩) _
        (Set.mem_insert _ _)).terminal.congr (cast_scaled_add _ _ _) (cast_scaled_add _ _ _)
    · exact (Plan.Gad.grey (P := plan m lit hlit) (α := ⟨α, hv⟩) _
        (Set.mem_insert_of_mem _ rfl)).terminal.congr (cast_scaled_add _ _ _)
          (cast_scaled_add _ _ _)
  · obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases List.mem_append.mp ht with ht | ht
    · have corner : ∀ x y : ℕ, (x = 0 ∨ x = scale m * boxW m) → (y = 0 ∨ y = scale m * boxH m) →
          (plan m lit hlit).Terminal (x : ℝ) (y : ℝ) := by
        intro x y hx hy
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
        · rcases hx with rfl | rfl
          · exact Or.inl z
          · exact Or.inr (sc _)
        · rcases hy with rfl | rfl
          · exact Or.inl z
          · exact Or.inr (sc _)
      simp only [frameSegs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl <;>
        exact corner _ _ (by simp) (by simp)
    · obtain ⟨α, hα, ht⟩ := List.mem_flatMap.mp ht
      have hv := mem_addrs.mp hα
      obtain ⟨s₁, -, -, s₄, -, -⟩ := shape_grey α
      have tl : ∀ {y : ℝ}, (plan m lit hlit).LeftOrd y → (plan m lit hlit).Terminal 0 y :=
        fun h => Or.inr (Or.inl ⟨rfl, h⟩)
      have tr : ∀ {y : ℝ}, (plan m lit hlit).RightOrd y →
          (plan m lit hlit).Terminal (scale m * (boxW m : ℝ)) y :=
        fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      have tb : ∀ {x : ℝ}, (plan m lit hlit).BotAbs x → (plan m lit hlit).Terminal x 0 :=
        fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
      have tt : ∀ {x : ℝ}, (plan m lit hlit).TopAbs x →
          (plan m lit hlit).Terminal x (scale m * (boxH m : ℝ)) :=
        fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
      simp only [addrSegs, forcedSegs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl
      · exact (tl ⟨⟨α, hv⟩, Or.inl rfl⟩).congr z (sc _)
      · by_cases hs : has (shape α) .bottom = true
        · simp only [hs, ↓reduceIte]
          exact (Plan.Gad.b₁ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr (sc _) (sc _)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (tr ⟨⟨α, hv⟩, Or.inr (Or.inr ⟨rfl, not_exists.mp fun h =>
            hs ((has_bottom_eq hlit ⟨α, hv⟩).mpr h)⟩)⟩).congr (sc _) (sc _)
      · by_cases hs : has (shape α) .top = true
        · simp only [hs, ↓reduceIte]
          exact (Plan.Gad.b₂ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
            (cast_scaled_add _ _ _) (cast_scaled_add _ _ _)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (tl ⟨⟨α, hv⟩, Or.inr (Or.inr ⟨rfl, not_exists.mp fun h =>
            hs ((has_top_eq hlit ⟨α, hv⟩).mpr h)⟩)⟩).congr z (cast_scaled_add _ _ _)
      · exact (tr ⟨⟨α, hv⟩, Or.inl rfl⟩).congr (sc _) (cast_scaled_add _ _ _)
      · exact (tl ⟨⟨α, hv⟩, Or.inr (Or.inl rfl)⟩).congr z (cast_scaled_add_one _ _ _)
      · exact (Plan.Gad.w₁ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
          (cast_scaled_sub_one _ _ (by omega)) (cast_scaled_add_one _ _ _)
      · exact (Plan.Gad.w₂ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
          (cast_scaled_add_one _ _ _) (cast_scaled_sub_one _ _ (by omega))
      · exact (tr ⟨⟨α, hv⟩, Or.inr (Or.inl rfl)⟩).congr (sc _)
          (cast_scaled_sub_one _ _ (by omega))
      · exact (tb ⟨⟨α, hv⟩, Or.inl rfl⟩).congr (sc _) z
      · by_cases hs : has (shape α) .left = true
        · simp only [hs, ↓reduceIte]
          exact (Plan.Gad.b₁ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr (sc _) (sc _)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (tt ⟨⟨α, hv⟩, Or.inr (Or.inr ⟨rfl, not_exists.mp fun h =>
            hs ((has_left_eq hlit ⟨α, hv⟩).mpr h)⟩)⟩).congr (sc _) (sc _)
      · by_cases hs : has (shape α) .right = true
        · simp only [hs, ↓reduceIte]
          exact (Plan.Gad.b₂ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
            (cast_scaled_add _ _ _) (cast_scaled_add _ _ _)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact (tb ⟨⟨α, hv⟩, Or.inr (Or.inr ⟨rfl, not_exists.mp fun h =>
            hs ((has_right_eq hlit ⟨α, hv⟩).mpr h)⟩)⟩).congr (cast_scaled_add _ _ _) z
      · exact (tt ⟨⟨α, hv⟩, Or.inl rfl⟩).congr (cast_scaled_add _ _ _) (sc _)
      · exact (Plan.Gad.w₁ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
          (cast_scaled_sub_one _ _ (by omega)) (cast_scaled_add_one _ _ _)
      · exact (tt ⟨⟨α, hv⟩, Or.inr (Or.inl rfl)⟩).congr (cast_scaled_sub_one _ _ (by omega)) (sc _)
      · exact (tb ⟨⟨α, hv⟩, Or.inr (Or.inl rfl)⟩).congr (cast_scaled_add_one _ _ _) z
      · exact (Plan.Gad.w₂ (P := plan m lit hlit) (α := ⟨α, hv⟩)).terminal.congr
          (cast_scaled_add_one _ _ _) (cast_scaled_sub_one _ _ (by omega))

/-- Every terminal of the plan is a terminal of the instance. -/
public theorem mem_of_terminal {x y : ℝ} (h : (plan m lit hlit).Terminal x y) :
    ∃ q ∈ terminals m lit, x = (q.1 : ℝ) ∧ y = (q.2 : ℝ) := by
  have z : (0 : ℝ) = ((0 : ℕ) : ℝ) := Nat.cast_zero.symm
  have sc : ∀ a : ℕ, scale m * (a : ℝ) = ((scale m * a : ℕ) : ℝ) :=
    fun a => (Nat.cast_mul _ _).symm
  have pt : ∀ {α : Addr} {a b : ℕ}, Valid m α → (a, b) ∈ addrPoints m lit α → x = (a : ℝ) →
      y = (b : ℝ) → ∃ q ∈ terminals m lit, x = (q.1 : ℝ) ∧ y = (q.2 : ℝ) :=
    fun hα hq hx hy => ⟨_, addrPoints_subset hα hq, hx, hy⟩
  have e₁ : ∀ {α : Addr} {a b : ℕ} {q : ℕ × ℕ}, Valid m α → ((a, b), q) ∈ addrSegs m lit α →
      x = (a : ℝ) → y = (b : ℝ) → ∃ q ∈ terminals m lit, x = (q.1 : ℝ) ∧ y = (q.2 : ℝ) :=
    fun hα hq hx hy => ⟨_, fst_mem_terminals (addrSegs_subset hα hq), hx, hy⟩
  have e₂ : ∀ {α : Addr} {a b : ℕ} {q : ℕ × ℕ}, Valid m α → (q, (a, b)) ∈ addrSegs m lit α →
      x = (a : ℝ) → y = (b : ℝ) → ∃ q ∈ terminals m lit, x = (q.1 : ℝ) ∧ y = (q.2 : ℝ) :=
    fun hα hq hx hy => ⟨_, snd_mem_terminals (addrSegs_subset hα hq), hx, hy⟩
  rcases h with ⟨α, h⟩ | ⟨rfl, α, h⟩ | ⟨rfl, α, h⟩ | ⟨rfl, α, h⟩ | ⟨rfl, α, h⟩ | ⟨hx, hy⟩
  · obtain ⟨s₁, -, -, s₄, -, -⟩ := shape_grey α.1
    cases h with
    | b₁ => exact pt α.2 List.mem_cons_self (sc _) (sc _)
    | b₂ =>
      exact pt α.2 (List.mem_cons_of_mem _ List.mem_cons_self) (cast_scaled_add _ _ _).symm
        (cast_scaled_add _ _ _).symm
    | w₁ =>
      exact pt α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (cast_scaled_sub_one _ _ (by omega)).symm (cast_scaled_add_one _ _ _).symm
    | w₂ =>
      exact pt α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) (cast_scaled_add_one _ _ _).symm
        (cast_scaled_sub_one _ _ (by omega)).symm
    | grey g hg =>
      rcases hg with rfl | rfl
      · exact pt α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))) (cast_scaled_add _ _ _).symm
          (cast_scaled_add _ _ _).symm
      · exact pt α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          (cast_scaled_add _ _ _).symm (cast_scaled_add _ _ _).symm
  · rcases h with rfl | rfl | ⟨rfl, hno⟩
    · exact e₁ α.2 List.mem_cons_self z (sc _)
    · exact e₁ α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) z
        (cast_scaled_add_one _ _ _).symm
    · have hs : has (shape α.1) .top = false := by
        rw [← Bool.not_eq_true, has_top_eq hlit α]; exact not_exists.mpr hno
      refine e₁ (a := 0) (q := (scale m * boxW m, scale m * Y m α.1 + scale m * (shape α.1).H))
        α.2 ?_ z (cast_scaled_add _ _ _).symm
      simp only [addrSegs, forcedSegs, hs, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · obtain ⟨s₁, -, -, s₄, -, -⟩ := shape_grey α.1
    rcases h with rfl | rfl | ⟨rfl, hno⟩
    · exact e₂ α.2 (List.mem_cons_of_mem _ List.mem_cons_self) (sc _) (cast_scaled_add _ _ _).symm
    · exact e₂ α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) (sc _) (cast_scaled_sub_one _ _ (by omega)).symm
    · have hs : has (shape α.1) .bottom = false := by
        rw [← Bool.not_eq_true, has_bottom_eq hlit α]; exact not_exists.mpr hno
      refine e₂ (a := scale m * boxW m) (q := (0, scale m * Y m α.1)) α.2 ?_ (sc _) (sc _)
      simp only [addrSegs, forcedSegs, hs, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self
  · rcases h with rfl | rfl | ⟨rfl, hno⟩
    · exact e₁ α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))) (sc _) z
    · exact e₁ α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))) (cast_scaled_add_one _ _ _).symm z
    · have hs : has (shape α.1) .right = false := by
        rw [← Bool.not_eq_true, has_right_eq hlit α]; exact not_exists.mpr hno
      refine e₁ (b := 0) (q := (scale m * X m lit α.1 + scale m * (shape α.1).W, scale m * boxH m))
        α.2 ?_ (cast_scaled_add _ _ _).symm z
      simp only [addrSegs, forcedSegs, hs, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · obtain ⟨s₁, -, -, s₄, -, -⟩ := shape_grey α.1
    rcases h with rfl | rfl | ⟨rfl, hno⟩
    · exact e₂ α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        (cast_scaled_add _ _ _).symm (sc _)
    · exact e₂ α.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))) (cast_scaled_sub_one _ _ (by omega)).symm (sc _)
    · have hs : has (shape α.1) .left = false := by
        rw [← Bool.not_eq_true, has_left_eq hlit α]; exact not_exists.mpr hno
      refine e₂ (b := scale m * boxH m) (q := (scale m * X m lit α.1, 0)) α.2 ?_ (sc _) (sc _)
      simp only [addrSegs, forcedSegs, hs, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  · have fr₁ : ∀ {t}, t ∈ frameSegs (scale m * boxW m) (scale m * boxH m) → t.1 ∈ terminals m lit :=
      fun h => fst_mem_terminals (frameSegs_subset h)
    have fr₂ : ∀ {t}, t ∈ frameSegs (scale m * boxW m) (scale m * boxH m) → t.2 ∈ terminals m lit :=
      fun h => snd_mem_terminals (frameSegs_subset h)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨_, fr₁ List.mem_cons_self, z, z⟩
    · exact ⟨_, fr₁ (List.mem_cons_of_mem _ List.mem_cons_self), z, sc _⟩
    · exact ⟨_, fr₂ List.mem_cons_self, sc _, z⟩
    · exact ⟨_, fr₂ (List.mem_cons_of_mem _ List.mem_cons_self), sc _, sc _⟩

end Terminals

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

/-!
## The bound of the instance read on the plan

The bound of the instance is the length of the sides of the box, plus the total length of the lines
of the plan, plus the scaled net costs of the gadgets, plus the slack (`bound_eq`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget Plan

/-- The layout of a formula has finitely many gadgets. -/
public noncomputable instance instFintypeGadgets (m : ℕ) : Fintype (Gadgets m) :=
  Fintype.subtype (addrs m).toFinset fun α => by rw [List.mem_toFinset, mem_addrs]

-- A sum over the list of gadgets is a sum over the type of gadgets.
theorem sum_addrs {m : ℕ} {M : Type} [AddCommMonoid M] (f : Addr → M) :
    ((addrs m).map f).sum = ∑ α : Gadgets m, f α.1 := by
  rw [← List.sum_toFinset f (nodup_addrs m)]
  exact Finset.sum_subtype _ (fun α => by rw [List.mem_toFinset, mem_addrs]) f

/-- The layout of a formula with `m` clauses has `20 m` gadgets. -/
public theorem card_gadgets (m : ℕ) : Fintype.card (Gadgets m) = 20 * m := by
  have h := sum_addrs (m := m) fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  simp [length_addrs]

theorem pick_has {p : Prop} {b : Bool} (h : b = true ↔ p) (x y : ℝ) :
    pick p x y = if b = true then x else y := by
  unfold pick
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mp hp)]

-- The total length of the forced segments of a gadget.
theorem addrSegs_sum (m : ℕ) (lit : ℕ → ℕ) (α : Addr) : ((addrSegs m lit α).map segLen).sum =
      (if has (shape α) .bottom then scale m * X m lit α else scale m * boxW m) +
      (scale m * boxW m - if has (shape α) .top then
        scale m * X m lit α + scale m * (shape α).W else 0) +
      (scale m * X m lit α + scale m * (shape α).g₁.1 - 1) +
      (scale m * boxW m - (scale m * X m lit α + scale m * (shape α).g₂.1 + 1)) +
      (if has (shape α) .left then scale m * Y m α else scale m * boxH m) +
      (scale m * boxH m - if has (shape α) .right then
        scale m * Y m α + scale m * (shape α).H else 0) +
      (scale m * boxH m - (scale m * Y m α + scale m * (shape α).g₁.2 + 1)) +
      (scale m * Y m α + scale m * (shape α).g₂.2 - 1) := by
  simp only [addrSegs, forcedSegs, segLen, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

-- The forced segments of a gadget are at least as long as its negative contribution.
theorem addrNeg_le (m : ℕ) (lit : ℕ → ℕ) (α : Addr) :
    addrNeg m lit α ≤ ((addrSegs m lit α).map segLen).sum := by
  have h₁ : (if has (shape α) .left then scale m * Y m α else 0) ≤
      if has (shape α) .left then scale m * Y m α else scale m * boxH m := by
    split_ifs <;> simp
  have h₂ : (if has (shape α) .bottom then scale m * X m lit α else 0) ≤
      if has (shape α) .bottom then scale m * X m lit α else scale m * boxW m := by
    split_ifs <;> simp
  rw [addrSegs_sum, addrNeg]
  omega

-- The contribution of one gadget to the bound.
theorem addr_eq {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) (α : Gadgets m) :
    ((((addrSegs m lit α.1).map segLen).sum : ℕ) : ℝ) + (addrPos m lit α.1 : ℝ) -
      (addrNeg m lit α.1 : ℝ) =
    (plan m lit hlit).baseLen α + scale m * (netCost (shape α.1) : ℝ) := by
  obtain ⟨-, b₂, -, b₄⟩ := box_margin hlit α.2
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := shape_grey α.1
  have hσ : 2 < scale m := by have := α.2.pos; unfold scale; omega
  have mul : ∀ {a b : ℕ}, a ≤ b → scale m * a ≤ scale m * b := fun h => Nat.mul_le_mul_left _ h
  have m₁ := mul (show X m lit α.1 + (shape α.1).W ≤ boxW m by omega)
  have m₂ := mul (show Y m α.1 + (shape α.1).H ≤ boxH m by omega)
  have m₃ := mul (show (shape α.1).g₂.1 + 1 ≤ (shape α.1).W by omega)
  have m₄ := mul (show (shape α.1).g₁.2 + 1 ≤ (shape α.1).H by omega)
  have m₅ := mul (show 1 ≤ (shape α.1).g₁.1 by omega)
  have m₆ := mul (show 1 ≤ (shape α.1).g₂.2 by omega)
  rw [Nat.mul_add] at m₁ m₂ m₃ m₄
  -- The lengths of the eight segments, as reals.
  have c₃ : ((scale m * X m lit α.1 + scale m * (shape α.1).g₁.1 - 1 : ℕ) : ℝ) =
      scale m * X m lit α.1 + scale m * (shape α.1).g₁.1 - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c₄ : ((scale m * boxW m - (scale m * X m lit α.1 + scale m * (shape α.1).g₂.1 + 1) : ℕ)
      : ℝ) = scale m * boxW m - (scale m * X m lit α.1 + scale m * (shape α.1).g₂.1 + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c₇ : ((scale m * boxH m - (scale m * Y m α.1 + scale m * (shape α.1).g₁.2 + 1) : ℕ)
      : ℝ) = scale m * boxH m - (scale m * Y m α.1 + scale m * (shape α.1).g₁.2 + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c₈ : ((scale m * Y m α.1 + scale m * (shape α.1).g₂.2 - 1 : ℕ) : ℝ) =
      scale m * Y m α.1 + scale m * (shape α.1).g₂.2 - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c₂ : ((scale m * boxW m - (scale m * X m lit α.1 + scale m * (shape α.1).W) : ℕ) : ℝ) =
      scale m * boxW m - (scale m * X m lit α.1 + scale m * (shape α.1).W) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c₆ : ((scale m * boxH m - (scale m * Y m α.1 + scale m * (shape α.1).H) : ℕ) : ℝ) =
      scale m * boxH m - (scale m * Y m α.1 + scale m * (shape α.1).H) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [addrSegs_sum]
  unfold baseLen
  rw [pick_has (has_bottom_eq hlit α), pick_has (has_top_eq hlit α),
    pick_has (has_left_eq hlit α), pick_has (has_right_eq hlit α)]
  simp only [plan, addrPos, addrNeg]
  split_ifs <;> simp only [Nat.cast_add, c₂, c₃, c₄, c₆, c₇, c₈, Nat.cast_mul, Nat.sub_zero,
    Nat.cast_zero] <;> ring

/-- The sum of `f` over the concatenation of the lists `g a` for `a` in `L` is the sum, over `a` in
`L`, of the sums of `f` over `g a`. -/
public theorem sum_map_flatMap {α β : Type} (f : β → ℕ) (g : α → List β) (L : List α) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

/-- The bound of the instance is the total length of the four sides of the box, plus the sum of
`baseLen` over all gadgets, plus the scaled sum of their net costs, plus the slack `5120 m`. -/
public theorem bound_eq {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) :
    (bound m lit : ℝ) = 2 * (plan m lit hlit).R + 2 * (plan m lit hlit).T +
      ∑ α, (plan m lit hlit).baseLen α + scale m * ∑ α : Gadgets m, (netCost (shape α.1) : ℝ) +
      5120 * m := by
  have hle : ((addrs m).map (addrNeg m lit)).sum ≤
      ((addrs m).map fun α => ((addrSegs m lit α).map segLen).sum).sum :=
    List.sum_le_sum fun α _ => addrNeg_le m lit α
  have hA : ((allForced m lit).map segLen).sum = (2 * (scale m * boxW m) + 2 * (scale m * boxH m)) +
      ((addrs m).map fun α => ((addrSegs m lit α).map segLen).sum).sum := by
    rw [allForced, List.map_append, List.sum_append, sum_map_flatMap]
    congr 1
    simp only [frameSegs, segLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  unfold bound
  rw [Nat.cast_sub (by omega), hA]
  have key := Finset.sum_congr (rfl : (Finset.univ : Finset (Gadgets m)) = Finset.univ)
    fun α _ => addr_eq hlit α
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at key
  have s₁ := sum_addrs (m := m) fun α => ((((addrSegs m lit α).map segLen).sum : ℕ) : ℝ)
  have s₂ := sum_addrs (m := m) fun α => (addrPos m lit α : ℝ)
  have s₃ := sum_addrs (m := m) fun α => (addrNeg m lit α : ℝ)
  rw [← s₁, ← s₂, ← s₃] at key
  push_cast
  simp only [List.map_map, Function.comp_def] at key ⊢
  have hR : (plan m lit hlit).R = scale m * boxW m := rfl
  have hT : (plan m lit hlit).T = scale m * boxH m := rfl
  rw [hR, hT]
  linarith

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

/-!
## The values of the strips for an assignment of the lines

An assignment `ν` of the lines of the layout gives every strip a value (`val`). The strips along the
line `t` and those that lead from it to the clauses have the value `ν t`, except that the third
literal of a clause reaches its CLAUSE through the NEGATOR `neg j`, behind which the strips have the
opposite value. The strip between the bottom gadgets of the lines `2 v` and `2 v + 1` has the value
`ν (2 v)`, so the NEGATOR at its end has opposite values on its two strips only if `ν` gives
opposite values to these two lines.

The two gadgets joined by a strip have the same value for it (`val_up`, `val_rt`). If `ν` gives
opposite values to each pair of lines `2 v` and `2 v + 1`, unused pairs included, and makes one of
the three lines of every clause true, every gadget has its least cost (`cost_assign`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget Plan

/-- The value of the strip on the side `d` of a gadget when every line `t` has the value `ν t`. -/
@[expose] public def val (lit : ℕ → ℕ) (ν : ℕ → Bool) : Addr → Side → Bool
  | .dum t, _ => ν t
  | .spl p, _ => ν (lit p)
  | .bot t, .top => ν (t - 1)
  | .bot t, _ => ν t
  | .trn j, _ => ν (lit (3 * j))
  | .adb j, _ => ν (lit (3 * j + 1))
  | .cls j, .left => ν (lit (3 * j))
  | .cls j, .right => !ν (lit (3 * j + 2))
  | .cls j, _ => ν (lit (3 * j + 1))
  | .ada j, _ => !ν (lit (3 * j + 2))
  | .neg j, .left => !ν (lit (3 * j + 2))
  | .neg j, _ => ν (lit (3 * j + 2))

/-- The list of the values `w d` of the strips of a shape, given by side, in the order of its
strips. -/
@[expose] public def assign (s : Shape) (w : Side → Bool) : List Bool := s.strips.map fun t => w t.1

/-- The list `assign s w` has one value for every strip of `s`. -/
public theorem length_assign (s : Shape) (w : Side → Bool) :
    (assign s w).length = s.strips.length := by
  simp [assign]

/-- Every gadget of the layout has one of the eight shapes. -/
public theorem shape_mem (α : Addr) : shape α ∈ shapes := by
  cases α <;> simp only [shape] <;> (try split_ifs) <;> decide

/-- The two gadgets joined by a vertical strip have the same value for it. -/
public theorem val_up {m : ℕ} {lit : ℕ → ℕ} {ν : ℕ → Bool} {α β : Addr} (h : up m lit α = some β) :
    val lit ν α .left = val lit ν β .right := by
  cases α with
  | dum t => simp [up] at h
  | spl p =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit (lit p) p with
    | none => rw [hp] at h; subst h; rfl
    | some q => rw [hp] at h; subst h; simp [val, (prev_eq_some hp).2.1]
  | bot t =>
    simp only [up, Option.some.injEq] at h
    cases hp : prev lit t (3 * m) with
    | none => rw [hp] at h; subst h; rfl
    | some q => rw [hp] at h; subst h; simp [val, (prev_eq_some hp).2.1]
  | trn j => simp [up] at h
  | adb j => simp [up] at h
  | cls j => simp only [up, Option.some.injEq] at h; subst h; rfl
  | ada j => simp only [up, Option.some.injEq] at h; subst h; rfl
  | neg j => simp only [up, Option.some.injEq] at h; subst h; rfl

/-- The two gadgets joined by a horizontal strip have the same value for it. -/
public theorem val_rt {lit : ℕ → ℕ} {ν : ℕ → Bool} {α β : Addr} (h : rt α = some β) :
    val lit ν α .bottom = val lit ν β .top := by
  cases α with
  | dum t => simp [rt] at h
  | spl p =>
    simp only [rt, Option.some.injEq] at h
    split_ifs at h with h₁ h₂ <;> subst h <;> simp only [val] <;> congr 2 <;> omega
  | bot t =>
    simp only [rt] at h
    split_ifs at h with h₁
    simp only [Option.some.injEq] at h
    subst h; simp [val]
  | trn j => simp [rt] at h
  | adb j => simp only [rt, Option.some.injEq] at h; subst h; rfl
  | cls j => simp [rt] at h
  | ada j => simp [rt] at h
  | neg j => simp [rt] at h

/-- If `ν` gives opposite values to the lines `2 v` and `2 v + 1` for every `v`, and in every clause
one of the three lines has the value `true`, then every gadget of the layout has its least cost. -/
public theorem cost_assign {m : ℕ} {lit : ℕ → ℕ} {ν : ℕ → Bool}
    (hneg : ∀ t, t % 2 = 0 → ν (t + 1) = !ν t)
    (hsat : ∀ j < m, ∃ k < 3, ν (lit (3 * j + k)) = true) {α : Addr} (hα : Valid m α) :
    cost (shape α) (assign (shape α) (val lit ν α)) = costMin (shape α) := by
  cases α with
  | dum t => exact cost_dummy _
  | spl p => exact (cost_splitter _ _ _).2.mpr ⟨rfl, rfl⟩
  | bot t =>
    by_cases h : t % 2 = 0
    · have hs : shape (.bot t) = turnB := by simp [shape, h]
      rw [hs]
      exact (cost_turnB (ν t) (ν t)).trans (by simp [costMin, turnB, negator, splitter, turnA])
    · have hs : shape (.bot t) = negator := by simp [shape, h]
      rw [hs]
      have e : ν t = !ν (t - 1) := by
        have := hneg (t - 1) (by omega)
        rwa [show t - 1 + 1 = t by omega] at this
      refine (cost_negator (ν (t - 1)) (ν t)).trans ?_
      rw [e]; cases ν (t - 1) <;> rfl
  | trn j =>
    exact (cost_turnA (ν (lit (3 * j))) (ν (lit (3 * j)))).trans
      (by simp [costMin, shape, negator, splitter, turnA])
  | adb j => exact (cost_adaptorB _ _).2.mpr rfl
  | cls j =>
    refine (cost_clause (ν (lit (3 * j))) (!ν (lit (3 * j + 2))) (ν (lit (3 * j + 1)))).trans ?_
    have hc : costMin clause = 90 := by decide
    change _ = costMin clause
    rw [hc]
    obtain ⟨k, hk, hv⟩ := hsat j hα
    refine ite_eq_right ?_
    rintro ⟨h₁, h₂, h₃⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · rw [Nat.add_zero, h₁] at hv; exact absurd hv (by decide)
    · rw [h₃] at hv; exact absurd hv (by decide)
    · rw [hv] at h₂; exact absurd h₂ (by decide)
  | ada j => exact (cost_adaptorA _ _).2.mpr rfl
  | neg j =>
    refine (cost_negator (ν (lit (3 * j + 2))) (!ν (lit (3 * j + 2)))).trans ?_
    cases ν (lit (3 * j + 2)) <;> rfl

/-! ### Potentials -/

-- The potential of an assignment given by side.
theorem potential_shapes : ∀ s ∈ shapes, ∀ a b c d : Bool,
    potential s (assign s fun e => match e with
      | .left => a | .right => b | .top => c | .bottom => d) =
    10 * ((if has s .left then (if a then 0 else 1) else 0) +
      (if has s .right then (if b then 1 else 0) else 0) +
      (if has s .top then (if c then 0 else 1) else 0) +
      (if has s .bottom then (if d then 1 else 0) else 0)) := by
  decide

theorem potential_assign (α : Addr) (w : Side → Bool) :
    potential (shape α) (assign (shape α) w) =
    10 * ((if has (shape α) .left then (if w .left then 0 else 1) else 0) +
      (if has (shape α) .right then (if w .right then 1 else 0) else 0) +
      (if has (shape α) .top then (if w .top then 0 else 1) else 0) +
      (if has (shape α) .bottom then (if w .bottom then 1 else 0) else 0)) := by
  rw [← potential_shapes _ (shape_mem α) (w .left) (w .right) (w .top) (w .bottom)]
  congr 2
  funext e
  cases e <;> rfl

-- The subtractions in `netCost` are not truncated: with `10` for a strip on the left and `10` for
-- one at the bottom it gives `costMin`.
theorem netCost_shapes : ∀ s ∈ shapes, netCost s + (if has s .left then 10 else 0) +
    (if has s .bottom then 10 else 0) = costMin s := by
  decide

/-- The real number `1` for `true` and `0` for `false`. -/
@[expose] public def b2r (b : Bool) : ℝ := b.toNat

/-- The local length of a gadget of the plan for values `w` of its strips is the excess of its cost
over the least cost, plus its net cost, plus `10 (l - r + (1 - b) - (1 - t))`, where `l`, `r`, `b`
and `t` are the values of the strips on its left, right, bottom and top as numbers `1` or `0`, and
the term of a missing strip is left out. -/
public theorem localLength_eq {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)
    (α : Gadgets m) (w : Side → Bool) : (localLength (shape α.1) (assign (shape α.1) w) : ℝ) =
      (cost (shape α.1) (assign (shape α.1) w) : ℝ) - costMin (shape α.1) +
      netCost (shape α.1) + 10 * (pick (∃ β, (plan m lit hlit).V α β) (b2r (w .left)) 0 -
        pick (∃ β, (plan m lit hlit).V β α) (b2r (w .right)) 0 +
        pick (∃ β, (plan m lit hlit).Hs α β) (1 - b2r (w .bottom)) 0 -
        pick (∃ β, (plan m lit hlit).Hs β α) (1 - b2r (w .top)) 0) := by
  have h₁ : (cost (shape α.1) (assign (shape α.1) w) : ℝ) =
      localLength (shape α.1) (assign (shape α.1) w) +
        potential (shape α.1) (assign (shape α.1) w) := by
    rw [cost, Nat.cast_add]
  have h₂ : (potential (shape α.1) (assign (shape α.1) w) : ℝ) = _ :=
    congrArg Nat.cast (potential_assign α.1 w)
  have h₃ : (((netCost (shape α.1) + (if has (shape α.1) .left then 10 else 0) +
      (if has (shape α.1) .bottom then 10 else 0) : ℕ)) : ℝ) = costMin (shape α.1) :=
    congrArg Nat.cast (netCost_shapes _ (shape_mem α.1))
  have e₁ : pick (∃ β, (plan m lit hlit).V α β) (b2r (w .left)) 0 =
      (if has (shape α.1) .left then 1 else 0) -
        ((if has (shape α.1) .left then (if w .left then 0 else 1) else 0 : ℕ) : ℝ) := by
    rw [pick_has (has_left_eq hlit α), b2r]
    cases w .left <;> cases has (shape α.1) .left <;> simp
  have e₂ : pick (∃ β, (plan m lit hlit).V β α) (b2r (w .right)) 0 =
      ((if has (shape α.1) .right then (if w .right then 1 else 0) else 0 : ℕ) : ℝ) := by
    rw [pick_has (has_right_eq hlit α), b2r]
    cases w .right <;> cases has (shape α.1) .right <;> simp
  have e₃ : pick (∃ β, (plan m lit hlit).Hs α β) (1 - b2r (w .bottom)) 0 =
      (if has (shape α.1) .bottom then 1 else 0) -
        ((if has (shape α.1) .bottom then (if w .bottom then 1 else 0) else 0 : ℕ) : ℝ) := by
    rw [pick_has (has_bottom_eq hlit α), b2r]
    cases w .bottom <;> cases has (shape α.1) .bottom <;> simp
  have e₄ : pick (∃ β, (plan m lit hlit).Hs β α) (1 - b2r (w .top)) 0 =
      ((if has (shape α.1) .top then (if w .top then 0 else 1) else 0 : ℕ) : ℝ) := by
    rw [pick_has (has_top_eq hlit α), b2r]
    cases w .top <;> cases has (shape α.1) .top <;> simp
  have e₅ : (((if has (shape α.1) .left then 10 else 0 : ℕ)) : ℝ) =
      10 * (if has (shape α.1) .left then 1 else 0) := by split_ifs <;> simp
  have e₆ : (((if has (shape α.1) .bottom then 10 else 0 : ℕ)) : ℝ) =
      10 * (if has (shape α.1) .bottom then 1 else 0) := by split_ifs <;> simp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h₂
  rw [Nat.cast_add, Nat.cast_add, e₅, e₆] at h₃
  rw [e₁, e₂, e₃, e₄]
  push_cast at h₂ ⊢
  linarith

/-! ### Widths -/

/-- A strip on the left of a gadget has the width `upWidth` of this gadget. -/
public theorem width_left {α : Addr} {a : ℕ} (h : (Side.left, a) ∈ (shape α).strips) :
    a = upWidth α := by
  cases α <;> simp only [shape] at h <;> (try split_ifs at h) <;>
    simp [dummy, splitter, turnA, turnB, adaptorA, adaptorB, clause, negator] at h <;>
    simp [upWidth, h]

/-- A strip at the bottom of a gadget has the width `rtWidth` of this gadget. -/
public theorem width_bottom {α : Addr} {a : ℕ} (h : (Side.bottom, a) ∈ (shape α).strips) :
    a = rtWidth α := by
  cases α <;> simp only [shape] at h <;> (try split_ifs at h) <;>
    simp [dummy, splitter, turnA, turnB, adaptorA, adaptorB, clause, negator] at h <;>
    simp [rtWidth, h]

/-- A strip on the right of the upper gadget of a vertical strip has the width `upWidth` of the
lower one. -/
public theorem width_right {m : ℕ} {lit : ℕ → ℕ} {α β : Addr} (r : up m lit α = some β) {a : ℕ}
    (h : (Side.right, a) ∈ (shape β).strips) : a = upWidth α := by
  cases α with
  | dum t => simp [up] at r
  | spl p =>
    simp only [up, Option.some.injEq] at r
    cases hp : prev lit (lit p) p <;> rw [hp] at r <;> subst r <;>
      simp [shape, dummy, splitter] at h <;> simp [upWidth, h]
  | bot t =>
    simp only [up, Option.some.injEq] at r
    cases hp : prev lit t (3 * m) <;> rw [hp] at r <;> subst r <;>
      simp [shape, dummy, splitter] at h <;> simp [upWidth, h]
  | trn j => simp [up] at r
  | adb j => simp [up] at r
  | cls j =>
    simp only [up, Option.some.injEq] at r; subst r; simp [shape, turnA] at h; simp [upWidth, h]
  | ada j =>
    simp only [up, Option.some.injEq] at r; subst r; simp [shape, clause] at h; simp [upWidth, h]
  | neg j =>
    simp only [up, Option.some.injEq] at r; subst r; simp [shape, adaptorA] at h; simp [upWidth, h]

/-- A strip on the top of the right gadget of a horizontal strip has the width `rtWidth` of the left
one. -/
public theorem width_top {α β : Addr} (r : rt α = some β) {a : ℕ}
    (h : (Side.top, a) ∈ (shape β).strips) : a = rtWidth α := by
  cases α with
  | dum t => simp [rt] at r
  | spl p =>
    simp only [rt, Option.some.injEq] at r
    split_ifs at r <;> subst r <;> simp [shape, turnA, adaptorB, negator] at h <;>
      simp [rtWidth, h]
  | bot t =>
    simp only [rt] at r
    split_ifs at r with h₁
    simp only [Option.some.injEq] at r
    subst r
    have h₂ : ¬ (t + 1) % 2 = 0 := by omega
    simp [shape, h₂, negator] at h
    simp [rtWidth, h]
  | trn j => simp [rt] at r
  | adb j =>
    simp only [rt, Option.some.injEq] at r; subst r; simp [shape, clause] at h; simp [rtWidth, h]
  | cls j => simp [rt] at r
  | ada j => simp [rt] at r
  | neg j => simp [rt] at r

/-! ### Two strips at one corner -/

/-- How far to the left of the upper right corner of a gadget, in units of the source, the path of
the strip on its top goes up when its value is `false`: `10` at a CLAUSE whose strip on the right
has the value `true`, and `0` otherwise. -/
@[expose] public def dent (lit : ℕ → ℕ) (ν : ℕ → Bool) : Addr → ℕ
  | .cls j => if ν (lit (3 * j + 2)) then 0 else 10
  | _ => 0

/-- A gadget with a strip on the left and one at the bottom has the same value for both. -/
public theorem val_left_eq_bottom {m : ℕ} {lit : ℕ → ℕ} {ν : ℕ → Bool} {α β γ : Addr}
    (h : up m lit α = some β) (h' : rt α = some γ) : val lit ν α .left = val lit ν α .bottom := by
  cases α <;> simp [up, rt] at h h' <;> rfl

/-- For a gadget with a strip on the right and one on the top, either the two have the same value
and `dent` is `0`, or the strip on the right has the width `10`, and `dent` is `10` if its value is
`true` and `0` if it is `false`. -/
public theorem val_right_top {m : ℕ} {lit : ℕ → ℕ} {ν : ℕ → Bool} {α β γ : Addr}
    (h : up m lit α = some β) (h' : rt γ = some β) :
    (val lit ν β .right = val lit ν β .top ∧ dent lit ν β = 0) ∨
      (upWidth α = 10 ∧ dent lit ν β = if val lit ν β .right then 10 else 0) := by
  cases β with
  | trn j => exact Or.inl ⟨rfl, rfl⟩
  | cls j =>
    right
    constructor
    · cases α with
      | ada j => rfl
      | dum t => simp [up] at h
      | trn j => simp [up] at h
      | adb j => simp [up] at h
      | cls j => simp [up] at h
      | neg j => simp [up] at h
      | spl p =>
        simp only [up, Option.some.injEq] at h
        cases hp : prev lit (lit p) p <;> rw [hp] at h <;> simp at h
      | bot t =>
        simp only [up, Option.some.injEq] at h
        cases hp : prev lit t (3 * m) <;> rw [hp] at h <;> simp at h
    · by_cases hv : ν (lit (3 * j + 2)) = true <;> simp [dent, val, hv]
  | _ =>
    exfalso
    first
    | (have := has_top_of_rt h'; simp [has, shape, dummy, splitter, adaptorA] at this; done)
    | (have := has_right_of_up h; simp [has, shape, negator, turnB, adaptorB] at this; done)
    | (have := has_right_of_up h; simp only [shape] at this; split_ifs at this <;>
        simp [has, negator, turnB] at this)

/-- If `dent` is not `0` for a gadget of the layout, a vertical strip of the layout with the width
`dent` leads to it, and its value is `true`. -/
public theorem exists_right_of_dent {m : ℕ} {lit : ℕ → ℕ} {ν : ℕ → Bool} {β : Addr}
    (h : dent lit ν β ≠ 0) (hβ : Valid m β) :
    ∃ α, Valid m α ∧ up m lit α = some β ∧ upWidth α = dent lit ν β ∧
      val lit ν β .right = true := by
  cases β with
  | cls j =>
    refine ⟨.ada j, hβ, rfl, ?_⟩
    simp only [dent] at h ⊢
    simp only [upWidth, val]
    cases hv : ν (lit (3 * j + 2)) <;> simp [hv] at h ⊢
  | _ => simp [dent] at h

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
