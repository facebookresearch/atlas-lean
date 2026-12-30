/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.GadgetBounds
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.GridNetwork
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.LayoutPlan
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.PlanGrid
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.PlanLocal
import Mathlib.Tactic.Linarith

/-!
# From a network to a satisfying assignment

If the instance built from a well-formed MONOTONE 3-SAT instance is feasible, the MONOTONE 3-SAT
instance is satisfiable (`Layout.feasible_of_build`). A network within the bound is moved onto the
grid of the terminals. If there is a clause, packing and the lower bounds inside the gadgets keep
the total excess of the costs of the gadgets, plus the penalties for strips for which the two
gadgets have different values, below `2`. So all costs are least and the values agree at every
strip. A formula without clauses is satisfiable anyway.
-/

/-!
## Least costs give a satisfying assignment

If every gadget of the layout has its least cost for some values of its strips, and the two gadgets
joined by a strip have the same value for it, then some assignment of the variables makes the line
of one position of every clause true (`sat_of_costs`). The proof gives the variable of the lines
`2 v` and `2 v + 1` the value that the DUMMY of the line `2 v` has for its strip.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget

-- Let `w` give every gadget values for its strips such that every gadget has its least cost and the
-- two gadgets joined by a strip have the same value for it. Then some assignment of the variables
-- makes, in every clause, the line of one of its positions true.
theorem sat_of_costs {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)
    (w : Addr → Side → Bool)
    (hc : ∀ α, Valid m α → cost (shape α) (assign (shape α) (w α)) = costMin (shape α))
    (hV : ∀ α β, Valid m α → up m lit α = some β → w α .left = w β .right)
    (hH : ∀ α β, Valid m α → rt α = some β → w α .bottom = w β .top) : Sat m lit := by
  -- The SPLITTERs of a line carry the value of its DUMMY.
  have spl : ∀ p < 3 * m, w (.spl p) .right = w (.dum (lit p)) .right ∧
      w (.spl p) .bottom = w (.dum (lit p)) .right := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      have h := hc (.spl p) hp
      have h' : cost splitter [w (.spl p) .left, w (.spl p) .right, w (.spl p) .bottom] = 87 := h
      obtain ⟨e₁, e₂⟩ := (cost_splitter _ _ _).2.mp h'
      have hl : w (.spl p) .left = w (.dum (lit p)) .right := by
        cases hq : prev lit (lit p) p with
        | none => exact hV (.spl p) (.dum (lit p)) hp (by simp [up, hq])
        | some q =>
          obtain ⟨q₁, q₂, -⟩ := prev_eq_some hq
          rw [hV (.spl p) (.spl q) hp (by simp [up, hq]), (ih q q₁ (by omega)).1, q₂]
      exact ⟨e₁ ▸ hl, by rw [← e₂, ← e₁]; exact hl⟩
  -- The bottom gadget of a line sees the value of its DUMMY.
  have bot : ∀ t < 6 * m, w (.bot t) .left = w (.dum t) .right := by
    intro t ht
    cases hq : prev lit t (3 * m) with
    | none => exact hV (.bot t) (.dum t) ht (by simp [up, hq])
    | some q =>
      obtain ⟨q₁, q₂, -⟩ := prev_eq_some hq
      rw [hV (.bot t) (.spl q) ht (by simp [up, hq]), (spl q q₁).1, q₂]
  -- The two lines of a variable carry opposite values.
  have opp : ∀ t < 6 * m, t % 2 = 0 → w (.dum (t + 1)) .right = !w (.dum t) .right := by
    intro t ht he
    have ho : ¬ (t + 1) % 2 = 0 := by omega
    have ht' : t + 1 < 6 * m := by omega
    have h := hc (.bot t) ht
    rw [show shape (.bot t) = turnB by simp [shape, he]] at h
    have h₁ : cost turnB [w (.bot t) .bottom, w (.bot t) .left] = 50 := h
    rw [cost_turnB] at h₁
    have e₁ : w (.bot t) .bottom = w (.bot t) .left := by
      by_contra hne; rw [ite_eq_right hne] at h₁; exact absurd h₁ (by decide)
    have k := hc (.bot (t + 1)) ht'
    rw [show shape (.bot (t + 1)) = negator by simp [shape, ho]] at k
    have k₁ : cost negator [w (.bot (t + 1)) .top, w (.bot (t + 1)) .left] = 110 := k
    rw [cost_negator] at k₁
    have e₂ : w (.bot (t + 1)) .top ≠ w (.bot (t + 1)) .left := by
      intro hne
      rw [ite_eq_right (not_not.mpr hne)] at k₁; exact absurd k₁ (by decide)
    have e₃ : w (.bot t) .bottom = w (.bot (t + 1)) .top :=
      hH (.bot t) (.bot (t + 1)) ht (by simp [rt, he])
    rw [← bot t ht, ← bot (t + 1) ht', ← e₁, e₃]
    revert e₂
    cases w (.bot (t + 1)) .top <;> cases w (.bot (t + 1)) .left <;> simp
  refine ⟨fun v => w (.dum (2 * v)) .right, fun j hj => ?_⟩
  have val : ∀ p < 3 * m, lineVal (fun v => w (.dum (2 * v)) .right) (lit p) =
      w (.dum (lit p)) .right := by
    intro p hp
    have ht := hlit p hp
    unfold lineVal
    split_ifs with he
    · dsimp only; rw [show 2 * (lit p / 2) = lit p by omega]
    · have := opp (2 * (lit p / 2)) (by omega) (by omega)
      rw [show 2 * (lit p / 2) + 1 = lit p by omega] at this
      exact this.symm
  -- The three values that reach the CLAUSE.
  have p₀ : 3 * j < 3 * m := by omega
  have p₁ : 3 * j + 1 < 3 * m := by omega
  have p₂ : 3 * j + 2 < 3 * m := by omega
  have c₁ : w (.cls j) .left = w (.dum (lit (3 * j))) .right := by
    have h : cost turnA [w (.trn j) .top, w (.trn j) .right] = 50 := hc (.trn j) hj
    rw [cost_turnA] at h
    have e : w (.trn j) .top = w (.trn j) .right := by
      by_contra hne; rw [ite_eq_right hne] at h; exact absurd h (by decide)
    rw [hV (.cls j) (.trn j) hj rfl, ← e, ← hH (.spl (3 * j)) (.trn j) p₀ (by simp [rt])]
    exact (spl _ p₀).2
  have c₂ : w (.cls j) .top = w (.dum (lit (3 * j + 1))) .right := by
    have h : cost adaptorB [w (.adb j) .top, w (.adb j) .bottom] = 65 := hc (.adb j) hj
    have e := (cost_adaptorB _ _).2.mp h
    have r₁ : (3 * j + 1) % 3 = 1 := by omega
    have r₂ : (3 * j + 1) / 3 = j := by omega
    rw [← hH (.adb j) (.cls j) hj rfl, ← e,
      ← hH (.spl (3 * j + 1)) (.adb j) p₁ (by simp [rt, r₁, r₂])]
    exact (spl _ p₁).2
  have c₃ : w (.cls j) .right = !w (.dum (lit (3 * j + 2))) .right := by
    have h : cost adaptorA [w (.ada j) .right, w (.ada j) .left] = 65 := hc (.ada j) hj
    have e := (cost_adaptorA _ _).2.mp h
    have k : cost negator [w (.neg j) .top, w (.neg j) .left] = 110 := hc (.neg j) hj
    rw [cost_negator] at k
    have e₂ : w (.neg j) .top ≠ w (.neg j) .left := by
      intro hne; rw [ite_eq_right (not_not.mpr hne)] at k; exact absurd k (by decide)
    have r₁ : (3 * j + 2) % 3 = 2 := by omega
    have r₂ : (3 * j + 2) / 3 = j := by omega
    have e₃ : w (.neg j) .top = w (.dum (lit (3 * j + 2))) .right := by
      rw [← hH (.spl (3 * j + 2)) (.neg j) p₂ (by simp [rt, r₁, r₂])]
      exact (spl _ p₂).2
    rw [← hV (.ada j) (.cls j) hj rfl, ← e, ← hV (.neg j) (.ada j) hj rfl, ← e₃]
    revert e₂
    cases w (.neg j) .top <;> cases w (.neg j) .left <;> simp
  have h : cost clause [w (.cls j) .left, w (.cls j) .right, w (.cls j) .top] = 90 :=
    hc (.cls j) hj
  rw [cost_clause] at h
  have bad : ¬ (w (.cls j) .left = false ∧ w (.cls j) .right = true ∧ w (.cls j) .top = false) := by
    intro hb; rw [ite_eq_left hb] at h; exact absurd h (by decide)
  rw [c₁, c₂, c₃] at bad
  by_cases h₀ : w (.dum (lit (3 * j))) .right = true
  · exact ⟨0, by omega, by rw [Nat.add_zero, val _ p₀]; exact h₀⟩
  by_cases h₁ : w (.dum (lit (3 * j + 1))) .right = true
  · exact ⟨1, by omega, by rw [val _ p₁]; exact h₁⟩
  by_cases h₂ : w (.dum (lit (3 * j + 2))) .right = true
  · exact ⟨2, by omega, by rw [val _ p₂]; exact h₂⟩
  rw [Bool.not_eq_true] at h₀ h₁ h₂
  exact absurd ⟨h₀, by rw [h₂]; rfl, h₁⟩ bad

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

/-!
## A yes-instance comes from a satisfiable formula

For a well-formed MONOTONE 3-SAT instance, a network of axis-parallel segments that joins the
terminals of the built instance by shortest routes and is no longer than its bound is moved onto the
grid of the coordinates of the terminals. There it contains the lines for some switches
(`GridJoin.exists_switch`). These give every gadget values for its strips (`seen`). In every gadget
the unit edges besides the lines, together with the free segments for these values, join its points
(`GridJoin.local_route`), so their total length is at least the scaled local length of these values
minus `4` (`rest_ge`). Adding up with `GridJoin.pack`, for a formula with a clause, the total excess
of the costs of the gadgets over the least costs, plus `10` for each strip for which its two gadgets
have different values, is below `2`. So all costs are least and the values agree at every strip
(`costs_least`), and the formula is satisfiable (`feasible_of_build`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget Plan MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat
open ThreeColorabilityB0CPG (gridPoint)

/-! ### Lines from segments -/

theorem hline_seg {N : List ((ℝ × ℝ) × (ℝ × ℝ))} {z w : ℝ × ℝ} {y a b : ℝ} (h : (z, w) ∈ N)
    (h₁ : z = (a, y)) (h₂ : w = (b, y)) : HLine (netUnion N) y a b := by
  subst h₁ h₂
  exact hline_of_mem (l := (y, a, b)) h

theorem vline_seg {N : List ((ℝ × ℝ) × (ℝ × ℝ))} {z w : ℝ × ℝ} {x c d : ℝ} (h : (z, w) ∈ N)
    (h₁ : z = (x, c)) (h₂ : w = (x, d)) : VLine (netUnion N) x c d := by
  subst h₁ h₂
  exact vline_of_mem (l := (x, c, d)) h

theorem mem_zip_assign {s : Shape} {w : Side → Bool} {d : Side} {a : ℕ} (h : (d, a) ∈ s.strips)
    {b : Bool} (hb : w d = b) : ((d, a), b) ∈ s.strips.zip (assign s w) := by
  subst hb
  rw [assign, ← List.map_prod_left_eq_zip]
  exact List.mem_map.mpr ⟨(d, a), h, rfl⟩

theorem exists_strip {s : Shape} {d : Side} (h : has s d = true) : ∃ a, (d, a) ∈ s.strips := by
  obtain ⟨⟨d', a⟩, h₁, h₂⟩ := List.any_eq_true.mp h
  have : d' = d := by simpa using h₂
  subst this
  exact ⟨a, h₁⟩

section Seen

variable {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)
  (S : (plan m lit hlit).Switch)

open Classical in
-- The values that a gadget has for its strips, read from the switches: the value on its left or on
-- its top is `true` when the line along this side runs along the whole side of its box, and the
-- value on its right or at its bottom is `true` when it does not.
noncomputable def seen (α : Gadgets m) : Side → Bool
  | .left => decide ((plan m lit hlit).y₁ α ≤ S.hL α)
  | .right => decide ((plan m lit hlit).y₀ α < S.hR α)
  | .top => decide (S.kT α ≤ (plan m lit hlit).x₀ α)
  | .bottom => decide (S.kB α < (plan m lit hlit).x₁ α)

-- The abscissa and the ordinate of the lower left corner of a gadget, as integers.
def xz (α : Gadgets m) : ℤ := ((scale m * X m lit α.1 : ℕ) : ℤ)

def yz (α : Gadgets m) : ℤ := ((scale m * Y m α.1 : ℕ) : ℤ)

theorem xz_eq (α : Gadgets m) : ((xz (lit := lit) α : ℤ) : ℝ) = (plan m lit hlit).x₀ α := by
  simp only [xz, plan]; push_cast; ring

theorem yz_eq (α : Gadgets m) : ((yz α : ℤ) : ℝ) = (plan m lit hlit).y₀ α := by
  simp only [yz, plan]; push_cast; ring

-- The free segments of a gadget for the values `seen`.
noncomputable def freeSeen (α : Gadgets m) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  freeSegments (shape α.1) (scale m) (xz (lit := lit) α) (yz α)
    (assign (shape α.1) (seen hlit S α))

theorem gridPoint_white₁ (α : Gadgets m) :
    gridPoint (white₁ (shape α.1) (scale m) (xz (lit := lit) α) (yz α)) =
      ((plan m lit hlit).u₁ α, (plan m lit hlit).v₁ α) := by
  simp only [gridPoint, white₁, xz, yz, plan]; push_cast; ext <;> simp <;> ring

theorem gridPoint_white₂ (α : Gadgets m) :
    gridPoint (white₂ (shape α.1) (scale m) (xz (lit := lit) α) (yz α)) =
      ((plan m lit hlit).u₂ α, (plan m lit hlit).v₂ α) := by
  simp only [gridPoint, white₂, xz, yz, plan]; push_cast; ext <;> simp <;> ring

-- These segments contain the free part of the gadget for the switches (`Switch.Free`).
theorem free_seen (α : Gadgets m) : S.Free α (netUnion (freeSeen hlit S α)) := by
  have eX := xz_eq hlit α
  have eY := yz_eq hlit α
  have ex := x₁_eq hlit α
  have ey := y₁_eq hlit α
  have w₁ := gridPoint_white₁ hlit α
  have w₂ := gridPoint_white₂ hlit α
  have hside : ∀ {t}, t ∈ sideSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α) →
      t ∈ freeSeen hlit S α := fun h => List.mem_append_left _ (List.mem_append_left _ h)
  have hwhite : ∀ {t}, t ∈ whiteSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α) →
      t ∈ freeSeen hlit S α := fun h => List.mem_append_left _ (List.mem_append_right _ h)
  have hstrip : ∀ {t}, t ∈ stripSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α)
      (assign (shape α.1) (seen hlit S α)) → t ∈ freeSeen hlit S α :=
    fun h => List.mem_append_right _ h
  have sB : has (shape α.1) .bottom ≠ true →
      (((xz (lit := lit) α : ℝ), (yz α : ℝ)), ((xz (lit := lit) α : ℝ) + scale m * (shape α.1).W,
        (yz α : ℝ))) ∈ sideSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α) := by
    intro h
    have h' : ((shape α.1).strips.any fun t => t.1 == Side.bottom) = false := by
      rw [← Bool.not_eq_true]; exact h
    simp only [sideSegs, h', Bool.false_eq_true, ↓reduceIte]
    simp
  have sL : has (shape α.1) .left ≠ true →
      (((xz (lit := lit) α : ℝ), (yz α : ℝ)), ((xz (lit := lit) α : ℝ),
        (yz α : ℝ) + scale m * (shape α.1).H)) ∈
        sideSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α) := by
    intro h
    have h' : ((shape α.1).strips.any fun t => t.1 == Side.left) = false := by
      rw [← Bool.not_eq_true]; exact h
    simp only [sideSegs, h', Bool.false_eq_true, ↓reduceIte]
    simp
  have sT : has (shape α.1) .top ≠ true →
      (((xz (lit := lit) α : ℝ), (yz α : ℝ) + scale m * (shape α.1).H),
        ((xz (lit := lit) α : ℝ) + scale m * (shape α.1).W,
          (yz α : ℝ) + scale m * (shape α.1).H)) ∈
        sideSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α) := by
    intro h
    have h' : ((shape α.1).strips.any fun t => t.1 == Side.top) = false := by
      rw [← Bool.not_eq_true]; exact h
    simp only [sideSegs, h', Bool.false_eq_true, ↓reduceIte]
    simp
  have sR : has (shape α.1) .right ≠ true →
      (((xz (lit := lit) α : ℝ) + scale m * (shape α.1).W, (yz α : ℝ)),
        ((xz (lit := lit) α : ℝ) + scale m * (shape α.1).W,
          (yz α : ℝ) + scale m * (shape α.1).H)) ∈
        sideSegs (shape α.1) (scale m) (xz (lit := lit) α) (yz α) := by
    intro h
    have h' : ((shape α.1).strips.any fun t => t.1 == Side.right) = false := by
      rw [← Bool.not_eq_true]; exact h
    simp only [sideSegs, h', Bool.false_eq_true, ↓reduceIte]
    simp
  refine
    { w₁l := ?_, w₁u := ?_, w₂r := ?_, w₂d := ?_, left_out := ?_, left_in := ?_, bot_out := ?_
      bot_in := ?_, right_out := ?_, right_in := ?_, top_out := ?_, top_in := ?_ }
  · exact hline_seg (hwhite List.mem_cons_self) (by rw [w₁, eX]) w₁
  · exact vline_seg (hwhite (List.mem_cons_of_mem _ List.mem_cons_self)) w₁
      (by rw [w₁, eY, ey])
  · exact hline_seg (hwhite (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) w₂
      (by rw [w₂, eX, ex])
  · exact vline_seg (hwhite (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))) (by rw [w₂, eY]) w₂
  · intro h
    by_cases hs : has (shape α.1) .left = true
    · obtain ⟨β, hβ⟩ := (has_left_eq hlit α).mp hs
      obtain ⟨a, ha⟩ := exists_strip hs
      have hw : seen hlit S α .left = true := by simp only [seen, decide_eq_true_eq]; exact h β hβ
      exact vline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
        (by rw [eX, eY]) (by rw [eX, eY, ey])
    · exact vline_seg (hside (sL hs)) (by rw [eX, eY]) (by rw [eX, eY, ey])
  · intro β hβ h
    obtain ⟨a, ha⟩ := exists_strip ((has_left_eq hlit α).mpr ⟨β, hβ⟩)
    have hw : seen hlit S α .left = false := by
      simp only [seen, decide_eq_false_iff_not]; exact not_le.mpr h
    have e := x₁_eq_of_V hlit hβ
    rw [← width_left ha] at e
    exact ⟨hline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
      (by rw [eX, eY]) (by rw [eX, eY, e]),
      vline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)) (by rw [eX, eY, e]) (by rw [eX, eY, e, ey])⟩
  · intro h
    by_cases hs : has (shape α.1) .bottom = true
    · obtain ⟨β, hβ⟩ := (has_bottom_eq hlit α).mp hs
      obtain ⟨a, ha⟩ := exists_strip hs
      have hw : seen hlit S α .bottom = false := by
        simp only [seen, decide_eq_false_iff_not]; exact not_lt.mpr (h β hβ)
      exact hline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
        (by rw [eX, eY]) (by rw [eX, eY, ex])
    · exact hline_seg (hside (sB hs)) (by rw [eX, eY]) (by rw [eX, eY, ex])
  · intro β hβ h
    obtain ⟨a, ha⟩ := exists_strip ((has_bottom_eq hlit α).mpr ⟨β, hβ⟩)
    have hw : seen hlit S α .bottom = true := by simp only [seen, decide_eq_true_eq]; exact h
    have e := y₁_eq_of_Hs hlit hβ
    rw [← width_bottom ha] at e
    exact ⟨vline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
      (by rw [eX, eY]) (by rw [eX, eY, e]),
      hline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)) (by rw [eX, eY, e]) (by rw [eX, eY, e, ex])⟩
  · intro h
    by_cases hs : has (shape α.1) .right = true
    · obtain ⟨β, hβ⟩ := (has_right_eq hlit α).mp hs
      obtain ⟨a, ha⟩ := exists_strip hs
      have hw : seen hlit S α .right = false := by
        simp only [seen, decide_eq_false_iff_not]; exact not_lt.mpr (h β hβ)
      exact vline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
        (by rw [eX, eY, ex]) (by rw [eX, eY, ex, ey])
    · exact vline_seg (hside (sR hs)) (by rw [eX, eY, ex]) (by rw [eX, eY, ex, ey])
  · intro β hβ h
    obtain ⟨a, ha⟩ := exists_strip ((has_right_eq hlit α).mpr ⟨β, hβ⟩)
    have hw : seen hlit S α .right = true := by simp only [seen, decide_eq_true_eq]; exact h
    have e := x₁_eq_of_V hlit hβ
    rw [← width_right hβ ha] at e
    have e' : (plan m lit hlit).x₀ α + scale m * ((shape α.1).W : ℝ) - scale m * (a : ℝ) =
        (plan m lit hlit).x₀ β := by rw [← ex, e]; ring
    exact ⟨hline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)) (by rw [eX, eY, e', ey])
        (by rw [eX, eY, ex, ey]),
      vline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
        (by rw [eX, eY, e']) (by rw [eX, eY, e', ey])⟩
  · intro h
    by_cases hs : has (shape α.1) .top = true
    · obtain ⟨β, hβ⟩ := (has_top_eq hlit α).mp hs
      obtain ⟨a, ha⟩ := exists_strip hs
      have hw : seen hlit S α .top = true := by simp only [seen, decide_eq_true_eq]; exact h β hβ
      exact hline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
        (by rw [eX, eY, ey]) (by rw [eX, eY, ex, ey])
    · exact hline_seg (hside (sT hs)) (by rw [eX, eY, ey]) (by rw [eX, eY, ex, ey])
  · intro β hβ h
    obtain ⟨a, ha⟩ := exists_strip ((has_top_eq hlit α).mpr ⟨β, hβ⟩)
    have hw : seen hlit S α .top = false := by
      simp only [seen, decide_eq_false_iff_not]; exact not_le.mpr h
    have e := y₁_eq_of_Hs hlit hβ
    rw [← width_top hβ ha] at e
    have e' : (plan m lit hlit).y₀ α + scale m * ((shape α.1).H : ℝ) - scale m * (a : ℝ) =
        (plan m lit hlit).y₀ β := by rw [← ey, e]; ring
    exact ⟨vline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)) (by rw [eX, eY, e', ex])
        (by rw [eX, eY, ex, ey]),
      hline_seg (hstrip (List.mem_flatMap.mpr ⟨_, mem_zip_assign ha hw, List.mem_cons_self⟩))
        (by rw [eX, eY, e']) (by rw [eX, eY, e', ex])⟩

theorem _root_.MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Plan.Gad.congr
    {ι : Type} {P : Plan ι} {α : ι} {x y : ℝ} (h : P.Gad α x y) {z : ℝ × ℝ} (hz : z = (x, y)) :
    P.Gad α z.1 z.2 := by
  subst hz; exact h

-- The points of a placed gadget are its points in the plan.
theorem gad_of_points (α : Gadgets m) {q : ℤ × ℤ}
    (h : q ∈ Gadget.points (shape α.1) (scale m) (xz (lit := lit) α) (yz α)) :
    (plan m lit hlit).Gad α (gridPoint q).1 (gridPoint q).2 := by
  have eX := xz_eq hlit α
  have eY := yz_eq hlit α
  have g₁ : gridPoint (grey₁ (shape α.1) (scale m) (xz (lit := lit) α) (yz α)) =
      greyPt₁ (lit := lit) α := by
    simp only [gridPoint, grey₁, xz, yz, greyPt₁]; push_cast; ext <;> simp <;> ring
  have g₂ : gridPoint (grey₂ (shape α.1) (scale m) (xz (lit := lit) α) (yz α)) =
      greyPt₂ (lit := lit) α := by
    simp only [gridPoint, grey₂, xz, yz, greyPt₂]; push_cast; ext <;> simp <;> ring
  have hb : q = b₁ (shape α.1) (scale m) (xz (lit := lit) α) (yz α) ∨
      q = b₂ (shape α.1) (scale m) (xz (lit := lit) α) (yz α) ∨
      q = white₁ (shape α.1) (scale m) (xz (lit := lit) α) (yz α) ∨
      q = white₂ (shape α.1) (scale m) (xz (lit := lit) α) (yz α) ∨
      q = grey₁ (shape α.1) (scale m) (xz (lit := lit) α) (yz α) ∨
      q = grey₂ (shape α.1) (scale m) (xz (lit := lit) α) (yz α) := by
    unfold Gadget.points at h
    split_ifs at h <;> simp at h <;> tauto
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · refine Gad.b₁.congr ?_
    simp only [gridPoint, b₁]; rw [eX, eY]
  · refine Gad.b₂.congr ?_
    simp only [gridPoint, b₂]; push_cast; rw [eX, eY, x₁_eq hlit α, y₁_eq hlit α]
  · exact Gad.w₁.congr (gridPoint_white₁ hlit α)
  · exact Gad.w₂.congr (gridPoint_white₂ hlit α)
  · exact (Gad.grey (P := plan m lit hlit) (α := α) _ (Set.mem_insert _ _)).congr g₁
  · exact (Gad.grey (P := plan m lit hlit) (α := α) _ (Set.mem_insert_of_mem _ rfl)).congr g₂

-- The local lower bound in the network. In every gadget, the unit edges of the network besides the
-- lines have a total length of at least the scaled local length of the values `seen`, minus `4`.
theorem rest_ge {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (J : GridJoin (plan m lit hlit) Sx Sy N)
    (hH : ∀ α, ∀ l ∈ S.hLines α, HLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sx ∧ l.2.2 ∈ Sx)
    (hV : ∀ α, ∀ l ∈ S.vLines α, VLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sy ∧ l.2.2 ∈ Sy)
    (α : Gadgets m) :
    (scale m * localLength (shape α.1) (assign (shape α.1) (seen hlit S α)) : ℝ) - 4 ≤
      netLength (S.rest Sx Sy N α) := by
  have hσ : 4 ≤ scale m := by have := α.2.pos; unfold scale; omega
  refine localLength_le_netLength (shape_mem α.1) hσ (xz (lit := lit) α) (yz α)
    (length_assign _ _) (S.rest_axis α) fun pq hpq => ?_
  rw [netUnion_append]
  have hmem := List.mem_product.mp (List.mem_filter.mp hpq).1
  exact J.local_route S hH hV (isClosed_netUnion _) (free_seen hlit S α)
    (gad_of_points hlit α hmem.1) (gad_of_points hlit α hmem.2)

-- The value (`1` or `0`) that the upper gadget of the strip on the left of a gadget has for this
-- strip.
noncomputable def fromUp (α : Gadgets m) : ℝ :=
  pick (∃ β, (plan m lit hlit).V α β ∧ (plan m lit hlit).y₀ β < S.hL α) 1 0

-- The value (`1` or `0`) that the right gadget of the strip at the bottom of a gadget has for this
-- strip.
noncomputable def fromRt (α : Gadgets m) : ℝ :=
  pick (∃ β, (plan m lit hlit).Hs α β ∧ S.kB α ≤ (plan m lit hlit).x₀ β) 1 0

theorem fromUp_eq {α β : Gadgets m} (h : (plan m lit hlit).V α β) :
    fromUp hlit S α = b2r (seen hlit S β .right) := by
  unfold fromUp b2r
  by_cases hs : (plan m lit hlit).y₀ β < S.hL α
  · rw [pick, ite_eq_left ⟨β, h, hs⟩]
    have : seen hlit S β .right = true := by
      simp only [seen, decide_eq_true_eq]; rw [← S.hL_eq h]; exact hs
    rw [this]; simp
  · have hn : ¬ ∃ β, (plan m lit hlit).V α β ∧ (plan m lit hlit).y₀ β < S.hL α := by
      rintro ⟨β', h', hs'⟩; rw [(plan m lit hlit).V_fun h' h] at hs'; exact hs hs'
    rw [pick, ite_eq_right hn]
    have : seen hlit S β .right = false := by
      simp only [seen, decide_eq_false_iff_not]; rw [← S.hL_eq h]; exact hs
    rw [this]; simp

theorem fromRt_eq {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) :
    fromRt hlit S α = b2r (seen hlit S β .top) := by
  unfold fromRt b2r
  by_cases hs : S.kB α ≤ (plan m lit hlit).x₀ β
  · rw [pick, ite_eq_left ⟨β, h, hs⟩]
    have : seen hlit S β .top = true := by
      simp only [seen, decide_eq_true_eq]; rw [← S.kB_eq h]; exact hs
    rw [this]; simp
  · have hn : ¬ ∃ β, (plan m lit hlit).Hs α β ∧ S.kB α ≤ (plan m lit hlit).x₀ β := by
      rintro ⟨β', h', hs'⟩; rw [(plan m lit hlit).Hs_fun h' h] at hs'; exact hs hs'
    rw [pick, ite_eq_right hn]
    have : seen hlit S β .top = false := by
      simp only [seen, decide_eq_false_iff_not]; rw [← S.kB_eq h]; exact hs
    rw [this]; simp

-- If the upper gadget of a vertical strip has the value `true` for it, so has the lower one.
theorem left_ge {α β : Gadgets m} (h : (plan m lit hlit).V α β) :
    seen hlit S β .right = true → seen hlit S α .left = true := by
  simp only [seen, decide_eq_true_eq]
  intro hs
  rw [← S.hL_eq h] at hs
  exact ((plan m lit hlit).V_spec h).2.2.2.le.trans hs.le

-- If the left gadget of a horizontal strip has the value `true` for it, so has the right one.
theorem bottom_le {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) :
    seen hlit S α .bottom = true → seen hlit S β .top = true := by
  simp only [seen, decide_eq_true_eq]
  intro hs
  rw [← S.kB_eq h]
  exact hs.le.trans ((plan m lit hlit).Hs_spec h).2.2.2.le

-- Let `m > 0`, and let a network no longer than the bound join the terminals of the plan on their
-- own grid and contain the lines for the switches `S`, with their ends on the grid. Then every
-- gadget has its least cost for the values `seen`, and the two gadgets at every strip have the same
-- value for it.
theorem costs_least {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (J : GridJoin (plan m lit hlit) Sx Sy N) (hm : 0 < m) (hlen : netLength N ≤ bound m lit)
    (hH : ∀ α, ∀ l ∈ S.hLines α, HLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sx ∧ l.2.2 ∈ Sx)
    (hV : ∀ α, ∀ l ∈ S.vLines α, VLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sy ∧ l.2.2 ∈ Sy) :
    (∀ α : Gadgets m, cost (shape α.1) (assign (shape α.1) (seen hlit S α)) =
      costMin (shape α.1)) ∧
    (∀ α β, (plan m lit hlit).V α β → seen hlit S α .left = seen hlit S β .right) ∧
    (∀ α β, (plan m lit hlit).Hs α β → seen hlit S α .bottom = seen hlit S β .top) := by
  have hσ : (2 : ℝ) < scale m := two_lt_scale hm
  have hLR : (plan m lit hlit).L < (plan m lit hlit).R := by
    have : 0 < scale m * boxW m := Nat.mul_pos (by unfold scale; omega) (by unfold boxW; omega)
    simp only [plan]; exact_mod_cast this
  have hBT : (plan m lit hlit).B < (plan m lit hlit).T := by
    have : 0 < scale m * boxH m := Nat.mul_pos (by unfold scale; omega) (by unfold boxH; omega)
    simp only [plan]; exact_mod_cast this
  have pack := J.pack hLR hBT S hH hV
  have hloc := Finset.sum_le_sum fun α (_ : α ∈ (Finset.univ : Finset (Gadgets m))) =>
    rest_ge hlit S J hH hV α
  -- The excess of every gadget.
  let E : Gadgets m → ℝ := fun α =>
    (cost (shape α.1) (assign (shape α.1) (seen hlit S α)) : ℝ) - costMin (shape α.1)
  let D : Gadgets m → ℝ := fun α =>
    pick (∃ β, (plan m lit hlit).V α β) (b2r (seen hlit S α .left) - fromUp hlit S α) 0
  let D' : Gadgets m → ℝ := fun α =>
    pick (∃ β, (plan m lit hlit).Hs α β) (fromRt hlit S α - b2r (seen hlit S α .bottom)) 0
  have b0 : ∀ b, 0 ≤ b2r b ∧ b2r b ≤ 1 := fun b => by cases b <;> simp [b2r]
  have hE : ∀ α, 0 ≤ E α := by
    intro α
    have := (costMin_spec (shape_mem α.1) (length_assign (shape α.1) (seen hlit S α))).1
    have h' : (costMin (shape α.1) : ℝ) ≤
      cost (shape α.1) (assign (shape α.1) (seen hlit S α)) := by exact_mod_cast this
    simp only [E]; linarith
  have hD : ∀ α, 0 ≤ D α := by
    intro α
    simp only [D]
    by_cases h : ∃ β, (plan m lit hlit).V α β
    · rw [pick, ite_eq_left h]
      obtain ⟨β, h⟩ := h
      rw [fromUp_eq hlit S h]
      cases hr : seen hlit S β .right with
      | true => rw [left_ge hlit S h hr]; simp
      | false =>
        have h₀ : b2r false = 0 := by simp [b2r]
        rw [h₀, sub_zero]; exact (b0 _).1
    · rw [pick, ite_eq_right h]
  have hD' : ∀ α, 0 ≤ D' α := by
    intro α
    simp only [D']
    by_cases h : ∃ β, (plan m lit hlit).Hs α β
    · rw [pick, ite_eq_left h]
      obtain ⟨β, h⟩ := h
      rw [fromRt_eq hlit S h]
      cases hr : seen hlit S α .bottom with
      | true => rw [bottom_le hlit S h hr]; simp
      | false =>
        have h₀ : b2r false = 0 := by simp [b2r]
        rw [h₀, sub_zero]; exact (b0 _).1
    · rw [pick, ite_eq_right h]
  -- The local lengths add up to the net costs and the excess.
  have h₁ : ∑ α, pick (∃ β, (plan m lit hlit).V α β) (fromUp hlit S α) 0 =
      ∑ β, pick (∃ α, (plan m lit hlit).V α β) (b2r (seen hlit S β .right)) 0 :=
    sum_reindex (r := (plan m lit hlit).V) (plan m lit hlit).V_inj (plan m lit hlit).V_fun
      fun h => fromUp_eq hlit S h
  have h₂ : ∑ α, pick (∃ β, (plan m lit hlit).Hs α β) (1 - fromRt hlit S α) 0 =
      ∑ β, pick (∃ α, (plan m lit hlit).Hs α β) (1 - b2r (seen hlit S β .top)) 0 :=
    sum_reindex (r := (plan m lit hlit).Hs) (plan m lit hlit).Hs_inj (plan m lit hlit).Hs_fun
      fun h => by rw [fromRt_eq hlit S h]
  have hsum : ∑ α : Gadgets m, (localLength (shape α.1) (assign (shape α.1) (seen hlit S α)) : ℝ) =
      ∑ α, (E α + 10 * D α + 10 * D' α) + ∑ α : Gadgets m, (netCost (shape α.1) : ℝ) := by
    have pt : ∀ α : Gadgets m,
        (localLength (shape α.1) (assign (shape α.1) (seen hlit S α)) : ℝ) =
        (E α + 10 * D α + 10 * D' α) + netCost (shape α.1) +
        10 * (pick (∃ β, (plan m lit hlit).V α β) (fromUp hlit S α) 0 -
          pick (∃ β, (plan m lit hlit).V β α) (b2r (seen hlit S α .right)) 0) +
        10 * (pick (∃ β, (plan m lit hlit).Hs α β) (1 - fromRt hlit S α) 0 -
          pick (∃ β, (plan m lit hlit).Hs β α) (1 - b2r (seen hlit S α .top)) 0) := by
      intro α
      rw [localLength_eq hlit α (seen hlit S α)]
      have e₁ : pick (∃ β, (plan m lit hlit).V α β) (b2r (seen hlit S α .left)) 0 =
          D α + pick (∃ β, (plan m lit hlit).V α β) (fromUp hlit S α) 0 := by
        simp only [D]
        by_cases h : ∃ β, (plan m lit hlit).V α β
        · simp only [pick, ite_eq_left h]; ring
        · simp only [pick, ite_eq_right h]; ring
      have e₂ : pick (∃ β, (plan m lit hlit).Hs α β) (1 - b2r (seen hlit S α .bottom)) 0 =
          D' α + pick (∃ β, (plan m lit hlit).Hs α β) (1 - fromRt hlit S α) 0 := by
        simp only [D']
        by_cases h : ∃ β, (plan m lit hlit).Hs α β
        · simp only [pick, ite_eq_left h]; ring
        · simp only [pick, ite_eq_right h]; ring
      rw [e₁, e₂]
      simp only [E]
      ring
    rw [Finset.sum_congr rfl fun α _ => pt α, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, h₁, h₂]
    ring
  -- The total excess is below two.
  have total : ∑ α, (E α + 10 * D α + 10 * D' α) < 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
      card_gadgets, nsmul_eq_mul] at hloc
    rw [S.sum_len] at pack
    rw [bound_eq hlit] at hlen
    push_cast at hloc
    have hs : (scale m : ℝ) = 5120 * m + 1 := by unfold scale; push_cast; ring
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hL : (plan m lit hlit).L = 0 := rfl
    have hB : (plan m lit hlit).B = 0 := rfl
    rw [hL, hB] at pack
    by_contra hge
    rw [not_lt] at hge
    have : (scale m : ℝ) * 2 ≤ scale m * ∑ α, (E α + 10 * D α + 10 * D' α) :=
      mul_le_mul_of_nonneg_left hge (by linarith)
    rw [mul_add] at hloc
    linarith
  have each : ∀ α, E α + 10 * D α + 10 * D' α < 2 := fun α =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun α => E α + 10 * D α + 10 * D' α)
      (fun β _ => by have := hE β; have := hD β; have := hD' β; positivity)
      (Finset.mem_univ α)) total
  refine ⟨fun α => ?_, fun α β h => ?_, fun α β h => ?_⟩
  · by_contra hne
    have h2 := (costMin_spec (shape_mem α.1) (length_assign (shape α.1) (seen hlit S α))).2 hne
    have h2' : (costMin (shape α.1) : ℝ) + 2 ≤
      cost (shape α.1) (assign (shape α.1) (seen hlit S α)) := by exact_mod_cast h2
    have := each α
    have := hD α
    have := hD' α
    simp only [E] at *
    linarith
  · have k := each α
    have k₁ := hE α
    have k₂ := hD' α
    have k₃ : D α = b2r (seen hlit S α .left) - b2r (seen hlit S β .right) := by
      simp only [D]; rw [pick, ite_eq_left ⟨β, h⟩, fromUp_eq hlit S h]
    rw [k₃] at k
    cases hl : seen hlit S α .left <;> cases hr : seen hlit S β .right <;> rw [hl, hr] at k
    · exact absurd (left_ge hlit S h hr) (by rw [hl]; decide)
    · simp [b2r] at k; linarith
  · have k := each α
    have k₁ := hE α
    have k₂ := hD α
    have k₃ : D' α = b2r (seen hlit S β .top) - b2r (seen hlit S α .bottom) := by
      simp only [D']; rw [pick, ite_eq_left ⟨β, h⟩, fromRt_eq hlit S h]
    rw [k₃] at k
    cases hl : seen hlit S α .bottom <;> cases hr : seen hlit S β .top <;> rw [hl, hr] at k
    · simp [b2r] at k; linarith
    · exact absurd (bottom_le hlit S h hl) (by rw [hr]; decide)

end Seen

-- If some network of axis-parallel segments, no longer than the bound, contains a shortest route
-- between any two terminals, then some assignment of the variables makes, in every clause, the line
-- of one of its positions true.
theorem sat_of_network {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m)
    {N₀ : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN₀ : ∀ s ∈ N₀, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)
    (hlen : netLength N₀ ≤ bound m lit)
    (hjoin : ∀ p ∈ terminals m lit, ∀ q ∈ terminals m lit,
      ShortestRoute (netUnion N₀) ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ))) : Sat m lit := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => false, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  -- The grid of the coordinates of the terminals.
  obtain ⟨Sx, hSx⟩ : ∃ Sx : Finset ℝ, ∀ x, x ∈ Sx ↔ ∃ q ∈ terminals m lit, x = (q.1 : ℝ) :=
    ⟨((terminals m lit).map fun q => (q.1 : ℝ)).toFinset, fun x => by
      simp only [List.mem_toFinset, List.mem_map]
      exact exists_congr fun q => and_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩⟩
  obtain ⟨Sy, hSy⟩ : ∃ Sy : Finset ℝ, ∀ y, y ∈ Sy ↔ ∃ q ∈ terminals m lit, y = (q.2 : ℝ) :=
    ⟨((terminals m lit).map fun q => (q.2 : ℝ)).toFinset, fun x => by
      simp only [List.mem_toFinset, List.mem_map]
      exact exists_congr fun q => and_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩⟩
  have mem : ∀ {x y}, (plan m lit hlit).Terminal x y → x ∈ Sx ∧ y ∈ Sy := by
    intro x y h
    obtain ⟨q, hq, rfl, rfl⟩ := mem_of_terminal hlit h
    exact ⟨(hSx _).mpr ⟨q, hq, rfl⟩, (hSy _).mpr ⟨q, hq, rfl⟩⟩
  have corner : (plan m lit hlit).Terminal (plan m lit hlit).L (plan m lit hlit).B :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))))
  obtain ⟨f, g, hf, hg, hfS, hfix, hgS, hgix, hle⟩ :=
    exists_projNet N₀ ⟨_, (mem corner).1⟩ ⟨_, (mem corner).2⟩
  have J : GridJoin (plan m lit hlit) Sx Sy (projNet f g N₀) :=
    { axis := projNet_axis hN₀
      grid := gridNet_projNet hfS hgS N₀
      mem := mem
      abs := fun x hx => by
        obtain ⟨q, hq, rfl⟩ := (hSx x).mp hx
        exact ⟨_, terminal_of_mem hlit hq⟩
      ord := fun y hy => by
        obtain ⟨q, hq, rfl⟩ := (hSy y).mp hy
        exact ⟨_, terminal_of_mem hlit hq⟩
      join := fun {a b c d} h h' => by
        have m₁ := mem h
        have m₂ := mem h'
        obtain ⟨p, hp, rfl, rfl⟩ := mem_of_terminal hlit h
        obtain ⟨q, hq, rfl, rfl⟩ := mem_of_terminal hlit h'
        have := ShortestRoute.project hN₀ hf hg hfS hgS _ _ _ le_rfl (hjoin p hp q hq)
        simp only [Prod.map_apply] at this
        rwa [hfix _ m₁.1, hgix _ m₁.2, hfix _ m₂.1, hgix _ m₂.2] at this }
  obtain ⟨S, hH, hV⟩ := J.exists_switch
  obtain ⟨c₁, c₂, c₃⟩ := costs_least hlit S J hm (hle.trans hlen) hH hV
  refine sat_of_costs hlit (fun α d => if h : Valid m α then seen hlit S ⟨α, h⟩ d else false)
    ?_ ?_ ?_
  · intro α hα
    have := c₁ ⟨α, hα⟩
    simpa only [hα, ↓reduceDIte] using this
  · intro α β hα h
    have hβ := Addr.up_valid hlit hα h
    simp only [hα, hβ, ↓reduceDIte]
    exact c₂ ⟨α, hα⟩ ⟨β, hβ⟩ h
  · intro α β hα h
    have hβ := Addr.rt_valid hα h
    simp only [hα, hβ, ↓reduceDIte]
    exact c₃ ⟨α, hα⟩ ⟨β, hβ⟩ h

/-- If the MINIMUM MANHATTAN NETWORK instance built from a well-formed MONOTONE 3-SAT instance is
feasible, the MONOTONE 3-SAT instance is satisfiable. -/
public theorem feasible_of_build {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    (h : MinimumManhattanNetworkFeasible (build i)) : MonotoneThreeSatFeasible i := by
  rw [feasible_iff_sat hw]
  rw [minimumManhattanNetworkFeasible_iff] at h
  obtain ⟨N, hN, hlen, hjoin⟩ := h
  refine sat_of_network (litOf_lt fun c hc => (hw c hc).1) hN hlen fun p hp q hq => ?_
  have pt : ∀ {p : ℕ × ℕ}, p ∈ terminals i.2.length (litOf i.2) →
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ points (build i) := by
    intro p hp
    simp only [points, build, List.map_map, List.mem_map, Function.comp_def]
    exact ⟨p, hp, by simp⟩
  exact hjoin _ (pt hp) _ (pt hq)

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
