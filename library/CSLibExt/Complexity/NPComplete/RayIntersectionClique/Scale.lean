/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Spine
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The seven dual points in a column

The two coordinates of a dual point will be the slope and the scaled intercept of a line.
A point accepts secants whose slopes lie strictly on its specified side of its cutoff.
Each spine position supplies a vertex point. Each lower chord contributes `a` at its source
and `b` at its destination. An upper chord contributes `u`, `w`, and `z` at its source and
`t` at its destination. An absent incidence leaves its place empty.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual

open Book

/-- The seven possible roles, in increasing order of the slope coordinate. -/
inductive Kind where
  | b | v | a | u | t | w | z
  deriving DecidableEq

/-- A role, its column and the other endpoint of the chord (the same column for a vertex). -/
structure Slot where
  k : Kind
  i : ℕ
  j : ℕ
  deriving DecidableEq

/-- The dual scale `4096 ^ i` of column `i`. -/
noncomputable def X (i : ℕ) : ℝ := 4096 ^ i

/-- Every column scale is positive by `pow_pos`. -/
theorem pos (i : ℕ) : 0 < X i := pow_pos (by norm_num) _

/-- By `pow_le_pow_right₀`, the scale in any later column is at least 4096 times the
earlier one. -/
theorem gap {i j : ℕ} (h : i < j) : 4096 * X i ≤ X j := by
  rw [X, X, mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

/-- Slope coefficient within a column. -/
def coeff : Kind → ℕ
  | .b => 90
  | .v => 100
  | .a => 101
  | .u => 102
  | .t => 110
  | .w => 1600
  | .z => 2400

/-- The roles at the larger endpoint of a chord. -/
def incoming : Kind → Bool
  | .b | .t => true
  | _ => false

/-- The four roles used by upper chords. -/
def high : Kind → Bool
  | .u | .w | .z | .t => true
  | _ => false

/-- The chord to which a nonvertex belongs. -/
def owner (s : Slot) : Edge :=
  if incoming s.k then ⟨high s.k, s.j, s.i⟩ else ⟨high s.k, s.i, s.j⟩

/-- Occupancy of a slot by a vertex or a chord of the layout. -/
def Present (n : ℕ) (es : List Edge) (s : Slot) : Prop :=
  if s.k = .v then s.i < n ∧ s.j = s.i else owner s ∈ es

/-- A slot's column, opposite index and orientation are consistent with the spine order. -/
structure Ordered (n : ℕ) (s : Slot) : Prop where
  col : s.i < n
  other : s.j < n
  earlier : incoming s.k = true → s.j < s.i
  later : incoming s.k = false → s.k ≠ .v → s.i < s.j

variable {n : ℕ} {es : List Edge} {s r : Slot}

/-- For a present slot of a valid layout both indices are below `n`, and nonvertex indices have
the order prescribed by the role. -/
theorem ordered (hl : Layout n es) (hs : Present n es s) : Ordered n s := by
  unfold Present at hs
  split at hs
  · obtain ⟨hi, he⟩ := hs
    constructor <;> simp_all [incoming]
  · have := hl.bounds _ hs
    cases h : incoming s.k <;> simp [owner, h] at this <;> constructor <;> grind

/-- Two present slots of a valid layout with the same column and role are equal. -/
theorem unique (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (hi : s.i = r.i) (hk : s.k = r.k) : s = r := by
  rcases s with ⟨k, i, j⟩
  rcases r with ⟨l, a, b⟩
  dsimp at hi hk
  subst l a
  by_cases h : k = .v
  · simp [Present, h] at hs hr
    simp [hs, hr]
  cases hp : incoming k
  · simp only [Present, owner, h, hp, Bool.false_eq_true, ↓reduceIte] at hs hr
    have := hl.source _ hs _ hr rfl rfl
    simpa using this
  · simp only [Present, owner, h, hp, ↓reduceIte] at hs hr
    have := hl.target _ hs _ hr rfl rfl
    simpa using this

/-- Slope of the supporting line. -/
noncomputable def slope (s : Slot) : ℝ := coeff s.k * X s.i

/-- Intercept divided by the common scale used in the integer construction. -/
noncomputable def intercept (s : Slot) : ℝ :=
  match s.k with
  | .b => 50 * X s.j - 90 * X s.i
  | .v => 0
  | .a => 4 * X s.i
  | .u => 8 * X s.i
  | .t => 110 * X s.i - 1200 * X s.j
  | .w => -1493 * X s.i
  | .z => 0

/-- Threshold for the slopes of secants in the dual plane. -/
noncomputable def cut (s : Slot) : ℝ :=
  match s.k with
  | .v => 2
  | .a => -1 - X s.i / (4 * X s.j)
  | .u => -1 - 1 / 1024
  | .z => 1 + 4 * X s.i / X s.j
  | _ => 100

/-- Only `a` and `u` require a slope above the threshold. -/
def lowerCut : Kind → Bool
  | .a | .u => true
  | _ => false

/-- The open half-line for `s` accepts the dual slope `c`. -/
def Accepts (s : Slot) (c : ℝ) : Prop :=
  if lowerCut s.k then cut s < c else c < cut s

/-- Slope of the secant through two dual points. -/
noncomputable def sec (s r : Slot) := (intercept r - intercept s) / (slope r - slope s)

/-- Reversing the endpoints preserves the secant slope by `neg_div_neg_eq`. -/
theorem sec_comm (s r : Slot) : sec s r = sec r s := by
  unfold sec
  rw [← neg_sub (intercept s), ← neg_sub (slope s), neg_div_neg_eq]

/-- For an ordered slot in column `i`, the slope lies between `90 * X i` and `2400 * X i` and
bounds the absolute value of the scaled intercept. -/
theorem envelope (hs : Ordered n s) :
    90 * X s.i ≤ slope s ∧ slope s ≤ 2400 * X s.i ∧
    -slope s ≤ intercept s ∧ intercept s ≤ slope s := by
  have hi := pos s.i
  have hj := pos s.j
  have hm (h : incoming s.k = true) := gap (hs.earlier h)
  cases h : s.k <;> norm_num [slope, coeff, intercept, h, incoming] at hm ⊢ <;>
    constructor <;> first | linarith | (repeat' apply And.intro) <;> linarith

/-- Two ordered slots for the same bound have strictly increasing slopes when their columns are
strictly increasing. -/
theorem slope_lt (hs : Ordered n s) (hr : Ordered n r) (hi : s.i < r.i) : slope s < slope r := by
  linarith [(envelope hs).2.1, (envelope hr).1, pos s.i, gap hi]

/-- Two present slots of a valid layout with equal slopes coincide. -/
theorem slope_inj (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (h : slope s = slope r) : s = r := by
  have h₁ := ordered hl hs
  have h₂ := ordered hl hr
  rcases lt_trichotomy s.i r.i with hi | hi | hi
  · exact ((slope_lt h₁ h₂ hi).ne h).elim
  · apply unique hl hs hr hi
    unfold slope at h
    rw [hi] at h
    have he : coeff s.k = coeff r.k := by
      exact_mod_cast mul_right_cancel₀ (pos r.i).ne' h
    cases hk : s.k <;> cases hl : r.k <;> simp [coeff, hk, hl] at he ⊢
  · exact ((slope_lt h₂ h₁ hi).ne h.symm).elim

/-- Which roles are rejected by the first endpoint within one column. -/
def reject : Kind → Kind → Bool
  | .v, .b | .v, .a | .v, .u | .v, .t | .u, .w | .z, .w => true
  | _, _ => false

private def Test (k l : Kind) (c : ℝ) : Prop :=
  match k with
  | .v => if reject k l then 2 < c else c < 2
  | .a => -1 < c
  | .u => if reject k l then c < -1 - 1 / 1024 else -1 - 1 / 1024 < c
  | .z => if reject k l then 3 / 2 < c else c < 1
  | _ => c < 100

private theorem tested {c : ℝ} {l : Kind} (hs : Ordered n s) (h : Test s.k l c) :
    Accepts s c ↔ reject s.k l = false := by
  have hi := pos s.i
  have hj := pos s.j
  have h₁ : -1 - X s.i / (4 * X s.j) < -1 := by
    exact sub_lt_self _ (by positivity)
  have h₂ : 1 < 1 + 4 * X s.i / X s.j := lt_add_of_pos_right _ (by positivity)
  have h₃ (hk : s.k = .z) : 1 + 4 * X s.i / X s.j < 3 / 2 := by
    have := gap (hs.later (by rw [hk]; rfl) (by simp [hk]))
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hj]
    linarith
  cases hk : s.k <;> cases l <;> simp [hk, Accepts, lowerCut, Test, cut, reject] at h h₃ ⊢ <;>
    linarith

private theorem local_test {i j l : ℕ} {k p : Kind} (h : coeff k < coeff p)
    (hs : Ordered n ⟨k, i, j⟩) (hr : Ordered n ⟨p, i, l⟩) :
    let c := sec ⟨k, i, j⟩ ⟨p, i, l⟩
    Test k p c ∧ Test p k c := by
  have hx := pos i
  have hy := pos j
  have hz := pos l
  have h₁ (ha : incoming k = true) : 4096 * X j ≤ X i := gap (hs.earlier ha)
  have h₂ (ha : incoming p = true) : 4096 * X l ≤ X i := gap (hr.earlier ha)
  have hm : 0 < slope ⟨p, i, l⟩ - slope ⟨k, i, j⟩ :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) hx)
  cases k <;> cases p <;> norm_num [coeff] at h
  all_goals
    simp only [sec, Test, reject, Bool.false_eq_true, ↓reduceIte, div_lt_iff₀ hm, lt_div_iff₀ hm]
    norm_num [slope, coeff, intercept, incoming] at h₁ h₂ ⊢
    (repeat' apply And.intro) <;> linarith

private theorem local_result (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (hi : s.i = r.i) (h : coeff s.k < coeff r.k) :
    (Accepts s (sec s r) ∧ Accepts r (sec s r)) ↔
      reject s.k r.k = false ∧ reject r.k s.k = false := by
  rcases s with ⟨k, i, j⟩
  rcases r with ⟨p, a, l⟩
  dsimp at hi
  subst a
  have hs' := ordered hl hs
  have hr' := ordered hl hr
  have ht := local_test h hs' hr'
  exact and_congr (tested hs' ht.1) (tested hr' ht.2)

/-- Two distinct present slots in the same column of a valid layout both accept their secant
exactly when neither role rejects the other. -/
theorem same_column (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (hne : s ≠ r) (hi : s.i = r.i) :
    (Accepts s (sec s r) ∧ Accepts r (sec s r)) ↔
      reject s.k r.k = false ∧ reject r.k s.k = false := by
  rcases lt_trichotomy (coeff s.k) (coeff r.k) with h | h | h
  · exact local_result hl hs hr hi h
  · exact (hne (slope_inj hl hs hr (by simp [slope, h, hi]))).elim
  · rw [sec_comm, and_comm, local_result hl hr hs hi.symm h, and_comm]

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual
