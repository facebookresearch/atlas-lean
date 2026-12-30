/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Problem
public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Secants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer open rays from a two-page layout

The supporting line for a dual point `(m,b)` is `y = m x + b Q`, where `Q = 1024 · 4096^n`.
Its open ray starts at abscissa `-Q` times the cutoff. The factors of `Q` clear both varying
denominators. The exported formula uses only powers of two, sums and products of naturals,
with subtraction on the exponents alone. Distinct slots present in the same valid layout
have distinct supporting slopes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual

open Book

/-- The integer scale of column `i`. -/
def scale (i : ℕ) : ℕ := 2 ^ (12 * i)

/-- The common multiplier clearing the denominators for a layout on `n` positions. -/
def factor (n : ℕ) : ℕ := 1024 * scale n

/-- The integer intercept before multiplication by the common factor. -/
def offset (s : Slot) : ℕ × ℕ :=
  match s.k with
  | .b => (50 * scale s.j, 90 * scale s.i)
  | .v => (0, 0)
  | .a => (4 * scale s.i, 0)
  | .u => (8 * scale s.i, 0)
  | .t => (110 * scale s.i, 1200 * scale s.j)
  | .w => (0, 1493 * scale s.i)
  | .z => (0, 0)

/-- The integer abscissa of the excluded endpoint. -/
def start (n : ℕ) (s : Slot) : ℕ × ℕ :=
  match s.k with
  | .v => (0, 2 * factor n)
  | .a => (factor n + 256 * scale (n + s.i - s.j), 0)
  | .u => (factor n + scale n, 0)
  | .z => (0, factor n + 4096 * scale (n + s.i - s.j))
  | _ => (0, 100 * factor n)

/-- Assemble an integer ray from a slope, an intercept, the initial abscissa, and a sign. -/
def line (q m : ℕ) (b x : ℕ × ℕ) (left : Bool) : Ray :=
  ((x, (m * x.1 + b.1 * q, m * x.2 + b.2 * q)),
    if left then ((0, 1), (0, m)) else ((1, 0), (m, 0)))

/-- Ray emitted for one slot. -/
def emit (n : ℕ) (s : Slot) : Ray :=
  line (factor n) (coeff s.k * scale s.i) (offset s) (start n s) (lowerCut s.k)

/-- The horizontal component of every emitted direction is nonzero. -/
theorem nonzero (n : ℕ) (s : Slot) : toInt (emit n s).2.1 ≠ 0 := by
  cases h : lowerCut s.k <;> simp [emit, line, h, toInt]

private theorem scale_cast (i : ℕ) : (scale i : ℝ) = X i := by
  unfold scale X
  push_cast
  rw [pow_mul]
  norm_num

private theorem factor_cast (n : ℕ) : (factor n : ℝ) = 1024 * X n := by
  simp [factor, scale_cast]

private theorem factor_pos (n : ℕ) : (0 : ℝ) < factor n := by
  rw [factor_cast]
  exact mul_pos (by norm_num) (pos n)

private theorem scale_quot {n j : ℕ} (hj : j < n) (i : ℕ) :
    (scale (n + i - j) : ℝ) = X n * X i / X j := by
  rw [scale_cast, X, X, X, X, pow_sub₀ _ (by norm_num) (by omega), pow_add, div_eq_mul_inv]

private theorem offset_cast (s : Slot) : (toInt (offset s) : ℝ) = intercept s := by
  cases h : s.k <;> simp [offset, toInt, intercept, h, scale_cast]

private theorem start_cast {n : ℕ} {s : Slot} (h : Ordered n s) :
    (toInt (start n s) : ℝ) = -(factor n : ℝ) * cut s := by
  have hq := scale_quot h.other s.i
  cases hk : s.k <;> simp [start, toInt, cut, hk, hq, scale_cast, factor_cast] <;> ring

private def Sign (s : Slot) : ℝ := if lowerCut s.k then -1 else 1

private theorem parametric {n : ℕ} {s : Slot} (h : Ordered n s) (z : ℝ × ℝ) :
    z ∈ rayPoints (emit n s) ↔ ∃ t : ℝ, 0 < t ∧
      z = (-(factor n : ℝ) * cut s + t * Sign s,
        slope s * (-(factor n : ℝ) * cut s) + intercept s * factor n + t * (Sign s * slope s)) := by
  have h₁ (m q : ℕ) (x b : ℕ × ℕ) :
      (toInt (m * x.1 + b.1 * q, m * x.2 + b.2 * q) : ℝ) =
        m * (toInt x : ℝ) + (toInt b : ℝ) * q := by
    simp [toInt]
    ring
  simp only [rayPoints, Set.mem_ofPred_eq, emit, line, h₁, start_cast h, offset_cast]
  cases hk : lowerCut s.k <;> simp [Sign, hk, slope, toInt, scale_cast]

private theorem on_line {n : ℕ} {s : Slot} (h : Ordered n s) (z : ℝ × ℝ) :
    z ∈ rayPoints (emit n s) ↔ z.2 = slope s * z.1 + intercept s * factor n ∧
      0 < Sign s * (z.1 + factor n * cut s) := by
  rw [parametric h]
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · dsimp only; ring
    · cases hk : lowerCut s.k <;> simp [Sign, hk] <;> linarith
  · rintro ⟨hz, ht⟩
    refine ⟨_, ht, Prod.ext ?_ ?_⟩
    · cases hk : lowerCut s.k <;> simp [Sign, hk]
    · rw [hz]
      cases hk : lowerCut s.k <;> simp [Sign, hk] <;> ring

private theorem abscissa {n : ℕ} {s r : Slot} (hs : Ordered n s) (hr : Ordered n r)
    (hne : slope s ≠ slope r) {z : ℝ × ℝ} (hz : z ∈ rayPoints (emit n s))
    (hz' : z ∈ rayPoints (emit n r)) : z.1 = -(factor n : ℝ) * sec s r := by
  have h₁ := ((on_line hs z).mp hz).1
  have h₂ := ((on_line hr z).mp hz').1
  have hd := sub_ne_zero.mpr hne.symm
  unfold sec
  field_simp
  linarith

private theorem cutoff_iff (s : Slot) (n : ℕ) (c : ℝ) :
    0 < Sign s * (-(factor n : ℝ) * c + factor n * cut s) ↔ Accepts s c := by
  have h := factor_pos n
  cases hk : lowerCut s.k <;>
    simp only [Sign, Accepts, hk, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;>
    constructor <;> intro ht <;> nlinarith

variable {n : ℕ} {es : List Edge} {s r : Slot}

/-- Two present slots of a valid layout are equal if their emitted rays have equal point sets. -/
theorem emit_inj (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (he : rayPoints (emit n s) = rayPoints (emit n r)) : s = r := by
  by_contra h
  have hn : slope s ≠ slope r := fun h' => h (slope_inj hl hs hr h')
  have ha := ordered hl hs
  have hb := ordered hl hr
  have hx (t : ℝ) (ht : 0 < t) : -(factor n : ℝ) * cut s + t * Sign s =
      -(factor n : ℝ) * sec s r := by
    let z := (-(factor n : ℝ) * cut s + t * Sign s,
      slope s * (-(factor n : ℝ) * cut s) + intercept s * factor n + t * (Sign s * slope s))
    have hz : z ∈ rayPoints (emit n s) := (parametric ha z).mpr ⟨t, ht, rfl⟩
    exact abscissa ha hb hn hz (he ▸ hz)
  have ht := hx 1 (by norm_num)
  have hu := hx 2 (by norm_num)
  cases hk : lowerCut s.k <;> simp [Sign, hk] at ht hu <;> linarith

/-- For distinct present slots of a valid layout the emitted open rays intersect exactly when
their slots have no conflict. -/
theorem meet_iff (hl : Layout n es) (hs : Present n es s) (hr : Present n es r) (hne : s ≠ r) :
    (rayPoints (emit n s) ∩ rayPoints (emit n r)).Nonempty ↔ ¬Conflict s r := by
  rw [← accepted hl hs hr hne]
  have ha := ordered hl hs
  have hb := ordered hl hr
  have hn : slope s ≠ slope r := fun h => hne (slope_inj hl hs hr h)
  constructor
  · rintro ⟨z, hz, hz'⟩
    have hx := abscissa ha hb hn hz hz'
    have h₁ := ((on_line ha z).mp hz).2
    have h₂ := ((on_line hb z).mp hz').2
    rw [hx, cutoff_iff] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨hs', hr'⟩
    let x := -(factor n : ℝ) * sec s r
    refine ⟨(x, slope s * x + intercept s * factor n),
      (on_line ha _).mpr ⟨rfl, (cutoff_iff _ _ _).mpr hs'⟩,
      (on_line hb _).mpr ⟨?_, (cutoff_iff _ _ _).mpr hr'⟩⟩
    have hd := sub_ne_zero.mpr hn.symm
    dsimp [x, sec]
    field_simp
    ring

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual
