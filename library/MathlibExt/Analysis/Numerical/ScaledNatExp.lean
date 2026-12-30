/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.ScaledNat
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-point bounds for the exponential function

On natural numbers read at scale `2 ^ 30` (`MathlibExt.Analysis.Numerical.ScaledNat`), the
evaluators `ScaledNat.expUb` and `ScaledNat.expLb` bound `Real.exp x` from above for
`0 ≤ x ≤ toReal a` with `x ≤ 256`, and from below for `toReal a ≤ x`, by halving the argument
at most eight times and squaring a Taylor polynomial (Mathlib's `Real.exp_bound` and
`Real.sum_le_exp_of_nonneg`); `ScaledNat.expm1DivUb` bounds `(Real.exp x - 1) / x`, read as `1`
at `x = 0`, for `0 ≤ x ≤ toReal a ≤ 256`. The evaluators compute on natural numbers only, so
concrete bounds follow by `decide +kernel`. Unlike the rational interval
`Certified.expInterval`, which encloses `exp q` for rational `|q| ≤ 1`, these bounds hold for
real arguments up to `256` with fixed-size numbers.
-/

@[expose] public section

namespace ScaledNat

namespace Internal

/-- The scaled value of `1 / 4`. -/
def qtrScale : ℕ := 268435456

/-- The scaled value of `1 / 2`. -/
def halfScale : ℕ := 536870912

/-- Rounded-up square. -/
def sqUp (a : ℕ) : ℕ := letVal a fun x => mulUp x x

/-- Rounded-down square. -/
def sqDown (a : ℕ) : ℕ := letVal a fun x => mulDown x x

/-- Upper evaluator of `exp`: halve at most `k` times to `≤ 1/4`, then a degree-5 Taylor bound. -/
def expUbAux : ℕ → ℕ → ℕ
  | 0, y =>
      letVal y fun y =>
      letVal (sqUp y) fun y2 =>
      letVal (mulUp y2 y) fun y3 =>
      letVal (sqUp y2) fun y4 =>
      letVal (mulUp y4 y) fun y5 =>
      scale + y + (y2 + 1) / 2 + (y3 + 5) / 6 + (y4 + 23) / 24 + (y5 + 99) / 100
  | k + 1, a =>
      letVal a fun a =>
      match a.ble qtrScale with
      | true => expUbAux 0 a
      | false => sqUp (expUbAux k ((a + 1) / 2))

/-- Lower evaluator of `exp`: halve at most `k` times to `≤ 1/2`, then a degree-4 Taylor sum. -/
def expLbAux : ℕ → ℕ → ℕ
  | 0, y =>
      letVal y fun y =>
      letVal (sqDown y) fun y2 =>
      letVal (mulDown y2 y) fun y3 =>
      letVal (sqDown y2) fun y4 =>
      scale + y + y2 / 2 + y3 / 6 + y4 / 24
  | k + 1, a =>
      letVal a fun a =>
      match a.ble halfScale with
      | true => expLbAux 0 a
      | false => sqDown (expLbAux k (a / 2))

private lemma exp_taylor5_ub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 100 := by
  have h := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; exact hy1) (n := 5) (by decide)
  rw [abs_of_nonneg hy0] at h
  have h1 := (abs_le.mp h).2
  have hsum : ∑ m ∈ Finset.range 5, y ^ m / (m.factorial : ℝ) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  have hfac : ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ) : ℝ) = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hfac] at h1
  linarith

private lemma exp_taylor4_lb {y : ℝ} (hy0 : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy0 5
  have hsum : ∑ m ∈ Finset.range 5, y ^ m / (m.factorial : ℝ) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma expLbAux_ge_scale : ∀ (k a : ℕ), scale ≤ expLbAux k a
  | 0, a => by unfold expLbAux; simp only [letVal_eq]; omega
  | k + 1, a => by
      unfold expLbAux
      rw [letVal_eq]
      cases a.ble halfScale
      · simp only [sqDown, letVal_eq]; unfold mulDown
        have h1 := expLbAux_ge_scale k (a / 2)
        have h2 := Nat.mul_le_mul h1 h1
        exact (Nat.le_div_iff_mul_le scale_pos).mpr h2
      · simp only; unfold expLbAux; simp only [letVal_eq]; omega

end Internal

/-- Upper evaluator of `exp`: `Real.exp x ≤ toReal (expUb a)` if `0 ≤ x ≤ toReal a`, `x ≤ 256`. -/
def expUb (a : ℕ) : ℕ := Internal.expUbAux 8 a

/-- Lower evaluator of `exp`: `toReal (expLb a) ≤ Real.exp x` if `toReal a ≤ x`. -/
def expLb (a : ℕ) : ℕ := Internal.expLbAux 8 a

/-- An upper bound on `(exp x - 1) / x`, read as `1` at `x = 0`, for `0 ≤ x ≤ toReal a ≤ 256`. -/
def expm1DivUb : ℕ → ℕ
  | 0 => scale
  | a' + 1 =>
      let a := a' + 1
      match a.ble scale with
      | true =>
          letVal (mulUp a a) fun a2 =>
          letVal (mulUp a2 a) fun a3 =>
          letVal (mulUp a2 a2) fun a4 =>
          scale + (a + 1) / 2 + (a2 + 5) / 6 + (a3 + 23) / 24 + (a4 + 99) / 100
      | false => divUp (expUb a - scale) a

namespace Internal

private lemma expUbAux_zero_sound {y : ℝ} {a : ℕ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ha : y ≤ toReal a) :
    Real.exp y ≤ toReal (expUbAux 0 a) := by
  have hT := exp_taylor5_ub hy0 hy1
  let a2 := mulUp a a
  let a3 := mulUp a2 a
  let a4 := mulUp a2 a2
  let a5 := mulUp a4 a
  have hy2 : y ^ 2 ≤ toReal a2 := by rw [sq]; exact mul_le_toReal_mulUp ha hy0 ha
  have hy3 : y ^ 3 ≤ toReal a3 := by
    rw [show y ^ 3 = y ^ 2 * y by ring]
    exact mul_le_toReal_mulUp hy2 hy0 ha
  have hy4 : y ^ 4 ≤ toReal a4 := by
    rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
    exact mul_le_toReal_mulUp hy2 (sq_nonneg y) hy2
  have hy5 : y ^ 5 ≤ toReal a5 := by
    rw [show y ^ 5 = y ^ 4 * y by ring]
    exact mul_le_toReal_mulUp hy4 hy0 ha
  have h2 : y ^ 2 / 2 ≤ toReal ((a2 + 1) / 2) := toReal_div_ceil_le (d := 2) hy2
  have h3 : y ^ 3 / 6 ≤ toReal ((a3 + 5) / 6) := toReal_div_ceil_le (d := 6) hy3
  have h4 : y ^ 4 / 24 ≤ toReal ((a4 + 23) / 24) := toReal_div_ceil_le (d := 24) hy4
  have h5 : y ^ 5 / 100 ≤ toReal ((a5 + 99) / 100) := toReal_div_ceil_le (d := 100) hy5
  refine le_trans hT ?_
  have hdef : expUbAux 0 a =
      scale + a + (a2 + 1) / 2 + (a3 + 5) / 6 + (a4 + 23) / 24 + (a5 + 99) / 100 := by
    unfold expUbAux sqUp; simp only [letVal_eq]; rfl
  rw [hdef, toReal_add, toReal_add, toReal_add, toReal_add, toReal_add, toReal_scale]
  linarith

private lemma expUbAux_sound : ∀ (k : ℕ) {x : ℝ} {a : ℕ},
    0 ≤ x → x ≤ toReal a → x ≤ (2 : ℝ) ^ k → Real.exp x ≤ toReal (expUbAux k a)
  | 0, x, a, hx0, hxa, hx1 => by
      simp only [pow_zero] at hx1
      exact expUbAux_zero_sound hx0 hx1 hxa
  | k + 1, x, a, hx0, hxa, hxk => by
      unfold expUbAux
      rw [letVal_eq]
      cases hb : a.ble qtrScale
      · simp only [sqUp, letVal_eq]
        have hx20 : 0 ≤ x / 2 := by linarith
        have hx2a : x / 2 ≤ toReal ((a + 1) / 2) := toReal_div_ceil_le (d := 2) hxa
        have hx2k : x / 2 ≤ (2 : ℝ) ^ k := by rw [pow_succ] at hxk; linarith
        have ih := expUbAux_sound k hx20 hx2a hx2k
        have hexp : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]
        exact mul_le_toReal_mulUp ih (le_of_lt (Real.exp_pos _)) ih
      · simp only
        have haq : a ≤ qtrScale := Nat.le_of_ble_eq_true hb
        have hq1 : toReal a ≤ 1 := by
          unfold toReal
          rw [div_le_one cast_scale_pos]
          have : a ≤ scale := le_trans haq (by unfold qtrScale scale; decide)
          exact_mod_cast this
        exact expUbAux_zero_sound hx0 (le_trans hxa hq1) hxa

private lemma expLbAux_zero_sound {y : ℝ} {a : ℕ}
    (hy0 : 0 ≤ y) (ha : toReal a ≤ y) :
    toReal (expLbAux 0 a) ≤ Real.exp y := by
  have hT := exp_taylor4_lb hy0
  let a2 := mulDown a a
  let a3 := mulDown a2 a
  let a4 := mulDown a2 a2
  have hy2 : toReal a2 ≤ y ^ 2 := by rw [sq]; exact toReal_mulDown_le_mul ha ha
  have hy3 : toReal a3 ≤ y ^ 3 := by
    rw [show y ^ 3 = y ^ 2 * y by ring]
    exact toReal_mulDown_le_mul hy2 ha
  have hy4 : toReal a4 ≤ y ^ 4 := by
    rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
    exact toReal_mulDown_le_mul hy2 hy2
  have h2 : toReal (a2 / 2) ≤ y ^ 2 / 2 := toReal_div_floor_le (d := 2) hy2
  have h3 : toReal (a3 / 6) ≤ y ^ 3 / 6 := toReal_div_floor_le (d := 6) hy3
  have h4 : toReal (a4 / 24) ≤ y ^ 4 / 24 := toReal_div_floor_le (d := 24) hy4
  refine le_trans ?_ hT
  have hdef : expLbAux 0 a = scale + a + a2 / 2 + a3 / 6 + a4 / 24 := by
    unfold expLbAux sqDown; simp only [letVal_eq]; rfl
  rw [hdef, toReal_add, toReal_add, toReal_add, toReal_add, toReal_scale]
  linarith

private lemma expLbAux_sound : ∀ (k : ℕ) {x : ℝ} {a : ℕ},
    0 ≤ x → toReal a ≤ x → toReal (expLbAux k a) ≤ Real.exp x
  | 0, x, a, hx0, hax => expLbAux_zero_sound hx0 hax
  | k + 1, x, a, hx0, hax => by
      unfold expLbAux
      rw [letVal_eq]
      cases hb : a.ble halfScale
      · simp only [sqDown, letVal_eq]
        have hx20 : 0 ≤ x / 2 := by linarith
        have hx2a : toReal (a / 2) ≤ x / 2 := toReal_div_floor_le (d := 2) hax
        have ih := expLbAux_sound k hx20 hx2a
        have hexp : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]
        exact toReal_mulDown_le_mul ih ih
      · simp only
        exact expLbAux_zero_sound hx0 hax

end Internal

/-- If `0 ≤ x ≤ toReal a` and `x ≤ 256`, then `Real.exp x ≤ toReal (expUb a)`. -/
theorem exp_le_toReal_expUb {x : ℝ} {a : ℕ}
    (hx0 : 0 ≤ x) (hxa : x ≤ toReal a) (hx256 : x ≤ 256) :
    Real.exp x ≤ toReal (expUb a) :=
  Internal.expUbAux_sound 8 hx0 hxa (by norm_num; exact hx256)

/-- If `toReal a ≤ x`, then `toReal (expLb a) ≤ Real.exp x`. -/
theorem toReal_expLb_le_exp {x : ℝ} {a : ℕ}
    (hax : toReal a ≤ x) :
    toReal (expLb a) ≤ Real.exp x :=
  Internal.expLbAux_sound 8 (le_trans (toReal_nonneg a) hax) hax

/-- If `0 ≤ x ≤ toReal a ≤ 256`, `(exp x - 1) / x` (`1` at `x = 0`) `≤ toReal (expm1DivUb a)`. -/
theorem expm1_div_le_toReal_expm1DivUb {x : ℝ} {a : ℕ}
    (hx0 : 0 ≤ x) (hxa : x ≤ toReal a) (ha256 : toReal a ≤ 256) :
    (if x = 0 then (1 : ℝ) else (Real.exp x - 1) / x) ≤ toReal (expm1DivUb a) := by
  cases a with
  | zero =>
      have hx : x = 0 := le_antisymm (by simpa [toReal] using hxa) hx0
      simp [hx, expm1DivUb, toReal_scale]
  | succ a' =>
      set a := a' + 1
      have ha_pos : 0 < toReal a :=
        div_pos (Nat.cast_pos.mpr (Nat.succ_pos a')) cast_scale_pos
      cases hb : a.ble scale
      · have hdef : expm1DivUb a = divUp (expUb a - scale) a := by
          change (match a.ble scale with | true => _ | false => divUp (expUb a - scale) a) = _
          rw [hb]
        rw [hdef]
        have hmono : (if x = 0 then (1 : ℝ) else (Real.exp x - 1) / x) ≤
            (Real.exp (toReal a) - 1) / toReal a := by
          split_ifs with hx
          · have h1 := Real.add_one_le_exp (toReal a)
            rw [le_div_iff₀ ha_pos]; linarith
          · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
            rcases lt_or_eq_of_le hxa with hlt | rfl
            · have hconv := convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ x)
                (Set.mem_univ (toReal a)) (ne_of_gt hxpos) (ne_of_gt ha_pos) (le_of_lt hlt)
              simpa [Real.exp_zero] using hconv
            · exact le_rfl
        refine le_trans hmono ?_
        have hexp : Real.exp (toReal a) ≤ toReal (expUb a) :=
          exp_le_toReal_expUb (le_of_lt ha_pos) le_rfl ha256
        have hge : scale ≤ expUb a := by
          have h1 : (1 : ℝ) ≤ toReal (expUb a) :=
            le_trans (Real.one_le_exp (le_of_lt ha_pos)) hexp
          unfold toReal at h1
          rw [one_le_div cast_scale_pos] at h1
          exact_mod_cast h1
        have hnum : Real.exp (toReal a) - 1 ≤ toReal (expUb a - scale) := by
          unfold toReal at hexp ⊢
          rw [Nat.cast_sub hge, sub_div, div_self (ne_of_gt cast_scale_pos)]
          linarith
        exact div_le_toReal_divUp hnum
          (Nat.succ_pos a') le_rfl
      · let a2 := mulUp a a
        let a3 := mulUp a2 a
        let a4 := mulUp a2 a2
        have hdef : expm1DivUb a =
            scale + (a + 1) / 2 + (a2 + 5) / 6 + (a3 + 23) / 24 + (a4 + 99) / 100 := by
          change (match a.ble scale with | true => _ | false => _) = _
          rw [hb]; simp only [letVal_eq]; rfl
        rw [hdef]
        have hale : a ≤ scale := Nat.le_of_ble_eq_true hb
        have ha1 : toReal a ≤ 1 := by
          unfold toReal; rw [div_le_one cast_scale_pos]; exact_mod_cast hale
        have hx1 : x ≤ 1 := le_trans hxa ha1
        have hbound : (if x = 0 then (1 : ℝ) else (Real.exp x - 1) / x) ≤
            1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 100 := by
          split_ifs with hx
          · subst hx; norm_num
          · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
            have hT := Internal.exp_taylor5_ub hx0 hx1
            rw [div_le_iff₀ hxpos]
            have hmul : (1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 100) * x =
                x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by ring
            linarith
        refine le_trans hbound ?_
        have hx2 : x ^ 2 ≤ toReal a2 := by rw [sq]; exact mul_le_toReal_mulUp hxa hx0 hxa
        have hx3 : x ^ 3 ≤ toReal a3 := by
          rw [show x ^ 3 = x ^ 2 * x by ring]
          exact mul_le_toReal_mulUp hx2 hx0 hxa
        have hx4 : x ^ 4 ≤ toReal a4 := by
          rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
          exact mul_le_toReal_mulUp hx2 (sq_nonneg x) hx2
        have h1 : x / 2 ≤ toReal ((a + 1) / 2) :=
          toReal_div_ceil_le (d := 2) hxa
        have h2 : x ^ 2 / 6 ≤ toReal ((a2 + 5) / 6) :=
          toReal_div_ceil_le (d := 6) hx2
        have h3 : x ^ 3 / 24 ≤ toReal ((a3 + 23) / 24) :=
          toReal_div_ceil_le (d := 24) hx3
        have h4 : x ^ 4 / 100 ≤ toReal ((a4 + 99) / 100) :=
          toReal_div_ceil_le (d := 100) hx4
        rw [toReal_add, toReal_add, toReal_add, toReal_add, toReal_scale]
        linarith

/-- `scale ≤ expLb a`, that is `1 ≤ toReal (expLb a)`. -/
theorem scale_le_expLb (a : ℕ) : scale ≤ expLb a :=
  Internal.expLbAux_ge_scale 8 a

end ScaledNat
