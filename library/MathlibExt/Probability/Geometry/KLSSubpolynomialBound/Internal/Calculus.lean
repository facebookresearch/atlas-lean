/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellFlow

/-!
# Calculus rules for the localization operator

Linear and chain rules for the drifted backward heat operator, and a maximum principle
starting from an arbitrary point.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

public section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A constant function is regular at every point. -/
lemma regular_const (c : E) (t a : ℝ) : Regular c t (fun _ _ => a) :=
  regular_timeFn c (differentiableAt_const a)

/-- The localization operator of a constant function is `0`. -/
lemma op_const (b : Fin n → ℝ) (c : E) (t a : ℝ) : op b c t (fun _ _ => a) = 0 := by
  rw [op_timeFn b c t (fun _ => a), deriv_const]

/-- A constant multiple of a function that is regular at `(c, t)` is regular there. -/
lemma Regular.const_mul (hu : Regular c t u) (a : ℝ) : Regular c t (fun x s => a * u x s) :=
  (regular_const c t a).mul hu

/-- The localization operator of a constant multiple of a function that is regular at `(c, t)` is
the same multiple of its image. -/
lemma Regular.op_const_mul (hu : Regular c t u) (b : Fin n → ℝ) (a : ℝ) :
    op b c t (fun x s => a * u x s) = a * op b c t u := by
  simpa using hu.op_time_mul b (differentiableAt_const a)

/-- The sum of two functions that are regular at `(c, t)` is regular there. -/
lemma Regular.add (hu : Regular c t u) (hv : Regular c t v) :
    Regular c t (fun x s => u x s + v x s) := by
  simpa using hu.sub (hv.const_mul (-1))

/-- The localization operator of the sum of two functions that are regular at `(c, t)` is the sum of
their images. -/
lemma Regular.op_add (hu : Regular c t u) (hv : Regular c t v) (b : Fin n → ℝ) :
    op b c t (fun x s => u x s + v x s) = op b c t u + op b c t v := by
  have h := hu.op_sub (hv.const_mul (-1)) b
  rw [hv.op_const_mul] at h
  simpa using h

/-- The partial derivatives in space of the difference of two functions that are regular at `(c, t)`
are the differences of their partial derivatives. -/
lemma slopeAt_sub (hu : Regular c t u) (hv : Regular c t v) (i : Fin n) :
    slopeAt c t (fun x s => u x s - v x s) i = slopeAt c t u i - slopeAt c t v i :=
  deriv_sub (hu.space i 0) (hv.space i 0)

variable {φ φ' φ'' : ℝ → ℝ} {S : Set ℝ}

private lemma hasDerivAt_line_comp (hu : Regular c t u) (hS : ∀ x s, u x s ∈ S)
    (h1 : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun r => φ (line u c t i r)) (φ' (line u c t i s) * deriv (line u c t i) s) s :=
  (h1 (line u c t i s) (hS _ _)).comp s (hu.space i s).hasDerivAt

private lemma deriv_line_comp (hu : Regular c t u) (hS : ∀ x s, u x s ∈ S)
    (h1 : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (i : Fin n) :
    deriv (line (fun x s => φ (u x s)) c t i) =
      fun s => φ' (line u c t i s) * deriv (line u c t i) s :=
  funext fun s => (hasDerivAt_line_comp hu hS h1 i s).deriv

/-- If `u` is regular at `(c, t)` with values in `S`, and `φ` has the derivative `φ'` and `φ'` the
derivative `φ''` at the points of `S`, then `φ ∘ u` is regular at `(c, t)`. -/
lemma Regular.comp (hu : Regular c t u) (hS : ∀ x s, u x s ∈ S)
    (h1 : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (h2 : ∀ y ∈ S, HasDerivAt φ' (φ'' y) y) :
    Regular c t (fun x s => φ (u x s)) := by
  refine ⟨((h1 _ (hS c t)).comp t hu.time.hasDerivAt).differentiableAt, fun i s =>
    (hasDerivAt_line_comp hu hS h1 i s).differentiableAt, fun i => ?_⟩
  rw [deriv_line_comp hu hS h1]
  exact ((hasDerivAt_line_comp hu hS h2 i 0).mul (hu.twice i).hasDerivAt).differentiableAt

private lemma Regular.slope_comp (hu : Regular c t u) (hS : ∀ x s, u x s ∈ S)
    (h1 : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (i : Fin n) :
    slopeAt c t (fun x s => φ (u x s)) i = φ' (u c t) * slopeAt c t u i := by
  rw [slopeAt, deriv_line_comp hu hS h1]
  simp only [line_zero, slopeAt]

/-- **Chain rule for the localization operator.** If `u` is regular at `(c, t)` with values in `S`,
and `φ` has the derivative `φ'` and `φ'` the derivative `φ''` at the points of `S`, then the image
of `φ ∘ u` is `φ' (u) (op u) + φ'' (u) / 2 * ∑ᵢ (∂ᵢ u)²`. -/
lemma Regular.op_comp (hu : Regular c t u) (hS : ∀ x s, u x s ∈ S)
    (h1 : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (h2 : ∀ y ∈ S, HasDerivAt φ' (φ'' y) y)
    (b : Fin n → ℝ) :
    op b c t (fun x s => φ (u x s)) =
      φ' (u c t) * op b c t u + φ'' (u c t) / 2 * ∑ i, slopeAt c t u i ^ 2 := by
  unfold op
  rw [mul_add, mul_sum, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  · exact ((h1 _ (hS c t)).comp t hu.time.hasDerivAt).deriv
  refine sum_congr rfl fun i _ => ?_
  rw [hu.slope_comp hS h1, deriv_line_comp hu hS h1]
  have hd : deriv (fun s => φ' (line u c t i s) * deriv (line u c t i) s) 0 = _ :=
    ((hasDerivAt_line_comp hu hS h2 i 0).mul (hu.twice i).hasDerivAt).deriv
  rw [hd]
  simp only [line_zero, slopeAt]
  ring

/-! ### Moving the origin -/

private lemma line_shift (u : E → ℝ → ℝ) (c₀ c : E) (t₀ t : ℝ) (i : Fin n) :
    line (fun x s => u (c₀ + x) (t₀ + s)) c t i = line u (c₀ + c) (t₀ + t) i := by
  funext s
  simp only [line, add_assoc]

private lemma Regular.shift {c₀ : E} {t₀ : ℝ} (hu : Regular (c₀ + c) (t₀ + t) u) :
    Regular c t (fun x s => u (c₀ + x) (t₀ + s)) := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · exact (hu.time.hasDerivAt.comp_const_add t₀ t).differentiableAt
  · rw [line_shift]; exact hu.space i
  · rw [line_shift]; exact hu.twice i

private lemma op_shift (b : Fin n → ℝ) (c₀ : E) (t₀ : ℝ) (u : E → ℝ → ℝ) :
    op b c t (fun x s => u (c₀ + x) (t₀ + s)) = op b (c₀ + c) (t₀ + t) u := by
  unfold op slopeAt
  simp only [line_shift]
  rw [deriv_comp_const_add (f := u (c₀ + c))]

/-- **Maximum principle.** Let `u` be continuous on `ℝⁿ × ℝ` and bounded above on the times
`[t₀, T]`, where `t₀ < T`, with `u ≤ 0` at time `T`. If, at every point with time in `[t₀, T)` where
`u > 0`, the function `u` is regular and its image under the localization operator is nonnegative
for some drift of squared norm at most `M`, then `u ≤ 0` at time `t₀`. -/
theorem max_principle {t₀ T K M : ℝ} (hT : t₀ < T) (hM : 0 ≤ M)
    (hcont : Continuous (fun p : E × ℝ => u p.1 p.2))
    (hup : ∀ x, ∀ s ∈ Icc t₀ T, u x s ≤ K) (hend : ∀ x, u x T ≤ 0)
    (hsub : ∀ x, ∀ s ∈ Ico t₀ T, 0 < u x s → Regular x s u ∧
      ∃ b, (∑ i, b i ^ 2) ≤ M ∧ 0 ≤ op b x s u) (c₀ : E) : u c₀ t₀ ≤ 0 := by
  by_contra! hpos
  have hl : 0 < T - t₀ := sub_pos.mpr hT
  let a := u c₀ t₀ / 4
  have ha : 0 < a := by unfold a; positivity
  let g (s : ℝ) := a * (1 + (T - s) / (T - t₀))
  have hg (s) : HasDerivAt g (-(a / (T - t₀))) s := by
    unfold g
    convert ((((hasDerivAt_id' s).const_sub T).div_const (T - t₀)).const_add 1).const_mul a using 1
    ring
  let w (x : E) (s : ℝ) := u x s - g s
  let w' (x : E) (s : ℝ) := w (c₀ + x) (t₀ + s)
  have hg0 (s : ℝ) (hs : s ≤ T) : a ≤ g s := by
    unfold g
    have : 0 ≤ (T - s) / (T - t₀) := div_nonneg (sub_nonneg.mpr hs) hl.le
    nlinarith
  have hw0 : w' 0 0 = 2 * a := by
    unfold w' w g a
    rw [add_zero, add_zero, div_self hl.ne']
    ring
  refine compare (u := w') (T := T - t₀) (A := K) (M := M) hl hM ?_ ?_ (by rw [hw0]; positivity)
    ?_ ?_
  · have hgc : Continuous g := by unfold g; fun_prop
    exact (hcont.comp (by fun_prop : Continuous fun p : E × ℝ => (c₀ + p.1, t₀ + p.2))).sub
      (hgc.comp (by fun_prop))
  · intro x s hs
    have h1 := hup (c₀ + x) (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := hg0 (t₀ + s) (by linarith [hs.2])
    unfold w' w
    linarith
  · intro x
    have h1 := hend (c₀ + x)
    rw [hw0]
    unfold w' w
    rw [add_sub_cancel]
    linarith [hg0 T le_rfl]
  · intro x s hs hx
    have hs' : t₀ + s ∈ Ico t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := hg0 (t₀ + s) hs'.2.le
    have hu : 0 < u (c₀ + x) (t₀ + s) := by
      have : 0 < u (c₀ + x) (t₀ + s) - g (t₀ + s) := hx
      linarith
    obtain ⟨hr, b, hb, hop⟩ := hsub _ _ hs' hu
    have hgr : Regular (c₀ + x) (t₀ + s) (fun _ r => g r) :=
      regular_timeFn _ (hg _).differentiableAt
    refine ⟨(hr.sub hgr).shift, b, hb, ?_⟩
    rw [op_shift b c₀ t₀ w, show w = fun x s => u x s - (fun _ r => g r) x s from rfl,
      hr.op_sub hgr, op_timeFn, (hg _).deriv]
    have : 0 < a / (T - t₀) := div_pos ha hl
    linarith

end MathlibExt.Probability.ThinShell.Localization
