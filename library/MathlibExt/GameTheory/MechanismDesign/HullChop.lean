/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.HullRaise
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform

@[expose] public section

/-! # Raise, flatten and chop a Lemma 2 curve (a parameter family inspired by Case I.1)

Set `H(q) = interceptHull r c (min q a) - d`. At `q`, `hullChop r a c d` is the minimum of `H(q)`
and `H(a) * (1 - q) / (1 - a)`, with division by zero interpreted as zero.

* `interceptHull_eqOn_of_eq_zero`: for a Lemma 2 curve, raising to the curve's own value `r(0)`
  changes nothing on `[0, 1]`;
* `interceptHull_shape_of_le`: for `r(0) ≤ c ≤ r(a)` the raise has the Lemma 2 shape with the same
  `a`, and its value at `0` is `c`;
* `hullChop_shape`: for `r(0) ≤ c ≤ r(a)` and `d ≤ c`, `hullChop r a c d` has the Lemma 2 shape with
  the same `a`; at `c = r(0)` and `d = 0` it agrees with `r` on `[0, 1]` (`hullChop_eqOn_self`);
* Under the curve assumptions below, let `g = hullChop r a c d`. If `0 ≤ d ≤ interceptHull r c a`,
  then `r(x) ≤ g(x) + d` for every `x ∈ [0, 1]` (`le_hullChop_add`). If also `g` is continuous on
  `[0, 1]` and `c' - d ≤ e`, then `hullChop r a c' d q ≤ interceptHull g e q` for every `q ∈ [0, 1]`
  (`hullChop_le_interceptHull`). Neither comparison requires `r` to be concave.

Here a Lemma 2 curve is continuous and concave on `[0, 1]` with `r(0) ≥ 0`, nondecreasing on
`[0, a]`, and linear from `(a, r(a))` to `(1, 0)`, with `0 < a < 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1, and Lemma 6 (the chop). Lemma 2(2) supplies
the increasing head and affine tail. Case I.1 motivates the raise, and the proof of Lemma 6 gives
the full-intercept chop. The parameter family and the results stated here are derived here.
-/

open Set

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- Set `H(q) = interceptHull r c (min q a) - d`. At `q`, `hullChop r a c d` is the minimum of
`H(q)` and `H(a) * (1 - q) / (1 - a)`, with division by zero interpreted as zero. -/
noncomputable def hullChop (r : ℝ → ℝ) (a c d : ℝ) : ℝ → ℝ :=
  tailor (fun q => flatAfter (interceptHull r c) a q - d) a

/-- For any curve `r` and reals `a, c, d, q`, `hullChop r a c d q` equals `min (interceptHull r
c (min q a) - d) ((interceptHull r c a - d) * (1 - q) / (1 - a))`. -/
theorem hullChop_apply (r : ℝ → ℝ) (a c d q : ℝ) :
    hullChop r a c d q =
      min (interceptHull r c (min q a) - d) ((interceptHull r c a - d) * (1 - q) / (1 - a)) := by
  simp [hullChop, tailor, chord, flatAfter]

section

variable {r : ℝ → ℝ} {a : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
  (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn r (Icc 0 a))
  (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a))
include hr hc h0 ha0 ha1 hmono hlin

/-- **Raising to `r(0)` changes nothing.** Let `r` be concave and continuous on `[0, 1]` with
`r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q) / (1 - a)` on
`[a, 1]`. Then `interceptHull r (r 0)` agrees with `r` on `[0, 1]`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3,
Case I.1. The cited construction motivates this result; the statement for the affine-majorant hull
is derived here. -/
theorem interceptHull_eqOn_of_eq_zero : EqOn (interceptHull r (r 0)) r (Icc 0 1) := by
  intro q hq
  refine le_antisymm ?_ (le_interceptHull hc hq)
  by_contra! hlt
  set e := (interceptHull r (r 0) q - r q) / 3
  have he : 0 < e := by simp only [e]; linarith
  have hab := abs_interceptHull_sub_le hc (c := r 0) (c' := r 0 + e) hq
  have hdiff : |r 0 - (r 0 + e)| = e := by
    rw [show r 0 - (r 0 + e) = -e by ring, abs_neg, abs_of_pos he]
  rw [hdiff] at hab
  have hle := (le_abs_self _).trans hab
  have hup := interceptHull_le_add hr hc h0 ha0 ha1 hmono hlin (c := r 0 + e)
    (lt_add_of_pos_right _ he) hq
  simp only [e] at hle hup
  linarith

/-- **The raise keeps the Lemma 2 shape for `r(0) ≤ c ≤ r(a)`.** Let `r` be concave and
continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q)
= r(a) (1 - q) / (1 - a)` on `[a, 1]`. If `r(0) ≤ c ≤ r(a)`, then `g = interceptHull r c` is
concave and continuous on `[0, 1]`, `g(0) = c ≥ 0`, nondecreasing on `[0, a]`, and linear from
`(a, g(a))` to `(1, 0)`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3,
Case I.1. The cited construction motivates this result; the statement for the affine-majorant hull
is derived here. -/
theorem interceptHull_shape_of_le {c : ℝ} (hc0 : r 0 ≤ c) (hca : c ≤ r a) :
    (ConcaveOn ℝ (Icc 0 1) (interceptHull r c) ∧ ContinuousOn (interceptHull r c) (Icc 0 1) ∧
      0 ≤ interceptHull r c 0 ∧ MonotoneOn (interceptHull r c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull r c q = interceptHull r c a * (1 - q) / (1 - a)) ∧
      interceptHull r c 0 = c := by
  rcases eq_or_lt_of_le hc0 with he | hs
  · subst he
    have eq := interceptHull_eqOn_of_eq_zero hr hc h0 ha0 ha1 hmono hlin
    have hz := eq (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    have ha := eq (show a ∈ Icc 0 1 from ⟨ha0.le, ha1.le⟩)
    refine ⟨⟨hr.congr eq.symm, hc.congr eq, hz.symm ▸ h0, ?_, ?_⟩, hz⟩
    · intro x hx y hy hxy
      rw [eq ⟨hx.1, hx.2.trans ha1.le⟩, eq ⟨hy.1, hy.2.trans ha1.le⟩]
      exact hmono hx hy hxy
    · intro q hq
      rw [eq ⟨ha0.le.trans hq.1, hq.2⟩, ha]
      exact hlin q hq
  · have hpk : 0 ≤ r a := h0.trans (hmono ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le)
    have hint : c ≤ supportIntercept r a := by
      rw [supportIntercept_eq_of_linear hr hc h0 ha0 ha1 hmono hlin ⟨le_rfl, ha1⟩]
      refine hca.trans ?_
      apply (le_div_iff₀ (sub_pos.mpr ha1)).2
      nlinarith [mul_nonneg hpk ha0.le]
    exact ⟨interceptHull_shape hr hc h0 ha0 ha1 hmono hlin ⟨ha0, ha1⟩ hs hint hca,
      interceptHull_zero hc hs⟩

/-- **Raising and chopping keep the Lemma 2 shape.** Let `r` be concave and continuous on `[0,
1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q) / (1
- a)` on `[a, 1]`. If `r(0) ≤ c ≤ r(a)` and `d ≤ c`, then `g = hullChop r a c d` is concave and
continuous on `[0, 1]`, `g(0) = c - d ≥ 0`, nondecreasing on `[0, a]`, and linear from `(a,
g(a))` to `(1, 0)`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3,
Case I.1, and Lemma 6. The cited construction motivates this result; the statement for the
affine-majorant hull is derived here. -/
theorem hullChop_shape {c d : ℝ} (hc0 : r 0 ≤ c) (hca : c ≤ r a) (hdc : d ≤ c) :
    ConcaveOn ℝ (Icc 0 1) (hullChop r a c d) ∧ ContinuousOn (hullChop r a c d) (Icc 0 1) ∧
      hullChop r a c d 0 = c - d ∧ 0 ≤ hullChop r a c d 0 ∧
      MonotoneOn (hullChop r a c d) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, hullChop r a c d q = hullChop r a c d a * (1 - q) / (1 - a) := by
  obtain ⟨⟨hhc, hhcont, -, hhmono, -⟩, hz⟩ :=
    interceptHull_shape_of_le hr hc h0 ha0 ha1 hmono hlin hc0 hca
  set g : ℝ → ℝ := fun q => flatAfter (interceptHull r c) a q - d
  have hg : ConcaveOn ℝ (Icc 0 1) g :=
    (concaveOn_flatAfter hhc ha0.le ha1.le hhmono).sub (convexOn_const d (convex_Icc 0 1))
  have hgc : ContinuousOn g (Icc 0 1) :=
    (continuousOn_flatAfter hhcont ha0.le ha1.le).sub continuousOn_const
  have hge : d ≤ interceptHull r c a := by
    refine hdc.trans ?_
    conv_lhs => rw [← hz]
    exact hhmono ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le
  have hg1 : 0 ≤ g 1 := by
    simp only [g, flatAfter, min_eq_right ha1.le]
    exact sub_nonneg.mpr hge
  have hleft {x : ℝ} (hx : x ∈ Icc 0 a) : tailor g a x = interceptHull r c x - d := by
    rw [tailor_eq_of_le hg hg1 ha1 hx.1 hx.2]
    simp only [g, flatAfter, min_eq_left hx.2]
  have h00 : hullChop r a c d 0 = c - d := by
    change tailor g a 0 = c - d
    rw [hleft ⟨le_rfl, ha0.le⟩, hz]
  change ConcaveOn ℝ (Icc 0 1) (tailor g a) ∧ ContinuousOn (tailor g a) (Icc 0 1) ∧
    hullChop r a c d 0 = c - d ∧ 0 ≤ hullChop r a c d 0 ∧ MonotoneOn (tailor g a) (Icc 0 a) ∧
    ∀ q ∈ Icc a 1, tailor g a q = tailor g a a * (1 - q) / (1 - a)
  refine ⟨concaveOn_tailor hg a, continuousOn_tailor hgc a, h00, ?_, ?_, ?_⟩
  · rw [h00]; exact sub_nonneg.mpr hdc
  · intro x hx y hy hxy
    rw [hleft hx, hleft hy]
    exact sub_le_sub_right (hhmono hx hy hxy) d
  · intro q hq
    have ha : tailor g a a = g a := tailor_eq_of_le hg hg1 ha1 ha0.le le_rfl
    rw [tailor_eq_of_ge hg hg1 ha0.le ha1 hq.1 hq.2, chord, ha]

/-- **At `c = r(0)` and `d = 0` the family member is `r`.** Let `r` be concave and continuous on
`[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q)
/ (1 - a)` on `[a, 1]`. Then `hullChop r a (r 0) 0` agrees with `r` on `[0, 1]`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3,
Case I.1. The cited construction motivates this result; the statement for the affine-majorant hull
is derived here. -/
theorem hullChop_eqOn_self : EqOn (hullChop r a (r 0) 0) r (Icc 0 1) := by
  have eq := interceptHull_eqOn_of_eq_zero hr hc h0 ha0 ha1 hmono hlin
  intro q hq
  simp only [hullChop, tailor, chord, flatAfter, sub_zero]
  have hqa : min q a ∈ Icc (0 : ℝ) 1 := ⟨le_min hq.1 ha0.le, (min_le_right _ _).trans ha1.le⟩
  have haa : min a a = a := min_self a
  rw [eq hqa, haa, eq ⟨ha0.le, ha1.le⟩]
  rcases le_total q a with hqa' | haq
  · rw [min_eq_left hqa']
    refine min_eq_left ?_
    have hpk : 0 ≤ r a := h0.trans (hmono ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le)
    have hrq : r q ≤ r a := hmono ⟨hq.1, hqa'⟩ ⟨ha0.le, le_rfl⟩ hqa'
    rw [le_div_iff₀ (sub_pos.mpr ha1)]
    nlinarith [mul_nonneg hpk (sub_nonneg.mpr hqa')]
  · rw [min_eq_right haq, ← hlin q ⟨haq, hq.2⟩]
    refine min_eq_right ?_
    have hpk : 0 ≤ r a := h0.trans (hmono ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le)
    rw [hlin q ⟨haq, hq.2⟩, div_le_iff₀ (sub_pos.mpr ha1)]
    nlinarith [mul_nonneg hpk (sub_nonneg.mpr haq)]

omit hr in
/-- **Undoing the chop.** Let `r` be concave and continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a
∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q) / (1 - a)` on `[a, 1]`. If `0 ≤ d
≤ interceptHull r c a` and `x ∈ [0, 1]`, then `r(x) ≤ hullChop r a c d x + d`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3,
Case I.1. The cited construction motivates this result; the statement for the affine-majorant hull
is derived here. -/
theorem le_hullChop_add {c d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ interceptHull r c a) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    r x ≤ hullChop r a c d x + d := by
  have h1a : 0 < 1 - a := by linarith [ha1]
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have hHa : r a ≤ interceptHull r c a := le_interceptHull hc haI
  have hra0 : 0 ≤ r a := h0.trans (hmono ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le)
  rw [hullChop_apply]
  rcases le_total x a with hxa | hxa
  · rw [min_eq_left hxa]
    have ht : 1 ≤ (1 - x) / (1 - a) := by rw [le_div_iff₀ h1a]; linarith
    have hrx : r x ≤ r a := hmono ⟨hx.1, hxa⟩ ⟨ha0.le, le_rfl⟩ hxa
    have h2 : interceptHull r c a ≤ (interceptHull r c a - d) * (1 - x) / (1 - a) + d := by
      rw [mul_div_assoc]; nlinarith
    have := le_interceptHull (c := c) hc hx
    rw [← min_add_add_right]
    exact le_min (by linarith) (by linarith)
  · rw [min_eq_right hxa]
    set t := (1 - x) / (1 - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.2]) h1a.le
    have ht1 : t ≤ 1 := by rw [div_le_one h1a]; linarith
    have hrx : r x = r a * t := by rw [hlin x ⟨hxa, hx.2⟩]; simp only [t]; ring
    rw [← min_add_add_right, mul_div_assoc]
    refine le_min ?_ ?_
    · rw [hrx]; nlinarith
    · rw [hrx]; nlinarith [mul_nonneg hd0 (sub_nonneg.mpr ht1)]

omit hr in
/-- **The family member with a raised intercept lies below the raise of the family member.** Let
`r` be concave and continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on
`[0, a]`, and `r(q) = r(a) (1 - q) / (1 - a)` on `[a, 1]`. If `0 ≤ d ≤ interceptHull r c a`, `g
= hullChop r a c d` is continuous on `[0, 1]`, and `c' - d ≤ e`, then `hullChop r a c' d q ≤
interceptHull g e q` for every `q ∈ [0, 1]`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3,
Case I.1. The cited construction motivates this result; the statement for the affine-majorant hull
is derived here. -/
theorem hullChop_le_interceptHull {c d c' e : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ interceptHull r c a)
    (hgc : ContinuousOn (hullChop r a c d) (Icc 0 1)) (he : c' - d ≤ e) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : hullChop r a c' d q ≤ interceptHull (hullChop r a c d) e q := by
  have h1a : 0 < 1 - a := by linarith [ha1]
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  refine le_csInf ((interceptMajorants_nonempty hgc e).image _) ?_
  rintro _ ⟨ℓ, hℓ, rfl⟩
  -- `ℓ + d` is a majorant of `r` with intercept at least `c'`
  have hmaj : (ℓ.1, ℓ.2 + d) ∈ interceptMajorants r c' := by
    refine ⟨by linarith [hℓ.1], fun x hx => ?_⟩
    have := hℓ.2 x hx
    have := le_hullChop_add hc h0 ha0 ha1 hmono hlin hd0 hd hx
    simp only; linarith
  have hline : ∀ x ∈ Icc (0 : ℝ) 1, interceptHull r c' x - d ≤ ℓ.1 * x + ℓ.2 := fun x hx => by
    have := interceptHull_le_line hx hmaj; simp only at this; linarith
  -- `ℓ(1) ≥ g(1) = 0`
  have hg1 : hullChop r a c d 1 = 0 := by
    rw [hullChop_apply, min_eq_right ha1.le]
    have : interceptHull r c a - d ≥ 0 := by linarith
    simp only [sub_self, mul_zero, zero_div]
    exact min_eq_right this
  have hℓ1 : 0 ≤ ℓ.1 * 1 + ℓ.2 := by
    have := hℓ.2 1 ⟨zero_le_one, le_rfl⟩; rw [hg1] at this; exact this
  simp only
  rw [hullChop_apply]
  rcases le_total q a with hqa | hqa
  · rw [min_eq_left hqa]
    exact (min_le_left _ _).trans (hline q hq)
  · refine (min_le_right _ _).trans ?_
    set t := (1 - q) / (1 - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hq.2]) h1a.le
    have ht1 : t ≤ 1 := by rw [div_le_one h1a]; linarith
    have hqt : q = t * a + (1 - t) * 1 := by simp only [t]; field_simp; ring
    have ha := hline a haI
    rw [mul_div_assoc]
    change (interceptHull r c' a - d) * t ≤ ℓ.1 * q + ℓ.2
    rw [hqt]
    nlinarith

end

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
