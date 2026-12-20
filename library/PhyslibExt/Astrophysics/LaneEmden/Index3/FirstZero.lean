/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The first zero of the index-three Lane–Emden equation

Every solution of `θ'' + (2/r) θ' + θ³ = 0` that starts positive at the centre has a
finite first zero.

## i. Overview

With the mass variable `m r = -r² θ' r` the equation becomes the first-order system

  `θ' = -m / r²`,   `m' = r² θ³`.

No solution of this system stays positive on all of `(0, ∞)`; nothing is assumed at
`r = 0`. The argument is elementary and uses no integrals:

1. `m` is monotone on `(0, ∞)`, since `m' ≥ 0`.
2. If `m ≤ 0` everywhere, `θ` is nondecreasing, so `m' ≥ θ(1)³ > 0` on `[1, ∞)` and `m`
   becomes positive, a contradiction.
3. Otherwise `m r₀ > 0`. For `r ≥ r₀` the map `s ↦ θ s - m r / s` is antitone on
   `[r, 2r]`; with `θ (2r) > 0` this gives `m r ≤ 2 r θ r`, hence `m' ≥ m³ / (8 r)`.
4. `F r = (m r ^ 2)⁻¹ + log r / 4` is then antitone on `[r₀, ∞)`, while
   `F r > log r / 4 → ∞`, a contradiction.

With the intermediate value theorem this gives the first zero of a solution that is
continuous at the centre with `θ 0 > 0`.

## ii. Key results

- `LaneEmden3.exists_first_zero` : a solution on `(0, ∞)`, right-continuous at `0` with
  `θ 0 > 0`, has a first zero `ξ > 0` and is positive on `[0, ξ)`.

## iii. Table of contents

- A. The mass form: no positive solution on `(0, ∞)`
- B. The second-order form and the first zero

## iv. References

- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of
  Chicago Press (1939), Chapter IV: polytropes of index `n < 5` have a finite radius.
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University
  (2011), §4.1: the first zero of the Lane–Emden function is the stellar surface.

The statement is classical; the proof above is written for this library.
-/

@[expose] public section

open Real Set

namespace LaneEmden3

/-!

## A. The mass form: no positive solution on `(0, ∞)`

-/

/-- No pair `(θ, m)` with `θ' = -m / r²`, `m' = r² θ³` and `θ > 0` on all of `(0, ∞)`
exists. -/
lemma no_global_positive (θ m : ℝ → ℝ)
    (hθ : ∀ r, 0 < r → HasDerivAt θ (-(m r) / r ^ 2) r)
    (hm : ∀ r, 0 < r → HasDerivAt m (r ^ 2 * θ r ^ 3) r)
    (hpos : ∀ r, 0 < r → 0 < θ r) : False := by
  -- Step 1: `m` monotone on `(0, ∞)`.
  have hmono : MonotoneOn m (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun r => r ^ 2 * θ r ^ 3)
    · intro x hx
      exact (hm x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hm x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have := hpos x hx
      positivity
  by_cases hcase : ∃ r₀, 0 < r₀ ∧ 0 < m r₀
  · obtain ⟨r₀, hr₀, hmr₀⟩ := hcase
    have hmpos : ∀ r, r₀ ≤ r → 0 < m r := fun r hr =>
      lt_of_lt_of_le hmr₀ (hmono hr₀ (lt_of_lt_of_le hr₀ hr) hr)
    -- Step 3: `m r ≤ 2 r θ r` for `r ≥ r₀`.
    have hkey : ∀ r, r₀ ≤ r → m r ≤ 2 * r * θ r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
      have hanti : AntitoneOn (fun s => θ s - m r * s⁻¹) (Icc r (2 * r)) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r (2 * r))
          (f' := fun s => -(m s) / s ^ 2 - m r * (-(s ^ 2)⁻¹))
        · intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le hr0 hx.1
          exact (((hθ x hx0).sub ((hasDerivAt_inv hx0.ne').const_mul (m r)))).continuousAt
            |>.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := lt_trans hr0 hx.1
          exact ((hθ x hx0).sub ((hasDerivAt_inv hx0.ne').const_mul (m r))).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := lt_trans hr0 hx.1
          have hmx : m r ≤ m x := hmono hr0 hx0 hx.1.le
          have hx2 : 0 < x ^ 2 := by positivity
          have : -(m x) / x ^ 2 - m r * (-(x ^ 2)⁻¹) = (m r - m x) / x ^ 2 := by
            field_simp
            ring
          rw [this]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hx2.le
      have hle := hanti ⟨le_refl r, by linarith⟩ ⟨by linarith, le_refl (2 * r)⟩
        (by linarith : r ≤ 2 * r)
      simp only at hle
      have h2r := hpos (2 * r) (by linarith)
      have e1 : m r * (2 * r)⁻¹ * (2 * r) = m r := by field_simp
      have e2 : m r * r⁻¹ * (2 * r) = 2 * m r := by field_simp
      have hmul := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 2 * r)
      nlinarith [mul_pos h2r hr0]
    -- Step 4: `F` antitone on `[r₀, ∞)`.
    let F : ℝ → ℝ := fun r => (m r ^ 2)⁻¹ + Real.log r / 4
    have hFderiv : ∀ r, r₀ ≤ r → HasDerivAt F
        (-((2 : ℕ) * m r ^ (2 - 1) * (r ^ 2 * θ r ^ 3)) / (m r ^ 2) ^ 2 + r⁻¹ / 4) r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
      have hm2 : m r ^ 2 ≠ 0 := by have := hmpos r hr; positivity
      exact (((hm r hr0).pow 2).inv hm2).add ((Real.hasDerivAt_log hr0.ne').div_const 4)
    have hFanti : AntitoneOn F (Ici r₀) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici r₀)
        (f' := fun r => -((2 : ℕ) * m r ^ (2 - 1) * (r ^ 2 * θ r ^ 3)) / (m r ^ 2) ^ 2 + r⁻¹ / 4)
      · intro x hx
        exact (hFderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hFderiv x (le_of_lt hx)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hxr : r₀ ≤ x := le_of_lt hx
        have hx0 : 0 < x := lt_trans hr₀ hx
        have hmx := hmpos x hxr
        have hθx := hpos x hx0
        have hk := hkey x hxr
        -- `m³ ≤ 8 x (x² θ³)`
        have hcube : m x ^ 3 ≤ 8 * x * (x ^ 2 * θ x ^ 3) := by
          have := pow_le_pow_left₀ hmx.le hk 3
          nlinarith [this]
        have hrw : -((2 : ℕ) * m x ^ (2 - 1) * (x ^ 2 * θ x ^ 3)) / (m x ^ 2) ^ 2 + x⁻¹ / 4
            = (m x ^ 3 - 8 * x * (x ^ 2 * θ x ^ 3)) / (4 * x * m x ^ 3) := by
          field_simp
          push_cast
          ring
        rw [hrw]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    -- Contradiction from the divergent logarithm.
    set R : ℝ := max r₀ (Real.exp (4 * |F r₀| + 4)) with hR
    have hR₀ : r₀ ≤ R := le_max_left _ _
    have hFR := hFanti (mem_Ici.mpr le_rfl) hR₀ hR₀
    have hlog : 4 * |F r₀| + 4 ≤ Real.log R := by
      have := Real.log_le_log (Real.exp_pos _) (le_max_right r₀ (Real.exp (4 * |F r₀| + 4)))
      rwa [Real.log_exp] at this
    have hinv : 0 < (m R ^ 2)⁻¹ := by have := hmpos R hR₀; positivity
    have habs := le_abs_self (F r₀)
    have : F R = (m R ^ 2)⁻¹ + Real.log R / 4 := rfl
    linarith
  · -- Step 2: `m ≤ 0` on `(0, ∞)`.
    push Not at hcase
    have hθmono : MonotoneOn θ (Ioi 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
        (f' := fun r => -(m r) / r ^ 2)
      · intro x hx
        exact (hθ x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        exact (hθ x hx).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        have := hcase x hx
        exact div_nonneg (by linarith) (by positivity)
    set c := θ 1 with hc
    have hc0 : 0 < c := hpos 1 one_pos
    have hgmono : MonotoneOn (fun r => m r - c ^ 3 * r) (Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (f' := fun r => r ^ 2 * θ r ^ 3 - c ^ 3 * 1)
      · intro x hx
        have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
        exact ((hm x hx0).sub ((hasDerivAt_id x).const_mul (c ^ 3))).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
        exact ((hm x hx0).sub ((hasDerivAt_id x).const_mul (c ^ 3))).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
        have hθx : c ≤ θ x := hθmono (mem_Ioi.mpr one_pos) hx0 hx.le
        have h3 : c ^ 3 ≤ θ x ^ 3 := pow_le_pow_left₀ hc0.le hθx 3
        have hx1 : (1 : ℝ) < x := hx
        have hx2 : 1 ≤ x ^ 2 := by nlinarith
        have hθ3 : 0 ≤ θ x ^ 3 := by have := hpos x hx0; positivity
        nlinarith
    set R : ℝ := 1 + (|m 1| + 1) / c ^ 3 with hR
    have hc3 : 0 < c ^ 3 := by positivity
    have hR1 : 1 ≤ R := by
      have : 0 ≤ (|m 1| + 1) / c ^ 3 := by positivity
      linarith
    have hg := hgmono (mem_Ici.mpr le_rfl) hR1 hR1
    simp only at hg
    have hmR := hcase R (by linarith)
    have hcR : c ^ 3 * R = c ^ 3 + (|m 1| + 1) := by
      rw [hR]; field_simp
    have := neg_abs_le (m 1)
    nlinarith

/-!

## B. The second-order form and the first zero

-/

/-- A solution of `θ'' + (2/r) θ' + θ³ = 0` on `(0, ∞)` takes a nonpositive value
somewhere in `(0, ∞)`. -/
lemma exists_nonpos (θ θ' θ'' : ℝ → ℝ)
    (h1 : ∀ r, 0 < r → HasDerivAt θ (θ' r) r)
    (h2 : ∀ r, 0 < r → HasDerivAt θ' (θ'' r) r)
    (hode : ∀ r, 0 < r → θ'' r + 2 / r * θ' r + θ r ^ 3 = 0) :
    ∃ r, 0 < r ∧ θ r ≤ 0 := by
  by_contra hcon
  push Not at hcon
  apply no_global_positive θ (fun r => -(r ^ 2 * θ' r))
  · intro r hr
    convert h1 r hr using 1
    field_simp
  · intro r hr
    have hd := (((hasDerivAt_pow 2 r).mul (h2 r hr))).neg
    convert hd using 1
    have h := hode r hr
    have hθ'' : θ'' r = -(2 / r * θ' r) - θ r ^ 3 := by linarith
    rw [hθ'']
    field_simp
    ring
  · exact hcon

/-- **Finite first zero.** A solution of `θ'' + (2/r) θ' + θ³ = 0` on `(0, ∞)` that is
right-continuous at `0` with `θ 0 > 0` has a first zero `ξ > 0`: `θ ξ = 0` and `θ > 0`
on `[0, ξ)`. -/
theorem exists_first_zero (θ θ' θ'' : ℝ → ℝ)
    (h1 : ∀ r, 0 < r → HasDerivAt θ (θ' r) r)
    (h2 : ∀ r, 0 < r → HasDerivAt θ' (θ'' r) r)
    (hode : ∀ r, 0 < r → θ'' r + 2 / r * θ' r + θ r ^ 3 = 0)
    (hc0 : ContinuousWithinAt θ (Ici 0) 0) (h0 : 0 < θ 0) :
    ∃ ξ, 0 < ξ ∧ θ ξ = 0 ∧ ∀ r ∈ Ico 0 ξ, 0 < θ r := by
  obtain ⟨R, hR, hθR⟩ := exists_nonpos θ θ' θ'' h1 h2 hode
  have hcont : ContinuousOn θ (Icc 0 R) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      exact hc0.mono Icc_subset_Ici_self
    · exact (h1 x h).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc 0 R ∩ θ ⁻¹' Iic 0 with hS
  have hSclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨R, ⟨⟨hR.le, le_refl R⟩, hθR⟩⟩
  have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hξS : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
  set ξ := sInf S with hξ
  have hξ0 : 0 ≤ ξ := hξS.1.1
  have hξne : ξ ≠ 0 := by
    intro h
    have := hξS.2
    rw [h] at this
    exact absurd (this : θ 0 ≤ 0) (not_le.mpr h0)
  have hξpos : 0 < ξ := lt_of_le_of_ne hξ0 (Ne.symm hξne)
  have hbelow : ∀ r ∈ Ico 0 ξ, 0 < θ r := by
    intro r hr
    by_contra hneg
    push Not at hneg
    have hrS : r ∈ S := ⟨⟨hr.1, le_trans hr.2.le hξS.1.2⟩, hneg⟩
    have := csInf_le hSbdd hrS
    linarith [hr.2]
  refine ⟨ξ, hξpos, ?_, hbelow⟩
  -- IVT on `[0, ξ]`.
  have hcontξ : ContinuousOn θ (Icc 0 ξ) := hcont.mono (Icc_subset_Icc_right hξS.1.2)
  have hmem : (0 : ℝ) ∈ Icc (θ ξ) (θ 0) := ⟨hξS.2, h0.le⟩
  obtain ⟨c, hc, hθc⟩ := intermediate_value_Icc' hξ0 hcontξ hmem
  have hcS : c ∈ S := ⟨⟨hc.1, le_trans hc.2 hξS.1.2⟩, le_of_eq hθc⟩
  have hξc : ξ ≤ c := csInf_le hSbdd hcS
  have : c = ξ := le_antisymm hc.2 hξc
  rw [← this]; exact hθc

end LaneEmden3

end
