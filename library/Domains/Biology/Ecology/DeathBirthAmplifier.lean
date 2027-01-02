/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound on death-Birth amplification

The degree bound for a uniformly placed mutant gives the same upper bound at every
population size, even if degrees grow with the size of the population.
-/

namespace Domains.Biology.Ecology.DeathBirthMoran.Amplifier

open Filter

/-- A loopless weight matrix for death-Birth updating. Weights are nonnegative and every
vacancy has a possible parent. These are the hypotheses on the weights in
`fixationProb_le_of_forall_exists_pos`; the weights may be asymmetric. -/
@[expose] public def legal {V : Type} (W : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0) ∧ ∀ j, ∃ i, 0 < W i j

private lemma fixed_bound {V : Type} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (hW : legal W) {r : ℝ} (hr : 1 < r) : fixationProb W r ≤ 1 - 1 / (r + 1) := by
  have hd : 0 ≤ averageOutDegree W := by unfold averageOutDegree; positivity
  have h : 0 < r := zero_lt_one.trans hr
  have hp : 0 < averageOutDegree W * r + averageOutDegree W + r - 1 := by nlinarith
  refine (fixationProb_le_of_forall_exists_pos hW.1 hW.2.1 hW.2.2 hr).trans ?_
  rw [show 1 - 1 / (r + 1) = r / (r + 1) by field_simp; ring,
    div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_pos h (sub_pos.mpr hr)]

/-- For nonnegative loopless weights with a possible parent at each vertex and mutant
fitness `r > 1`, the death-Birth fixation probability of one uniformly placed mutant is
at most `1 - 1 / (r + 1)`, by `fixationProb_le_of_forall_exists_pos`. For a family of
such populations of every size from two on, the liminf `q r` is strictly below one,
ruling out super amplification. Any positive implied scale `s` with `q r = 1 - 1 / s`
is at most `r + 1`. Hence no affine function with slope above one or quadratic with
positive leading coefficient bounds the scale from below for all `r > 1`.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee, M. A. Nowak, "Limits on amplifiers
of natural selection under death-Birth updating", PLoS Computational Biology 16 (2020)
e1007494, Theorem 2, <https://doi.org/10.1371/journal.pcbi.1007494> (PMC6968837)
(not read; unverified) -/
public theorem scaleBound :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (W : Matrix V V ℝ), legal W →
      ∀ r : ℝ, 1 < r → fixationProb W r ≤ 1 - 1 / (r + 1)) ∧
    ∀ W : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ, (∀ n ≥ 2, legal (W n)) →
      let q := fun r : ℝ => liminf (fun n => fixationProb (W n) r) atTop
      (∀ r : ℝ, 1 < r → q r < 1 ∧ ∀ s : ℝ, 0 < s → q r = 1 - 1 / s → s ≤ r + 1) ∧
      ∀ s : ℝ → ℝ, (∀ r, 1 < r → 0 < s r ∧ q r = 1 - 1 / s r) →
        (¬ ∃ a b : ℝ, 1 < a ∧ ∀ r, 1 < r → a * r + b ≤ s r) ∧
        (¬ ∃ a b c : ℝ, 0 < a ∧ ∀ r, 1 < r → a * r ^ 2 + b * r + c ≤ s r) := by
  refine ⟨fun _ _ _ _ W hW _ hr => fixed_bound W hW hr, ?_⟩
  intro W hW q
  have bound (r : ℝ) (hr : 1 < r) : q r ≤ 1 - 1 / (r + 1) := by
    apply liminf_le_of_frequently_le
    · apply Eventually.frequently
      filter_upwards [eventually_ge_atTop 2] with n hn using fixed_bound (W n) (hW n hn) hr
    · refine isBoundedUnder_of_eventually_ge (a := 0) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact fixationProb_nonneg (hW n hn).1 (zero_lt_one.trans hr) (hW n hn).2.2
  have scale (r : ℝ) (hr : 1 < r) (s : ℝ) (hs : 0 < s) (he : q r = 1 - 1 / s) :
      s ≤ r + 1 := by
    apply (one_div_le_one_div (by linarith : 0 < r + 1) hs).mp
    linarith [bound r hr]
  constructor
  · intro r hr
    exact ⟨(bound r hr).trans_lt (sub_lt_self _ (one_div_pos.mpr (by linarith))), scale r hr⟩
  intro s hs
  have upper (r : ℝ) (hr : 1 < r) := scale r hr (s r) (hs r hr).1 (hs r hr).2
  constructor
  · rintro ⟨a, b, ha, hab⟩
    obtain ⟨r, hr⟩ := exists_gt (max 1 ((1 - b) / (a - 1)))
    obtain ⟨hr₁, hr₂⟩ := max_lt_iff.mp hr
    linarith [(div_lt_iff₀ (sub_pos.mpr ha)).mp hr₂, hab r hr₁, upper r hr₁]
  · rintro ⟨a, b, c, ha, habc⟩
    obtain ⟨r, hr⟩ := exists_gt (max (max 1 (1 - c)) ((2 - b) / a))
    obtain ⟨h, hr₂⟩ := max_lt_iff.mp hr
    obtain ⟨hr₁, hc⟩ := max_lt_iff.mp h
    have hb := (div_lt_iff₀ ha).mp hr₂
    nlinarith [mul_lt_mul_of_pos_right hb (zero_lt_one.trans hr₁), habc r hr₁, upper r hr₁]

end Domains.Biology.Ecology.DeathBirthMoran.Amplifier
