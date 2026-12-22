/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DelayedHIVEducation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegativity of the delayed HIV/AIDS model

Solutions with admissible parameters and initial state in the phase set remain nonnegative.
The proof bounds the negative components on compact time intervals and applies comparison
with right derivatives to exponentially weighted components, including the delayed history.

## Main results

* `nonneg_of_inPhaseSet`:
  for admissible parameters, all five components of a solution whose initial state with
  history `I` lies in the phase set are nonnegative for every nonnegative time.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021); published in Computational and Applied
  Mathematics 40(6) (2021), article 210, doi:10.1007/s40314-021-01601-8. Statement numbers here
  are those of the arXiv version.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet

open Set
open Domains.Biology.Epidemiology.DelayedHIVEducation
private theorem mul_lower (x y L w : ℝ) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hx : -w ≤ x) (hy : -w ≤ y) (hxL : |x| ≤ L) (hyL : |y| ≤ L) :
    -L * w ≤ x * y := by
  by_cases hx0 : 0 ≤ x
  · by_cases hy0 : 0 ≤ y
    · exact (by nlinarith : -L * w ≤ 0).trans (mul_nonneg hx0 hy0)
    · calc
        -L * w = L * (-w) := by ring
        _ ≤ x * (-w) := mul_le_mul_of_nonpos_right ((le_abs_self x).trans hxL)
          (neg_nonpos.mpr hw)
        _ ≤ x * y := mul_le_mul_of_nonneg_left hy hx0
  · by_cases hy0 : 0 ≤ y
    · calc
        -L * w = (-w) * L := by ring
        _ ≤ (-w) * y := mul_le_mul_of_nonpos_left ((le_abs_self y).trans hyL)
          (neg_nonpos.mpr hw)
        _ ≤ x * y := mul_le_mul_of_nonneg_right hx hy0
    · exact (by nlinarith : -L * w ≤ 0).trans (mul_nonneg_of_nonpos_of_nonpos
        (le_of_not_ge hx0) (le_of_not_ge hy0))
private theorem mul_upper (x y L w : ℝ) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hx : -w ≤ x) (hx0 : x ≤ 0) (hyL : |y| ≤ L) : x * y ≤ L * w := by
  by_cases hy0 : 0 ≤ y
  · exact (mul_nonpos_of_nonpos_of_nonneg hx0 hy0).trans (mul_nonneg hL hw)
  · have hy : -y ≤ L := by linarith [(abs_le.mp hyL).1]
    calc
      x * y = (-x) * (-y) := by ring
      _ ≤ w * L := mul_le_mul (by linarith) hy (by linarith) hw
      _ = L * w := mul_comm _ _
private def rhs (p : Params) (s : Fin 5 → ℝ) (j : ℝ) : Fin 5 → ℝ :=
  ![p.B - p.γ * s 0 * s 3 - p.β₀ * s 0 * j - p.μ * s 0,
    p.γ₁ * s 0 * s 3 - p.β₁ * s 1 * j - p.μ * s 1,
    p.γ₂ * s 0 * s 3 - p.β₂ * s 2 * j - p.μ * s 2,
    p.q * s 4 - p.η * s 3,
    p.β₀ * s 0 * j + p.β₁ * s 1 * j + p.β₂ * s 2 * j - p.μ * s 4 - p.d * s 4]
private theorem rhs_lower (p : Params) (hp : p.Admissible) (s : Fin 5 → ℝ)
    (j L w : ℝ) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hs : ∀ k, -w ≤ s k) (hj : -w ≤ j) (hsL : ∀ k, |s k| ≤ L) (hjL : |j| ≤ L) :
    ∀ k, s k ≤ 0 →
      -((p.γ + p.γ₁ + p.γ₂ + p.β₀ + p.β₁ + p.β₂) * L + p.q) * w ≤ rhs p s j k := by
  have hg : 0 ≤ p.γ := by dsimp [Params.γ]; linarith [hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos]
  have hmul : ∀ k, -L * w ≤ s k * j := fun k =>
    mul_lower (s k) j L w hL hw (hs k) hj (hsL k) hjL
  have hsz := mul_lower (s 0) (s 3) L w hL hw (hs 0) (hs 3) (hsL 0) (hsL 3)
  intro k hk
  fin_cases k <;> norm_num [rhs] at hk ⊢
  · have h1 := mul_upper (s 0) (s 3) L w hL hw (hs 0) hk (hsL 3)
    have h2 := mul_upper (s 0) j L w hL hw (hs 0) hk hjL
    have hr : 0 ≤ -p.μ * s 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.μ_pos]) hk
    have hc : 0 ≤ (p.γ₁ + p.γ₂ + p.β₁ + p.β₂) * L * w + p.q * w := by
      have := hp.γ₁_pos; have := hp.γ₂_pos; have := hp.β₁_pos; have := hp.β₂_pos
      have := hp.q_pos; positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hg,
      mul_le_mul_of_nonneg_left h2 hp.β₀_pos.le, hp.B_pos]
  · have h1 := mul_upper (s 1) j L w hL hw (hs 1) hk hjL
    have hr : 0 ≤ -p.μ * s 1 := mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.μ_pos]) hk
    have hc : 0 ≤ (p.γ + p.γ₂ + p.β₀ + p.β₂) * L * w + p.q * w := by
      have := hp.γ₂_pos; have := hp.β₀_pos; have := hp.β₂_pos; have := hp.q_pos; positivity
    nlinarith [mul_le_mul_of_nonneg_left hsz hp.γ₁_pos.le,
      mul_le_mul_of_nonneg_left h1 hp.β₁_pos.le]
  · have h1 := mul_upper (s 2) j L w hL hw (hs 2) hk hjL
    have hr : 0 ≤ -p.μ * s 2 := mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.μ_pos]) hk
    have hc : 0 ≤ (p.γ + p.γ₁ + p.β₀ + p.β₁) * L * w + p.q * w := by
      have := hp.γ₁_pos; have := hp.β₀_pos; have := hp.β₁_pos; have := hp.q_pos; positivity
    nlinarith [mul_le_mul_of_nonneg_left hsz hp.γ₂_pos.le,
      mul_le_mul_of_nonneg_left h1 hp.β₂_pos.le]
  · have hr : 0 ≤ -p.η * s 3 := mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.η_pos]) hk
    have hc : 0 ≤ (p.γ + p.γ₁ + p.γ₂ + p.β₀ + p.β₁ + p.β₂) * L * w := by
      have := hp.γ₁_pos; have := hp.γ₂_pos; have := hp.β₀_pos; have := hp.β₁_pos
      have := hp.β₂_pos; positivity
    nlinarith [mul_le_mul_of_nonneg_left (hs 4) hp.q_pos.le]
  · have hr : 0 ≤ -p.μ * s 4 - p.d * s 4 := by
      have hm := mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.μ_pos] : -p.μ ≤ 0) hk
      have hd := mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.d_pos] : -p.d ≤ 0) hk
      linarith
    have hc : 0 ≤ (p.γ + p.γ₁ + p.γ₂) * L * w + p.q * w := by
      have := hp.γ₁_pos; have := hp.γ₂_pos; have := hp.q_pos; positivity
    nlinarith [mul_le_mul_of_nonneg_left (hmul 0) hp.β₀_pos.le,
      mul_le_mul_of_nonneg_left (hmul 1) hp.β₁_pos.le,
      mul_le_mul_of_nonneg_left (hmul 2) hp.β₂_pos.le]
private theorem nonneg_on_compact (x v : Fin 5 → ℝ → ℝ) (u C T : ℝ)
    (hu : 0 ≤ u) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hc : ∀ k, Continuous (x k))
    (hd : ∀ k t, 0 ≤ t → HasDerivWithinAt (x k) (v k t) (Ici t) t)
    (h0 : ∀ k, 0 ≤ x k 0) (hh : ∀ t ∈ Icc (-u) 0, 0 ≤ x 4 t)
    (hb : ∀ t ∈ Icc 0 T, ∀ w, 0 < w → (∀ k, -w ≤ x k t) →
      -w ≤ x 4 (t - u) → ∀ k, x k t ≤ 0 → -C * w ≤ v k t) :
    ∀ k t, t ∈ Icc 0 T → 0 ≤ x k t := by
  let K := 2 * C + 1
  have hK : 0 < K := by dsimp [K]; linarith
  let f := fun k t => -x k t * Real.exp (-(K * t))
  let F := fun t => max 0 (Finset.univ.sup' Finset.univ_nonempty (fun k => f k t))
  have hfc : ∀ k, Continuous (f k) := fun k =>
    (hc k).neg.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hFc : Continuous F := continuous_const.max
    (Continuous.finset_sup'_apply Finset.univ_nonempty (fun k _ => hfc k))
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hFc.continuousOn
  let M := F a
  have hM0 : 0 ≤ M := le_max_left _ _
  have hle : ∀ k t, t ∈ Icc 0 T → f k t ≤ M := by
    intro k t ht
    exact (Finset.le_sup' (f · t) (Finset.mem_univ k)).trans
      ((le_max_right _ _).trans (hmax ht))
  have hlower : ∀ k t, t ∈ Icc 0 T → -(M * Real.exp (K * t)) ≤ x k t := by
    intro k t ht
    have h := mul_le_mul_of_nonneg_right (hle k t ht) (Real.exp_pos (K * t)).le
    have h' : -x k t ≤ M * Real.exp (K * t) := by
      simpa [f, mul_assoc, ← Real.exp_add] using h
    linarith
  by_cases hM : M = 0
  · intro k t ht
    simpa [hM] using hlower k t ht
  have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM)
  have hhalf : ∀ k t, t ∈ Icc 0 T → f k t ≤ M / 2 := by
    intro k
    apply image_le_of_deriv_right_lt_deriv_boundary (f' := fun t =>
      -v k t * Real.exp (-(K * t)) - K * f k t) (hfc k).continuousOn
    · intro t ht
      have he := (((hasDerivAt_id t).const_mul K).neg.exp).hasDerivWithinAt (s := Ici t)
      convert (hd k t ht.1).neg.mul he using 1
      · rfl
      · dsimp [f]; ring
    · have hn : f k 0 ≤ 0 := by simpa [f] using neg_nonpos.mpr (h0 k)
      exact hn.trans (by positivity)
    · intro t
      exact hasDerivAt_const t (M / 2)
    · intro t ht heq
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      let w := M * Real.exp (K * t)
      have hw : 0 < w := mul_pos hMpos (Real.exp_pos _)
      have hdelay : -w ≤ x 4 (t - u) := by
        by_cases htu : 0 ≤ t - u
        · have hlow := hlower 4 (t - u) ⟨htu, by linarith [ht.2]⟩
          have he : Real.exp (K * (t - u)) ≤ Real.exp (K * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hm := mul_le_mul_of_nonneg_left he hM0
          dsimp [w]
          linarith
        · exact (neg_nonpos.mpr hw.le).trans
            (hh (t - u) ⟨by linarith [ht.1], by linarith⟩)
      have hxneg : x k t ≤ 0 := by
        by_contra hn
        have hfneg : f k t < 0 := mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
        linarith
      have hbound := hb t ht' w hw (fun j => hlower j t ht') hdelay k hxneg
      have hm := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(K * t))).le
      have hm' : -C * M ≤ v k t * Real.exp (-(K * t)) := by
        simpa [w, mul_assoc, ← Real.exp_add] using hm
      dsimp [K] at *
      nlinarith
  have hFa : F a ≤ M / 2 := max_le (by positivity)
    (Finset.sup'_le Finset.univ_nonempty (f · a) (fun k _ => hhalf k a ha))
  have : M ≤ M / 2 := hFa
  linarith

/-- **Nonnegativity of solutions of the delayed HIV/AIDS model.** Let the parameters `p` be
admissible (`Params.Admissible`) and let `(S₀, S₁, S₂, Z, I)` be a solution
(`Params.IsSolution`) whose initial state `(S₀(0), S₁(0), S₂(0), Z(0))` with history `I` lies in
the phase set `𝒳_u` (`Params.InPhaseSet`). Then `S₀(t), S₁(t), S₂(t), Z(t), I(t) ≥ 0` for every
`t ≥ 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 2, "Positivity and uniform boundedness of
solution". -/
public theorem nonneg_of_inPhaseSet (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I) :
    ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t
    := by
  intro T hT
  let x : Fin 5 → ℝ → ℝ := ![S₀, S₁, S₂, Z, I]
  let v := fun k t => rhs p (fun j => x j t) (I (t - p.u)) k
  have hc : ∀ k, Continuous (x k) := by
    intro k
    fin_cases k
    · exact hx.continuous_S₀
    · exact hx.continuous_S₁
    · exact hx.continuous_S₂
    · exact hx.continuous_Z
    · exact hx.continuous_I
  have hd : ∀ k t, 0 ≤ t → HasDerivWithinAt (x k) (v k t) (Ici t) t := by
    intro k t ht
    fin_cases k
    · exact hx.hasDerivWithinAt_S₀ t ht
    · exact hx.hasDerivWithinAt_S₁ t ht
    · exact hx.hasDerivWithinAt_S₂ t ht
    · exact hx.hasDerivWithinAt_Z t ht
    · exact hx.hasDerivWithinAt_I t ht
  let H := fun t => ∑ k : Fin 5, |x k t|
  have hH : Continuous H := continuous_finsetSum _ (fun k _ => (hc k).abs)
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, neg_nonpos.mpr hp.u_nonneg, hT⟩ hH.continuousOn
  let L := H b
  have hL : 0 ≤ L := Finset.sum_nonneg (fun k _ => abs_nonneg (x k b))
  have habs : ∀ k t, t ∈ Icc (-p.u) T → |x k t| ≤ L := by
    intro k t ht
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (x j t))
      (Finset.mem_univ k)).trans (hmax ht)
  let C := (p.γ + p.γ₁ + p.γ₂ + p.β₀ + p.β₁ + p.β₂) * L + p.q
  have hC : 0 ≤ C := by
    have hg : 0 ≤ p.γ := by
      dsimp [Params.γ]
      linarith [hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos]
    have := hp.γ₁_pos
    have := hp.γ₂_pos
    have := hp.β₀_pos
    have := hp.β₁_pos
    have := hp.β₂_pos
    have := hp.q_pos
    positivity
  have hinit : ∀ k, 0 ≤ x k 0 := by
    intro k
    fin_cases k
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2.1
    · exact h0.2.2.2.1
    · exact h0.2.2.2.2.1 0 ⟨neg_nonpos.mpr hp.u_nonneg, le_rfl⟩
  have hn := nonneg_on_compact x v p.u C T hp.u_nonneg hC hT hc hd hinit
    h0.2.2.2.2.1 (by
      intro t ht w hw hs hj k hk
      exact rhs_lower p hp (fun j => x j t) (I (t - p.u)) L w hL hw.le hs hj
        (fun j => habs j t ⟨by linarith [ht.1, hp.u_nonneg], ht.2⟩)
        (habs 4 (t - p.u) ⟨by linarith [ht.1], by linarith [ht.2, hp.u_nonneg]⟩) k hk)
  exact ⟨hn 0 T ⟨hT, le_rfl⟩, hn 1 T ⟨hT, le_rfl⟩, hn 2 T ⟨hT, le_rfl⟩,
    hn 3 T ⟨hT, le_rfl⟩, hn 4 T ⟨hT, le_rfl⟩⟩

end Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet
