/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Antigenicity
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Biological consistency and weighted bounds

Control a negative excursion by taking the least exponentially discounted coordinate on a
compact time interval. Since only a derivative along that coordinate is needed, no regularity
of the vector field away from the admissible region is required.
-/

open Set Filter Topology

namespace Domains.Biology.Epidemiology.Antigenicity

noncomputable section

variable {P : Parameters} {J : ℝ → ℝ} {x : ℝ → Fin 4 → ℝ} {b : ℝ}

/-- A trajectory of the four equations on `[0,b]`. The derivatives at the endpoints
are taken within the time interval. No sign constraint is imposed on the trajectory. -/
@[expose] public def Solves (P : Parameters) (J : ℝ → ℝ) (x : ℝ → Fin 4 → ℝ) (b : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, HasDerivWithinAt x (field P J (x t)) (Icc 0 b) t

private theorem healthy_nonneg (sol : Solves P J x b) (h₀ : Admissible (x 0)) :
    ∀ t ∈ Icc 0 b, 0 ≤ x t 0 := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) := (hasDerivWithinAt_pi.mp (sol t ht) 0).neg
  have h := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := b)
    (f := fun s => -x s 0) (f' := fun s => -field P J (x s) 0)
    (B := fun _ => 0) (B' := fun _ => 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (neg_nonpos.mpr h₀.1.le) (fun t => hasDerivAt_const t 0)
    (fun t _ he => by simp [field, neg_eq_zero.mp he, P.hβ])
  exact fun _ ht => neg_nonpos.mp (h ht)

-- Even for negative V, the incidence is bounded below by a multiple of V.
private theorem incidence_lower (P : Parameters) {C u v z : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ y ≥ 0, J y ∈ Icc (0 : ℝ) 1) (hneg : ∀ y ≤ 0, C * y ≤ J y)
    (hu : 0 ≤ u) (hz : z < 0) (hzv : z ≤ v) :
    C / P.τ * z ≤ u / P.τ * J (v / u) := by
  have hleft := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hC P.hτ.le) hz.le
  rcases hu.eq_or_lt with rfl | hu
  · simpa using hleft
  rcases le_total 0 v with hv | hv
  · exact hleft.trans (mul_nonneg (div_nonneg hu.le P.hτ.le) (hpos _ (div_nonneg hv hu.le)).1)
  calc
    _ ≤ C / P.τ * v := mul_le_mul_of_nonneg_left hzv (div_nonneg hC P.hτ.le)
    _ = u / P.τ * (C * (v / u)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hneg _ (div_nonpos_of_nonpos_of_nonneg hv hu.le))
      (div_nonneg hu.le P.hτ.le)

private theorem inward (P : Parameters) {C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ y ≥ 0, J y ∈ Icc (0 : ℝ) 1) (hneg : ∀ y ≤ 0, C * y ≤ J y)
    {y : Fin 4 → ℝ} (ht : 0 ≤ y 0) {i : Fin 4} (hi : y i < 0) (hm : ∀ j, y i ≤ y j) :
    (P.a + C / P.τ + 1) * y i < field P J y i := by
  have hτ := div_nonneg hC P.hτ.le
  have hvir (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (P.a + C / P.τ + 1) * y i < P.a * r * y 1 - P.ζ * y i * y 0 := by
    have hk := mul_le_of_le_one_right P.ha hr.2.le
    have hw := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos P.hζ.le hi.le) ht
    exact (mul_lt_mul_of_neg_right (show P.a * r < P.a + C / P.τ + 1 by linarith) hi).trans_le
      ((mul_le_mul_of_nonneg_left (hm 1) (mul_nonneg P.ha hr.1.le)).trans
        (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hw)))
  fin_cases i
  · exact (not_lt_of_ge ht hi).elim
  · change (P.a + C / P.τ + 1) * y 1 < y 0 / P.τ * J (y 2 / y 0) - P.α * y 1
    exact (mul_lt_mul_of_neg_right (show C / P.τ < P.a + C / P.τ + 1 by linarith [P.ha])
      hi).trans_le ((incidence_lower P hC hpos hneg ht hi (hm 2)).trans
        (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos P.hα.le hi.le))))
  · exact hvir P.θ P.hθ
  · exact hvir (1 - P.θ) ⟨sub_pos.mpr P.hθ.2, sub_lt_self _ P.hθ.1⟩

private theorem all_nonneg (sol : Solves P J x b) (h₀ : Admissible (x 0))
    (hpos : ∀ y ≥ 0, J y ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hneg : ∀ y ≤ 0, C * y ≤ J y) : ∀ t ∈ Icc 0 b, ∀ i, 0 ≤ x t i := by
  intro t ht k
  by_contra! hbad
  let K := P.a + C / P.τ + 1
  let w (i : Fin 4) (s : ℝ) := x s i * Real.exp (-K * s)
  have hd (i : Fin 4) (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt (w i)
      ((field P J (x s) i - K * x s i) * Real.exp (-K * s)) (Icc 0 b) s := by
    exact ((hasDerivWithinAt_pi.mp (sol s hs) i).mul
      (((hasDerivAt_id' s).const_mul (-K)).exp.hasDerivWithinAt)).congr_deriv (by ring)
  have hb := ht.1.trans ht.2
  have hmin (i : Fin 4) := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb)
    (show ContinuousOn (w i) (Icc 0 b) from fun s hs => (hd i s hs).continuousWithinAt)
  choose u hu hmu using hmin
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => w j (u j))
    (Finset.univ_nonempty (α := Fin 4))
  have hleast (j : Fin 4) (s : ℝ) (hs : s ∈ Icc 0 b) : w i (u i) ≤ w j s :=
    (hi j (Finset.mem_univ j)).trans (hmu j hs)
  have hn : x (u i) i < 0 := neg_of_mul_neg_left
    ((hleast k t ht).trans_lt (mul_neg_of_neg_of_pos hbad (Real.exp_pos _))) (Real.exp_pos _).le
  have htime : 0 < u i := by
    refine (hu i).1.lt_of_ne fun he => ?_
    rw [← he] at hn
    have hinit : ∀ j, 0 ≤ x 0 j := by
      intro j
      fin_cases j
      · exact h₀.1.le
      · exact h₀.2.1
      · exact h₀.2.2.1
      · exact h₀.2.2.2
    exact (hinit i).not_gt hn
  have hm (j : Fin 4) : x (u i) i ≤ x (u i) j :=
    le_of_mul_le_mul_right (hleast j _ (hu i)) (Real.exp_pos _)
  have hstrict := inward P hC hpos hneg (healthy_nonneg sol h₀ _ (hu i)) hn hm
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (0 : ℝ) b).segment_subset (hu i) (left_mem_Icc.mpr hb))
  have htangent := (hmu i).isLocalMinOn.hasFDerivWithinAt_nonneg
    (hd i _ (hu i)).hasFDerivWithinAt hc
  have hn' := mul_neg_of_neg_of_pos (sub_neg.mpr htime)
    (mul_pos (sub_pos.mpr hstrict) (Real.exp_pos (-K * u i)))
  exact hn'.not_ge (by simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    using htangent)

private theorem healthy_bound (sol : Solves P J x b) (hpos : ∀ y ≥ 0, J y ∈ Icc (0 : ℝ) 1)
    (hn : ∀ t ∈ Icc 0 b, ∀ i, 0 ≤ x t i) {t : ℝ} (ht : t ∈ Icc 0 b) :
    x 0 0 * Real.exp (-(P.β + 1 / P.τ) * t) ≤ x t 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) := (hasDerivWithinAt_pi.mp (sol s hs) 0).neg
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s => -x s 0) (f' := fun s => -field P J (x s) 0)
    (δ := -x 0 0) (K := -(P.β + 1 / P.τ)) (ε := 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs _ hr => ((hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_le hr) le_rfl (fun s hs => ?_) t ht
  · rwa [gronwallBound_ε0, sub_zero, neg_mul, neg_le_neg_iff] at hg
  · have h := hn s (Ico_subset_Icc_self hs)
    have hJ := (hpos _ (div_nonneg (h 2) (h 0))).2
    have hU := mul_le_of_le_one_right (div_nonneg (h 0) P.hτ.le) hJ
    have hV := mul_nonneg (mul_nonneg P.hω.le (add_nonneg (h 2) (h 3))) (h 0)
    change -(P.β * (1 - x s 0) - x s 0 / P.τ * J (x s 2 / x s 0) +
      P.ω * (x s 2 + x s 3) * x s 0) ≤ _
    simp only [div_eq_mul_inv] at hU ⊢
    linarith only [P.hβ, hU, hV]

private theorem total_derivative (sol : Solves P J x b) {t : ℝ} (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun s => total P (x s))
      (P.β * (1 - x t 0) + P.eta / P.ζ * x t 1) (Icc 0 b) t := by
  have hd := hasDerivWithinAt_pi.mp (sol t ht)
  refine ((hd 0 |>.add (hd 1)).add (((hd 2).add (hd 3)).const_mul (P.ω / P.ζ))).congr_deriv ?_
  simp [field, Parameters.eta]
  field_simp [P.hζ.ne']
  ring

private theorem total_bound (sol : Solves P J x b) (hn : ∀ t ∈ Icc 0 b, ∀ i, 0 ≤ x t i)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    total P (x t) ≤ gronwallBound (total P (x 0)) (max (P.eta / P.ζ) 0) P.β t := by
  have hd := fun s hs => total_derivative sol (t := s) hs
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => total P (x s))
    (f' := fun s => P.β * (1 - x s 0) + P.eta / P.ζ * x s 1)
    (δ := total P (x 0)) (K := max (P.eta / P.ζ) 0) (ε := P.β)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs _ hr => ((hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_le hr) le_rfl (fun s hs => ?_) t ht
  · rwa [sub_zero] at hg
  · have h := hn s (Ico_subset_Icc_self hs)
    have hu : x s 1 ≤ total P (x s) := (le_add_of_nonneg_left (h 0)).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg P.hω.le P.hζ.le) (add_nonneg (h 2) (h 3))))
    rw [add_comm (_ * total _ _)]
    exact add_le_add (mul_le_of_le_one_right P.hβ.le (sub_le_self _ (h 0)))
      (mul_le_mul (le_max_left _ _) hu (h 1) (le_max_right _ _))

/-- **Uniform bounds on a solution interval.** Assume the response is in `[0,1]` on
nonnegative inputs and lies above `C y` for `y ≤ 0` for some `C ≥ 0`. From any admissible
initial state, every solution stays admissible. The healthy population is bounded below by
`T₀ exp(−(β+1/τ)t)` and the weighted total by Grönwall's bound with initial value `Φ₀`,
coefficient `max (η/ζ) 0` and source `β`. The burst `a` is nonnegative as in `Parameters`.
This version applies both to the given response and to its clipped extension. -/
public theorem Solves.estimates (sol : Solves P J x b) (h₀ : Admissible (x 0))
    (hpos : ∀ y ≥ 0, J y ∈ Icc (0 : ℝ) 1) (hneg : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≤ 0, C * y ≤ J y)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    Admissible (x t) ∧ x 0 0 * Real.exp (-(P.β + 1 / P.τ) * t) ≤ x t 0 ∧
      total P (x t) ≤ gronwallBound (total P (x 0)) (max (P.eta / P.ζ) 0) P.β t := by
  obtain ⟨C, hC, hlow⟩ := hneg
  have hn := all_nonneg sol h₀ hpos hC hlow
  have hT := healthy_bound sol hpos hn ht
  exact ⟨⟨(mul_pos h₀.1 (Real.exp_pos _)).trans_le hT, hn t ht 1, hn t ht 2, hn t ht 3⟩,
    hT, total_bound sol hn ht⟩

/-- **Biological consistency and weighted population estimates.** For a saturating response,
positive `β, τ, ω, α, ζ`, `a ≥ 0` and `0 < θ < 1`, every solution starting at `T > 0`,
`U,V,W ≥ 0` retains those signs on its interval `[0,b]`. Write `Φ = T + U + (ω/ζ)(V+W)`,
`η = aω − αζ` and `γ = |η/ζ|`. Then `Φ(t) ≤ Φ(0) + βt` if `η ≤ 0`; if `η > 0`, the bound is
`Φ(0) exp(γt) + (β/γ)(exp(γt) − 1)`.

Source: F. Dubois, H. V. J. Le Meur and C. Reiss, *Mathematical modeling of antigenicity for
HIV dynamics*, arXiv:0810.2988, §§4-1 and 4-2, Theorems 7 and 13 (not read; unverified). -/
public theorem Solves.admissible_and_total_le (sol : Solves P J x b) (hJ : Saturating J)
    (h₀ : Admissible (x 0)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    Admissible (x t) ∧
      (P.eta ≤ 0 → total P (x t) ≤ total P (x 0) + P.β * t) ∧
      (0 < P.eta → total P (x t) ≤ total P (x 0) * Real.exp (P.gamma * t) +
        P.β / P.gamma * (Real.exp (P.gamma * t) - 1)) := by
  obtain ⟨ht', _, hg⟩ := sol.estimates h₀ hJ.bounds hJ.negative_lower ht
  refine ⟨ht', fun h => ?_, fun h => ?_⟩
  · rwa [max_eq_right (div_nonpos_of_nonpos_of_nonneg h P.hζ.le), gronwallBound_K0] at hg
  · have hp := div_pos h P.hζ
    rw [Parameters.gamma, abs_of_pos hp]
    rwa [max_eq_left hp.le, gronwallBound_of_K_ne_0 hp.ne'] at hg

end
end Domains.Biology.Epidemiology.Antigenicity
