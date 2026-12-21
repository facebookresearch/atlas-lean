/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global solution of the finite-type branching Riccati equation

* `finiteTypeBranchingRiccati_global_solution`
-/

set_option autoImplicit false

@[expose] public section

open Matrix ProbabilityTheory

namespace WantedExt.Probability.FiniteTypeBranchingRiccatiWanted

open Set
open MathlibExt.Analysis.ODE.MaximalSolutionWanted

section Helpers

variable {E : Type*} [Fintype E]

private noncomputable def riccatiField (A : Matrix E E ℝ) (γ : ℝ) (x : E → ℝ) : E → ℝ :=
  A *ᵥ x - (γ / 2) • x ^ 2

private lemma contDiff_riccatiField (A : Matrix E E ℝ) (γ : ℝ) :
    ContDiff ℝ 1 (riccatiField A γ) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun x : E → ℝ ↦ ∑ j, A i j * x j - (γ / 2) * (x i)^2)
  fun_prop

private lemma lipschitzOn_riccatiField (A : Matrix E E ℝ) (γ R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L (riccatiField A γ) (Metric.closedBall 0 R) := by
  have h := contDiff_riccatiField A γ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E → ℝ) R).exists_bound_of_continuousOn
    (h.continuous_fderiv (by decide)).continuousOn
  refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _ ↦ h.differentiable (by decide) x) _
    (convex_closedBall _ _)
  intro x hx
  exact_mod_cast (hB x hx).trans (le_max_left B 0)

private noncomputable def clip (M : ℝ) (x : E → ℝ) : E → ℝ :=
  fun i ↦ min (max 0 (x i)) M

private lemma lipschitz_clip (M : ℝ) : LipschitzWith 1 (clip (E := E) M) := by
  have h : LipschitzWith 1 (fun x : ℝ ↦ min (max 0 x) M) :=
    (LipschitzWith.id.const_max 0).min_const M
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦
    ((h.dist_le_mul (x i) (y i)).trans (by simpa using dist_le_pi_dist x y i))

omit [Fintype E] in
private lemma clip_bounds {M : ℝ} (hM : 0 ≤ M) (x : E → ℝ) (i : E) :
    0 ≤ clip M x i ∧ clip M x i ≤ M :=
  ⟨le_min (le_max_left _ _) hM, min_le_right _ _⟩

-- Use the last time the trajectory lies below the barrier before a putative overshoot.
private lemma le_of_deriv_nonpos_above {g g' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t, HasDerivAt g (g' t) t) (h0 : g 0 ≤ c)
    (hsign : ∀ t, c < g t → g' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : g t ≤ c := by
  by_contra! h
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  let S := Icc 0 t ∩ g ⁻¹' Iic c
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  obtain ⟨a, ha, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hmono : AntitoneOn g (Icc a t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hc.continuousOn
      (fun s _ ↦ (hd s).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    apply hsign
    by_contra! hsc
    have hsS : s ∈ S := ⟨⟨ha.1.1.trans hs.1.le, hs.2.le⟩, hsc⟩
    exact (not_lt_of_ge (hmax hsS)) hs.1
  exact (not_le_of_gt h) ((hmono ⟨le_rfl, ha.1.2⟩ ⟨ha.1.2, le_rfl⟩ ha.1.2).trans ha.2)

private lemma clipped_solution_bounds {A : Matrix E E ℝ} (hA : IsRateMatrix A)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) {u : ℝ → E → ℝ}
    (hd : ∀ t, HasDerivAt u (riccatiField A γ (clip M (u t))) t)
    (h0 : ∀ i, 0 ≤ u 0 i ∧ u 0 i ≤ M) {t : ℝ} (ht : 0 ≤ t) (i : E) :
    0 ≤ u t i ∧ u t i ≤ M := by
  classical
  have hi s := hasDerivAt_pi.mp (hd s) i
  constructor
  · have h := le_of_deriv_nonpos_above (fun s ↦ (hi s).neg) (c := 0)
      (neg_nonpos.mpr (h0 i).1) (t := t) ?_ ht
    · exact neg_nonpos.mp h
    · intro s hs
      have hz : clip M (u s) i = 0 := by
        have hneg : u s i ≤ 0 := le_of_lt (neg_pos.mp hs)
        simp [clip, max_eq_left hneg, min_eq_left hM]
      apply neg_nonpos.mpr
      change 0 ≤ (∑ j, A i j * clip M (u s) j) - (γ / 2) * (clip M (u s) i)^2
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
      apply Finset.sum_nonneg
      intro j _
      by_cases hij : i = j
      · subst j
        simp [hz]
      · exact mul_nonneg (hA.nonneg_of_ne hij) (clip_bounds hM (u s) j).1
  · apply le_of_deriv_nonpos_above hi (h0 i).2 _ ht
    intro s hs
    have hz : clip M (u s) i = M := by
      exact min_eq_right (hs.le.trans (le_max_right _ _))
    change (∑ j, A i j * clip M (u s) j) - (γ / 2) * (clip M (u s) i)^2 ≤ 0
    have hsum : (∑ j, A i j * clip M (u s) j) ≤ 0 := by
      calc
        _ ≤ ∑ j, A i j * M := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hij : i = j
          · subst j
            rw [hz]
          · exact mul_le_mul_of_nonneg_left (clip_bounds hM (u s) j).2 (hA.nonneg_of_ne hij)
        _ = 0 := by rw [← Finset.sum_mul, hA.sum_row, zero_mul]
    exact sub_nonpos.mpr (hsum.trans (mul_nonneg (div_nonneg hγ (by norm_num)) (sq_nonneg _)))

private lemma riccati_unique (A : Matrix E E ℝ) (γ : ℝ) {u v : ℝ → E → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0)) (h0 : v 0 = u 0)
    (hdu : ∀ t ∈ Ici 0, HasDerivWithinAt u (riccatiField A γ (u t)) (Ici 0) t)
    (hdv : ∀ t ∈ Ici 0, HasDerivWithinAt v (riccatiField A γ (v t)) (Ici 0) t) :
    EqOn v u (Ici 0) := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hseg := isCompact_Icc (a := (0 : ℝ)) (b := t)
  obtain ⟨Ru, hRu⟩ := hseg.exists_bound_of_continuousOn (hu.mono hsub)
  obtain ⟨Rv, hRv⟩ := hseg.exists_bound_of_continuousOn (hv.mono hsub)
  obtain ⟨L, hL⟩ := lipschitzOn_riccatiField A γ (max Ru Rv)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ riccatiField A γ)
    (s := fun _ ↦ Metric.closedBall 0 (max Ru Rv)) (fun _ _ ↦ hL)
    (hv.mono hsub)
    (fun s hs ↦ (hdv s hs.1).mono fun _ hr ↦ hs.1.trans hr)
    (fun s hs ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (hRv s ⟨hs.1, hs.2.le⟩).trans (le_max_right Ru Rv))
    (hu.mono hsub)
    (fun s hs ↦ (hdu s hs.1).mono fun _ hr ↦ hs.1.trans hr)
    (fun s hs ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (hRu s ⟨hs.1, hs.2.le⟩).trans (le_max_left Ru Rv))
    h0
  exact heq ⟨ht, le_rfl⟩

private lemma hasDerivAt_mulVec {ι : Type*} [Fintype ι]
    {P : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {P' : Matrix ι ι ℝ} {x' : ι → ℝ} {s : ℝ}
    (hP : HasDerivAt (fun r (j k : ι) ↦ P r j k) (fun j k ↦ P' j k) s)
    (hx : HasDerivAt x x' s) (i : ι) :
    HasDerivAt (fun r ↦ (P r *ᵥ x r) i) ((P' *ᵥ x s) i + (P s *ᵥ x') i) s := by
  have hrow : ∀ j k, HasDerivAt (fun r ↦ P r j k) (P' j k) s := by
    intro j k
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hP j) k
  simp only [mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hrow i j).mul (hasDerivAt_pi.mp hx j)

private lemma riccati_le_transition [DecidableEq E] {A : Matrix E E ℝ}
    (hA : IsRateMatrix A) {γ : ℝ} (hγ : 0 ≤ γ) {u : ℝ → E → ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivAt u (riccatiField A γ (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) (i : E) :
    u t i ≤ (ctmcTransition A t *ᵥ u 0) i := by
  let w : ℝ → ℝ := fun s ↦ (ctmcTransition A (t - s) *ᵥ u s) i
  have hw (s : ℝ) (hs : s ∈ Ici 0) :
      HasDerivAt w (-(ctmcTransition A (t - s) *ᵥ ((γ / 2) • u s ^ 2)) i) s := by
    have htransition : HasDerivAt (fun r (j k : E) ↦ ctmcTransition A r j k)
        (fun j k ↦ (ctmcTransition A (t - s) * A) j k) (t - s) :=
      hasDerivAt_ctmcTransition_forward A (t - s)
    have hP' : HasDerivAt (fun r (j k : E) ↦ ctmcTransition A (t - r) j k)
        (fun j k ↦ (-(ctmcTransition A (t - s) * A)) j k) s := by
      apply hasDerivAt_pi.mpr
      intro j
      apply hasDerivAt_pi.mpr
      intro k
      simpa only [Function.comp_def, id_eq, Matrix.neg_apply, mul_neg, mul_one] using
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp htransition j) k).comp s
          ((hasDerivAt_id s).const_sub t)
    have h := hasDerivAt_mulVec hP' (hd s hs) i
    simpa only [w, riccatiField, mulVec_sub, neg_mulVec, ← mulVec_mulVec, Pi.neg_apply,
      Pi.sub_apply, neg_add_eq_sub, sub_sub_cancel_left] using h
  have hmono : AntitoneOn w (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    · exact fun s hs ↦ (hw s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hw s hs.1.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      apply neg_nonpos.mpr
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hA.ctmcTransition_nonneg (sub_nonneg.mpr hs.2.le) i j)
        (mul_nonneg (div_nonneg hγ (by norm_num)) (sq_nonneg _))
  simpa [w] using hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

end Helpers

/-- **Global solution of the finite-type branching Riccati equation.** For a rate matrix `A`
on a nonempty finite state space, `γ > 0` and coordinatewise nonnegative `f`, the column-vector
IVP `u' = A *ᵥ u - (γ / 2) • u ^ 2`, `u 0 = f`, has a unique global `C¹` solution on
`[0, ∞)`, with coordinatewise squaring, and
`0 ≤ u t i ≤ (ctmcTransition A t *ᵥ f) i ≤ ‖f‖` for every `t ≥ 0` and `i`.
Here `‖f‖` is the finite function-space supremum norm. Solutions are represented on `ℝ`;
regularity, the derivative (including at zero), and uniqueness are required within `[0, ∞)`.

Source: K. Fleischmann and J. M. Swart, *Trimmed trees and embedded particle systems*,
Annals of Probability 32 (2004), §2.3.1, equation (2.43) and Lemmas 25–26,
https://arxiv.org/pdf/math/0410113, with `G = A`, `α = γ / 2` and `β = 0`. -/
public theorem finiteTypeBranchingRiccati_global_solution
    {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    (A : Matrix E E ℝ) (hA : IsRateMatrix A)
    (γ : ℝ) (hγ : 0 < γ) (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ u : ℝ → E → ℝ,
      ContDiffOn ℝ 1 u (Set.Ici 0) ∧
      u 0 = f ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt u (A *ᵥ u t - (γ / 2) • (u t ^ 2)) (Set.Ici 0) t) ∧
      (∀ v : ℝ → E → ℝ,
        ContDiffOn ℝ 1 v (Set.Ici 0) → v 0 = f →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt v (A *ᵥ v t - (γ / 2) • (v t ^ 2)) (Set.Ici 0) t) →
        Set.EqOn v u (Set.Ici 0)) ∧
      ∀ t ∈ Set.Ici 0, ∀ i : E,
        0 ≤ u t i ∧
        u t i ≤ (ctmcTransition A t *ᵥ f) i ∧
        (ctmcTransition A t *ᵥ f) i ≤ ‖f‖
    := by
  let M := ‖f‖
  have hM : 0 ≤ M := norm_nonneg _
  have hfM (i : E) : f i ≤ M := (le_abs_self _).trans (norm_le_pi_norm f i)
  obtain ⟨L, hL⟩ := lipschitzOn_riccatiField A γ M
  have hclip (x : E → ℝ) : clip M x ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (clip_bounds hM x i).1]
    exact (clip_bounds hM x i).2
  let F := fun x : E → ℝ ↦ riccatiField A γ (clip M x)
  have hF : LipschitzWith L F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hL.dist_le_mul _ (hclip x) _ (hclip y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using (lipschitz_clip M).dist_le_mul x y) L.coe_nonneg)
  obtain ⟨u, ⟨h0, hd⟩, _⟩ := ode_global_exists_of_global_lipschitz
    (fun _ ↦ F) 0 f L (hF.continuous.comp continuous_snd) (fun _ ↦ hF)
  have hbox (t : ℝ) (ht : t ∈ Ici 0) (i : E) : 0 ≤ u t i ∧ u t i ≤ M :=
    clipped_solution_bounds hA hγ.le hM hd (by simpa only [h0] using fun j ↦ ⟨hf j, hfM j⟩) ht i
  have hdu (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt u (riccatiField A γ (u t)) t := by
    have heq : clip M (u t) = u t := funext fun i ↦ by
      simp [clip, max_eq_right (hbox t ht i).1, min_eq_left (hbox t ht i).2]
    simpa only [F, heq] using hd t
  have hcont : ContinuousOn u (Ici 0) := fun t _ ↦ (hd t).continuousAt.continuousWithinAt
  have hwithin (t : ℝ) (ht : t ∈ Ici 0) := (hdu t ht).hasDerivWithinAt (s := Ici 0)
  have hdiff : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici _
  have hreg : ContDiffOn ℝ 1 u (Ici 0) := by
    refine (contDiffOn_one_iff_derivWithin hdiff).mpr ⟨?_, ?_⟩
    · exact fun t ht ↦ (hwithin t ht).differentiableWithinAt
    · exact ((contDiff_riccatiField A γ).continuous.comp_continuousOn hcont).congr
        fun t ht ↦ (hwithin t ht).derivWithin (hdiff t ht)
  refine ⟨u, hreg, h0, hwithin, ?_, ?_⟩
  · intro v hv hv0 hvd
    exact riccati_unique A γ hcont hv.continuousOn (hv0.trans h0.symm) hwithin hvd
  · intro t ht i
    refine ⟨(hbox t ht i).1, h0 ▸ riccati_le_transition hA hγ.le hdu ht i, ?_⟩
    calc
      (ctmcTransition A t *ᵥ f) i ≤ ∑ j, ctmcTransition A t i j * M :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfM j)
          (hA.ctmcTransition_nonneg ht i j)
      _ = M := by rw [← Finset.sum_mul, hA.sum_ctmcTransition, one_mul]

end WantedExt.Probability.FiniteTypeBranchingRiccatiWanted
