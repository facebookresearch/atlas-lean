/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AntigenicityBounds
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Global existence for the single-class antigenicity model

Clip the argument of the response, not the trajectory. The clipped field is locally
Lipschitz on `T > 0`, and the bounds keep every forward trajectory in that region,
where the original and clipped fields agree along admissible trajectories.
-/

open Set Filter Topology
open MathlibExt.Analysis.ODE.MaximalSolutionWanted

namespace Domains.Biology.Epidemiology.Antigenicity

noncomputable section

variable {P : Parameters} {J : ℝ → ℝ}

private def region : Set (Fin 4 → ℝ) := {y | 0 < y 0}

private theorem open_region : IsOpen region := isOpen_lt continuous_const (continuous_apply _)

private def clip (J : ℝ → ℝ) (u : ℝ) := J (max u 0)

private theorem clip_eq {y : Fin 4 → ℝ} (hy : Admissible y) :
    field P (clip J) y = field P J y := by
  simp only [field, clip, max_eq_left (div_nonneg hy.2.2.1 hy.1.le)]

private def auxiliary (P : Parameters) (z : (Fin 4 → ℝ) × ℝ) := field P (fun _ => z.2) z.1

private theorem auxiliary_smooth (P : Parameters) : ContDiff ℝ 1 (auxiliary P) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [auxiliary, field] <;> fun_prop

private def ratio (y : Fin 4 → ℝ) := y 2 / y 0

private theorem ratio_lip : LocallyLipschitzOn region ratio := by
  have hconv : Convex ℝ region :=
    (convex_Ioi 0).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)
  exact ContDiffOn.locallyLipschitzOn hconv
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).contDiffOn.div
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn fun _ hy => ne_of_gt hy)

private theorem field_lip (P : Parameters) (hJ : Saturating J) :
    LocallyLipschitzOn region (field P (clip J)) := by
  apply locallyLipschitzOn_iff_restrict.mpr
  have hh : LocallyLipschitz (clip J) := hJ.lipschitz_clipped.locallyLipschitz
  have h := (auxiliary_smooth P).locallyLipschitz.comp
    ((LipschitzWith.subtype_val region).locallyLipschitz.prodMk (hh.comp ratio_lip.restrict))
  convert h using 1
  funext z
  simp only [Set.domRestrict, Function.comp_apply, auxiliary, field, ratio]

-- The lower bound on T is uniform over each bounded time interval. The upper bound on
-- the total population bounds V and W with the inverse of their weight.
private theorem compact_trap (P : Parameters) {x₀ : Fin 4 → ℝ} (hi : Admissible x₀) (b : ℝ) :
    ∃ K : Set (Fin 4 → ℝ), IsCompact K ∧ K ⊆ region ∧ ∀ t ≤ b, ∀ y : Fin 4 → ℝ,
      Admissible y → x₀ 0 * Real.exp (-(P.β + 1 / P.τ) * t) ≤ y 0 →
      total P y ≤ gronwallBound (total P x₀) (max (P.eta / P.ζ) 0) P.β t → y ∈ K := by
  let c := P.ω / P.ζ
  have hc : 0 < c := div_pos P.hω P.hζ
  let R := gronwallBound (total P x₀) (max (P.eta / P.ζ) 0) P.β b
  let r := x₀ 0 * Real.exp (-(P.β + 1 / P.τ) * b)
  have hr : 0 < r := mul_pos hi.1 (Real.exp_pos _)
  refine ⟨Icc ![r, 0, 0, 0] ![R, R, R / c, R / c], isCompact_Icc,
    fun y hy => hr.trans_le (hy.1 0), ?_⟩
  intro t ht y hy hT hg
  have h₀ : 0 ≤ total P x₀ := add_nonneg (add_nonneg hi.1.le hi.2.1)
    (mul_nonneg hc.le (add_nonneg hi.2.2.1 hi.2.2.2))
  have htot : total P y ≤ R := hg.trans (gronwallBound_mono h₀ P.hβ.le (le_max_right _ _) ht)
  have hlow : r ≤ y 0 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hi.1.le) hT
    exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr
      (add_nonneg P.hβ.le (one_div_pos.mpr P.hτ).le))
  have htU : y 0 + y 1 ≤ R := (le_add_of_nonneg_right
    (mul_nonneg hc.le (add_nonneg hy.2.2.1 hy.2.2.2))).trans htot
  have htV : y 2 + y 3 ≤ R / c := (le_div_iff₀' hc).mpr
    ((le_add_of_nonneg_left (add_nonneg hy.1.le hy.2.1)).trans htot)
  constructor
  · intro i
    fin_cases i
    · exact hlow
    · exact hy.2.1
    · exact hy.2.2.1
    · exact hy.2.2.2
  · intro i
    fin_cases i
    · exact (le_add_of_nonneg_right hy.2.1).trans htU
    · exact (le_add_of_nonneg_left hy.1.le).trans htU
    · exact (le_add_of_nonneg_right hy.2.2.2).trans htV
    · exact (le_add_of_nonneg_left hy.2.2.1).trans htV

private theorem forward_solution (P : Parameters) (hJ : Saturating J)
    {x₀ : Fin 4 → ℝ} (hi : Admissible x₀) :
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivAt x (field P J (x t)) t := by
  have hl := field_lip P hJ
  let U := (univ : Set ℝ) ×ˢ region
  obtain ⟨I, x, hx, _, hI, hseg, hsol, hexit⟩ := ode_maximal_solution_exit_compact U
    (fun z => field P (clip J) z.2) 0 x₀ (isOpen_univ.prod open_region) ⟨mem_univ _, hi.1⟩
    (hl.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)) (by
      intro z hz
      obtain ⟨K, N, hN, hK⟩ := hl hz.2
      rw [open_region.nhdsWithin_eq hz.2] at hN
      exact ⟨K, univ ×ˢ N, prod_mem_nhds univ_mem hN,
        fun _ u v hu hv => hK.dist_le_mul u hu.1.2 v hv.1.2⟩)
  have hbound (t : ℝ) (ht : t ∈ I) (ht₀ : 0 ≤ t) :
      Admissible (x t) ∧ x₀ 0 * Real.exp (-(P.β + 1 / P.τ) * t) ≤ x t 0 ∧
      total P (x t) ≤ gronwallBound (total P x₀) (max (P.eta / P.ζ) 0) P.β t := by
    have hs : Solves P (clip J) x t := fun s h =>
      (hsol s (hseg 0 hI t ht h)).2.hasDerivWithinAt
    rw [← hx]
    exact hs.estimates (hx.symm ▸ hi) (fun y _ => hJ.bounds _ (le_max_right y 0))
      ⟨0, le_rfl, fun y _ => by rw [zero_mul]; exact (hJ.bounds _ (le_max_right y 0)).1⟩
      (right_mem_Icc.mpr ht₀)
  have hglobal (b : ℝ) (hb : 0 ≤ b) : b ∈ I := by
    by_contra hnot
    obtain ⟨K, hc, hK, htrap⟩ := compact_trap P hi b
    obtain ⟨c, hci, he⟩ := (hexit (Icc 0 b ×ˢ K) (isCompact_Icc.prod hc)
      (fun z hz => ⟨mem_univ _, hK hz.2⟩)).1
    let t := max c 0
    have ht : t ∈ I := by
      rcases le_total c 0 with h | h
      · simpa [t, max_eq_right h] using hI
      · simpa [t, max_eq_left h] using hci
    have ht₀ : 0 ≤ t := le_max_right _ _
    have htb : t ≤ b := le_of_not_gt fun h => hnot (hseg 0 hI t ht ⟨hb, h.le⟩)
    obtain ⟨ha, hT, hΦ⟩ := hbound t ht ht₀
    exact he t ht (le_max_left _ _) ⟨⟨ht₀, htb⟩, htrap t htb (x t) ha hT hΦ⟩
  refine ⟨x, hx, fun t ht => ?_⟩
  have htI := hglobal t ht
  rw [← clip_eq (hbound t htI ht).1]
  exact (hsol t htI).2

-- All solutions from the same admissible datum follow the clipped field. It has a common
-- Lipschitz constant on the union of two compact trajectory images.
private theorem agree (hJ : Saturating J) {x y : ℝ → Fin 4 → ℝ} {b : ℝ}
    (hx : Solves P J x b) (hy : Solves P J y b) (hi : Admissible (x 0)) (he : x 0 = y 0) :
    EqOn x y (Icc 0 b) := by
  have hc (z : ℝ → Fin 4 → ℝ) (hz : Solves P J z b) : ContinuousOn z (Icc 0 b) :=
    fun t ht => (hz t ht).continuousWithinAt
  have hadm (z : ℝ → Fin 4 → ℝ) (hz : Solves P J z b) (hi' : Admissible (z 0))
      (t : ℝ) (ht : t ∈ Icc 0 b) : Admissible (z t) :=
    (hz.admissible_and_total_le hJ hi' ht).1
  have hs (z : ℝ → Fin 4 → ℝ) (hz : Solves P J z b) (hi' : Admissible (z 0)) :
      z '' Icc 0 b ⊆ region := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hadm z hz hi' t ht).1
  have hd (z : ℝ → Fin 4 → ℝ) (hz : Solves P J z b) (hi' : Admissible (z 0))
      (t : ℝ) (ht : t ∈ Ico 0 b) : HasDerivWithinAt z (field P (clip J) (z t)) (Ici t) t := by
    rw [clip_eq (hadm z hz hi' t (Ico_subset_Icc_self ht))]
    exact (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hj : Admissible (y 0) := he ▸ hi
  have hK := (isCompact_Icc.image_of_continuousOn (hc x hx)).union
    (isCompact_Icc.image_of_continuousOn (hc y hy))
  obtain ⟨K, hlip⟩ := ((field_lip P hJ).mono
    (union_subset (hs x hx hi) (hs y hy hj))).exists_lipschitzOnWith_of_compact hK
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field P (clip J))
    (s := fun _ => x '' Icc 0 b ∪ y '' Icc 0 b) (K := K) (fun _ _ => hlip)
    (hc x hx) (hd x hx hi) (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    (hc y hy) (hd y hy hj) (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) he

/-- **Global existence for the antigenicity model.** For positive `β, τ, ω, α, ζ`,
`a ≥ 0`, `0 < θ < 1`, a saturating response and admissible initial data, there is a solution
for all nonnegative times. Every solution on `[0,b]` with these initial data agrees with it there.

Source: F. Dubois, H. V. J. Le Meur and C. Reiss, *Mathematical modeling of antigenicity for
HIV dynamics*, arXiv:0810.2988, §4-2, Theorem 13 (not read; unverified). Agreement is
derived here. -/
public theorem exists_global (P : Parameters) (hJ : Saturating J)
    {x₀ : Fin 4 → ℝ} (hi : Admissible x₀) :
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧ (∀ t ≥ 0, HasDerivAt x (field P J (x t)) t) ∧
      ∀ b : ℝ, ∀ y : ℝ → Fin 4 → ℝ, y 0 = x₀ → Solves P J y b → EqOn x y (Icc 0 b) := by
  obtain ⟨x, hx, hd⟩ := forward_solution P hJ hi
  exact ⟨x, hx, hd, fun _ _ hy hs => agree hJ (fun t ht => (hd t ht.1).hasDerivWithinAt)
    hs (hx.symm ▸ hi) (hx.trans hy.symm)⟩

end
end Domains.Biology.Epidemiology.Antigenicity
