/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten.QSSAContract
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness of Michaelis–Menten solutions on a time window

Two window solutions with the same total enzyme and initial substrate and complex agree
on the closed window, including a singleton window, for arbitrary real parameters and data.
The proof bounds both paired trajectories on a compact ball, obtains a Lipschitz bound for
the polynomial field there, and applies Mathlib's ODE uniqueness theorem.

## References

G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
in Mathematics 140, American Mathematical Society (2012), Theorem 2.2 and the opening uniqueness
argument of Section 2.6, pp. 38 and 50–51 in the author's preliminary version,
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf.
Model: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state
approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations",
Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1, Eq. (1).
-/

@[expose] public section

namespace WantedExt.Biology.MichaelisMentenWindowUniquenessWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- Two Michaelis–Menten window solutions with the same total enzyme and initial substrate
and complex agree throughout the closed window `[0, t₁]`, including `t₁ = 0`. Rates, total
enzyme and initial concentrations are arbitrary real numbers.

Sources: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
in Mathematics 140, American Mathematical Society (2012), Theorem 2.2 and the opening uniqueness
argument of Section 2.6, pp. 38 and 50–51 in the author's preliminary version,
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf.
Model: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state
approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations",
Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1, Eq. (1). -/
public theorem eq_of_initial (k₁ kb k₂ e₀ t₁ : ℝ) (ht₁ : 0 ≤ t₁)
    (s c s' c' : ℝ → ℝ)
    (h : IsSolutionOn k₁ kb k₂ e₀ t₁ s c)
    (h' : IsSolutionOn k₁ kb k₂ e₀ t₁ s' c')
    (hs : s 0 = s' 0) (hc : c 0 = c' 0) :
    ∀ t ∈ Set.Icc 0 t₁, s t = s' t ∧ c t = c' t
    := by
  rcases ht₁.eq_or_lt with hzero | _
  · subst t₁
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact ⟨hs, hc⟩
  · let F : ℝ × ℝ → ℝ × ℝ := fun x =>
      (substrateRate k₁ kb x.1 x.2 (e₀ - x.2),
        complexRate k₁ kb k₂ x.1 x.2 (e₀ - x.2))
    have hF : ContDiff ℝ 1 F := by
      unfold F substrateRate complexRate
      exact (((contDiff_const.mul (contDiff_const.sub contDiff_snd)).mul contDiff_fst).add
        (contDiff_const.mul contDiff_snd)).prodMk
        (((contDiff_const.mul (contDiff_const.sub contDiff_snd)).mul contDiff_fst).sub
          (contDiff_const.mul contDiff_snd))
    have hd : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt (fun t => (s t, c t)) (F (s t, c t)) t :=
      fun t ht => (h.hasDerivAt_substrate t ht).prodMk (h.hasDerivAt_complex t ht)
    have hd' : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt (fun t => (s' t, c' t)) (F (s' t, c' t)) t :=
      fun t ht => (h'.hasDerivAt_substrate t ht).prodMk (h'.hasDerivAt_complex t ht)
    have hcont : ContinuousOn (fun t => (s t, c t)) (Set.Icc 0 t₁) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hcont' : ContinuousOn (fun t => (s' t, c' t)) (Set.Icc 0 t₁) :=
      fun t ht => (hd' t ht).continuousAt.continuousWithinAt
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont'
    obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith
      (hF.contDiffOn (s := Metric.closedBall 0 (max C₁ C₂))) one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    have heq := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => F) (s := fun _ => Metric.closedBall 0 (max C₁ C₂))
      (fun _ _ => hK) hcont
      (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.2
        ((hC₁ t (Set.Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
      hcont' (fun t ht => (hd' t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.2
        ((hC₂ t (Set.Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
      (Prod.ext hs hc)
    exact fun t ht => Prod.ext_iff.1 (heq ht)

end WantedExt.Biology.MichaelisMentenWindowUniquenessWanted
