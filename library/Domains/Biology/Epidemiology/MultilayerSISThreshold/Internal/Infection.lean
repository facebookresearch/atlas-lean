/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Model
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Entries
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Population
import MathlibExt.Analysis.ODE.CooperativeComparison
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# Infected fractions of the multi-layer model

For finite classes and patches and `Admissible P`, every feasible state (positive counts, infected
fractions in `[0, 1]`) has a forward solution, and every forward solution from it stays feasible for
all `t ≥ 0`. Nonzero initial infection persists for all `t ≥ 0`. At a time `t > 0`, a zero infected
fraction forces a zero at each pair that feeds it through a positive entry of the linearization.

## Main results

* `solution_feasible`: solutions from feasible states stay feasible.
* `exists_solution`: every feasible state has a forward solution.
* `infected_ne_zero`: nonzero infection persists.
* `infected_eq_zero_of_linearMatrix_pos`: zeros spread along positive entries of the linearization.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

open Matrix Filter Set
open scoped Topology
open WantedExt.Biology.MultilayerSISThresholdWanted

variable {Class Patch : Type*} [Fintype Class] [Fintype Patch] [DecidableEq Class]
  [DecidableEq Patch] {P : Params Class Patch}

/-! ### Invariance of the box for given population counts -/

section Box

variable {b : ℝ} {x p : ℝ → Class × Patch → ℝ}

private theorem continuousOn_linearMatrix_path (hxc : ContinuousOn x (Icc 0 b))
    (hx : ∀ t ∈ Icc 0 b, ∀ a, 0 < x t a) (a c : Class × Patch) :
    ContinuousOn (fun t => linearMatrix P (x t) a c) (Icc 0 b) := fun t ht =>
  (continuousAt_linearMatrix (sum_patch_pos (fun a => (hx t ht a).le) (hx t ht a)).ne'
    (hx t ht a).ne' c).comp_continuousWithinAt (hxc t ht)

private theorem continuousOn_forceMatrix_path (hxc : ContinuousOn x (Icc 0 b))
    (hx : ∀ t ∈ Icc 0 b, ∀ a, 0 < x t a) (a c : Class × Patch) :
    ContinuousOn (fun t => forceMatrix P (x t) a c) (Icc 0 b) := fun t ht =>
  (continuousAt_forceMatrix (sum_patch_pos (fun a => (hx t ht a).le) (hx t ht a)).ne'
    c).comp_continuousWithinAt (hxc t ht)

private theorem infection_nonneg (hP : Admissible P) (hxc : ContinuousOn x (Icc 0 b))
    (hx : ∀ t ∈ Icc 0 b, ∀ a, 0 < x t a) (hpc : ContinuousOn p (Icc 0 b))
    (hp : ∀ t ∈ Ioc 0 b, HasDerivAt p (field P (p t, x t)).1 t) (h0 : ∀ a, 0 ≤ p 0 a) :
    ∀ t ∈ Icc 0 b, ∀ a, 0 ≤ p t a := by
  have hpa : ∀ a, ContinuousOn (fun t => p t a) (Icc 0 b) := fun a =>
    (continuous_apply a).comp_continuousOn hpc
  have hF : ContinuousOn (fun t a => ∑ c, linearMatrix P (x t) a c -
      (forceMatrix P (x t) *ᵥ p t) a) (Icc 0 b) := by
    refine continuousOn_pi.2 fun a => ContinuousOn.sub ?_ ?_
    · exact continuousOn_finsetSum _ fun c _ => continuousOn_linearMatrix_path hxc hx a c
    · exact continuousOn_finsetSum _ fun c _ =>
        (continuousOn_forceMatrix_path hxc hx a c).mul (hpa c)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  intro t ht a
  refine CooperativeComparison.nonneg_of_mulVec_le_deriv (b := b) (C := K)
    (fun s i j => linearMatrix P (x s) i j -
      if i = j then (forceMatrix P (x s) *ᵥ p s) i else 0) p
    (fun s => (field P (p s, x s)).1) hpa (fun s hs i => hasDerivAt_pi.1 (hp s hs) i) h0 ?_ ?_ ?_
    t ht a
  · intro s _ i
    rw [field_fst]
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact le_of_eq (by ring)
  · intro s hs i j hij
    simp only [hij, ite_false, sub_zero]
    exact linearMatrix_nonneg hP (fun a => (hx s (Ioc_subset_Icc_self hs) a).le) hij
  · intro s hs i
    have h1 := (norm_le_pi_norm _ i).trans (hK s (Ioc_subset_Icc_self hs))
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (le_abs_self _).trans h1

private theorem infection_le_one (hP : Admissible P) (hxc : ContinuousOn x (Icc 0 b))
    (hx : ∀ t ∈ Icc 0 b, ∀ a, 0 < x t a) (hpc : ContinuousOn p (Icc 0 b))
    (hp : ∀ t ∈ Ioc 0 b, HasDerivAt p (field P (p t, x t)).1 t) (h0 : ∀ a, 0 ≤ p 0 a)
    (h1 : ∀ a, p 0 a ≤ 1) : ∀ t ∈ Icc 0 b, ∀ a, p t a ≤ 1 := by
  have hnn := infection_nonneg hP hxc hx hpc hp h0
  have hpa : ∀ a, ContinuousOn (fun t => p t a) (Icc 0 b) := fun a =>
    (continuous_apply a).comp_continuousOn hpc
  intro t ht a
  have key := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := b) (C := 0)
    (fun s i j => linearMatrix P (x s) i j - forceMatrix P (x s) i j -
      if i = j then (forceMatrix P (x s) *ᵥ p s) i else 0) (fun s i => 1 - p s i)
    (fun s i => -(field P (p s, x s)).1 i) (fun i => continuousOn_const.sub (hpa i))
    (fun s hs i => (hasDerivAt_pi.1 (hp s hs) i).const_sub 1) (fun i => sub_nonneg.2 (h1 i))
    ?_ ?_ ?_ t ht a
  · exact sub_nonneg.1 key
  · intro s _ i
    have hrow := sum_linearMatrix (P := P) (x := x s) i
    have e1 : ∑ j, linearMatrix P (x s) i j * (1 - p s j) =
        ∑ j, linearMatrix P (x s) i j - (linearMatrix P (x s) *ᵥ p s) i := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
    have e2 : ∑ j, forceMatrix P (x s) i j * (1 - p s j) =
        ∑ j, forceMatrix P (x s) i j - (forceMatrix P (x s) *ᵥ p s) i := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
    have e3 : ((fun i j => linearMatrix P (x s) i j - forceMatrix P (x s) i j -
        if i = j then (forceMatrix P (x s) *ᵥ p s) i else 0 : Matrix _ _ ℝ) *ᵥ
          fun i => 1 - p s i) i =
        ∑ j, linearMatrix P (x s) i j * (1 - p s j) -
          ∑ j, forceMatrix P (x s) i j * (1 - p s j) -
            (forceMatrix P (x s) *ᵥ p s) i * (1 - p s i) := by
      change ∑ j, (linearMatrix P (x s) i j - forceMatrix P (x s) i j -
        if i = j then (forceMatrix P (x s) *ᵥ p s) i else 0) * (1 - p s j) = _
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    change _ ≤ -(field P (p s, x s)).1 i
    rw [field_fst, e3, e1, e2]
    dsimp only
    have hδ := hP.2.2.2 i
    linarith
  · intro s hs i j hij
    simp only [hij, ite_false, sub_zero]
    exact sub_nonneg.2 (forceMatrix_le_linearMatrix hP
      (fun a => (hx s (Ioc_subset_Icc_self hs) a).le) hij)
  · intro s hs i
    have hs' := Ioc_subset_Icc_self hs
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [sum_linearMatrix]
    have h2 : 0 ≤ (forceMatrix P (x s) *ᵥ p s) i := Finset.sum_nonneg fun j _ =>
      mul_nonneg (forceMatrix_nonneg hP (fun a => (hx s hs' a).le) i j) (hnn s hs' j)
    have hδ := hP.2.2.2 i
    linarith

end Box

/-! ### Solutions of the coupled system -/

variable {z : ℝ → (Class × Patch → ℝ) × (Class × Patch → ℝ)}

/-- The infected fractions of a solution have, at every `t ≥ 0`, the first component of the field as
derivative within `[0, ∞)`. -/
theorem solution_fst (hz : Solution (field P) z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => (z t).1) (field P (z t)).1 (Ici 0) t :=
  (ContinuousLinearMap.fst ℝ (Class × Patch → ℝ)
    (Class × Patch → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

/-- The population counts of a solution solve the population equation. -/
theorem solution_snd (hz : Solution (field P) z) :
    Solution (populationField P) fun t => (z t).2 := fun t ht =>
  (ContinuousLinearMap.snd ℝ (Class × Patch → ℝ)
    (Class × Patch → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

/-- For `Admissible P`, a solution from a feasible state stays feasible at every time `t ≥ 0`. -/
theorem solution_feasible (hP : Admissible P) (hz : Solution (field P) z)
    (h0 : z 0 ∈ feasible Class Patch) {t : ℝ} (ht : 0 ≤ t) : z t ∈ feasible Class Patch := by
  have hx := solution_snd hz
  have hxpos : ∀ s ∈ Icc 0 t, ∀ a, 0 < (z s).2 a := fun s hs a =>
    population_pos hP hx h0.2 hs.1 a
  have hxc : ContinuousOn (fun s => (z s).2) (Icc 0 t) := fun s hs =>
    (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hpc : ContinuousOn (fun s => (z s).1) (Icc 0 t) := fun s hs =>
    (solution_fst hz hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hp : ∀ s ∈ Ioc 0 t, HasDerivAt (fun s => (z s).1) (field P ((z s).1, (z s).2)).1 s :=
    fun s hs => (solution_fst hz hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have h1 := infection_nonneg hP hxc hxpos hpc hp (fun a => (h0.1 a).1) t ⟨ht, le_rfl⟩
  have h2 := infection_le_one hP hxc hxpos hpc hp (fun a => (h0.1 a).1) (fun a => (h0.1 a).2) t
    ⟨ht, le_rfl⟩
  exact ⟨fun a => ⟨h1 a, h2 a⟩, hxpos t ⟨ht, le_rfl⟩⟩

/-! ### Existence -/

private theorem abs_mulVec_le {J : Type*} [Fintype J] {M : Matrix J J ℝ} {K : ℝ} {a : J}
    (hK : ∑ c, |M a c| ≤ K) (u : J → ℝ) : |(M *ᵥ u) a| ≤ K * ‖u‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (norm_nonneg u))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u c) (abs_nonneg _)

-- For a continuous path of positive counts the infection field is locally Lipschitz in `p`.
private theorem field_locally_lipschitz {X : ℝ → Class × Patch → ℝ}
    (hA : ∀ a c, Continuous fun t => linearMatrix P (X t) a c)
    (hC : ∀ a c, Continuous fun t => forceMatrix P (X t) a c) (w : ℝ × (Class × Patch → ℝ)) :
    ∃ C : NNReal, ∃ s ∈ 𝓝 w, ∀ t : ℝ, ∀ u v : Class × Patch → ℝ, (t, u) ∈ s ∩ Set.univ →
      (t, v) ∈ s ∩ Set.univ →
      dist (field P (u, X t)).1 (field P (v, X t)).1 ≤ C * dist u v := by
  set B : ℝ → ℝ := fun t =>
    ∑ a, ∑ c, (|linearMatrix P (X t) a c| + |forceMatrix P (X t) a c|) with hB
  have hBc : Continuous B := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
    (hA a c).abs.add (hC a c).abs
  set K := B w.1 + 1 with hK
  set R := ‖w.2‖ + 1 with hR
  have hB0 : ∀ t, 0 ≤ B t := fun t => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hK0 : 0 ≤ K := add_nonneg (hB0 _) zero_le_one
  have hR0 : 0 ≤ R := by positivity
  have hs1 : ∀ᶠ y : ℝ × (Class × Patch → ℝ) in 𝓝 w, B y.1 < K :=
    (hBc.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  have hs2 : ∀ᶠ y : ℝ × (Class × Patch → ℝ) in 𝓝 w, ‖y.2‖ < R :=
    (continuous_snd.norm).continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨⟨K + 2 * (R * K), by positivity⟩, {y | B y.1 < K ∧ ‖y.2‖ < R}, hs1.and hs2, ?_⟩
  rintro t u v ⟨⟨hBt, hu⟩, -⟩ ⟨⟨-, hv⟩, -⟩
  have hrow : ∀ a, ∑ c, (|linearMatrix P (X t) a c| + |forceMatrix P (X t) a c|) ≤ K := fun a =>
    (Finset.single_le_sum (f := fun a => ∑ c, (|linearMatrix P (X t) a c| +
      |forceMatrix P (X t) a c|)) (fun a _ => Finset.sum_nonneg fun c _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)).trans hBt.le
  have hArow : ∀ a, ∑ c, |linearMatrix P (X t) a c| ≤ K := fun a =>
    (Finset.sum_le_sum fun c _ => le_add_of_nonneg_right (abs_nonneg _)).trans (hrow a)
  have hCrow : ∀ a, ∑ c, |forceMatrix P (X t) a c| ≤ K := fun a =>
    (Finset.sum_le_sum fun c _ => le_add_of_nonneg_left (abs_nonneg _)).trans (hrow a)
  change dist (field P (u, X t)).1 (field P (v, X t)).1 ≤ (K + 2 * (R * K)) * dist u v
  rw [dist_pi_le_iff (by positivity)]
  intro a
  rw [Real.dist_eq, field_fst, field_fst, dist_eq_norm]
  dsimp only
  have h1 := abs_mulVec_le (hArow a) (u - v)
  have h2 := abs_mulVec_le (hCrow a) (u - v)
  have h3 := abs_mulVec_le (hCrow a) v
  have h4 : |u a| ≤ R := (norm_le_pi_norm u a).trans hu.le
  have h5 : |u a - v a| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) a
  rw [Matrix.mulVec_sub, Pi.sub_apply] at h1 h2
  have e : (linearMatrix P (X t) *ᵥ u) a - u a * (forceMatrix P (X t) *ᵥ u) a -
      ((linearMatrix P (X t) *ᵥ v) a - v a * (forceMatrix P (X t) *ᵥ v) a) =
      ((linearMatrix P (X t) *ᵥ u) a - (linearMatrix P (X t) *ᵥ v) a) -
        u a * ((forceMatrix P (X t) *ᵥ u) a - (forceMatrix P (X t) *ᵥ v) a) -
        (u a - v a) * (forceMatrix P (X t) *ᵥ v) a := by ring
  rw [e]
  have h6 : |u a * ((forceMatrix P (X t) *ᵥ u) a - (forceMatrix P (X t) *ᵥ v) a)| ≤
      R * (K * ‖u - v‖) := by
    rw [abs_mul]
    exact mul_le_mul h4 h2 (abs_nonneg _) hR0
  have h7 : |(u a - v a) * (forceMatrix P (X t) *ᵥ v) a| ≤ ‖u - v‖ * (K * R) := by
    rw [abs_mul]
    exact mul_le_mul h5 (h3.trans (mul_le_mul_of_nonneg_left hv.le hK0)) (abs_nonneg _)
      (norm_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith

private theorem exists_infection (hP : Admissible P) {X : ℝ → Class × Patch → ℝ}
    (hX : Continuous X) (hXpos : ∀ t a, 0 < X t a) {p₀ : Class × Patch → ℝ}
    (hp₀ : p₀ ∈ box (Class × Patch)) : ∃ p : ℝ → Class × Patch → ℝ, p 0 = p₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt p (field P (p t, X t)).1 t := by
  have hA : ∀ a c, Continuous fun t => linearMatrix P (X t) a c := fun a c =>
    continuous_iff_continuousAt.2 fun t =>
      (continuousAt_linearMatrix (sum_patch_pos (fun a => (hXpos t a).le) (hXpos t a)).ne'
        (hXpos t a).ne' c).comp hX.continuousAt
  have hC : ∀ a c, Continuous fun t => forceMatrix P (X t) a c := fun a c =>
    continuous_iff_continuousAt.2 fun t =>
      (continuousAt_forceMatrix (sum_patch_pos (fun a => (hXpos t a).le) (hXpos t a)).ne'
        c).comp hX.continuousAt
  have hf : Continuous fun w : ℝ × (Class × Patch → ℝ) => (field P (w.2, X w.1)).1 := by
    refine continuous_pi fun a => ?_
    simp only [field_fst, Matrix.mulVec, dotProduct]
    have hw : ∀ c, Continuous fun w : ℝ × (Class × Patch → ℝ) => w.2 c := fun c =>
      (continuous_apply c).comp continuous_snd
    exact (continuous_finsetSum _ fun c _ => ((hA a c).comp continuous_fst).mul (hw c)).sub
      ((hw a).mul (continuous_finsetSum _ fun c _ => ((hC a c).comp continuous_fst).mul (hw c)))
  obtain ⟨I, p, hp0, -, h0I, hIconn, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact Set.univ
      (fun w : ℝ × (Class × Patch → ℝ) => (field P (w.2, X w.1)).1) 0 p₀ isOpen_univ
      (mem_univ _) hf.continuousOn (fun w _ => field_locally_lipschitz hA hC w)
  refine ⟨p, hp0, fun T hT => (hsol T ?_).2⟩
  by_contra hTI
  -- the solution would stay in the compact set `[0, T] × [0, 1]^J`
  obtain ⟨c, hcI, hc⟩ := (hexit (Icc 0 T ×ˢ Icc 0 1) (isCompact_Icc.prod isCompact_Icc)
    (subset_univ _)).1
  have hmI : max c 0 ∈ I := by
    rcases max_choice c 0 with h | h <;> rw [h]
    · exact hcI
    · exact h0I
  have hm0 : 0 ≤ max c 0 := le_max_right _ _
  have hmT : max c 0 ≤ T := by
    by_contra h
    push Not at h
    exact hTI (hIconn 0 h0I _ hmI ⟨hT, h.le⟩)
  have hsub : Icc 0 (max c 0) ⊆ I := hIconn 0 h0I _ hmI
  have hpc : ContinuousOn p (Icc 0 (max c 0)) := fun t ht =>
    (hsol t (hsub ht)).2.continuousAt.continuousWithinAt
  have h0 : ∀ a, 0 ≤ p 0 a := fun a => by rw [hp0]; exact (hp₀ a).1
  have h1 : ∀ a, p 0 a ≤ 1 := fun a => by rw [hp0]; exact (hp₀ a).2
  have hd : ∀ t ∈ Ioc 0 (max c 0), HasDerivAt p (field P (p t, X t)).1 t := fun t ht =>
    (hsol t (hsub (Ioc_subset_Icc_self ht))).2
  refine hc _ hmI (le_max_left _ _) ⟨⟨hm0, hmT⟩, fun a => ?_, fun a => ?_⟩
  · exact infection_nonneg hP hX.continuousOn (fun t _ => hXpos t) hpc hd h0 _ ⟨hm0, le_rfl⟩ a
  · exact infection_le_one hP hX.continuousOn (fun t _ => hXpos t) hpc hd h0 h1 _
      ⟨hm0, le_rfl⟩ a

/-- For `Admissible P`, every feasible state is the initial value of a forward solution. -/
theorem exists_solution (hP : Admissible P) {s : (Class × Patch → ℝ) × (Class × Patch → ℝ)}
    (hs : s ∈ feasible Class Patch) : ∃ z, z 0 = s ∧ Solution (field P) z := by
  obtain ⟨x, hx0, hx⟩ := exists_population P s.2
  have hxsol : Solution (populationField P) x := fun t _ => (hx t).hasDerivWithinAt
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  obtain ⟨p, hp0, hp⟩ := exists_infection hP (X := fun t => x (max t 0))
    (hxc.comp (continuous_id.max continuous_const))
    (fun t a => population_pos hP hxsol (fun a => by rw [hx0]; exact hs.2 a) (le_max_right _ _) a)
    hs.1
  refine ⟨fun t => (p t, x t), Prod.ext hp0 hx0, fun t ht => ?_⟩
  have h1 := hp t ht
  rw [max_eq_left (mem_Ici.1 ht)] at h1
  exact (h1.prodMk (hx t)).hasDerivWithinAt

/-! ### Positivity -/

-- The number of infected individuals decays at most exponentially.
private theorem neg_mul_le_field (hP : Admissible P) {x p : Class × Patch → ℝ}
    (hx : ∀ a, 0 < x a) (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (a : Class × Patch) :
    -((P.recovery a - P.move a.1 a.2 a.2) * (p a * x a)) ≤
      (field P (p, x)).1 a * x a + p a * populationField P x a := by
  have hx' : ∀ a, 0 ≤ x a := fun a => (hx a).le
  set S := ∑ k ∈ Finset.univ.erase a.2, P.move a.1 k a.2 * x (a.1, k) with hS
  have hpop : populationField P x a = S + P.move a.1 a.2 a.2 * x a := by
    rw [hS, populationField, ← Finset.add_sum_erase _ _ (Finset.mem_univ a.2), add_comm]
  have hdiag : linearMatrix P x a a * x a = (forceMatrix P x a a - P.recovery a) * x a - S := by
    rw [linearMatrix_apply_self, ← Finset.sum_div, ← hS]
    field_simp [(hx a).ne']
  set O := ∑ b ∈ Finset.univ.erase a, (linearMatrix P x a b - p a * forceMatrix P x a b) * p b
    with hO
  have hO0 : 0 ≤ O := Finset.sum_nonneg fun b hb => by
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have h1 := forceMatrix_le_linearMatrix hP hx' hab
    have h2 := forceMatrix_nonneg hP hx' a b
    refine mul_nonneg ?_ (hp b).1
    nlinarith [(hp a).1, (hp a).2]
  have hfield : (field P (p, x)).1 a =
      (linearMatrix P x a a - p a * forceMatrix P x a a) * p a + O := by
    rw [field_fst]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hO]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun b _ => by ring)
  have hF : 0 ≤ forceMatrix P x a a * (1 - p a) * p a * x a :=
    mul_nonneg (mul_nonneg (mul_nonneg (forceMatrix_nonneg hP hx' a a)
      (sub_nonneg.2 (hp a).2)) (hp a).1) (hx' a)
  have h3 : (field P (p, x)).1 a * x a = linearMatrix P x a a * x a * p a -
      p a * forceMatrix P x a a * p a * x a + O * x a := by rw [hfield]; ring
  rw [h3, hdiag, hpop]
  have h4 := mul_nonneg hO0 (hx' a)
  linarith

-- An infected pair stays infected.
private theorem infected_persist (hP : Admissible P) (hz : Solution (field P) z)
    (h0 : z 0 ∈ feasible Class Patch) {a : Class × Patch} (ha : 0 < (z 0).1 a) {t : ℝ}
    (ht : 0 ≤ t) : 0 < (z t).1 a := by
  have hx := solution_snd hz
  have h := MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
    (u := fun s => (z s).1 a * (z s).2 a)
    (u' := fun s => (field P (z s)).1 a * (z s).2 a + (z s).1 a * populationField P (z s).2 a)
    (k := P.recovery a - P.move a.1 a.2 a.2)
    (fun s hs => (hasDerivWithinAt_pi.1 (solution_fst hz hs) a).mul
      (hasDerivWithinAt_pi.1 (hx s hs) a))
    (fun s hs => neg_mul_le_field hP (solution_feasible hP hz h0 hs).2
      (solution_feasible hP hz h0 hs).1 a) (mul_pos ha (h0.2 a)) ht
  exact pos_of_mul_pos_left h ((solution_feasible hP hz h0 ht).2 a).le

/-- For `Admissible P`, the infection is nonzero at every time `t ≥ 0` along a solution from a
feasible state with nonzero infection. -/
theorem infected_ne_zero (hP : Admissible P) (hz : Solution (field P) z)
    (h0 : z 0 ∈ feasible Class Patch) (hne : (z 0).1 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  exact fun h => (infected_persist hP hz h0 (lt_of_le_of_ne (h0.1 a).1 (Ne.symm ha)) ht).ne'
    (congrFun h a)

/-- For `Admissible P`, if a pair `a` is uninfected at a positive time along a solution from a
feasible state, so is every pair `b` for which the entry `(a, b)` of the linearization at that time
is positive. -/
theorem infected_eq_zero_of_linearMatrix_pos (hP : Admissible P) (hz : Solution (field P) z)
    (h0 : z 0 ∈ feasible Class Patch) {t : ℝ} (ht : 0 < t) {a b : Class × Patch}
    (ha : (z t).1 a = 0) (hpos : 0 < linearMatrix P (z t).2 a b) : (z t).1 b = 0 := by
  have hf := solution_feasible hP hz h0 ht.le
  -- the vanishing coordinate has a local minimum, so its derivative vanishes
  have hd : HasDerivAt (fun s => (z s).1 a) ((field P (z t)).1 a) t :=
    (hasDerivWithinAt_pi.1 (solution_fst hz ht.le) a).hasDerivAt (Ici_mem_nhds ht)
  have hmin : IsLocalMin (fun s => (z s).1 a) t :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => by
      change (z t).1 a ≤ (z s).1 a
      rw [ha]
      exact ((solution_feasible hP hz h0 (le_of_lt hs)).1 a).1
  have h1 := hmin.hasDerivAt_eq_zero hd
  rw [field_fst, ha, zero_mul, sub_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by
    by_cases hc : a = c
    · subst hc
      rw [ha, mul_zero]
    · exact mul_nonneg (linearMatrix_nonneg hP (fun a => (hf.2 a).le) hc) (hf.1 c).1).1 h1 b
        (Finset.mem_univ b)
  exact (mul_eq_zero.1 h2).resolve_left hpos.ne'

end Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal
