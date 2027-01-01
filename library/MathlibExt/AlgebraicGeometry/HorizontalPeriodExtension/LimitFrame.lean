/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Normalization
import Mathlib.Analysis.Analytic.Constructions

/-!
# Limit frames and inclusions

Single column replacements of the normalized pivot matrix give the entries of the
frame. The functionals selected by the pivot remain dual at the center by continuity. A
second application of continuity extends inclusions of subspaces across the puncture.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "P₀" => nhdsWithin (0 : ℂ) {0}ᶜ

/-- In a finite-dimensional ambient space, inclusion near the puncture extends to zero for
two families admitting local analytic frames at zero, possibly of different ranks. -/
theorem FramedAt.le_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {k m : ℕ} {U V : ℂ → Submodule ℂ F}
    (hu : FramedAt k U 0) (hv : FramedAt m V 0) (hle : ∀ᶠ z in P₀, U z ≤ V z) :
    U 0 ≤ V 0 := by
  obtain ⟨s, hs, eu⟩ := hu
  obtain ⟨v, hv, ev⟩ := hv
  obtain ⟨l, dl, hl⟩ := moving_dual (fun i => (hv i).differentiableAt)
    ev.self_of_nhds.independent
  rw [eu.self_of_nhds.span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let h (t : ℂ) := ∑ j, l j t (s i t) • v j t
  have dh : DifferentiableAt ℂ h 0 :=
    DifferentiableAt.fun_sum (A := fun j t => l j t (s i t) • v j t) fun j _ =>
      ((dl j).clm_apply (hs i).differentiableAt).smul (hv j).differentiableAt
  have eq : h 0 = s i 0 := by
    apply agree_zero dh.continuousAt (hs i).continuousAt
    filter_upwards [hle, eu.filter_mono nhdsWithin_le_nhds, ev.filter_mono nhdsWithin_le_nhds,
      hl.filter_mono nhdsWithin_le_nhds] with t ht hu hv hl' using hv.expand hl' (ht (hu.mem i))
  change s i 0 ∈ V 0
  rw [← eq]
  exact (V 0).sum_mem fun j _ => (V 0).smul_mem _ (ev.self_of_nhds.mem j)

/-- A finite family of curves analytic at zero remains independent there if a fixed family of
functionals is dual to their values in a punctured neighborhood. -/
theorem independent_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {k : ℕ} {s : Fin k → ℂ → F} {l : Fin k → F →L[ℂ] ℂ}
    (hs : ∀ i, AnalyticAt ℂ (s i) 0)
    (h : ∀ᶠ t in P₀, IsDual (fun i => s i t) l) :
    LinearIndependent ℂ (fun i => s i 0) := by
  suffices IsDual (fun i => s i 0) l from this.independent
  intro i j
  exact agree_zero (g := fun _ => if j = i then (1 : ℂ) else 0)
    ((l i).continuous.continuousAt.comp (hs j).continuousAt) continuousAt_const
    (h.mono fun _ ht => ht i j)

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)
local notation "π₁" => Function.Periodic.qParam 1

variable {b k : ℕ} {p : ℤ}

/-- Suppose the deck difference has zero `b`th power and the level has rank `k` at `i`. There
are `k` curves analytic at zero, independent there, and forming a frame of the descended
level at order `b` near the puncture. -/
theorem limit_vectors (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k) :
    ∃ s : Fin k → ℂ → E, (∀ i, AnalyticAt ℂ (s i) 0) ∧
      LinearIndependent ℂ (fun i => s i 0) ∧
      ∀ᶠ t in P₀, IsFrame (descended H b p t) (fun i => s i t) := by
  obtain ⟨d, m, hd, h⟩ := descended_minors H hT hk
  have hv : ∀ᶠ t in P₀, FramedAt k (descended H b p) t := by
    filter_upwards [self_mem_nhdsWithin, Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht ht'
    exact descended_framed H hT hk ht (by simpa [Metric.mem_ball] using ht')
  obtain ⟨a, g, dg, he⟩ := pivot_frame hv d h
  let c := fun (i : Fin k) (j : Fin r) => Function.update a i (Sum.inr j)
  let e₀ := EuclideanSpace.equiv (Fin r) ℂ
  let s := fun i t => e₀.symm (fun j => g (c i j) t)
  have hs (i) : AnalyticAt ℂ (s i) 0 :=
    (e₀.symm.analyticAt _).comp (AnalyticAt.pi (fun j => dg (c i j)))
  have hu : ∀ᶠ t in P₀, IsFrame (descended H b p t) (fun i => s i t) ∧
      IsDual (fun i => s i t) (d ∘ a) := by
    filter_upwards [he] with t ht
    obtain ⟨v, h₁, h₂, h₃⟩ := ht
    have eq : (fun i => s i t) = v := by
      funext i
      apply e₀.injective
      unfold s
      rw [e₀.apply_symm_apply]
      funext j
      have heq := (h₃ (c i j)).symm.trans (h₂.replacement i (Sum.inr j))
      rw [hd] at heq
      exact heq
    rw [eq]
    exact ⟨h₁, h₂⟩
  exact ⟨s, hs, independent_zero hs (hu.mono fun _ ht => ht.2), hu.mono fun _ ht => ht.1⟩

/-- When the deck difference has zero `b`th power, each level extends in Euclidean
coordinates. The extension has local analytic frames on the open unit disk of the same rank
as the level at `i`, agrees with the descended level at order `b` away from zero in the disk,
and vanishes outside. -/
theorem extend_level (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (p : ℤ) :
    ∃ U : ℂ → Submodule ℂ E,
      (∀ t : ℂ, ‖t‖ < 1 → FramedAt (Module.finrank ℂ (level H p Complex.I)) U t) ∧
      (∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → U t = descended H b p t) ∧
      ∀ t : ℂ, 1 ≤ ‖t‖ → U t = ⊥ := by
  let k := Module.finrank ℂ (level H p Complex.I)
  obtain ⟨s, ds, hs, he⟩ := limit_vectors H hT (p := p) (k := k) rfl
  let U (t : ℂ) := if ‖t‖ < 1 then
    if t = 0 then Submodule.span ℂ (Set.range fun i => s i 0) else descended H b p t
    else ⊥
  have eq (t : ℂ) (ht : t ≠ 0) (ht' : ‖t‖ < 1) : U t = descended H b p t := by
    simp [U, ht, ht']
  refine ⟨U, ?_, eq, fun t ht => by simp [U, not_lt.mpr ht]⟩
  intro t ht
  have hball : ∀ᶠ u in nhds t, ‖u‖ < 1 := continuousAt_id.norm.eventually (gt_mem_nhds ht)
  by_cases ht' : t = 0
  · subst t
    refine ⟨s, ds, ?_⟩
    filter_upwards [hball, eventually_nhdsWithin_iff.mp he] with u hu hu'
    by_cases h : u = 0
    · subst u
      exact ⟨hs, by unfold U; rw [ite_eq_left ht, ite_eq_left rfl]⟩
    rw [eq u h hu]
    exact hu' h
  obtain ⟨v, dv, hv⟩ := descended_framed H hT (p := p) (k := k) rfl ht' ht
  refine ⟨v, dv, ?_⟩
  filter_upwards [hball, hv, eventually_ne_nhds ht'] with u hu hu' hn
  rw [eq u hn hu]
  exact hu'

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
