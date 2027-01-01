/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.MahlerSpan
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Module

/-!
# Changing the coefficient field in a Mahler system

Polynomial linear dependence of a family with rational coefficients descends from `ℂ` to `ℚ`
by projecting the coefficients of the relation along a rational linear functional.
-/

open scoped LaurentSeries Polynomial PowerSeries RatFunc
open Submodule

namespace AutomaticDecimalTranscendence

variable {K L ι : Type} [Field K] [Field L] [Fintype ι]

/-- A field homomorphism `f : K →+* L` acts on Laurent series via `IsFractionRing.lift` of
the coefficient map on power series. -/
public noncomputable def liftSeries (f : K →+* L) : K⸨X⸩ →+* L⸨X⸩ := by
  refine IsFractionRing.lift (A := K⟦X⟧) (K := K⸨X⸩) (L := L⸨X⸩)
    (g := (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map f)) ?_
  intro a b h
  exact PowerSeries.map_injective f f.injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ) h)

/-- On power series, `liftSeries` maps the coefficients by `f`. -/
public theorem liftSeries_coe (f : K →+* L) (F : K⟦X⟧) :
    liftSeries f F = (PowerSeries.map f F : L⸨X⸩) := by
  refine IsFractionRing.lift_algebraMap (K := K⸨X⸩)
    (g := (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map f)) ?_ F

private theorem compatible (f : K →+* L) :
    ∃ φ : K⟮X⟯ →+* L⟮X⟯, (algebraMap L⟮X⟯ L⸨X⸩).comp φ =
      (liftSeries f).comp (algebraMap K⟮X⟯ K⸨X⸩) := by
  let g := (algebraMap L[X] L⟮X⟯).comp (Polynomial.mapRingHom f)
  have hg : Function.Injective g := (IsFractionRing.injective L[X] L⟮X⟯).comp
    (Polynomial.map_injective f f.injective)
  refine ⟨IsFractionRing.lift hg, IsFractionRing.ringHom_ext (A := K[X]) ?_⟩
  intro a
  rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  change algebraMap L⟮X⟯ L⸨X⸩ (a.map f : L⟮X⟯) = liftSeries f (algebraMap K⟮X⟯ K⸨X⸩ (a : K⟮X⟯))
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, Polynomial.polynomial_map_coe, liftSeries_coe]

private theorem map_expand (f : K →+* L) (p : ℕ) [NeZero p] (F : K⟦X⟧) :
    liftSeries f (LaurentSeries.expand K p F) = LaurentSeries.expand L p (liftSeries f F) := by
  rw [expand_coe, liftSeries_coe, liftSeries_coe, expand_coe, PowerSeries.map_expand]

private theorem project_relation (F : ι → ℚ⟦X⟧) (a : ι → ℂ[X])
    (ha : ∑ i, (a i : ℂ⟦X⟧) * PowerSeries.map (algebraMap ℚ ℂ) (F i) = 0)
    (hne : ∃ i, a i ≠ 0) :
    ∃ b : ι → ℚ[X], (∑ i, (b i : ℚ⟦X⟧) * F i = 0) ∧ ∃ i, b i ≠ 0 := by
  obtain ⟨j, hj⟩ := hne
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one ℚ
    (Polynomial.leadingCoeff_ne_zero.mpr hj)
  let b : ι → ℚ[X] := fun i => AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange π (map_zero π) (AddMonoidAlgebra.coeff (a i)))
  have hb (i n) : (b i).coeff n = π ((a i).coeff n) := rfl
  refine ⟨b, ?_, j, ?_⟩
  · have hmul (x : ℂ) (y : ℚ) : π (x * algebraMap ℚ ℂ y) = π x * y := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    ext n
    have h := congrArg (fun z => π (PowerSeries.coeff n z)) ha
    simpa only [map_sum, PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_map,
      hmul, map_zero, hb] using h
  · intro h
    have he := hb j (a j).natDegree
    rw [h, Polynomial.coeff_zero, Polynomial.coeff_natDegree, hπ] at he
    exact zero_ne_one he

private theorem polynomial_relation (F : ι → K⟦X⟧) :
    ¬ LinearIndependent K⟮X⟯ (fun i => (F i : K⸨X⸩)) ↔
      ∃ a : ι → K[X], (∑ i, (a i : K⟦X⟧) * F i = 0) ∧ ∃ i, a i ≠ 0 := by
  rw [← LinearIndependent.iff_fractionRing K[X] K⟮X⟯, Fintype.not_linearIndependent_iff]
  refine exists_congr fun a => and_congr_left' ?_
  rw [← map_eq_zero_iff (HahnSeries.ofPowerSeries ℤ K) HahnSeries.ofPowerSeries_injective]
  simp only [map_sum, map_mul, Algebra.smul_def, Polynomial.algebraMap_hahnSeries_apply]

omit [Fintype ι] in
private theorem lift_independent [Finite ι] (F : ι → ℚ⟦X⟧)
    (hi : LinearIndependent ℚ⟮X⟯ (fun i => (F i : ℚ⸨X⸩))) :
    LinearIndependent ℂ⟮X⟯ (fun i => liftSeries (algebraMap ℚ ℂ) (F i)) := by
  let _ := Fintype.ofFinite ι
  simp_rw [liftSeries_coe]
  by_contra h
  obtain ⟨a, ha, hn⟩ := (polynomial_relation (fun i => PowerSeries.map (algebraMap ℚ ℂ) (F i))).mp h
  exact (polynomial_relation F).mpr (project_relation F a ha hn) hi

omit [Fintype ι] in
private theorem lift_span [Finite ι] (f : K →+* L) (p : ℕ) [NeZero p] (F : ι → K⟦X⟧)
    (h : span K⟮X⟯ (Set.range fun i => (F i : K⸨X⸩)) ≤
      span K⟮X⟯ (Set.range fun i => LaurentSeries.expand K p (F i))) :
    span L⟮X⟯ (Set.range fun i => liftSeries f (F i)) ≤
      span L⟮X⟯ (Set.range fun i => LaurentSeries.expand L p (liftSeries f (F i))) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨φ, hφ⟩ := compatible f
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K⟮X⟯).mp (h (subset_span ⟨i, rfl⟩))
  refine (mem_span_range_iff_exists_fun L⟮X⟯).mpr ⟨φ ∘ a, ?_⟩
  have he (b : K⟮X⟯) : algebraMap L⟮X⟯ L⸨X⸩ (φ b) = liftSeries f (algebraMap K⟮X⟯ K⸨X⸩ b) :=
    DFunLike.congr_fun hφ b
  have H := congrArg (liftSeries f) ha
  simp only [Algebra.smul_def, map_sum, map_mul, map_expand] at H
  simpa only [Function.comp_apply, Algebra.smul_def, he] using H

/-- For `p > 1`, a finite family of series in `ℚ[[X]]` independent over `ℚ(X)` and in
the `ℚ(X)`-span of its substitutions `X ↦ X^p` is independent even against coefficients
in `ℚ((X))` algebraic over `ℚ(X)`. -/
public theorem independent_rational_mahler (p : ℕ) [NeZero p] (hp : 1 < p) (F : ι → ℚ⟦X⟧)
    (hi : LinearIndependent ℚ⟮X⟯ (fun i => (F i : ℚ⸨X⸩)))
    (h : span ℚ⟮X⟯ (Set.range fun i => (F i : ℚ⸨X⸩)) ≤
      span ℚ⟮X⟯ (Set.range fun i => LaurentSeries.expand ℚ p (F i)))
    (a : ι → ℚ⸨X⸩) (ha : ∀ i, IsIntegral ℚ⟮X⟯ (a i))
    (he : ∑ i, a i * (F i : ℚ⸨X⸩) = 0) : ∀ i, a i = 0 := by
  let f := algebraMap ℚ ℂ
  obtain ⟨φ, hφ⟩ := compatible f
  have hG := independent_mahler p hp _ (lift_independent F hi) (lift_span f p F h)
  let b (i : ι) : algebraicClosure ℂ⟮X⟯ ℂ⸨X⸩ := ⟨liftSeries f (a i),
    mem_algebraicClosure_iff'.mpr ((ha i).map_of_comp_eq φ (liftSeries f) hφ)⟩
  have hz := congrArg (liftSeries f) he
  simp only [map_sum, map_mul, map_zero] at hz
  intro i
  have hb := Fintype.linearIndependent_iff.mp hG b hz i
  exact (map_eq_zero_iff _ (liftSeries f).injective).mp (congrArg Subtype.val hb)

end AutomaticDecimalTranscendence
