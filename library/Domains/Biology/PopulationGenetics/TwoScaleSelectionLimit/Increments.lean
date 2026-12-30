/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Dynamics
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Jump
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional moments of empirical increments

Partition by the starting configuration, apply the generator formula with a deterministic
center, and sum over the partition. The constants do not depend on the starting event.
-/

open MeasureTheory Filter Set Topology
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ+} {w σ ρ : ℝ}
    (e : Evolution m n w σ ρ P) {s t C : ℝ} {A : Set Ω}

/-- A time slice of the evolution is measurable for the ambient measurable space. -/
public lemma Evolution.measurable_at (t : ℝ) : Measurable (e.X t) :=
  (e.adapted t).mono (e.past.le t) le_rfl

variable [IsFiniteMeasure P]

private lemma dynkin_le (F : Configuration m n → ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[e.past s] A) (hzero : ∀ ω ∈ A, F (e.X s ω) = 0)
    (h : ∀ u ∈ Ioc s t, (∫ ω in A, accelerated w σ ρ F (e.X u ω) ∂P) ≤ C * P.real A) :
    (∫ ω in A, F (e.X t ω) ∂P) ≤ C * (t - s) * P.real A := by
  have hA' : MeasurableSet A := e.past.le _ _ hA
  have hprod := integrable_config (P := (volume.restrict (Ioc s t)).prod (P.restrict A))
    e.measurable (accelerated w σ ρ F)
  calc
    _ = ∫ ω in A, F (e.X t ω) - F (e.X s ω) ∂P :=
      setIntegral_congr_fun hA' (fun ω hω => by simp [hzero ω hω])
    _ = (∫ u in Ioc s t, ∫ ω in A, accelerated w σ ρ F (e.X u ω) ∂P) := e.dynkin F hs ht hA
    _ ≤ ∫ _u in Ioc s t, C * P.real A := setIntegral_mono_on hprod.integral_prod_left
      (integrable_const _) measurableSet_Ioc h
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr ht),
                        smul_eq_mul]; ring

private lemma centered_two (F : Configuration m n → ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[e.past s] A) (hzero : ∀ ω ∈ A, F (e.X s ω) = 0)
    (h : ∀ x, accelerated w σ ρ F x ≤ C) :
    (∫ ω in A, F (e.X t ω) ∂P) ≤ C * (t - s) * P.real A := by
  apply dynkin_le e F hs ht hA hzero
  intro u _
  have hu := integrable_config (P := P.restrict A) (e.measurable_at u) (accelerated w σ ρ F)
  refine (integral_mono hu (integrable_const C) (fun ω => h _)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma centered_four (F : Configuration m n → ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[e.past s] A) (hzero : ∀ ω ∈ A, F (e.X s ω) = 0)
    (hC : 0 ≤ C) (h : ∀ x, accelerated w σ ρ F x ≤ C)
    (h' : ∀ x, accelerated w σ ρ (fun y => F y ^ 2) x ≤ C * (F x + ((m : ℝ)⁻¹) ^ 2)) :
    (∫ ω in A, F (e.X t ω) ^ 2 ∂P) ≤ C * (C * (t - s) + ((m : ℝ)⁻¹) ^ 2) * (t - s) * P.real A := by
  refine dynkin_le e (fun y => F y ^ 2) hs ht hA (fun ω hω => by simp [hzero ω hω]) ?_
  intro u hu
  have hF := integrable_config (P := P.restrict A) (e.measurable_at u) F
  have hG := integrable_config (P := P.restrict A) (e.measurable_at u)
    (accelerated w σ ρ (fun y => F y ^ 2))
  have h₂ := (centered_two e F hs hu.1.le hA hzero h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub hu.2 le_rfl) hC)
      measureReal_nonneg)
  let r := ((m : ℝ)⁻¹) ^ 2
  calc
    _ ≤ ∫ ω in A, C * (F (e.X u ω) + r) ∂P :=
      integral_mono hG ((hF.add (integrable_const r)).const_mul C) (fun _ => h' _)
    _ = C * ((∫ ω in A, F (e.X u ω) ∂P) + P.real A * r) := by
      rw [integral_const_mul, integral_add hF (integrable_const r), setIntegral_const, smul_eq_mul]
    _ ≤ C * (C * (t - s) * P.real A + P.real A * r) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h₂ _) hC
    _ = _ := by unfold r; ring

private lemma partition_le (F : Configuration m n → Configuration m n → ℝ)
    (hA : MeasurableSet[e.past s] A)
    (h : ∀ y B, MeasurableSet[e.past s] B → (∀ ω ∈ B, e.X s ω = y) →
      (∫ ω in B, F y (e.X t ω) ∂P) ≤ C * P.real B) :
    (∫ ω in A, F (e.X s ω) (e.X t ω) ∂P) ≤ C * P.real A := by
  let B := fun y => A ∩ {ω | e.X s ω = y}
  have hB (y) : MeasurableSet[e.past s] (B y) :=
    hA.inter ((e.adapted s) (measurableSet_singleton y))
  have hB' (y) : MeasurableSet (B y) := e.past.le s _ (hB y)
  have hd : Pairwise (fun y z => Disjoint (B y) (B z)) := fun _ _ hne =>
    Set.disjoint_left.mpr fun _ hy hz => hne (hy.2.symm.trans hz.2)
  have hu : A = ⋃ y, B y := by ext ω; simp [B]
  have heq (y) : EqOn (fun ω => F y (e.X t ω)) (fun ω => F (e.X s ω) (e.X t ω)) (B y) := by
    intro ω hω
    have hω₂ : e.X s ω = y := hω.2
    simp [hω₂]
  have hi (y) : IntegrableOn (fun ω => F (e.X s ω) (e.X t ω)) (B y) P := by
    have hj := integrable_config (P := P.restrict (B y)) (e.measurable_at t) (F y)
    exact IntegrableOn.congr_fun hj (heq y) (hB' y)
  rw [hu, integral_iUnion_fintype hB' hd hi, measureReal_iUnion_fintype hd hB', Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← setIntegral_congr_fun (hB' y) (heq y)]
  exact h y (B y) (hB y) fun _ hω => hω.2

/-- For an evolution under a finite measure and `0 ≤ s ≤ t`, suppose the centered square
and fourth power of `Y` have generator upper bounds `C ≥ 0` and `C * (increment² + m⁻²)`.
For `h = t-s` their increment moments integrated over any event `A` at `s` are at most
`C * h * P(A)` and `C * (C * h + m⁻²) * h * P(A)`, respectively. -/
public theorem Evolution.increment_bounds (Y : Configuration m n → ℝ) (hC : 0 ≤ C)
    (h : ∀ x y, accelerated w σ ρ (fun z => (Y z - Y y) ^ 2) x ≤ C ∧
      accelerated w σ ρ (fun z => (Y z - Y y) ^ 4) x ≤ C * ((Y x - Y y) ^ 2 + ((m : ℝ)⁻¹) ^ 2))
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[e.past s] A) :
    (∫ ω in A, (Y (e.X t ω) - Y (e.X s ω)) ^ 2 ∂P) ≤ C * (t - s) * P.real A ∧
    (∫ ω in A, (Y (e.X t ω) - Y (e.X s ω)) ^ 4 ∂P) ≤
      C * (C * (t - s) + ((m : ℝ)⁻¹) ^ 2) * (t - s) * P.real A := by
  constructor
  · refine partition_le e (fun y z => (Y z - Y y) ^ 2) hA fun y B hB hy => ?_
    exact centered_two e _ hs ht hB (fun ω hω => by simp [hy ω hω]) fun x => (h x y).1
  · refine partition_le e (fun y z => (Y z - Y y) ^ 4) hA fun y B hB hy => ?_
    have h₄ (x : Configuration m n) := (h x y).2
    simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul] at h₄ ⊢
    exact centered_four e (fun z => (Y z - Y y) ^ 2) hs ht hB (fun ω hω => by simp [hy ω hω])
      hC (fun x => (h x y).1) h₄

end Domains.Biology.PopulationGenetics.TwoScaleSelection
