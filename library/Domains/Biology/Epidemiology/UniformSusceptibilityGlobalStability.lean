/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Logic.Relation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Transform
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.FiniteMaxBarrier
import MathlibExt.Analysis.Control.Barbalat
import Domains.Biology.Epidemiology.SEIRGlobalStability

/-!
# Sharp global threshold for epidemic models with uniform susceptibility

The theorem `sharp_global_threshold` gives global forward existence in the nonnegative state
space, disease-free stability at and below the threshold, and endemic stability above it.
-/

@[expose] public section

namespace WantedExt.Biology.UniformSusceptibilityGlobalStabilityWanted

open Filter Topology

/-- Parameters of the epidemic model with one uniformly susceptible class and finitely many
post-infection classes. Column `j` of `M` records outflow from class `j`; its off-diagonal
entry `M i j` is minus the transfer rate from `j` to `i`. -/
structure Params (ι : Type*) where
  recruit : ℝ
  deathS : ℝ
  death : ι → ℝ
  beta : ι → ℝ
  p : ι → ℝ
  M : Matrix ι ι ℝ

namespace Params

/-- A path of post-infection transfers from class `j` to class `i`, allowing a path of
length zero. -/
def TransferReachable {ι : Type*} (P : Params ι) (j i : ι) : Prop :=
  Relation.ReflTransGen (fun a b => a ≠ b ∧ P.M b a < 0) j i

/-- The model hypotheses: recruitment `Π > 0`, death rates `μ_S > 0` and `μ_j > 0`,
transmission rates `β_j ≥ 0` with some `β_j > 0`, entry proportions `p_j ≥ 0` with
`∑_j p_j = 1`, column sums `∑_i M_ij = μ_j`, `M` a non-singular M-matrix, and every class `i`
reachable by post-infection transfers from some class `j` with `p_j > 0`. The column sums and
the nonpositive off-diagonal entries give `M_jj = μ_j + ∑_{i ≠ j} m_ij`, where `m_ij = -M_ij` off
the diagonal; irreducibility of `M` is not required. -/
structure Admissible {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Params ι) : Prop where
  recruit_pos : 0 < P.recruit
  deathS_pos : 0 < P.deathS
  death_pos : ∀ j, 0 < P.death j
  beta_nonneg : ∀ j, 0 ≤ P.beta j
  beta_pos : ∃ j, 0 < P.beta j
  p_nonneg : ∀ j, 0 ≤ P.p j
  p_sum : ∑ j, P.p j = 1
  column_sum : ∀ j, ∑ i, P.M i j = P.death j
  nonsingularMMatrix : P.M.IsNonsingularMMatrix
  reachable : ∀ i, ∃ j, 0 < P.p j ∧ P.TransferReachable j i

/-- The force of infection `λ = βᵀ x`. -/
noncomputable def force {ι : Type*} [Fintype ι] (P : Params ι) (x : ι → ℝ) : ℝ :=
  dotProduct P.beta x

/-- The model `S' = Π - μ_S S - λ S`, `x' = λ S p - M x`, without return to `S`. -/
noncomputable def field {ι : Type*} [Fintype ι] (P : Params ι)
    (z : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  (P.recruit - P.deathS * z.1 - P.force z.2 * z.1,
    fun j => P.force z.2 * z.1 * P.p j - P.M.mulVec z.2 j)

/-- The basic reproduction number `R₀ = (Π / μ_S) βᵀ M⁻¹ p`. -/
noncomputable def R0 {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Params ι) : ℝ :=
  P.recruit / P.deathS * dotProduct P.beta (P.M⁻¹.mulVec P.p)

/-- The disease-free equilibrium `(Π / μ_S, 0)`. -/
noncomputable def diseaseFree {ι : Type*} (P : Params ι) : ℝ × (ι → ℝ) :=
  (P.recruit / P.deathS, 0)

/-- Initial states that can eventually transmit: some populated post-infection class can
reach a class with positive transmission rate. This includes latent infections with zero
initial force of infection, and excludes populations confined to classes that never transmit.
Positive recruitment permits subsequent transmission even if initially `S = 0`. -/
def CanTransmit {ι : Type*} (P : Params ι) (z : ℝ × (ι → ℝ)) : Prop :=
  ∃ j i, 0 < z.2 j ∧ P.TransferReachable j i ∧ 0 < P.beta i

end Params

/-- The closed nonnegative state space of the epidemic model. -/
def Nonnegative {ι : Type*} (z : ℝ × (ι → ℝ)) : Prop :=
  0 ≤ z.1 ∧ ∀ j, 0 ≤ z.2 j

/-- Lyapunov stability relative to the nonnegative state space and attraction of every
forward integral curve whose initial state belongs to the basin `A`. Derivatives at time zero
are taken within `[0, ∞)`. -/
def GloballyStable {ι : Type*} [Fintype ι] (P : Params ι)
    (A : Set (ℝ × (ι → ℝ))) (e : ℝ × (ι → ℝ)) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → ℝ × (ι → ℝ),
    IsIntegralCurveOn z (fun _ => P.field) (Set.Ici 0) → Nonnegative (z 0) →
      dist (z 0) e < δ → ∀ t, 0 ≤ t → dist (z t) e < ε) ∧
    ∀ z : ℝ → ℝ × (ι → ℝ), IsIntegralCurveOn z (fun _ => P.field) (Set.Ici 0) →
      Nonnegative (z 0) → z 0 ∈ A → Tendsto z atTop (𝓝 e)

section Proof

open Set Matrix
open MathlibExt.Analysis.ODE

private abbrev State (ι : Type*) := ℝ × (ι → ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Params ι}

private noncomputable def transfer (A : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else -A i j

omit [Fintype ι] in
private theorem transfer_nonneg {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) (i j : ι) :
    0 ≤ transfer A i j := by
  by_cases h : i = j
  · simp [transfer, h]
  · simpa [transfer, h] using hA i j h

private theorem mulVec_eq_diagonal_sub (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (A *ᵥ x) i = A i i * x i - ∑ j, transfer A i j * x j := by
  have h (j : ι) : A i j * x j + transfer A i j * x j =
      if i = j then A i i * x i else 0 := by
    by_cases hij : i = j
    · subst j
      simp [transfer]
    · simp [transfer, hij]
  have he := congrArg (fun f : ι → ℝ => ∑ j, f j) (funext h)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  exact eq_sub_of_add_eq he

private theorem positive_of_inflow {A : Matrix ι ι ℝ} (hA : A.IsZMatrix)
    {x b : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hb : ∀ j, 0 ≤ b j) (he : A *ᵥ x = b)
    {i : ι} (h : 0 < b i ∨ ∃ j, 0 < transfer A i j * x j) : 0 < x i := by
  have he' := congrFun he i
  rw [mulVec_eq_diagonal_sub] at he'
  have hn (j : ι) : 0 ≤ transfer A i j * x j :=
    mul_nonneg (transfer_nonneg hA i j) (hx j)
  refine (hx i).lt_of_ne (Ne.symm fun hzero => ?_)
  rw [hzero, mul_zero, zero_sub] at he'
  rcases h with hi | ⟨j, hj⟩
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => hn j]
  · have := Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ j)
    linarith [hb i]

-- The entry profile and transmission weights solve the right and left linear systems.
private noncomputable def entryProfile (P : Params ι) : ι → ℝ := P.M⁻¹ *ᵥ P.p

private noncomputable def weight (P : Params ι) : ι → ℝ := P.beta ᵥ* P.M⁻¹

private theorem det_unit (hP : P.Admissible) : IsUnit P.M.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp hP.nonsingularMMatrix.isUnit

private theorem entryProfile_eq (hP : P.Admissible) : P.M *ᵥ entryProfile P = P.p := by
  rw [entryProfile, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_unit hP),
    Matrix.one_mulVec]

private theorem entryProfile_pos (hP : P.Admissible) (i : ι) : 0 < entryProfile P i := by
  have hn (j : ι) : 0 ≤ entryProfile P j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hP.nonsingularMMatrix.inv_nonneg j k) (hP.p_nonneg k)
  obtain ⟨j, hj, hp⟩ := hP.reachable i
  induction hp with
  | refl =>
    exact positive_of_inflow hP.nonsingularMMatrix.1 hn hP.p_nonneg (entryProfile_eq hP) (.inl hj)
  | tail _ hab ih =>
    apply positive_of_inflow hP.nonsingularMMatrix.1 hn hP.p_nonneg (entryProfile_eq hP)
    exact .inr ⟨_, mul_pos (by simpa [transfer, hab.1.symm] using neg_pos.mpr hab.2) ih⟩

private theorem weight_nonneg (hP : P.Admissible) (j : ι) : 0 ≤ weight P j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hP.beta_nonneg i) (hP.nonsingularMMatrix.inv_nonneg i j)

private theorem weight_mul (hP : P.Admissible) : weight P ᵥ* P.M = P.beta := by
  rw [weight, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (det_unit hP), Matrix.vecMul_one]

private theorem weight_pos_of_beta_pos (hP : P.Admissible) {j : ι} (hj : 0 < P.beta j) :
    0 < weight P j := by
  apply positive_of_inflow (A := P.Mᵀ) (fun i k hik => hP.nonsingularMMatrix.1 k i hik.symm)
    (weight_nonneg hP) hP.beta_nonneg _ (.inl hj)
  rw [Matrix.mulVec_transpose, weight_mul hP]

private theorem force_nonneg (hP : P.Admissible) {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ P.force x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP.beta_nonneg j) (hx j)

private theorem force_pos (hP : P.Admissible) {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) {i : ι}
    (hi : 0 < P.beta i) (hxi : 0 < x i) : 0 < P.force x :=
  (mul_pos hi hxi).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg (hP.beta_nonneg j) (hx j)) (Finset.mem_univ i))

private noncomputable def gain (P : Params ι) : ℝ := P.force (entryProfile P)

private theorem gain_pos (hP : P.Admissible) : 0 < gain P := by
  obtain ⟨i, hi⟩ := hP.beta_pos
  exact force_pos hP (fun j => (entryProfile_pos hP j).le) hi (entryProfile_pos hP i)

private theorem weight_dot_p : weight P ⬝ᵥ P.p = gain P := by
  rw [gain, Params.force, entryProfile, Matrix.dotProduct_mulVec, weight]

omit [DecidableEq ι] in
private theorem force_smul (c : ℝ) (x : ι → ℝ) : P.force (c • x) = c * P.force x := by
  simp only [Params.force, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem diseaseFree_field (hP : P.Admissible) : P.field P.diseaseFree = 0 := by
  have he : P.deathS * (P.recruit / P.deathS) = P.recruit :=
    mul_div_cancel₀ _ hP.deathS_pos.ne'
  apply Prod.ext
  · simp [Params.field, Params.diseaseFree, Params.force, he]
  · funext i
    simp [Params.field, Params.diseaseFree, Params.force]

private noncomputable def endemic (P : Params ι) : State ι :=
  ((gain P)⁻¹, (P.recruit - P.deathS * (gain P)⁻¹) • entryProfile P)

private theorem endemic_incidence_pos (hP : P.Admissible) (hR : 1 < P.R0) :
    0 < P.recruit - P.deathS * (gain P)⁻¹ := by
  change 1 < P.recruit / P.deathS * gain P at hR
  rw [div_mul_eq_mul_div, lt_div_iff₀ hP.deathS_pos, one_mul] at hR
  rw [sub_pos, ← div_eq_mul_inv, div_lt_iff₀ (gain_pos hP)]
  exact hR

private theorem endemic_pos (hP : P.Admissible) (hR : 1 < P.R0) :
    0 < (endemic P).1 ∧ ∀ j, 0 < (endemic P).2 j :=
  ⟨inv_pos.mpr (gain_pos hP), fun j =>
    mul_pos (endemic_incidence_pos hP hR) (entryProfile_pos hP j)⟩

private theorem endemic_field (hP : P.Admissible) : P.field (endemic P) = 0 := by
  have h : P.force (endemic P).2 * (endemic P).1 = P.recruit - P.deathS * (gain P)⁻¹ := by
    change P.force (_ • entryProfile P) * (gain P)⁻¹ = _
    rw [force_smul, ← gain, mul_assoc, mul_inv_cancel₀ (gain_pos hP).ne', mul_one]
  apply Prod.ext
  · change P.recruit - P.deathS * (gain P)⁻¹ - P.force (endemic P).2 * (endemic P).1 = 0
    rw [h, sub_self]
  · funext j
    change P.force (endemic P).2 * (endemic P).1 * P.p j -
      (P.M *ᵥ ((P.recruit - P.deathS * (gain P)⁻¹) • entryProfile P)) j = 0
    simp [h, Matrix.mulVec_smul, entryProfile_eq hP, smul_eq_mul]

private theorem endemic_unique (hP : P.Admissible) {e : State ι}
    (hpos : ∃ j, 0 < e.2 j) (he : P.field e = 0) : e = endemic P := by
  have h₁ : P.recruit - P.deathS * e.1 - P.force e.2 * e.1 = 0 := congrArg Prod.fst he
  have h₂ : P.M *ᵥ e.2 = (P.force e.2 * e.1) • P.p := by
    funext j
    exact (sub_eq_zero.mp (congrFun (congrArg Prod.snd he) j)).symm
  have hlinear : e.2 = (P.force e.2 * e.1) • entryProfile P := by
    calc
      e.2 = P.M⁻¹ *ᵥ (P.M *ᵥ e.2) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (det_unit hP), Matrix.one_mulVec]
      _ = _ := by rw [h₂, Matrix.mulVec_smul, entryProfile]
  have hn : P.force e.2 ≠ 0 := by
    intro hz
    obtain ⟨j, hj⟩ := hpos
    have := congrFun hlinear j
    simp [hz] at this
    linarith
  have hf : P.force e.2 = (P.force e.2 * e.1) * gain P := by
    conv_lhs => rw [hlinear, force_smul, ← gain]
  have hs : e.1 = (gain P)⁻¹ := by
    have hm := mul_left_cancel₀ hn (show P.force e.2 * 1 = P.force e.2 * (e.1 * gain P) by
      simpa only [mul_one, ← mul_assoc] using hf)
    rw [← one_div]
    exact (eq_div_iff (gain_pos hP).ne').2 hm.symm
  have hw : P.force e.2 * e.1 = P.recruit - P.deathS * (gain P)⁻¹ := by
    nth_rw 1 [hs] at h₁
    linarith
  exact Prod.ext hs (by simpa only [endemic, hw] using hlinear)

omit [DecidableEq ι] in
private theorem contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  apply ContDiff.prodMk
  · simp only [Params.force, dotProduct]
    fun_prop
  · refine contDiff_pi.2 fun i => ?_
    simp only [Params.force, Matrix.mulVec, dotProduct]
    fun_prop

private noncomputable def coord (i : Option ι) : State ι →L[ℝ] ℝ :=
  match i with
  | none => ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)
  | some j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

private noncomputable def total : State ι →L[ℝ] ℝ :=
  coord none + ∑ j : ι, coord (some j)

omit [DecidableEq ι] in
private theorem total_eq (z : State ι) : total z = z.1 + ∑ j, z.2 j := by
  simp [total, coord]

-- The coordinate faces enforce nonnegativity and the remaining face bounds the total population.
private noncomputable def faces (i : Option (Option ι)) : State ι →L[ℝ] ℝ :=
  match i with
  | none => total
  | some j => -coord j

private noncomputable def region (B : ℝ) : Set (State ι) :=
  polyhedron faces (fun i => i.elim B (fun _ => 0))

omit [DecidableEq ι] in
private theorem region_iff {B : ℝ} {z : State ι} :
    z ∈ region B ↔ Nonnegative z ∧ total z ≤ B := by
  constructor
  · intro hz
    exact ⟨⟨by simpa [faces, coord] using hz (some none),
      fun j => by simpa [faces, coord] using hz (some (some j))⟩, hz none⟩
  · rintro ⟨hz, hB⟩ i
    cases i with
    | none => exact hB
    | some i =>
      cases i with
      | none => simpa [faces, coord] using hz.1
      | some j => simpa [faces, coord] using hz.2 j

omit [DecidableEq ι] in
private theorem region_compact (B : ℝ) : IsCompact (region B : Set (State ι)) := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron _ _)
  refine (Metric.isBounded_closedBall (x := (0 : State ι)) (r := max B 0)).subset fun z hz => ?_
  obtain ⟨hz, hB⟩ := region_iff.mp hz
  rw [total_eq] at hB
  have hsum : 0 ≤ ∑ j, z.2 j := Finset.sum_nonneg fun j _ => hz.2 j
  have h₁ : z.1 ≤ max B 0 := (by linarith : z.1 ≤ B).trans (le_max_left _ _)
  have h₂ (j : ι) : z.2 j ≤ max B 0 := by
    have := Finset.single_le_sum (fun i _ => hz.2 i) (Finset.mem_univ j)
    exact (by linarith [hz.1] : z.2 j ≤ B).trans (le_max_left _ _)
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  change dist z.1 (0 : ℝ) ≤ _ ∧ dist z.2 (0 : ι → ℝ) ≤ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1, dist_pi_le_iff (le_max_right B 0)]
  refine ⟨h₁, fun j => ?_⟩
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hz.2 j)] using h₂ j

private theorem region_inward (hP : P.Admissible) {d B : ℝ}
    (hd : d ≤ P.deathS) (hdi : ∀ j, d ≤ P.death j) (hB : P.recruit ≤ d * B)
    (z : State ι) (hz : z ∈ region B) (i : Option (Option ι))
    (hi : faces i z = i.elim B (fun _ => 0)) : faces i (P.field z) ≤ 0 := by
  have hn := (region_iff.mp hz).1
  cases i with
  | none =>
    change total z = B at hi
    change total (P.field z) ≤ 0
    have hout : ∑ j, (P.M *ᵥ z.2) j = ∑ j, P.death j * z.2 j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hP.column_sum]
    have hle : ∑ j, d * z.2 j ≤ ∑ j, P.death j * z.2 j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdi j) (hn.2 j)
    rw [total_eq] at hi
    rw [total_eq]
    simp only [Params.field, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.p_sum, mul_one, hout]
    rw [← Finset.mul_sum] at hle
    nlinarith [mul_le_mul_of_nonneg_right hd hn.1, congrArg (d * ·) hi]
  | some i =>
    cases i with
    | none =>
      change -z.1 = 0 at hi
      have he : z.1 = 0 := by linarith
      change -(P.recruit - P.deathS * z.1 - P.force z.2 * z.1) ≤ 0
      simpa [he] using hP.recruit_pos.le
    | some j =>
      change -z.2 j = 0 at hi
      have he : z.2 j = 0 := by linarith
      change -(P.force z.2 * z.1 * P.p j - (P.M *ᵥ z.2) j) ≤ 0
      rw [mulVec_eq_diagonal_sub, he, mul_zero, zero_sub]
      have hsum : 0 ≤ ∑ i, transfer P.M j i * z.2 i :=
        Finset.sum_nonneg fun i _ => mul_nonneg
          (transfer_nonneg hP.nonsingularMMatrix.1 j i) (hn.2 i)
      have hinc := mul_nonneg (mul_nonneg (force_nonneg hP hn.2) hn.1) (hP.p_nonneg j)
      linarith

private theorem exists_region (hP : P.Admissible) (z₀ : State ι) :
    ∃ B : ℝ, total z₀ < B ∧ ∀ z ∈ region B, ∀ i,
      faces i z = i.elim B (fun _ => 0) → faces i (P.field z) ≤ 0 := by
  let rates := insert P.deathS (Finset.univ.image P.death)
  have hn : rates.Nonempty := ⟨P.deathS, Finset.mem_insert_self _ _⟩
  let d := rates.min' hn
  have hd : 0 < d := by
    have hm := rates.min'_mem hn
    rcases Finset.mem_insert.mp hm with he | he
    · change 0 < rates.min' hn
      rw [he]
      exact hP.deathS_pos
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      change 0 < rates.min' hn
      rw [← hi]
      exact hP.death_pos i
  let B := max (total z₀) (P.recruit / d) + 1
  have hB : P.recruit ≤ d * B := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨B, (le_max_left _ _).trans_lt (lt_add_one _), ?_⟩
  apply region_inward hP (rates.min'_le _ (Finset.mem_insert_self _ _)) _ hB
  intro i
  exact rates.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

omit [DecidableEq ι] in
private theorem region_stays {B : ℝ}
    (hB : ∀ z ∈ region B, ∀ i, faces i z = i.elim B (fun _ => 0) → faces i (P.field z) ≤ 0)
    {z : ℝ → State ι} (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hz₀ : z 0 ∈ region B) {t : ℝ} (ht : 0 ≤ t) : z t ∈ region B :=
  mapsTo_polyhedron ((contDiff_field P).locallyLipschitz) hB
    (fun s hs => (hz s hs.1).mono Icc_subset_Ici_self) hz₀ ⟨ht, le_rfl⟩

omit [DecidableEq ι] in
private theorem region_exists_solution {B : ℝ}
    (hB : ∀ z ∈ region B, ∀ i, faces i z = i.elim B (fun _ => 0) → faces i (P.field z) ≤ 0)
    {z₀ : State ι} (hz₀ : z₀ ∈ region B) :
    ∃ z : ℝ → State ι, z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => P.field) (Ici 0) ∧
      ∀ t, 0 ≤ t → z t ∈ region B := by
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (region_compact B) (contDiff_field P).locallyLipschitz.locallyLipschitzOn
  obtain ⟨g, hg, heq⟩ := hL.extend_finite_dimension
  obtain ⟨z, ⟨hz₀', hz⟩, _⟩ := MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ => g) 0 z₀ _ (hg.continuous.comp continuous_snd) (fun _ => hg)
  have hst (t : ℝ) (ht : 0 ≤ t) : z t ∈ region B := by
    apply mapsTo_polyhedron hg.locallyLipschitz
      (fun x hx i hi => by simpa only [← heq hx] using hB x hx i hi)
      (fun s _ => (hz s).hasDerivWithinAt) (hz₀' ▸ hz₀) ⟨ht, le_rfl⟩
  exact ⟨z, hz₀', fun t ht => by simpa only [heq (hst t ht)] using (hz t).hasDerivWithinAt, hst⟩

open MathlibExt.Analysis.ODE.ScalarLinearPositivity
open MathlibExt.Analysis.ODE.BarrierDissipation
open MathlibExt.Biology.Epidemiology.SEIRVital
open scoped NNReal

private noncomputable def incidence (P : Params ι) (z : State ι) : ℝ := P.force z.2 * z.1

omit [DecidableEq ι] in
private theorem susceptible_deriv {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (z s).1)
      (P.recruit - P.deathS * (z t).1 - incidence P (z t)) (Ici 0) t :=
  (hz t ht).fst

omit [DecidableEq ι] in
private theorem infected_deriv {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivWithinAt (fun s => (z s).2 i)
      (incidence P (z t) * P.p i - (P.M *ᵥ (z t).2) i) (Ici 0) t :=
  hasDerivWithinAt_pi.mp (hz t ht).snd i

private theorem susceptible_pos (hP : P.Admissible) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t)) {t : ℝ} (ht : 0 < t) : 0 < (z t).1 := by
  apply pos_of_nonneg_of_hasDerivAt (fun s hs => (hn s hs).1)
    ((susceptible_deriv hz ht.le).hasDerivAt (Ici_mem_nhds ht)) ht
  intro hzero
  simpa [incidence, hzero] using hP.recruit_pos

private theorem infected_inflow_nonneg (hP : P.Admissible) {z : State ι} (hn : Nonnegative z)
    (i : ι) : 0 ≤ incidence P z * P.p i + ∑ j, transfer P.M i j * z.2 j :=
  add_nonneg (mul_nonneg (mul_nonneg (force_nonneg hP hn.2) hn.1) (hP.p_nonneg i))
    (Finset.sum_nonneg fun j _ => mul_nonneg (transfer_nonneg hP.nonsingularMMatrix.1 i j) (hn.2 j))

private theorem infected_pos_of_initial (hP : P.Admissible) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t)) {i : ι} (hi : 0 < (z 0).2 i) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z t).2 i := by
  refine pos_of_neg_mul_le_hasDerivWithinAt (k := P.M i i)
    (fun _ hs => infected_deriv hz hs i) ?_ hi ht
  intro s hs
  rw [mulVec_eq_diagonal_sub]
  linarith [infected_inflow_nonneg hP (hn s hs) i]

private theorem infected_pos_of_inflow (hP : P.Admissible) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t)) {t : ℝ} (ht : 0 < t) (i : ι)
    (hi : 0 < incidence P (z t) * P.p i ∨ ∃ j, 0 < transfer P.M i j * (z t).2 j) :
    0 < (z t).2 i := by
  apply pos_of_nonneg_of_hasDerivAt (fun s hs => (hn s hs).2 i)
    ((infected_deriv hz ht.le i).hasDerivAt (Ici_mem_nhds ht)) ht
  intro hzero
  rw [mulVec_eq_diagonal_sub, hzero, mul_zero, zero_sub, sub_neg_eq_add]
  have hinc := mul_nonneg (mul_nonneg (force_nonneg hP (hn t ht.le).2) (hn t ht.le).1)
    (hP.p_nonneg i)
  have hn' (j : ι) : 0 ≤ transfer P.M i j * (z t).2 j :=
    mul_nonneg (transfer_nonneg hP.nonsingularMMatrix.1 i j) ((hn t ht.le).2 j)
  rcases hi with hi | ⟨j, hj⟩
  · exact add_pos_of_pos_of_nonneg hi (Finset.sum_nonneg fun j _ => hn' j)
  · exact add_pos_of_nonneg_of_pos hinc
      (hj.trans_le (Finset.single_le_sum (fun j _ => hn' j) (Finset.mem_univ j)))

private theorem infected_pos_of_reachable (hP : P.Admissible) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t)) {t : ℝ} (ht : 0 < t) {i j : ι}
    (hji : P.TransferReachable j i) (hj : 0 < (z t).2 j) : 0 < (z t).2 i := by
  induction hji with
  | refl => exact hj
  | tail hpath hedge ih =>
    exact infected_pos_of_inflow hP hz hn ht _
      (.inr ⟨_, mul_pos (by simpa [transfer, hedge.1.symm] using neg_pos.mpr hedge.2) ih⟩)

private theorem infected_pos_of_canTransmit (hP : P.Admissible) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t)) (hcan : P.CanTransmit (z 0))
    {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (z t).2 i := by
  obtain ⟨j, k, hj, hjk, hk⟩ := hcan
  have hxk := infected_pos_of_reachable hP hz hn ht hjk
    (infected_pos_of_initial hP hz hn hj ht.le)
  have hinc : 0 < incidence P (z t) :=
    mul_pos (force_pos hP (hn t ht.le).2 hk hxk) (susceptible_pos hP hz hn ht)
  obtain ⟨l, hl, hli⟩ := hP.reachable i
  exact infected_pos_of_reachable hP hz hn ht hli
    (infected_pos_of_inflow hP hz hn ht l (.inl (mul_pos hinc hl)))

private noncomputable def entropy (e : State ι) (c : ι → ℝ) (z : State ι) : ℝ :=
  volterra e.1 z.1 + ∑ i, c i * volterra (e.2 i) (z.2 i)

private noncomputable def entropyRate (P : Params ι) (e : State ι) (c : ι → ℝ) (z : State ι) : ℝ :=
  (1 - e.1 / z.1) * (P.field z).1 +
    ∑ i, c i * ((1 - e.2 i / z.2 i) * (P.field z).2 i)

omit [DecidableEq ι] in
private theorem entropy_deriv {e : State ι} {c : ι → ℝ} {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (he : 0 < e.1) (hs : 0 < (z t).1) (hx : ∀ i, e.2 i = 0 ∨ 0 < e.2 i ∧ 0 < (z t).2 i) :
    HasDerivWithinAt (fun s => entropy e c (z s)) (entropyRate P e c (z t)) (Ici 0) t := by
  unfold entropy entropyRate
  apply HasDerivWithinAt.add
  · exact (hasDerivAt_volterra he.ne' hs.ne').comp_hasDerivWithinAt t (susceptible_deriv hz ht)
  · apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.const_mul
    rcases hx i with h | ⟨ha, hb⟩
    · simpa [h, volterra, Params.field, incidence] using infected_deriv hz ht i
    · exact (hasDerivAt_volterra ha.ne' hb.ne').comp_hasDerivWithinAt t (infected_deriv hz ht i)

omit [DecidableEq ι] in
private theorem volterra_nonneg_or_zero_base {a x : ℝ} (hx : 0 ≤ x)
    (h : a = 0 ∨ 0 < a ∧ 0 < x) : 0 ≤ volterra a x := by
  rcases h with rfl | ⟨ha, hx'⟩
  · simpa [volterra] using hx
  · exact volterra_nonneg ha hx'

omit [DecidableEq ι] in
private theorem entropy_nonneg {e z : State ι} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (he : 0 < e.1) (hs : 0 < z.1) (hn : Nonnegative z)
    (hx : ∀ i, e.2 i = 0 ∨ 0 < e.2 i ∧ 0 < z.2 i) : 0 ≤ entropy e c z :=
  add_nonneg (volterra_nonneg he hs) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hc i) (volterra_nonneg_or_zero_base (hn.2 i) (hx i)))

private noncomputable def lyapunovWeight (P : Params ι) : ι → ℝ := (gain P)⁻¹ • weight P

private theorem lyapunovWeight_nonneg (hP : P.Admissible) (i : ι) :
    0 ≤ lyapunovWeight P i :=
  mul_nonneg (inv_nonneg.mpr (gain_pos hP).le) (weight_nonneg hP i)

private theorem lyapunovWeight_pos (hP : P.Admissible) {i : ι} (hi : 0 < P.beta i) :
    0 < lyapunovWeight P i :=
  mul_pos (inv_pos.mpr (gain_pos hP)) (weight_pos_of_beta_pos hP hi)

private theorem lyapunovWeight_dot (hP : P.Admissible) :
    ∑ i, lyapunovWeight P i * P.p i = 1 := by
  simp only [lyapunovWeight, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  change (gain P)⁻¹ * (weight P ⬝ᵥ P.p) = 1
  rw [weight_dot_p, inv_mul_cancel₀ (gain_pos hP).ne']

private theorem diseaseFree_rate (hP : P.Admissible) (hR : P.R0 ≤ 1) {z : State ι}
    (hs : 0 < z.1) (hn : Nonnegative z) :
    entropyRate P P.diseaseFree (lyapunovWeight P) z ≤
      -P.deathS * ((z.1 - P.diseaseFree.1) ^ 2 / z.1) := by
  set c := lyapunovWeight P
  have hweight : ∑ i, c i * (P.field z).2 i =
      incidence P z - (gain P)⁻¹ * P.force z.2 := by
    simp only [Params.field, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← mul_one (incidence P z), ← lyapunovWeight_dot hP, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold incidence; ring
    · simp only [c, lyapunovWeight, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      change (gain P)⁻¹ * (weight P ⬝ᵥ (P.M *ᵥ z.2)) = _
      rw [Matrix.dotProduct_mulVec, weight_mul hP]
      rfl
  have hthreshold : P.diseaseFree.1 ≤ (gain P)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (gain_pos hP)).2 hR
  have hterm : (P.diseaseFree.1 - (gain P)⁻¹) * P.force z.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hthreshold) (force_nonneg hP hn.2)
  have heq : P.recruit = P.deathS * P.diseaseFree.1 := by
    change P.recruit = P.deathS * (P.recruit / P.deathS)
    exact (mul_div_cancel₀ _ hP.deathS_pos.ne').symm
  simp only [entropyRate, Params.diseaseFree, Pi.zero_apply, zero_div, sub_zero, one_mul]
  rw [hweight]
  change (1 - P.diseaseFree.1 / z.1) *
    (P.recruit - P.deathS * z.1 - incidence P z) + _ ≤ _
  calc
    _ = -P.deathS * ((z.1 - P.diseaseFree.1) ^ 2 / z.1) +
        (P.diseaseFree.1 - (gain P)⁻¹) * P.force z.2 := by
      rw [heq, incidence]
      field_simp
      ring
    _ ≤ _ := add_le_of_nonpos_right hterm

private noncomputable def potential (u : ℝ) : ℝ := u - Real.log u

private theorem potential_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (1 - 1 / u) * (v - u) ≤ potential v - potential u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have he : (1 - 1 / u) * (v - u) = v - u - v / u + 1 := by
    field_simp
    ring
  rw [he, potential, potential]
  linarith

omit [DecidableEq ι] in
private theorem balanced_sum {A : ι → ι → ℝ} (hA : ∀ i, ∑ j, A i j = ∑ j, A j i)
    (f : ι → ℝ) : ∑ i, ∑ j, A i j * (f j - f i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => A i j * f j)]
  simp only [← Finset.sum_mul, ← hA, sub_self]

-- Weight the equilibrium transfer and infection flows by the destination weight. Their row
-- and column sums agree, so the potential differences cancel when summed over all flows.
private theorem endemic_rate (hP : P.Admissible) (hR : 1 < P.R0) {z : State ι}
    (hs : 0 < z.1) (hx : ∀ j, 0 < z.2 j) :
    entropyRate P (endemic P) (lyapunovWeight P) z ≤
      -P.deathS * ((z.1 - (endemic P).1) ^ 2 / z.1) := by
  let e := endemic P
  let c := lyapunovWeight P
  let a := z.1 / e.1
  let u (i : ι) := z.2 i / e.2 i
  let T (i j : ι) := c i * transfer P.M i j * e.2 j
  let N (i j : ι) := (c i * P.p i) * (e.1 * P.beta j * e.2 j)
  have he := endemic_pos hP hR
  have ha : 0 < a := div_pos hs he.1
  have hu (i : ι) : 0 < u i := div_pos (hx i) (he.2 i)
  have hc (i : ι) : 0 ≤ c i := mul_nonneg he.1.le (weight_nonneg hP i)
  have hT (i j : ι) : 0 ≤ T i j :=
    mul_nonneg (mul_nonneg (hc i) (transfer_nonneg hP.nonsingularMMatrix.1 i j)) (he.2 j).le
  have hN (i j : ι) : 0 ≤ N i j :=
    mul_nonneg (mul_nonneg (hc i) (hP.p_nonneg i))
      (mul_nonneg (mul_nonneg he.1.le (hP.beta_nonneg j)) (he.2 j).le)
  have hcp : ∑ i, c i * P.p i = 1 := lyapunovWeight_dot hP
  have hb : ∑ j, e.1 * P.beta j * e.2 j = incidence P e := by
    simp only [mul_assoc, ← Finset.mul_sum, incidence, Params.force, dotProduct]
    ring
  have hrow (i : ι) : ∑ j, (T i j + N i j) = c i * (P.M i i * e.2 i) := by
    have hf : incidence P e * P.p i - (P.M *ᵥ e.2) i = 0 :=
      congrFun (congrArg Prod.snd (endemic_field hP)) i
    rw [mulVec_eq_diagonal_sub] at hf
    simp only [Finset.sum_add_distrib, T, N, mul_assoc, ← Finset.mul_sum]
    have hb' : e.1 * (∑ j, P.beta j * e.2 j) = incidence P e := by
      unfold incidence Params.force dotProduct
      ring
    rw [hb', ← mul_add]
    exact congrArg (c i * ·) (by linarith)
  have hcol (j : ι) : ∑ i, (T i j + N i j) = c j * (P.M j j * e.2 j) := by
    have hw : P.Mᵀ *ᵥ c = e.1 • P.beta := by
      change P.Mᵀ *ᵥ (e.1 • weight P) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_transpose, weight_mul hP]
    have hf := congrFun hw j
    rw [mulVec_eq_diagonal_sub] at hf
    have ht (i : ι) : transfer P.Mᵀ j i = transfer P.M i j := by
      simp [transfer, eq_comm]
    simp only [ht, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at hf
    have ht' : ∑ i, c i * transfer P.M i j = ∑ i, transfer P.M i j * c i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [Finset.sum_add_distrib, T, N, ← Finset.sum_mul, hcp, one_mul, ht']
    linear_combination -e.2 j * hf
  have hbal (i : ι) : ∑ j, (T i j + N i j) = ∑ j, (T j i + N j i) :=
    (hrow i).trans (hcol i).symm
  have hin (i : ι) :
      c i * (P.field z).2 i =
        ∑ j, (T i j * (u j - u i) + N i j * (a * u j - u i)) := by
    have hu' (j : ι) : e.2 j * u j = z.2 j := by
      dsimp [u]
      exact mul_div_cancel₀ _ (he.2 j).ne'
    have ha' : e.1 * a = z.1 := by
      dsimp [a]
      exact mul_div_cancel₀ _ he.1.ne'
    have htransfer : ∑ j, T i j * u j = c i * ∑ j, transfer P.M i j * z.2 j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [T]
      rw [mul_assoc, hu', mul_assoc]
    have hnew : ∑ j, N i j * (a * u j) = c i * (incidence P z * P.p i) := by
      simp only [incidence, Params.force, dotProduct, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (c i * P.p i) * (e.1 * P.beta j * e.2 j) * (a * u j) =
        c i * (P.beta j * z.2 j * z.1 * P.p i)
      rw [← hu' j, ← ha']
      ring
    have hout : (∑ j, (T i j + N i j)) * u i = c i * (P.M i i * z.2 i) := by
      rw [hrow, ← hu' i]
      ring
    have hsum :
        ∑ j, (T i j * (u j - u i) + N i j * (a * u j - u i)) =
          (∑ j, T i j * u j) + (∑ j, N i j * (a * u j)) -
            (∑ j, (T i j + N i j)) * u i := by
      symm
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, htransfer, hnew, hout]
    change c i * (incidence P z * P.p i - (P.M *ᵥ z.2) i) = _
    rw [mulVec_eq_diagonal_sub]
    ring
  have hdiff (i : ι) : 1 - e.2 i / z.2 i = 1 - 1 / u i := by
    dsimp [u]
    field_simp
  have hbound (i : ι) :
      c i * ((1 - e.2 i / z.2 i) * (P.field z).2 i) ≤
        ∑ j, (T i j * (potential (u j) - potential (u i)) +
          N i j * (potential (a * u j) - potential (u i))) := by
    rw [hdiff, mul_left_comm, hin, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_add, mul_left_comm (1 - 1 / u i) (T i j),
      mul_left_comm (1 - 1 / u i) (N i j)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (potential_tangent (hu i) (hu j)) (hT i j))
      (mul_le_mul_of_nonneg_left (potential_tangent (hu i) (mul_pos ha (hu j))) (hN i j))
  have hpot (j : ι) : potential (a * u j) =
      potential (u j) + ((a - 1) * u j - Real.log a) := by
    unfold potential
    rw [Real.log_mul ha.ne' (hu j).ne']
    ring
  have hsumu : ∑ j, (e.1 * P.beta j * e.2 j) * u j = e.1 * P.force z.2 := by
    rw [Params.force, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he' : e.2 j * u j = z.2 j := by
      exact mul_div_cancel₀ _ (he.2 j).ne'
    rw [mul_assoc, he']
    ring
  have hnet :
      ∑ i, ∑ j, (T i j * (potential (u j) - potential (u i)) +
        N i j * (potential (a * u j) - potential (u i))) =
        (a - 1) * (e.1 * P.force z.2) - Real.log a * incidence P e := by
    have hsplit (i j : ι) :
        T i j * (potential (u j) - potential (u i)) +
            N i j * (potential (a * u j) - potential (u i)) =
          (T i j + N i j) * (potential (u j) - potential (u i)) +
            N i j * ((a - 1) * u j - Real.log a) := by
      rw [hpot]
      ring
    simp only [hsplit, Finset.sum_add_distrib, balanced_sum hbal, zero_add]
    rw [Finset.sum_comm]
    simp only [N, ← Finset.sum_mul, hcp, one_mul]
    have term (j : ι) :
        (e.1 * P.beta j * e.2 j) * ((a - 1) * u j - Real.log a) =
          (a - 1) * ((e.1 * P.beta j * e.2 j) * u j) -
            Real.log a * (e.1 * P.beta j * e.2 j) := by ring
    simp only [term, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumu, hb]
  have hrec : P.recruit - P.deathS * e.1 - incidence P e = 0 :=
    congrArg Prod.fst (endemic_field hP)
  have hlog : 1 - 1 / a - Real.log a ≤ 0 := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [Real.log_inv, ← one_div] at hl
    linarith
  have hfin : 0 ≤ incidence P e :=
    mul_nonneg (force_nonneg hP fun j => (he.2 j).le) he.1.le
  have hid : (1 - e.1 / z.1) * (P.field z).1 +
      ((a - 1) * (e.1 * P.force z.2) - Real.log a * incidence P e) =
      -P.deathS * ((z.1 - e.1) ^ 2 / z.1) +
        incidence P e * (1 - 1 / a - Real.log a) := by
    change (1 - e.1 / z.1) * (P.recruit - P.deathS * z.1 - incidence P z) + _ = _
    have hr : P.recruit = P.deathS * e.1 + incidence P e := by linarith
    rw [hr]
    have hsa : a * e.1 = z.1 := div_mul_cancel₀ _ he.1.ne'
    have hinv : 1 / a = e.1 / z.1 := by
      dsimp [a]
      field_simp
    have hcanc : (1 - e.1 / z.1) * incidence P z = (a - 1) * (e.1 * P.force z.2) := by
      have hprod : (1 - e.1 / z.1) * z.1 = z.1 - e.1 := by field_simp [hs.ne']
      have hprod' : (a - 1) * e.1 = z.1 - e.1 := by linarith
      unfold incidence
      calc
        _ = ((1 - e.1 / z.1) * z.1) * P.force z.2 := by ring
        _ = _ := by rw [hprod, ← hprod']; ring
    have hdec : (1 - e.1 / z.1) * (P.deathS * (e.1 - z.1)) =
        -P.deathS * ((z.1 - e.1) ^ 2 / z.1) := by
      field_simp [hs.ne']
      ring
    rw [show P.deathS * e.1 + incidence P e - P.deathS * z.1 - incidence P z =
      P.deathS * (e.1 - z.1) + incidence P e - incidence P z by ring]
    rw [mul_sub, mul_add, hdec, hcanc, ← hinv]
    ring
  change (1 - e.1 / z.1) * (P.field z).1 + _ ≤ _
  calc
    _ ≤ (1 - e.1 / z.1) * (P.field z).1 +
        ∑ i, ∑ j, (T i j * (potential (u j) - potential (u i)) +
          N i j * (potential (a * u j) - potential (u i))) :=
      add_le_add le_rfl (Finset.sum_le_sum fun i _ => hbound i)
    _ = _ := by rw [hnet, hid]
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hfin hlog)

-- A positive solution of `M q = 1` gives a comparison bound even in classes with zero
-- transmission weight.
private noncomputable def linearProfile (P : Params ι) : ι → ℝ := P.M⁻¹ *ᵥ (fun _ => 1)

private theorem linearProfile_eq (hP : P.Admissible) : P.M *ᵥ linearProfile P = fun _ => 1 := by
  rw [linearProfile, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_unit hP),
    Matrix.one_mulVec]

private theorem linearProfile_pos (hP : P.Admissible) (i : ι) : 0 < linearProfile P i :=
  positive_of_inflow hP.nonsingularMMatrix.1
    (fun j => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hP.nonsingularMMatrix.inv_nonneg j k) zero_le_one)
    (fun _ => zero_le_one) (linearProfile_eq hP) (.inl zero_lt_one)

private noncomputable def decay (P : Params ι) : ℝ := (1 + ∑ i, linearProfile P i)⁻¹

private theorem decay_pos (hP : P.Admissible) : 0 < decay P :=
  inv_pos.mpr (by
    have : 0 ≤ ∑ i, linearProfile P i := Finset.sum_nonneg fun i _ => (linearProfile_pos hP i).le
    positivity)

private theorem decay_le (hP : P.Admissible) (i : ι) : decay P ≤ (linearProfile P i)⁻¹ := by
  apply inv_anti₀ (linearProfile_pos hP i)
  have := Finset.single_le_sum (fun j _ => (linearProfile_pos hP j).le) (Finset.mem_univ i)
  linarith

private theorem infection_upper_bound [Nonempty ι] (hP : P.Admissible) {y : ℝ → ι → ℝ}
    {u : ℝ → ℝ} {a L η C : ℝ}
    (hy : ∀ t, a ≤ t → ∀ i, HasDerivAt (fun s => y s i)
      (u t * P.p i - (P.M *ᵥ y t) i) t)
    (hL : 0 ≤ L) (hη : 0 < η) (hC : 0 ≤ C)
    (hu : ∀ t, a ≤ t → u t ≤ L)
    (hinit : ∀ i, y a i ≤ (L + η + C) * linearProfile P i) {t : ℝ} (ht : a ≤ t) (i : ι) :
    y t i ≤ (L + η + C * Real.exp (-decay P * (t - a))) * linearProfile P i := by
  let q := linearProfile P
  let g (i : ι) (s : ℝ) := y s i / q i
  have hmax (s : ℝ) (i : ι) : g i s ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => g j s) :=
    Finset.le_sup' (fun j => g j s) (Finset.mem_univ i)
  have hp (j : ι) : P.p j ≤ 1 := by
    rw [← hP.p_sum]
    exact Finset.single_le_sum (fun k _ => hP.p_nonneg k) (Finset.mem_univ j)
  have hb := sup'_le_barrier (g := g) (L := L) (decay_pos hP) hη hC
    (fun j s hs => (hy s hs j).div_const (q j))
    ((Finset.sup'_le_iff _ _).mpr fun j _ => (div_le_iff₀ (linearProfile_pos hP j)).mpr (hinit j))
    (x := t) ?_ ht
  · exact (div_le_iff₀ (linearProfile_pos hP i)).mp ((hmax t i).trans hb)
  · intro s hs j hj hjL _
    have hq (k : ι) : 0 < q k := linearProfile_pos hP k
    have hj' : y s j = q j * g j s := by
      dsimp [g]
      field_simp [ne_of_gt (hq j)]
    have hy' (k : ι) : y s k ≤ q k * g j s := by
      rw [mul_comm]
      exact (div_le_iff₀ (hq k)).mp ((hmax s k).trans_eq hj.symm)
    have hm : g j s ≤ (P.M *ᵥ y s) j := by
      have hlin : P.M j j * q j - ∑ k, transfer P.M j k * q k = 1 := by
        simpa only [mulVec_eq_diagonal_sub] using congrFun (linearProfile_eq hP) j
      rw [mulVec_eq_diagonal_sub, hj']
      calc
        g j s = (P.M j j * q j - ∑ k, transfer P.M j k * q k) * g j s := by rw [hlin, one_mul]
        _ ≤ P.M j j * (q j * g j s) - ∑ k, transfer P.M j k * y s k := by
          rw [sub_mul, mul_assoc, Finset.sum_mul]
          apply sub_le_sub_left
          exact Finset.sum_le_sum fun k _ => by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hy' k) (transfer_nonneg hP.nonsingularMMatrix.1 j k)
    have hi : u s * P.p j ≤ L :=
      (mul_le_mul_of_nonneg_right (hu s hs) (hP.p_nonneg j)).trans (by
        simpa using mul_le_mul_of_nonneg_left (hp j) hL)
    calc
      _ ≤ (L - g j s) / q j := div_le_div_of_nonneg_right (sub_le_sub hi hm) (hq j).le
      _ ≤ -decay P * (g j s - L) := by
        have h := mul_le_mul_of_nonneg_right (decay_le hP j) (by linarith : 0 ≤ g j s - L)
        rw [div_eq_mul_inv]
        linarith

private theorem infection_error_bound [Nonempty ι] (hP : P.Admissible)
    {e : State ι} (he : P.field e = 0) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    {a L η C : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hη : 0 < η) (hC : 0 ≤ C)
    (hinput : ∀ t, a ≤ t → |incidence P (z t) - incidence P e| ≤ L)
    (hinit : ∀ i, |(z a).2 i - e.2 i| ≤ (L + η + C) * linearProfile P i)
    {t : ℝ} (ht : a ≤ t) (i : ι) :
    |(z t).2 i - e.2 i| ≤ (L + η + C * Real.exp (-decay P * (t - a))) * linearProfile P i := by
  let ze (s : ℝ) := if 0 ≤ s then z s else z 0 + s • P.field (z 0)
  let y (s : ℝ) : ι → ℝ := (ze s).2 - e.2
  let f (s : ℝ) := incidence P (z s) - incidence P e
  have hy (s : ℝ) (hs : a ≤ s) (j : ι) : HasDerivAt (fun r => y r j)
      (f s * P.p j - (P.M *ᵥ y s) j) s := by
    have hs' := ha.trans hs
    have hd : HasDerivAt ze (P.field (z s)) s := hasDerivAt_extend hz hs'
    have h := ((hasDerivAt_pi.mp hd.snd j).sub_const (e.2 j))
    have hj : incidence P e * P.p j - (P.M *ᵥ e.2) j = 0 :=
      congrFun (congrArg Prod.snd he) j
    refine h.congr_deriv ?_
    simp only [y, ze, ite_eq_left hs', Matrix.mulVec_sub, Pi.sub_apply, f]
    change incidence P (z s) * P.p j - (P.M *ᵥ (z s).2) j = _
    linear_combination hj
  have hyneg (s : ℝ) (hs : a ≤ s) (j : ι) : HasDerivAt (fun r => (-y r) j)
      ((-f s) * P.p j - (P.M *ᵥ (-y s)) j) s := by
    change HasDerivAt (-(fun r => y r j)) _ s
    refine (hy s hs j).neg.congr_deriv ?_
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    ring
  have hya (j : ι) : |y a j| ≤ (L + η + C) * linearProfile P j := by
    simpa only [y, ze, ite_eq_left ha, Pi.sub_apply] using hinit j
  have h₁ := infection_upper_bound hP hy hL hη hC (fun s hs => (abs_le.mp (hinput s hs)).2)
    (fun j => (abs_le.mp (hya j)).2) ht i
  have h₂ := infection_upper_bound hP hyneg hL hη hC
    (fun s hs => by linarith [(abs_le.mp (hinput s hs)).1])
    (fun j => by simpa only [Pi.neg_apply, neg_le] using (abs_le.mp (hya j)).1) ht i
  have hb := abs_le.mpr (show
    -( (L + η + C * Real.exp (-decay P * (t - a))) * linearProfile P i) ≤ y t i ∧
      y t i ≤ _ from ⟨by simpa only [Pi.neg_apply, neg_le] using h₂, h₁⟩)
  simpa only [y, ze, ite_eq_left (ha.trans ht), Pi.sub_apply] using hb

private def entropyDomain (e z : State ι) : Prop :=
  0 < z.1 ∧ ∀ i, e.2 i = 0 ∨ 0 < e.2 i ∧ 0 < z.2 i

private theorem entropyDomain_stays (hP : P.Admissible) {e : State ι} {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t)) (h₀ : entropyDomain e (z 0))
    (t : ℝ) (ht : 0 ≤ t) : entropyDomain e (z t) := by
  refine ⟨?_, fun i => ?_⟩
  · rcases ht.eq_or_lt with h | h
    · simpa [← h] using h₀.1
    · exact susceptible_pos hP hz hn h
  · rcases h₀.2 i with hi | ⟨hi, hxi⟩
    · exact .inl hi
    · exact .inr ⟨hi, infected_pos_of_initial hP hz hn hxi ht⟩

private def HasDissipation (P : Params ι) (e : State ι) (c : ι → ℝ) : Prop :=
  ∀ z, Nonnegative z → entropyDomain e z →
    entropyRate P e c z ≤ -P.deathS * ((z.1 - e.1) ^ 2 / z.1)

omit [DecidableEq ι] in
private theorem entropy_antitone {e : State ι} {c : ι → ℝ}
    (hdeath : 0 ≤ P.deathS) (he : 0 < e.1)
    (hd : HasDissipation P e c) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : ∀ t, 0 ≤ t → Nonnegative (z t))
    (hpos : ∀ t, 0 ≤ t → entropyDomain e (z t)) :
    AntitoneOn (fun t => entropy e c (z t)) (Ici 0) := by
  have hw (t : ℝ) (ht : 0 ≤ t) :=
    entropy_deriv (c := c) hz ht he (hpos t ht).1 (hpos t ht).2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hw t ht).continuousWithinAt)
    (fun t ht => (hw t (interior_subset ht)).mono interior_subset) ?_
  intro t ht
  have ht' := interior_subset ht
  exact (hd _ (hn t ht') (hpos t ht')).trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdeath)
      (div_nonneg (sq_nonneg _) (hpos t ht').1.le))

omit [DecidableEq ι] in
private theorem coord_le_of_region {B : ℝ} {z : State ι} (hz : z ∈ region B) (i : Option ι) :
    coord i z ≤ B := by
  obtain ⟨hn, hB⟩ := region_iff.mp hz
  rw [total_eq] at hB
  cases i with
  | none =>
    change z.1 ≤ B
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn.2 j)) hB
  | some j =>
    change z.2 j ≤ B
    exact (Finset.single_le_sum (fun k _ => hn.2 k) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left hn.1).trans hB)

omit [DecidableEq ι] in
private theorem curve_lipschitz {B : ℝ} {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hreg : ∀ t, 0 ≤ t → z t ∈ region B) :
    ∃ K : ℝ≥0, LipschitzOnWith K z (Ici 0) := by
  have hcompact := (region_compact B).image (contDiff_field P).continuous
  obtain ⟨K, hK⟩ := hcompact.isBounded.subset_closedBall (0 : State ι)
  refine ⟨K.toNNReal, (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hz ?_⟩
  intro t ht
  apply NNReal.le_toNNReal_of_coe_le
  have hmem := hK (Set.mem_image_of_mem P.field (hreg t ht))
  change ‖P.field (z t)‖ ≤ K
  simpa only [Metric.mem_closedBall, dist_zero_right] using hmem

-- Susceptible dissipation forces convergence of the susceptible coordinate. The uniformly
-- continuous susceptible derivative then tends to zero, giving the limit of incidence.
private theorem incidence_tendsto_of_entropy (hP : P.Admissible) {e : State ι}
    (he : 0 < e.1) (heq : P.field e = 0) (hd : HasDissipation P e (lyapunovWeight P))
    {z : ℝ → State ι} (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn₀ : Nonnegative (z 0)) (hpos₀ : entropyDomain e (z 0)) :
    Tendsto (fun t => (z t).1) atTop (𝓝 e.1) ∧
      Tendsto (fun t => incidence P (z t)) atTop (𝓝 (incidence P e)) := by
  obtain ⟨B, hB, hinward⟩ := exists_region hP (z 0)
  have hreg (t : ℝ) (ht : 0 ≤ t) : z t ∈ region B :=
    region_stays hinward hz (region_iff.mpr ⟨hn₀, hB.le⟩) ht
  have hnn (t : ℝ) (ht : 0 ≤ t) := (region_iff.mp (hreg t ht)).1
  have hpos := entropyDomain_stays hP hz hnn hpos₀
  have hS (t : ℝ) (ht : 0 ≤ t) : (z t).1 ≤ B := coord_le_of_region (hreg t ht) none
  have hBpos := hpos₀.1.trans_le (hS 0 le_rfl)
  obtain ⟨K, hK⟩ := curve_lipschitz hz hreg
  let S (t : ℝ) := (z t).1
  let g (t : ℝ) := |S t - e.1|
  have hg : Tendsto g atTop (𝓝 0) := by
    refine tendsto_zero_of_dissipation (M := (K : ℝ≥0)) (m := (0 : ℝ))
      (entropy_antitone hP.deathS_pos.le he hd hz hnn hpos)
      (fun t ht => entropy_nonneg (lyapunovWeight_nonneg hP) he
        (hpos t ht).1 (hnn t ht) (hpos t ht).2)
      (fun t _ => abs_nonneg _) ?_ ?_
    · intro s t hs hst
      have hdist := hK.dist_le_mul t (hs.trans hst) s hs
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hdist
      calc
        g t - g s ≤ |S t - S s| := by
          dsimp [g]
          have hh := abs_add_le ((S t - e.1) - (S s - e.1)) (S s - e.1)
          rw [sub_add_cancel, show S t - e.1 - (S s - e.1) = S t - S s by ring] at hh
          linarith
        _ ≤ dist (z t) (z s) := by
          rw [Prod.dist_eq, ← Real.dist_eq]
          exact le_max_left _ _
        _ ≤ _ := hdist
    · intro ε hε
      refine ⟨P.deathS * (ε ^ 2 / B), mul_pos hP.deathS_pos (div_pos (pow_pos hε _) hBpos), ?_⟩
      intro s t hs hst hgap
      apply le_sub_of_deriv_le hs hst
        (fun r hr => entropy_deriv hz hr he (hpos r hr).1 (hpos r hr).2)
      intro r hr
      have hr₀ := hs.trans hr.1
      have hspos := (hpos r hr₀).1
      have hεsq : ε ^ 2 ≤ (S r - e.1) ^ 2 := by
        have h := pow_le_pow_left₀ hε.le (hgap r hr) 2
        simpa only [g, sq_abs] using h
      have hdiv : ε ^ 2 / B ≤ (S r - e.1) ^ 2 / S r :=
        (div_le_div_of_nonneg_left (sq_nonneg _) hspos (hS r hr₀)).trans
          (div_le_div_of_nonneg_right hεsq hspos.le)
      exact (hd _ (hnn r hr₀) (hpos r hr₀)).trans
        (by linarith [mul_le_mul_of_nonneg_left hdiv hP.deathS_pos.le])
  have hSlim : Tendsto S atTop (𝓝 e.1) := by
    rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hg ε hε
    exact ⟨T, fun t ht => by
      simpa only [Real.dist_eq, sub_zero, abs_abs, g] using hT t ht⟩
  let ze (t : ℝ) := if 0 ≤ t then z t else z 0 + t • P.field (z 0)
  let v (t : ℝ) := (P.field (z t)).1
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (region_compact B) (contDiff_field P).locallyLipschitz.locallyLipschitzOn
  have hvL := (coord (none : Option ι)).lipschitzWith.comp_lipschitzOnWith
    (hL.comp hK hreg)
  have hze : Tendsto (fun t => (ze t).1) atTop (𝓝 e.1) :=
    hSlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [S, ze, ht])
  have hv : Tendsto v atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hze
      (fun t ht => (hasDerivAt_extend hz ht).fst) hvL
  have he' : P.recruit - P.deathS * e.1 - incidence P e = 0 := congrArg Prod.fst heq
  have hc : Tendsto (fun _ : ℝ => P.recruit) atTop (𝓝 P.recruit) := tendsto_const_nhds
  have hlim := (hc.sub (hSlim.const_mul P.deathS)).sub hv
  have hlim' : P.recruit - P.deathS * e.1 - 0 = incidence P e := by linarith
  rw [hlim'] at hlim
  refine ⟨hSlim, hlim.congr' (Eventually.of_forall fun t => ?_)⟩
  change P.recruit - P.deathS * (z t).1 -
    (P.recruit - P.deathS * (z t).1 - incidence P (z t)) = _
  ring

private theorem infection_tendsto_of_incidence [Nonempty ι] (hP : P.Admissible) {e : State ι}
    (he : P.field e = 0) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hinc : Tendsto (fun t => incidence P (z t)) atTop (𝓝 (incidence P e))) :
    Tendsto (fun t => (z t).2) atTop (𝓝 e.2) := by
  apply tendsto_pi_nhds.2
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q := linearProfile P
  let L := ε / (4 * q i)
  have hq (j : ι) : 0 < q j := linearProfile_pos hP j
  have hL : 0 < L := div_pos hε (mul_pos (by norm_num) (hq i))
  obtain ⟨a, ha, hinput⟩ : ∃ a : ℝ, 0 ≤ a ∧
      ∀ t, a ≤ t → |incidence P (z t) - incidence P e| ≤ L := by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hinc L hL
    exact ⟨max 0 T, le_max_left _ _, fun t ht => (hT t ((le_max_right _ _).trans ht)).le⟩
  let C := ∑ j, |(z a).2 j - e.2 j| / q j
  have hterm (j : ι) : 0 ≤ |(z a).2 j - e.2 j| / q j := div_nonneg (abs_nonneg _) (hq j).le
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hterm j
  have hinit (j : ι) : |(z a).2 j - e.2 j| ≤ (L + L + C) * q j := by
    apply (div_le_iff₀ (hq j)).mp
    exact (Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j)).trans (by linarith)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-decay P * (t - a))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (decay_pos hP)))
  have hsmall : Tendsto (fun t => C * Real.exp (-decay P * (t - a)) * q i) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hexp.const_mul C).mul_const (q i)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hsmall.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max a T, fun t ht => ?_⟩
  have hb := infection_error_bound hP he hz ha hL.le hL hC hinput hinit
    ((le_max_left _ _).trans ht) i
  have hcoef : (L + L) * q i = ε / 2 := by
    dsimp [L]
    field_simp [(hq i).ne']
    ring
  rw [Real.dist_eq]
  exact hb.trans_lt (by rw [add_mul, hcoef]; linarith [hT t ((le_max_right _ _).trans ht)])

-- Only coordinates with positive transmission rate contribute to incidence.
omit [Fintype ι] [DecidableEq ι] in
private noncomputable def visible (P : Params ι) (z : State ι) : State ι :=
  (z.1, fun i => if 0 < P.beta i then z.2 i else 0)

private theorem incidence_visible (hP : P.Admissible) (z : State ι) :
    incidence P (visible P z) = incidence P z := by
  unfold incidence
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change P.beta i * (if 0 < P.beta i then z.2 i else 0) = P.beta i * z.2 i
  by_cases h : 0 < P.beta i
  · simp [h]
  · have hzero : P.beta i = 0 := le_antisymm (le_of_not_gt h) (hP.beta_nonneg i)
    simp [hzero]

omit [DecidableEq ι] in
private theorem continuous_incidence (P : Params ι) : Continuous (incidence P) := by
  unfold incidence Params.force dotProduct
  fun_prop

private theorem exists_weight_floor (hP : P.Admissible) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ i, 0 < P.beta i → κ ≤ lyapunovWeight P i := by
  let indices := Finset.univ.filter (fun i => 0 < P.beta i)
  let weights := insert 1 (indices.image (lyapunovWeight P))
  have hn : weights.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let κ := weights.min' hn
  refine ⟨κ, ?_, weights.min'_le 1 (Finset.mem_insert_self _ _), ?_⟩
  · have hm := weights.min'_mem hn
    rcases Finset.mem_insert.mp hm with he | he
    · change 0 < weights.min' hn
      rw [he]
      exact zero_lt_one
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp he
      change 0 < weights.min' hn
      rw [← heq]
      exact lyapunovWeight_pos hP (Finset.mem_filter.mp hi).2
  · intro i hi
    exact weights.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)))

private theorem small_entropy_visible (hP : P.Admissible) {e z : State ι} {B κ η : ℝ}
    (he : entropyDomain e e) (hz : entropyDomain e z) (heB : e ∈ region B) (hzB : z ∈ region B)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hκc : ∀ i, 0 < P.beta i → κ ≤ lyapunovWeight P i)
    (hη : 0 < η) (hV : entropy e (lyapunovWeight P) z < κ * η ^ 2 / (2 * B)) :
    dist (visible P z) (visible P e) < η := by
  let V := entropy e (lyapunovWeight P) z
  let W (i : ι) := lyapunovWeight P i * volterra (e.2 i) (z.2 i)
  have hB : 0 < B := he.1.trans_le (coord_le_of_region heB none)
  have hnn := (region_iff.mp hzB).1
  have hW (i : ι) : 0 ≤ W i :=
    mul_nonneg (lyapunovWeight_nonneg hP i) (volterra_nonneg_or_zero_base (hnn.2 i) (hz.2 i))
  have hVS : volterra e.1 z.1 ≤ V :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hW i)
  have hVi (i : ι) : W i ≤ V :=
    (Finset.single_le_sum (fun j _ => hW j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (volterra_nonneg he.1 hz.1))
  have hdist {r : ℝ} (hr : κ * r ^ 2 ≤ 2 * B * V) : |r| < η := by
    have hb := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hV
    have hsq : κ * r ^ 2 < κ * η ^ 2 := hr.trans_lt (by simpa only [mul_comm] using hb)
    have hlt := lt_of_mul_lt_mul_left hsq hκ.le
    by_contra hn
    have hle : η ≤ |r| := le_of_not_gt hn
    have hge := pow_le_pow_left₀ hη.le hle 2
    rw [sq_abs] at hge
    linarith
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hη]
  constructor
  · change dist z.1 e.1 < η
    rw [Real.dist_eq]
    apply hdist
    have hs := sq_le_volterra he.1 hz.1 (coord_le_of_region heB none) (coord_le_of_region hzB none)
    calc
      _ ≤ (z.1 - e.1) ^ 2 := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hκ1 (sq_nonneg (z.1 - e.1))
      _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_left hVS (by positivity))
  · intro i
    change dist (ite _ _ _) (ite _ _ _) < η
    by_cases hi : 0 < P.beta i
    · rw [ite_eq_left hi, ite_eq_left hi, Real.dist_eq]
      apply hdist
      have hsq : (z.2 i - e.2 i) ^ 2 ≤ 2 * B * volterra (e.2 i) (z.2 i) := by
        rcases hz.2 i with hzero | ⟨hEi, hZi⟩
        · have hZi : z.2 i ≤ B := coord_le_of_region hzB (some i)
          rw [hzero]
          simp only [sub_zero, volterra, zero_mul]
          nlinarith [mul_nonneg (hnn.2 i) (sub_nonneg.mpr hZi), mul_nonneg hB.le (hnn.2 i)]
        · exact sq_le_volterra hEi hZi (coord_le_of_region heB (some i))
            (coord_le_of_region hzB (some i))
      calc
        _ ≤ lyapunovWeight P i * (z.2 i - e.2 i) ^ 2 :=
          mul_le_mul_of_nonneg_right (hκc i hi) (sq_nonneg _)
        _ ≤ lyapunovWeight P i * (2 * B * volterra (e.2 i) (z.2 i)) :=
          mul_le_mul_of_nonneg_left hsq (lyapunovWeight_nonneg hP i)
        _ = 2 * B * W i := by dsimp [W]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hVi i) (by positivity)
    · simpa [hi] using hη

omit [Fintype ι] [DecidableEq ι] in
private theorem eventually_entropyDomain [Finite ι] {e : State ι} (he : entropyDomain e e) :
    ∀ᶠ z in 𝓝 e, entropyDomain e z := by
  have hfst := continuous_fst.continuousAt.eventually (lt_mem_nhds he.1)
  have hsnd (i : ι) : ∀ᶠ z : State ι in 𝓝 e, e.2 i = 0 ∨ 0 < e.2 i ∧ 0 < z.2 i := by
    rcases he.2 i with h | ⟨hi, _⟩
    · exact Eventually.of_forall fun _ => .inl h
    · have hp : Continuous fun z : State ι => z.2 i := (continuous_apply i).comp continuous_snd
      exact (hp.continuousAt.eventually (lt_mem_nhds hi)).mono fun _ hz => .inr ⟨hi, hz⟩
  exact hfst.and (eventually_all.2 hsnd)

omit [DecidableEq ι] in
private theorem entropy_continuousAt {e : State ι} (he : entropyDomain e e) (c : ι → ℝ) :
    ContinuousAt (entropy e c) e := by
  have hC (i : ι) : ContinuousAt (fun z : State ι => volterra (e.2 i) (z.2 i)) e := by
    have hp : Continuous fun z : State ι => z.2 i := (continuous_apply i).comp continuous_snd
    rcases he.2 i with h | ⟨hi, _⟩
    · simpa [h, volterra] using hp.continuousAt (x := e)
    · have hv : ContinuousAt (volterra (e.2 i)) (e.2 i) :=
        (hasDerivAt_volterra hi.ne' hi.ne').continuousAt
      exact hv.tendsto.comp (hp.tendsto e)
  have hS : ContinuousAt (fun z : State ι => volterra e.1 z.1) e :=
    (hasDerivAt_volterra he.1.ne' he.1.ne').continuousAt.comp continuous_fst.continuousAt
  have hsum (s : Finset ι) :
      ContinuousAt (fun z : State ι => ∑ i ∈ s, c i * volterra (e.2 i) (z.2 i)) e := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | insert i s hi ih =>
      rw [show (fun z : State ι => ∑ j ∈ insert i s, c j * volterra (e.2 j) (z.2 j)) =
        (fun z => c i * volterra (e.2 i) (z.2 i) + ∑ j ∈ s, c j * volterra (e.2 j) (z.2 j)) from
          funext fun z => Finset.sum_insert hi]
      exact (continuousAt_const.mul (hC i)).add ih
  exact hS.add (hsum Finset.univ)

omit [DecidableEq ι] in
private theorem entropy_self {e : State ι} (he : entropyDomain e e) (c : ι → ℝ) :
    entropy e c e = 0 := by
  have h (i : ι) : volterra (e.2 i) (e.2 i) = 0 := by
    rcases he.2 i with hi | ⟨hi, _⟩
    · simp [hi, volterra]
    · exact (volterra_eq_zero_iff hi hi).2 rfl
  simp [(volterra_eq_zero_iff he.1 he.1).2 rfl, h, entropy]

private theorem stable_of_entropy [Nonempty ι] (hP : P.Admissible) {e : State ι}
    (he : entropyDomain e e) (hen : Nonnegative e) (heq : P.field e = 0)
    (hd : HasDissipation P e (lyapunovWeight P)) :
    ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → State ι,
      IsIntegralCurveOn z (fun _ => P.field) (Ici 0) → Nonnegative (z 0) →
      dist (z 0) e < δ → ∀ t, 0 ≤ t → dist (z t) e < ε := by
  intro ε hε
  obtain ⟨B, hB, hinward⟩ := exists_region hP e
  have heB : e ∈ region B := region_iff.mpr ⟨hen, hB.le⟩
  have hBpos := he.1.trans_le (coord_le_of_region heB none)
  obtain ⟨κ, hκ, hκ1, hκc⟩ := exists_weight_floor hP
  let q := linearProfile P
  let Q := 1 + ∑ i, q i
  have hq (i : ι) : 0 < q i := linearProfile_pos hP i
  have hQ : 0 < Q := by
    have : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => (hq i).le
    positivity
  let η := ε / (4 * Q)
  have hη : 0 < η := by positivity
  obtain ⟨r, hr, hinc⟩ :=
    Metric.continuousAt_iff.mp ((continuous_incidence P).continuousAt (x := visible P e)) η hη
  let σ := min r ε
  let α := κ * σ ^ 2 / (2 * B)
  have hσ : 0 < σ := lt_min hr hε
  have hα : 0 < α := by positivity
  have htB : ∀ᶠ z in 𝓝 e, total z < B :=
    total.continuous.continuousAt.eventually (gt_mem_nhds hB)
  have htV : ∀ᶠ z in 𝓝 e, entropy e (lyapunovWeight P) z < α :=
    (entropy_continuousAt he _).eventually (gt_mem_nhds (by rwa [entropy_self he]))
  have htX : ∀ᶠ z in 𝓝 e, ∀ i, |z.2 i - e.2 i| ≤ (η + η) * q i := by
    apply eventually_all.2
    intro i
    have hc : 0 < (η + η) * q i := mul_pos (add_pos hη hη) (hq i)
    refine ((coord (some i)).continuous.continuousAt.eventually
      (Metric.ball_mem_nhds (e.2 i) hc)).mono fun z hz => ?_
    exact (show dist (z.2 i) (e.2 i) < _ from hz).le
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp
    (htB.and (htV.and ((eventually_entropyDomain he).and htX)))
  refine ⟨δ, hδ, fun z hz hn₀ hz₀ t ht => ?_⟩
  obtain ⟨hzB, hzV, hzD, hzX⟩ := hnear hz₀
  have hreg (s : ℝ) (hs : 0 ≤ s) : z s ∈ region B :=
    region_stays hinward hz (region_iff.mpr ⟨hn₀, hzB.le⟩) hs
  have hnn (s : ℝ) (hs : 0 ≤ s) := (region_iff.mp (hreg s hs)).1
  have hdom := entropyDomain_stays hP hz hnn hzD
  have hanti := entropy_antitone hP.deathS_pos.le he.1 hd hz hnn hdom
  have hvisible (s : ℝ) (hs : 0 ≤ s) : dist (visible P (z s)) (visible P e) < σ :=
    small_entropy_visible hP he (hdom s hs) heB (hreg s hs) hκ hκ1 hκc hσ
      ((hanti (show 0 ∈ Ici (0 : ℝ) from le_rfl) hs hs).trans_lt hzV)
  have hinput (s : ℝ) (hs : 0 ≤ s) : |incidence P (z s) - incidence P e| ≤ η := by
    have hclose := hinc (show dist (visible P (z s)) (visible P e) < r from
      (hvisible s hs).trans_le (min_le_left _ _))
    simpa only [Real.dist_eq, incidence_visible hP] using hclose.le
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε]
  constructor
  · have h := (le_max_left (dist (z t).1 e.1) (dist (visible P (z t)).2 (visible P e).2)).trans_lt
      (hvisible t ht)
    exact h.trans_le (min_le_right _ _)
  · intro i
    have hb := infection_error_bound hP heq hz le_rfl hη.le hη (C := 0) le_rfl hinput
      (fun j => by simpa only [add_zero] using hzX j) ht i
    simp only [zero_mul, add_zero] at hb
    have hqi : q i ≤ Q := by
      have h := Finset.single_le_sum (fun j _ => (hq j).le) (Finset.mem_univ i)
      dsimp [Q]
      linarith
    have hηQ : (η + η) * Q = ε / 2 := by
      dsimp [η]
      field_simp [hQ.ne']
      ring
    rw [Real.dist_eq]
    calc
      _ ≤ (η + η) * q i := hb
      _ ≤ (η + η) * Q := mul_le_mul_of_nonneg_left hqi (add_pos hη hη).le
      _ < _ := by rw [hηQ]; linarith

private theorem attraction_of_entropy [Nonempty ι] (hP : P.Admissible) {e : State ι}
    (he : 0 < e.1) (heq : P.field e = 0) (hd : HasDissipation P e (lyapunovWeight P))
    {z : ℝ → State ι} (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0))
    (hn : Nonnegative (z 1)) (hpos : entropyDomain e (z 1)) :
    Tendsto z atTop (𝓝 e) := by
  have hshift : IsIntegralCurveOn (fun t => z (t + 1)) (fun _ => P.field) (Ici 0) :=
    (hz.comp_add 1).mono fun t ht => by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
      exact mem_Ici.2 (by linarith [mem_Ici.1 ht])
  obtain ⟨hS, hinc⟩ := incidence_tendsto_of_entropy hP he heq hd hshift
    (by simpa only [zero_add] using hn) (by simpa only [zero_add] using hpos)
  have hI := infection_tendsto_of_incidence hP heq hshift hinc
  have hlim : Tendsto (fun t => z (t + 1)) atTop (𝓝 e) := hS.prodMk_nhds hI
  exact (tendsto_map'_iff.2 hlim).mono_left (map_add_atTop_eq (1 : ℝ)).ge

private theorem nonnegative_of_curve (hP : P.Admissible) {z : ℝ → State ι}
    (hz : IsIntegralCurveOn z (fun _ => P.field) (Ici 0)) (hn : Nonnegative (z 0))
    (t : ℝ) (ht : 0 ≤ t) : Nonnegative (z t) := by
  obtain ⟨B, hB, hinward⟩ := exists_region hP (z 0)
  exact (region_iff.mp (region_stays hinward hz (region_iff.mpr ⟨hn, hB.le⟩) ht)).1

private theorem diseaseFree_stable [Nonempty ι] (hP : P.Admissible) (hR : P.R0 ≤ 1) :
    GloballyStable P {z | Nonnegative z} P.diseaseFree := by
  have hs : 0 < P.diseaseFree.1 := div_pos hP.recruit_pos hP.deathS_pos
  have hd : HasDissipation P P.diseaseFree (lyapunovWeight P) :=
    fun _ hn hpos => diseaseFree_rate hP hR hpos.1 hn
  refine ⟨stable_of_entropy hP ⟨hs, fun i => .inl rfl⟩
    ⟨hs.le, fun i => le_rfl⟩ (diseaseFree_field hP) hd, ?_⟩
  intro z hz h₀ _
  have hn := nonnegative_of_curve hP hz h₀
  exact attraction_of_entropy hP hs (diseaseFree_field hP) hd hz (hn 1 zero_le_one)
    ⟨susceptible_pos hP hz hn one_pos, fun i => .inl rfl⟩

private theorem endemic_stable [Nonempty ι] (hP : P.Admissible) (hR : 1 < P.R0) :
    GloballyStable P {z | Nonnegative z ∧ P.CanTransmit z} (endemic P) := by
  have he := endemic_pos hP hR
  have hd : HasDissipation P (endemic P) (lyapunovWeight P) := by
    intro z hn hpos
    apply endemic_rate hP hR hpos.1
    intro i
    rcases hpos.2 i with hi | hi
    · exact ((he.2 i).ne' hi).elim
    · exact hi.2
  refine ⟨stable_of_entropy hP ⟨he.1, fun i => .inr ⟨he.2 i, he.2 i⟩⟩
    ⟨he.1.le, fun i => (he.2 i).le⟩ (endemic_field hP) hd, ?_⟩
  intro z hz h₀ hz₀
  have hn := nonnegative_of_curve hP hz h₀
  exact attraction_of_entropy hP he.1 (endemic_field hP) hd hz (hn 1 zero_le_one)
    ⟨susceptible_pos hP hz hn one_pos,
      fun i => .inr ⟨he.2 i, infected_pos_of_canTransmit hP hz hn hz₀.2 one_pos i⟩⟩

end Proof

/-- **Sharp global threshold for uniform susceptibility.** For finitely many nonempty
post-infection classes and admissible parameters, `R₀ > 0` and every nonnegative initial state
has a solution for all nonnegative times that stays nonnegative. If `R₀ ≤ 1`, including equality,
the disease-free equilibrium is globally asymptotically stable. If `R₀ > 1`, there is exactly one
endemic equilibrium in the nonnegative state space, all of its coordinates are positive, it is
Lyapunov stable, and it attracts every nonnegative initial state from which transmission can
eventually occur. The finite indexing and the basin are made explicit; reachability from the
susceptible class, rather than irreducibility of the transfer matrix, is assumed.

Source: D. J. D. Earn and C. C. McCluskey, "Global stability of epidemic models with uniform
susceptibility", Proceedings of the National Academy of Sciences 122(49) (2025), e2510156122,
model (eq:ODE)–(eq:PITmatrix), Eq. (eq:Rzero), Theorems 1–2,
https://doi.org/10.1073/pnas.2510156122. -/
public theorem sharp_global_threshold {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Params ι) (hP : P.Admissible) :
    0 < P.R0 ∧
      (∀ z₀ : ℝ × (ι → ℝ), Nonnegative z₀ → ∃ z : ℝ → ℝ × (ι → ℝ),
        z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => P.field) (Set.Ici 0) ∧
          ∀ t, 0 ≤ t → Nonnegative (z t)) ∧
      (P.R0 ≤ 1 → P.field P.diseaseFree = 0 ∧
        GloballyStable P {z | Nonnegative z} P.diseaseFree) ∧
      (1 < P.R0 → ∃ e : ℝ × (ι → ℝ),
        (0 < e.1 ∧ ∀ j, 0 < e.2 j) ∧ P.field e = 0 ∧
          (∀ e' : ℝ × (ι → ℝ), Nonnegative e' → (∃ j, 0 < e'.2 j) →
            P.field e' = 0 → e' = e) ∧
          GloballyStable P {z | Nonnegative z ∧ P.CanTransmit z} e)
    := by
  refine ⟨mul_pos (div_pos hP.recruit_pos hP.deathS_pos) (gain_pos hP), ?_, ?_, ?_⟩
  · intro z₀ hn
    obtain ⟨B, hB, hinward⟩ := exists_region hP z₀
    obtain ⟨z, hz₀, hz, hreg⟩ := region_exists_solution hinward (region_iff.mpr ⟨hn, hB.le⟩)
    exact ⟨z, hz₀, hz, fun t ht => (region_iff.mp (hreg t ht)).1⟩
  · intro hR
    exact ⟨diseaseFree_field hP, diseaseFree_stable hP hR⟩
  · intro hR
    exact ⟨endemic P, endemic_pos hP hR, endemic_field hP,
      fun _ _ hpos he => endemic_unique hP hpos he, endemic_stable hP hR⟩

end WantedExt.Biology.UniformSusceptibilityGlobalStabilityWanted
