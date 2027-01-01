/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import MathlibExt.Analysis.ODE.CompactSublevelLaSalle
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import Domains.Biology.Epidemiology.SEIRGlobalStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global stability of the endemic equilibrium of multigroup SIR models

For a finite nonempty set of groups, admissible parameters, irreducible `β` and `R₀ > 1`,
the endemic equilibrium is unique and Lyapunov stable relative to interior feasible initial
states. It attracts every forward solution starting in the interior of the feasible region.
See Guo, Li and Shuai (2006), Theorem 3.3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MultigroupSIRGlobalStabilityWanted

open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parameters of the multigroup SIR model (1.3) of Guo, Li and Shuai (2006). -/
structure Params (ι : Type*) where
  /-- Recruitment rate `Λ_k`. -/
  recruit : ι → ℝ
  /-- Fraction `p_k` of recruits that are vaccinated. -/
  vacc : ι → ℝ
  /-- Death rate `dS_k` of susceptibles. -/
  deathS : ι → ℝ
  /-- Death rate `dI_k` of infectives. -/
  deathI : ι → ℝ
  /-- Death rate `dR_k` of recovered individuals. -/
  deathR : ι → ℝ
  /-- Vaccination rate `θ_k` of susceptibles. -/
  vaccRate : ι → ℝ
  /-- Disease-induced death rate `ε_k`. -/
  diseaseDeath : ι → ℝ
  /-- Recovery rate `γ_k`. -/
  recovery : ι → ℝ
  /-- Transmission coefficients `β_kj` from infectives of group `j` to susceptibles of
  group `k`. -/
  beta : Matrix ι ι ℝ

namespace Params

/-- The standing hypotheses: all rates nonnegative, `Λ_k, dS_k, dI_k, dR_k > 0`, and
`0 ≤ p_k < 1`. -/
structure Admissible (P : Params ι) : Prop where
  recruit_pos : ∀ k, 0 < P.recruit k
  vacc_nonneg : ∀ k, 0 ≤ P.vacc k
  vacc_lt_one : ∀ k, P.vacc k < 1
  deathS_pos : ∀ k, 0 < P.deathS k
  deathI_pos : ∀ k, 0 < P.deathI k
  deathR_pos : ∀ k, 0 < P.deathR k
  vaccRate_nonneg : ∀ k, 0 ≤ P.vaccRate k
  diseaseDeath_nonneg : ∀ k, 0 ≤ P.diseaseDeath k
  recovery_nonneg : ∀ k, 0 ≤ P.recovery k
  beta_nonneg : ∀ k j, 0 ≤ P.beta k j

/-- The vector field of model (1.3) on the state `(S, I)`. -/
noncomputable def field (P : Params ι) (x : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun k => (1 - P.vacc k) * P.recruit k - (P.deathS k + P.vaccRate k) * x.1 k
      - ∑ j, P.beta k j * x.1 k * x.2 j,
    fun k => ∑ j, P.beta k j * x.1 k * x.2 j
      - (P.deathI k + P.diseaseDeath k + P.recovery k) * x.2 k)

/-- The susceptible level `S_k⁰ = Λ_k (1 - p_k) / (dS_k + θ_k)` of the disease-free
equilibrium. -/
noncomputable def susceptibleDFE (P : Params ι) (k : ι) : ℝ :=
  P.recruit k * (1 - P.vacc k) / (P.deathS k + P.vaccRate k)

/-- **Basic reproduction number.** The number `R₀ = ρ(M₀)` of Eq. (1.6), taken as the library's
`NextGenerationMatrix.R0 F V = ρ(F V⁻¹)` with new infections `F = (β_ij S_i⁰)` and transfers
`V = diag (dI_i + ε_i + γ_i)`. When every `dI_i + ε_i + γ_i ≠ 0` (for instance under
`Admissible`), `V` is invertible and the matrix `M₀ = (β_ij S_i⁰ / (dI_i + ε_i + γ_i)) = V⁻¹ F`
of Eq. (1.7) is similar to `F V⁻¹`, so `R₀ = ρ(M₀)` as in the source.

Source: Guo, Li and Shuai (2006), Eqs. (1.6) and (1.7). -/
noncomputable def R0 (P : Params ι) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (fun i j => P.beta i j * P.susceptibleDFE i)
    (Matrix.diagonal fun i => P.deathI i + P.diseaseDeath i + P.recovery i)

/-- The interior of the feasible region `Γ` of Eq. (1.4): `S_k, I_k > 0`, `S_k < S_k⁰` and
`S_k + I_k < Λ_k / d*_k` with `d*_k = min (dS_k, dI_k + ε_k, dR_k)`. -/
def InteriorFeasible (P : Params ι) (x : (ι → ℝ) × (ι → ℝ)) : Prop :=
  ∀ k, 0 < x.1 k ∧ 0 < x.2 k ∧ x.1 k < P.susceptibleDFE k ∧
    x.1 k + x.2 k < P.recruit k / min (P.deathS k) (min (P.deathI k + P.diseaseDeath k)
      (P.deathR k))

end Params

open Params

open Matrix Set MetaMathlibExt.Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

private abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ)

private noncomputable def inflow (P : Params ι) (i : ι) :=
  (1 - P.vacc i) * P.recruit i

private noncomputable def lossS (P : Params ι) (i : ι) := P.deathS i + P.vaccRate i

private noncomputable def lossI (P : Params ι) (i : ι) :=
  P.deathI i + P.diseaseDeath i + P.recovery i

omit [Fintype ι] [DecidableEq ι] in
private lemma inflow_pos {P : Params ι} (hP : P.Admissible) (i : ι) : 0 < inflow P i :=
  mul_pos (sub_pos.mpr (hP.vacc_lt_one i)) (hP.recruit_pos i)

omit [Fintype ι] [DecidableEq ι] in
private lemma lossS_pos {P : Params ι} (hP : P.Admissible) (i : ι) : 0 < lossS P i :=
  add_pos_of_pos_of_nonneg (hP.deathS_pos i) (hP.vaccRate_nonneg i)

omit [Fintype ι] [DecidableEq ι] in
private lemma lossI_pos {P : Params ι} (hP : P.Admissible) (i : ι) : 0 < lossI P i :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hP.deathI_pos i) (hP.diseaseDeath_nonneg i)) (hP.recovery_nonneg i)

omit [Fintype ι] [DecidableEq ι] in
private lemma dfe_eq (P : Params ι) (i : ι) : P.susceptibleDFE i = inflow P i / lossS P i := by
  simp only [susceptibleDFE, inflow, lossS, mul_comm (P.recruit i)]

private noncomputable def infectedMatrix (P : Params ι) (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => P.beta i j * s i) - diagonal (lossI P)

omit [Fintype ι] in
private lemma infectedMatrix_offDiag (P : Params ι) (s : ι → ℝ) {i j : ι} (h : i ≠ j) :
    infectedMatrix P s i j = P.beta i j * s i := by
  change P.beta i j * s i - diagonal (lossI P) i j = _
  rw [diagonal_apply_ne _ h, sub_zero]

omit [Fintype ι] in
private lemma infectedMatrix_support {P : Params ι} (hirr : P.beta.IsIrreducible)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) : IsSupportIrreducible (infectedMatrix P s) :=
  IsSupportIrreducible.of_reachable hirr.isSupportIrreducible fun _ _ h =>
    ⟨h.1, by rw [infectedMatrix_offDiag P s h.1]; exact mul_ne_zero h.2 (hs _).ne'⟩

omit [Fintype ι] in
private lemma infectedMatrix_nonneg {P : Params ι} (hP : P.Admissible)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (i j : ι) (hij : i ≠ j) :
    0 ≤ infectedMatrix P s i j := by
  rw [infectedMatrix_offDiag P s hij]
  exact mul_nonneg (hP.beta_nonneg i j) (hs i).le

private lemma infectedMatrix_mulVec (P : Params ι) (s v : ι → ℝ) (i : ι) :
    (infectedMatrix P s *ᵥ v) i = s i * (P.beta *ᵥ v) i - lossI P i * v i := by
  rw [infectedMatrix, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp only [mulVec, dotProduct, Finset.mul_sum, of_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
private lemma field_components (P : Params ι) (x : State ι) (i : ι) :
    (P.field x).1 i = inflow P i - lossS P i * x.1 i - x.1 i * (P.beta *ᵥ x.2) i ∧
    (P.field x).2 i = x.1 i * (P.beta *ᵥ x.2) i - lossI P i * x.2 i := by
  have h : ∑ j, P.beta i j * x.1 i * x.2 j = x.1 i * (P.beta *ᵥ x.2) i := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [field, inflow, lossS, lossI, h, and_self]

omit [DecidableEq ι] in
private lemma force_nonneg {P : Params ι} (hP : P.Admissible) {v : ι → ℝ}
    (hv : 0 ≤ v) (i : ι) : 0 ≤ (P.beta *ᵥ v) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP.beta_nonneg i j) (hv j)

private lemma exists_growing_mode [Nonempty ι] {P : Params ι} (hP : P.Admissible)
    (hirr : P.beta.IsIrreducible) (hR0 : 1 < P.R0) :
    ∃ r > 0, ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, P.susceptibleDFE i * (P.beta *ᵥ v) i = (lossI P i + r) * v i := by
  have hs i : 0 < P.susceptibleDFE i := by
    rw [dfe_eq]; exact div_pos (inflow_pos hP i) (lossS_pos hP i)
  let F := Matrix.of fun i j => P.beta i j * P.susceptibleDFE i
  have hF (i j : ι) : 0 ≤ F i j :=
    mul_nonneg (hP.beta_nonneg i j) (hs i).le
  obtain ⟨μ, hμ, hμpos⟩ := (exists_re_pos_iff_one_lt_R0 hF
    (Matrix.isNonsingularMMatrix_diagonal (lossI_pos hP))).2 hR0
  have hA := infectedMatrix_support hirr hs
  have hnonneg := infectedMatrix_nonneg hP hs
  obtain ⟨r, u, v, hu, hv, hAv, huA⟩ := hA.exists_perron hnonneg
  have hr : 0 < r := by
    by_cases h : μ = (r : ℂ)
    · simpa [h] using hμpos
    · refine hμpos.trans (hA.re_lt_of_mem_spectrum hnonneg hu huA ?_ h)
      simpa only [infectedMatrix, F] using hμ
  refine ⟨r, hr, v, hv, fun i => ?_⟩
  have hi := congr_fun hAv i
  rw [infectedMatrix_mulVec] at hi
  change _ - _ = r * v i at hi
  linarith [add_mul (lossI P i) r (v i)]

-- Eliminating the susceptible variables from the equilibrium equations leaves a
-- monotone fixed-point map in the infective variables.
private noncomputable def endemicMap (P : Params ι) (v : ι → ℝ) (i : ι) : ℝ :=
  (inflow P i / lossI P i) * ((P.beta *ᵥ v) i / (lossS P i + (P.beta *ᵥ v) i))

private lemma exists_endemic [Nonempty ι] {P : Params ι} (hP : P.Admissible)
    (hirr : P.beta.IsIrreducible) (hR0 : 1 < P.R0) :
    ∃ e : State ι, (∀ i, 0 < e.1 i ∧ 0 < e.2 i) ∧ P.field e = 0 := by
  obtain ⟨r, hr, v, hv, hmode⟩ := exists_growing_mode hP hirr hR0
  let T := endemicMap P
  have hmono {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : T x ≤ T y := by
    intro i
    have hb : (P.beta *ᵥ x) i ≤ (P.beta *ᵥ y) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hP.beta_nonneg i j)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (inflow_pos hP i).le (lossI_pos hP i).le)
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (lossS_pos hP i) (force_nonneg hP hx i))
      (add_pos_of_pos_of_nonneg (lossS_pos hP i) (force_nonneg hP (hx.trans hxy) i))]
    nlinarith [mul_nonneg (lossS_pos hP i).le (sub_nonneg.mpr hb)]
  have hupper {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) : T x i ≤ inflow P i / lossI P i := by
    have hf := force_nonneg hP hx i
    have ha := lossS_pos hP i
    exact mul_le_of_le_one_right (div_nonneg (inflow_pos hP i).le (lossI_pos hP i).le)
      ((div_le_one (add_pos_of_pos_of_nonneg ha hf)).2 (by linarith))
  -- A small multiple of the growing mode is below its image under the map.
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i,
      lossI P i * (lossS P i + ε * (P.beta *ᵥ v) i) < lossS P i * (lossI P i + r) := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun ε : ℝ => lossI P i * (lossS P i + ε * (P.beta *ᵥ v) i)) 0 := by
      fun_prop
    apply (hc.continuousWithinAt.eventually (eventually_lt_nhds ?_))
    simp only [zero_mul, add_zero]
    nlinarith [mul_pos (lossS_pos hP i) hr]
  obtain ⟨ε, hε, hεpos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hεpos : 0 < ε := hεpos
  let v₀ := ε • v
  have hv₀ i : 0 < v₀ i := mul_pos hεpos (hv i)
  have hstart : v₀ ≤ T v₀ := by
    intro i
    have ha := lossS_pos hP i
    have hd := lossI_pos hP i
    have hden := add_pos_of_pos_of_nonneg ha (force_nonneg hP (fun j => (hv₀ j).le) i)
    have hm := hmode i
    rw [dfe_eq, div_mul_eq_mul_div, div_eq_iff ha.ne'] at hm
    change v₀ i ≤ (inflow P i / lossI P i) *
      ((P.beta *ᵥ v₀) i / (lossS P i + (P.beta *ᵥ v₀) i))
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hd hden)]
    have hb : (P.beta *ᵥ v₀) i = ε * (P.beta *ᵥ v) i := by
      simp [v₀, mulVec_smul]
    rw [hb]
    change (ε * v i) * (lossI P i * (lossS P i + ε * (P.beta *ᵥ v) i)) ≤
      inflow P i * (ε * (P.beta *ᵥ v) i)
    calc
      _ ≤ (ε * v i) * (lossS P i * (lossI P i + r)) :=
        mul_le_mul_of_nonneg_left (hε i).le (mul_nonneg hεpos.le (hv i).le)
      _ = _ := by linear_combination -ε * hm
  let u : ℕ → ι → ℝ := fun n => T^[n] v₀
  have hsucc (n : ℕ) : u (n + 1) = T (u n) := Function.iterate_succ_apply' T n v₀
  have hu : ∀ n, 0 ≤ u n ∧ u n ≤ u (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨fun i => (hv₀ i).le, hstart⟩
    | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      calc
        u (n + 1) = T (u n) := hsucc n
        _ ≤ T (u (n + 1)) := hmono ih.1 ih.2
        _ = u (n + 1 + 1) := (hsucc (n + 1)).symm
  have hum := monotone_nat_of_le_succ fun n => (hu n).2
  have hub (n : ℕ) (i : ι) : u n i ≤ inflow P i / lossI P i := by
    cases n with
    | zero => exact ((hu 0).2 i).trans (hupper (hu 0).1 i)
    | succ n => rw [hsucc]; exact hupper (hu n).1 i
  let y : ι → ℝ := fun i => ⨆ n, u n i
  have hlim : Tendsto u atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i =>
    tendsto_atTop_ciSup (fun _ _ h => hum h i)
      ⟨inflow P i / lossI P i, by rintro _ ⟨n, rfl⟩; exact hub n i⟩
  have hy (i : ι) : 0 < y i := (hv₀ i).trans_le
    (ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => hum (Nat.zero_le n) i))
  have hden (i : ι) : 0 < lossS P i + (P.beta *ᵥ y) i :=
    add_pos_of_pos_of_nonneg (lossS_pos hP i) (force_nonneg hP (fun i => (hy i).le) i)
  have hcont : ContinuousAt T y := by
    apply continuousAt_pi.mpr
    intro i
    have hc : Continuous fun v : ι → ℝ => (P.beta *ᵥ v) i := by
      simp only [mulVec, dotProduct]
      fun_prop
    exact continuousAt_const.mul (hc.continuousAt.div
      (continuousAt_const.add hc.continuousAt) (hden i).ne')
  have hfix : T y = y :=
    tendsto_nhds_unique (hcont.tendsto.comp hlim)
      ((hlim.comp (tendsto_add_atTop_nat 1)).congr fun n => hsucc n)
  let s : ι → ℝ := fun i => inflow P i / (lossS P i + (P.beta *ᵥ y) i)
  have hs (i : ι) : 0 < s i := div_pos (inflow_pos hP i) (hden i)
  refine ⟨(s, y), fun i => ⟨hs i, hy i⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · rw [(field_components P (s, y) i).1]
    have heq := (div_eq_iff (hden i).ne').1 (show s i = _ from rfl)
    change inflow P i - lossS P i * s i - s i * (P.beta *ᵥ y) i = 0
    nlinarith [mul_add (s i) (lossS P i) ((P.beta *ᵥ y) i)]
  · rw [(field_components P (s, y) i).2]
    have heq := congr_fun hfix i
    change (inflow P i / lossI P i) * ((P.beta *ᵥ y) i /
      (lossS P i + (P.beta *ᵥ y) i)) = y i at heq
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (lossI_pos hP i).ne' (hden i).ne')] at heq
    change s i * (P.beta *ᵥ y) i - lossI P i * y i = 0
    dsimp [s]
    field_simp [(hden i).ne']
    linear_combination heq

private def positiveStates (ι : Type*) : Set (State ι) :=
  {x | ∀ i, 0 < x.1 i ∧ 0 < x.2 i}

omit [Fintype ι] [DecidableEq ι] in
private lemma isOpen_positiveStates [Finite ι] : IsOpen (positiveStates ι) := by
  have h : positiveStates ι = ⋂ i : ι, ((fun x : State ι => x.1 i) ⁻¹' Ioi 0 ∩
      (fun x : State ι => x.2 i) ⁻¹' Ioi 0) := by
    ext x
    simp [positiveStates]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_Ioi.preimage ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_Ioi.preimage ((continuous_apply i).comp continuous_snd))

private noncomputable def flow (P : Params ι) (e : State ι) (i j : ι) : ℝ :=
  P.beta i j * e.1 i * e.2 j

omit [DecidableEq ι] in
private lemma equilibrium_flows {P : Params ι} {e : State ι} (he : P.field e = 0) (i : ι) :
    (∑ j, flow P e i j) = lossI P i * e.2 i ∧
      inflow P i = lossS P i * e.1 i + ∑ j, flow P e i j := by
  have h1 := congr_fun (congrArg Prod.fst he) i
  have h2 := congr_fun (congrArg Prod.snd he) i
  change inflow P i - lossS P i * e.1 i - (∑ j, flow P e i j) = 0 at h1
  change (∑ j, flow P e i j) - lossI P i * e.2 i = 0 at h2
  exact ⟨by linarith, by linarith⟩

-- Left eigenvector weights balance the incoming and outgoing equilibrium infection flows.
omit [DecidableEq ι] in
private lemma exists_balancing_weights [Nonempty ι] {P : Params ι} (hP : P.Admissible)
    (hirr : P.beta.IsIrreducible) {e : State ι} (he : e ∈ positiveStates ι) (heq : P.field e = 0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ∑ j, w j * flow P e j i = ∑ j, w i * flow P e i j := by
  classical
  have hs i := (he i).1
  have hi i := (he i).2
  obtain ⟨r, w, _, hw, -, _, hleft⟩ :=
    (infectedMatrix_support hirr hs).exists_perron (infectedMatrix_nonneg hP hs)
  have hright : infectedMatrix P e.1 *ᵥ e.2 = (0 : ℝ) • e.2 := by
    funext i
    rw [infectedMatrix_mulVec, ← (field_components P e i).2, heq]
    simp
  have hdot : 0 < w ⬝ᵥ e.2 :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hi i)) Finset.univ_nonempty
  have hr := eigenvalue_eq_of_dotProduct_ne_zero hdot.ne' hright hleft
  rw [← hr, zero_smul] at hleft
  refine ⟨w, hw, fun i => ?_⟩
  have hl := congr_fun hleft i
  rw [infectedMatrix, vecMul_sub, Pi.sub_apply, vecMul_diagonal] at hl
  change (∑ j, w j * (P.beta j i * e.1 j)) - w i * lossI P i = 0 at hl
  calc
    _ = (∑ j, w j * (P.beta j i * e.1 j)) * e.2 i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by unfold flow; ring
    _ = w i * (lossI P i * e.2 i) := by rw [sub_eq_zero.mp hl]; ring
    _ = _ := by rw [← (equilibrium_flows heq i).1, Finset.mul_sum]

omit [DecidableEq ι] in
private lemma sum_balanced {C : Matrix ι ι ℝ} (hC : ∀ i, ∑ j, C j i = ∑ j, C i j)
    (f : ι → ℝ) : ∑ i, ∑ j, C i j * (f j - f i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hC]

open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg volterra_eq_zero_iff
  hasDerivAt_volterra le_of_volterra_le le_two_mul_of_volterra_le)

private noncomputable def energy (e : State ι) (w : ι → ℝ) (x : State ι) : ℝ :=
  ∑ i, w i * (volterra (e.1 i) (x.1 i) + volterra (e.2 i) (x.2 i))

private noncomputable def energySlope (e : State ι) (w : ι → ℝ)
    (x : State ι) : State ι →L[ℝ] ℝ :=
  ∑ i, w i • ((1 - e.1 i / x.1 i) •
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)) +
    (1 - e.2 i / x.2 i) •
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)))

omit [DecidableEq ι] in
private lemma energy_hasFDerivAt {e : State ι} (he : e ∈ positiveStates ι)
    (w : ι → ℝ) {x : State ι} (hx : x ∈ positiveStates ι) :
    HasFDerivAt (energy e w) (energySlope e w x) x := by
  unfold energy energySlope
  apply HasFDerivAt.fun_sum
  intro i _
  let prS : State ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))
  let prI : State ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))
  have hdS := (hasDerivAt_volterra (he i).1.ne' (hx i).1.ne').comp_hasFDerivAt x
    prS.hasFDerivAt
  have hdI := (hasDerivAt_volterra (he i).2.ne' (hx i).2.ne').comp_hasFDerivAt x
    prI.hasFDerivAt
  exact (hdS.add hdI).const_mul (w i)

omit [DecidableEq ι] in
private lemma energy_contDiffOn {e : State ι} (he : e ∈ positiveStates ι) (w : ι → ℝ) :
    ContDiffOn ℝ 1 (energy e w) (positiveStates ι) := by
  have hc {a : ℝ} (ha : 0 < a) {f : State ι → ℝ} (hf : ContDiff ℝ 1 f)
      (hp : ∀ x ∈ positiveStates ι, 0 < f x) :
      ContDiffOn ℝ 1 (fun x => volterra a (f x)) (positiveStates ι) := by
    unfold volterra
    exact (hf.contDiffOn.sub contDiffOn_const).sub
      (contDiffOn_const.mul ((hf.div_const a).contDiffOn.log
        fun x hx => (div_pos (hp x hx) ha).ne'))
  unfold energy
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.mul ((hc (he i).1 (by fun_prop) fun x hx => (hx i).1).add
    (hc (he i).2 (by fun_prop) fun x hx => (hx i).2))

private lemma volterra_one_identity {a s u v : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v) :
    (1 - a / s) * (1 - s / a * v) + (1 - 1 / u) * (s / a * v - u) =
      (v - Real.log v) - (u - Real.log u) -
        (volterra 1 (a / s) + volterra 1 (s / a * v / u)) := by
  simp only [volterra, div_one, one_mul, Real.log_div (mul_pos (div_pos hs ha) hv).ne' hu.ne',
    Real.log_mul (div_pos hs ha).ne' hv.ne', Real.log_div ha.ne' hs.ne',
    Real.log_div hs.ne' ha.ne']
  field_simp
  ring

private noncomputable def dissipation (P : Params ι) (e x : State ι) (w : ι → ℝ) (i : ι) :=
  w i * (lossS P i * (x.1 i - e.1 i) ^ 2 / x.1 i) +
    ∑ j, w i * flow P e i j *
      (volterra 1 (e.1 i / x.1 i) + volterra 1 (x.1 i / e.1 i *
        (x.2 j / e.2 j) / (x.2 i / e.2 i)))

omit [DecidableEq ι] in
private lemma energySlope_field {P : Params ι} {e x : State ι} {w : ι → ℝ}
    (he : e ∈ positiveStates ι) (hx : x ∈ positiveStates ι) (heq : P.field e = 0)
    (hbal : ∀ i, ∑ j, w j * flow P e j i = ∑ j, w i * flow P e i j) :
    energySlope e w x (P.field x) = -∑ i, dissipation P e x w i := by
  let u := fun i => x.2 i / e.2 i
  let r := fun i => x.1 i / e.1 i
  have hu i : 0 < u i := div_pos (hx i).2 (he i).2
  have hscaled i j : flow P e i j * (r i * u j) = P.beta i j * x.1 i * x.2 j := by
    dsimp [flow, r, u]
    field_simp [(he i).1.ne', (he j).2.ne']
  have hInv i : 1 / u i = e.2 i / x.2 i := by simp [u]
  have hS i : (P.field x).1 i = lossS P i * (e.1 i - x.1 i) +
      ∑ j, flow P e i j * (1 - r i * u j) := by
    change inflow P i - lossS P i * x.1 i - (∑ j, P.beta i j * x.1 i * x.2 j) = _
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hscaled, (equilibrium_flows heq i).2]
    ring
  have hI i : (P.field x).2 i = ∑ j, flow P e i j * (r i * u j - u i) := by
    change (∑ j, P.beta i j * x.1 i * x.2 j) - lossI P i * x.2 i = _
    simp only [mul_sub, Finset.sum_sub_distrib, hscaled, ← Finset.sum_mul,
      (equilibrium_flows heq i).1]
    have h : e.2 i * u i = x.2 i := by
      dsimp [u]
      field_simp [(he i).2.ne']
    rw [mul_assoc, h]
  have hterm (i : ι) :
      w i * ((1 - e.1 i / x.1 i) * (P.field x).1 i +
        (1 - e.2 i / x.2 i) * (P.field x).2 i) =
      (∑ j, w i * flow P e i j * ((u j - Real.log (u j)) - (u i - Real.log (u i)))) -
        dissipation P e x w i := by
    rw [← hInv i, hS i, hI i, dissipation]
    have hdec : w i * ((1 - e.1 i / x.1 i) * (lossS P i * (e.1 i - x.1 i))) =
        -(w i * (lossS P i * (x.1 i - e.1 i) ^ 2 / x.1 i)) := by
      field_simp [(hx i).1.ne']
      ring
    have hedge :
        (∑ j, (w i * flow P e i j) *
          ((1 - e.1 i / x.1 i) * (1 - r i * u j) + (1 - 1 / u i) * (r i * u j - u i))) =
        (∑ j, w i * flow P e i j * ((u j - Real.log (u j)) - (u i - Real.log (u i)))) -
          ∑ j, w i * flow P e i j *
            (volterra 1 (e.1 i / x.1 i) + volterra 1 (r i * u j / u i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [volterra_one_identity (he i).1 (hx i).1 (hu i) (hu j), mul_sub]
    calc
      _ = -(w i * (lossS P i * (x.1 i - e.1 i) ^ 2 / x.1 i)) +
          ∑ j, (w i * flow P e i j) *
            ((1 - e.1 i / x.1 i) * (1 - r i * u j) + (1 - 1 / u i) * (r i * u j - u i)) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, hdec, add_assoc]
        congr 1
        congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
      _ = _ := by rw [hedge]; dsimp [r, u]; ring
  have happly : energySlope e w x (P.field x) =
      ∑ i, w i * ((1 - e.1 i / x.1 i) * (P.field x).1 i +
        (1 - e.2 i / x.2 i) * (P.field x).2 i) := by
    simp [energySlope, smul_eq_mul, mul_add]
  rw [happly]
  -- The differences of the terms depending only on infective ratios cancel by balance.
  simp only [hterm, Finset.sum_sub_distrib, sum_balanced (C := fun i j => w i * flow P e i j)
    hbal (fun i => u i - Real.log (u i)), zero_sub]

omit [Fintype ι] [DecidableEq ι] in
private lemma dissipation_terms {P : Params ι} (hP : P.Admissible) {e x : State ι} {w : ι → ℝ}
    (he : e ∈ positiveStates ι) (hx : x ∈ positiveStates ι) (hw : ∀ i, 0 < w i) (i : ι) :
    0 ≤ w i * (lossS P i * (x.1 i - e.1 i) ^ 2 / x.1 i) ∧
      ∀ j, 0 ≤ w i * flow P e i j *
        (volterra 1 (e.1 i / x.1 i) + volterra 1 (x.1 i / e.1 i *
          (x.2 j / e.2 j) / (x.2 i / e.2 i))) := by
  refine ⟨by have := lossS_pos hP i; have := (hx i).1; have := hw i; positivity, fun j => ?_⟩
  have hflow : 0 ≤ flow P e i j :=
    mul_nonneg (mul_nonneg (hP.beta_nonneg i j) (he i).1.le) (he j).2.le
  have ha : 0 < e.1 i / x.1 i := div_pos (he i).1 (hx i).1
  have hb : 0 < x.1 i / e.1 i * (x.2 j / e.2 j) / (x.2 i / e.2 i) :=
    div_pos (mul_pos (div_pos (hx i).1 (he i).1) (div_pos (hx j).2 (he j).2))
      (div_pos (hx i).2 (he i).2)
  exact mul_nonneg (mul_nonneg (hw i).le hflow)
    (add_nonneg (volterra_nonneg one_pos ha) (volterra_nonneg one_pos hb))

omit [DecidableEq ι] in
private lemma sum_dissipation_nonneg {P : Params ι} (hP : P.Admissible)
    {e x : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι) (hx : x ∈ positiveStates ι)
    (hw : ∀ i, 0 < w i) : 0 ≤ ∑ i, dissipation P e x w i :=
  Finset.sum_nonneg fun i _ => add_nonneg (dissipation_terms hP he hx hw i).1
    (Finset.sum_nonneg fun j _ => (dissipation_terms hP he hx hw i).2 j)

omit [DecidableEq ι] in
private lemma eq_ratios_of_dissipation_zero [Nonempty ι]
    {P : Params ι} (hP : P.Admissible) (hirr : P.beta.IsIrreducible)
    {e x : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι) (hx : x ∈ positiveStates ι)
    (hw : ∀ i, 0 < w i) (hz : ∑ i, dissipation P e x w i = 0) :
    x.1 = e.1 ∧ ∃ c : ℝ, x.2 = c • e.2 := by
  classical
  have hzero i : dissipation P e x w i = 0 := by
    apply le_antisymm _ (add_nonneg (dissipation_terms hP he hx hw i).1
      (Finset.sum_nonneg fun j _ => (dissipation_terms hP he hx hw i).2 j))
    rw [← hz]
    exact Finset.single_le_sum (fun j _ => add_nonneg (dissipation_terms hP he hx hw j).1
      (Finset.sum_nonneg fun k _ => (dissipation_terms hP he hx hw j).2 k)) (Finset.mem_univ i)
  have hS : x.1 = e.1 := by
    funext i
    have h := hzero i
    unfold dissipation at h
    have hn := Finset.sum_nonneg (s := Finset.univ)
      fun j _ => (dissipation_terms hP he hx hw i).2 j
    have hp : 0 < w i * (lossS P i * (x.1 i - e.1 i) ^ 2 / x.1 i) → False :=
      fun hp => (add_pos_of_pos_of_nonneg hp hn).ne' h
    by_contra hne
    exact hp (mul_pos (hw i)
      (div_pos (mul_pos (lossS_pos hP i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (hx i).1))
  refine ⟨hS, ?_⟩
  let u := fun i => x.2 i / e.2 i
  have hu i : 0 < u i := div_pos (hx i).2 (he i).2
  have hstep (i j : ι) (hij : P.beta i j ≠ 0) : u i = u j := by
    have hcoef : 0 < w i * flow P e i j :=
      mul_pos (hw i) (mul_pos (mul_pos (lt_of_le_of_ne (hP.beta_nonneg i j) hij.symm)
        (he i).1) (he j).2)
    have hs : (∑ k, w i * flow P e i k *
        (volterra 1 (e.1 i / x.1 i) + volterra 1 (x.1 i / e.1 i * u k / u i))) ≤ 0 := by
      have h := hzero i
      unfold dissipation at h
      dsimp [u]
      linarith only [h, (dissipation_terms hP he hx hw i).1]
    have hh := (Finset.single_le_sum (fun k _ => (dissipation_terms hP he hx hw i).2 k)
      (Finset.mem_univ j)).trans hs
    rw [hS, div_self (he i).1.ne', one_mul] at hh
    have hh' : volterra 1 (u j / u i) ≤ 0 := by
      have h := nonpos_of_mul_nonpos_right hh hcoef
      simpa [volterra] using h
    have hp := div_pos (hu j) (hu i)
    have heq := (volterra_eq_zero_iff one_pos hp).1 (le_antisymm hh' (volterra_nonneg one_pos hp))
    exact (by simpa only [one_mul] using (div_eq_iff (hu i).ne').1 heq : u j = u i).symm
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  refine ⟨u i₀, funext fun i => ?_⟩
  have hpath : u i₀ = u i := by
    induction hirr.isSupportIrreducible i₀ i with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hstep _ _ h.2)
  change x.2 i = u i₀ * e.2 i
  rw [hpath]
  exact (div_mul_cancel₀ _ (he i).2.ne').symm

omit [DecidableEq ι] in
private lemma eq_of_zero_dissipation [Nonempty ι] {P : Params ι}
    (hP : P.Admissible) (hirr : P.beta.IsIrreducible) {e x : State ι} {w : ι → ℝ}
    (he : e ∈ positiveStates ι) (hx : x ∈ positiveStates ι) (hw : ∀ i, 0 < w i)
    (heq : P.field e = 0) (hz : ∑ i, dissipation P e x w i = 0)
    (hSzero : (P.field x).1 = 0) : x = e := by
  obtain ⟨hS, c, hI⟩ := eq_ratios_of_dissipation_zero hP hirr he hx hw hz
  let i : ι := Classical.choice ‹Nonempty ι›
  have hflow : ∑ j, flow P x i j = c * ∑ j, flow P e i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [flow, hS, hI, Pi.smul_apply, smul_eq_mul]
      ring
  have hzS := congr_fun hSzero i
  change inflow P i - lossS P i * x.1 i - (∑ j, flow P x i j) = 0 at hzS
  rw [hS, hflow, (equilibrium_flows heq i).2] at hzS
  have hpos : 0 < ∑ j, flow P e i j := by
    rw [(equilibrium_flows heq i).1]
    exact mul_pos (lossI_pos hP i) (he i).2
  have hc : c = 1 := by nlinarith
  exact Prod.ext hS (by simpa [hc] using hI)

omit [Fintype ι] [DecidableEq ι] in
private lemma energy_term_nonneg {e x : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι)
    (hx : x ∈ positiveStates ι) (hw : ∀ i, 0 < w i) (i : ι) :
    0 ≤ w i * (volterra (e.1 i) (x.1 i) + volterra (e.2 i) (x.2 i)) :=
  mul_nonneg (hw i).le (add_nonneg (volterra_nonneg (he i).1 (hx i).1)
    (volterra_nonneg (he i).2 (hx i).2))

omit [DecidableEq ι] in
private lemma energy_eq_zero_iff {e x : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι)
    (hx : x ∈ positiveStates ι) (hw : ∀ i, 0 < w i) : energy e w x = 0 ↔ x = e := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hzero i : volterra (e.1 i) (x.1 i) + volterra (e.2 i) (x.2 i) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (hw i)
      rw [← h]
      exact Finset.single_le_sum (fun j _ => energy_term_nonneg he hx hw j) (Finset.mem_univ i)
    exact Prod.ext (funext fun i => (volterra_eq_zero_iff (he i).1 (hx i).1).1
      (le_antisymm (by linarith [hzero i, volterra_nonneg (he i).2 (hx i).2])
        (volterra_nonneg (he i).1 (hx i).1)))
      (funext fun i => (volterra_eq_zero_iff (he i).2 (hx i).2).1
        (le_antisymm (by linarith [hzero i, volterra_nonneg (he i).1 (hx i).1])
          (volterra_nonneg (he i).2 (hx i).2)))
  · subst x
    unfold energy
    simp only [(volterra_eq_zero_iff (he _).1 (he _).1).2 rfl,
      (volterra_eq_zero_iff (he _).2 (he _).2).2 rfl, add_zero, mul_zero, Finset.sum_const_zero]

private def energySublevel (e : State ι) (w : ι → ℝ) (b : ℝ) : Set (State ι) :=
  {x ∈ positiveStates ι | energy e w x ≤ b}

omit [DecidableEq ι] in
private lemma isCompact_energySublevel {e : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι)
    (hw : ∀ i, 0 < w i) (b : ℝ) : IsCompact (energySublevel e w b) := by
  classical
  let lower (a : ι → ℝ) (i : ι) := a i * Real.exp (-(b / w i + a i) / a i)
  let upper (a : ι → ℝ) (i : ι) := 2 * (b / w i + a i)
  let box := Icc (lower e.1) (upper e.1) ×ˢ Icc (lower e.2) (upper e.2)
  -- Each scalar entropy term bounds its coordinate above and away from zero.
  have hbpos : box ⊆ positiveStates ι := fun x hx i =>
    ⟨(mul_pos (he i).1 (Real.exp_pos _)).trans_le (hx.1.1 i),
      (mul_pos (he i).2 (Real.exp_pos _)).trans_le (hx.2.1 i)⟩
  have hsubset : energySublevel e w b ⊆ box := by
    intro x hx
    have hxpos : x ∈ positiveStates ι := hx.1
    have bound i : volterra (e.1 i) (x.1 i) + volterra (e.2 i) (x.2 i) ≤ b / w i := by
      apply (le_div_iff₀ (hw i)).2
      rw [mul_comm]
      exact (Finset.single_le_sum (fun j _ => energy_term_nonneg he hxpos hw j)
        (Finset.mem_univ i)).trans hx.2
    have hS i : volterra (e.1 i) (x.1 i) ≤ b / w i := by
      linarith [bound i, volterra_nonneg (he i).2 (hxpos i).2]
    have hI i : volterra (e.2 i) (x.2 i) ≤ b / w i := by
      linarith [bound i, volterra_nonneg (he i).1 (hxpos i).1]
    exact ⟨⟨fun i => le_of_volterra_le (he i).1 (hxpos i).1 (hS i),
        fun i => le_two_mul_of_volterra_le (he i).1 (hxpos i).1 (hS i)⟩,
      ⟨fun i => le_of_volterra_le (he i).2 (hxpos i).2 (hI i),
        fun i => le_two_mul_of_volterra_le (he i).2 (hxpos i).2 (hI i)⟩⟩
  have h : box ∩ (energy e w) ⁻¹' Iic b = energySublevel e w b :=
    Set.ext fun x => ⟨fun hx => ⟨hbpos hx.1, hx.2⟩, fun hx => ⟨hsubset hx, hx.2⟩⟩
  rw [← h]
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ inter_subset_left
  exact ((energy_contDiffOn he w).continuousOn.mono hbpos).preimage_isClosed_of_isClosed
    (isClosed_Icc.prod isClosed_Icc) isClosed_Iic

omit [DecidableEq ι] in
private lemma field_contDiff (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold Params.field
  apply ContDiff.prodMk
  · apply contDiff_pi.2
    intro i
    fun_prop
  · apply contDiff_pi.2
    intro i
    fun_prop

open MathlibExt.Analysis.ODE
open MathlibExt.Analysis.ODE.CompactSublevelLaSalle

omit [DecidableEq ι] in
private lemma sublevel_forward_invariant {P : Params ι} (hP : P.Admissible)
    {e : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι) (heq : P.field e = 0)
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, ∑ j, w j * flow P e j i = ∑ j, w i * flow P e i j)
    (b : ℝ) : MathlibExt.Analysis.ODE.IsForwardInvariant P.field (energySublevel e w b) := by
  let K := energySublevel e w b
  have hc := field_contDiff P
  have hfc : ContinuousOn (fun p : ℝ × State ι => P.field p.2) (univ ×ˢ positiveStates ι) :=
    (hc.continuous.comp continuous_snd).continuousOn
  have hlip (p : ℝ × State ι) :
      ∃ C : NNReal, ∃ s ∈ 𝓝 p, ∀ t : ℝ, ∀ u v : State ι,
        (t, u) ∈ s ∩ (univ ×ˢ positiveStates ι) → (t, v) ∈ s ∩ (univ ×ˢ positiveStates ι) →
          dist (P.field u) (P.field v) ≤ C * dist u v := by
    obtain ⟨C, s, hs, hC⟩ := hc.locallyLipschitz p.2
    exact ⟨C, univ ×ˢ s, prod_mem_nhds univ_mem hs,
      fun _ u v hu hv => hC.dist_le_mul u hu.1.2 v hv.1.2⟩
  have hVdot (_ : ℝ) (x : State ι) (hx : x ∈ positiveStates ι) :
      fderiv ℝ (energy e w) x (P.field x) ≤ 0 := by
    rw [(energy_hasFDerivAt he w hx).fderiv, energySlope_field he hx heq hbal]
    exact neg_nonpos.mpr (sum_dissipation_nonneg hP he hx hw)
  have hex := (compact_sublevel_forward_invariance_lasalle isOpen_positiveStates
    (fun p : ℝ × State ι => P.field p.2) hfc (fun p _ => hlip p)
    (energy e w) (energy_contDiffOn he w) b K rfl (isCompact_energySublevel he hw b) 0
    (fun t _ x hx => hVdot t x hx)).1
  intro x hx
  obtain ⟨φ, hφ0, hφ, -, hφK⟩ := hex x hx
  exact ⟨φ, fun t ht => (hφ t ht).2.hasDerivWithinAt, hφ0, hφK⟩

omit [DecidableEq ι] in
private lemma stays_in_sublevel {P : Params ι} {K : Set (State ι)}
    (hinv : MathlibExt.Analysis.ODE.IsForwardInvariant P.field K) {x : ℝ → State ι}
    (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0)) (hx₀ : x 0 ∈ K) :
    ∀ t, 0 ≤ t → x t ∈ K := by
  obtain ⟨φ, hφ, hφ0, hφK⟩ := hinv _ hx₀
  have hagree := eqOn_Ici_of_isIntegralCurveOn (field_contDiff P).locallyLipschitz hx hφ hφ0.symm
  exact fun t ht => (hagree ht).symm ▸ hφK t ht

omit [DecidableEq ι] in
private lemma eq_of_constant_energy [Nonempty ι] {P : Params ι} (hP : P.Admissible)
    (hirr : P.beta.IsIrreducible) {e : State ι} {w : ι → ℝ}
    (he : e ∈ positiveStates ι) (heq : P.field e = 0)
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, ∑ j, w j * flow P e j i = ∑ j, w i * flow P e i j)
    {x : ℝ → State ι} (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0))
    (hpos : ∀ t, 0 ≤ t → x t ∈ positiveStates ι)
    (hconst : ∀ t, 0 ≤ t → energy e w (x t) = energy e w (x 0)) : x 0 = e := by
  have hzero (t : ℝ) (ht : 0 ≤ t) : ∑ i, dissipation P e (x t) w i = 0 := by
    have hd := (energy_hasFDerivAt he w (hpos t ht)).comp_hasDerivWithinAt t
      ((hx t ht).mono (Ici_subset_Ici.mpr ht))
    have hc : HasDerivWithinAt (fun s => energy e w (x s)) 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (energy e w (x 0))).congr
        (fun s hs => hconst s (ht.trans hs)) (hconst t ht)
    have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ hd hc
    rw [energySlope_field he (hpos t ht) heq hbal, neg_eq_zero] at h
    exact h
  have hS t (ht : 0 ≤ t) : (x t).1 = e.1 :=
    (eq_ratios_of_dissipation_zero hP hirr he (hpos t ht) hw (hzero t ht)).1
  have hSd : HasDerivWithinAt (fun t => (x t).1) (P.field (x 0)).1 (Ici 0) 0 :=
    (hx 0 le_rfl).fst
  have hSc : HasDerivWithinAt (fun t => (x t).1) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) e.1).congr hS (hS 0 le_rfl)
  exact eq_of_zero_dissipation hP hirr he (hpos 0 le_rfl) hw heq (hzero 0 le_rfl)
    ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hSd hSc)

omit [DecidableEq ι] in
private lemma exists_sublevel_in_ball {e : State ι} {w : ι → ℝ}
    (he : e ∈ positiveStates ι) (hw : ∀ i, 0 < w i) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, energySublevel e w b ⊆ Metric.ball e ε := by
  let A := energySublevel e w 1 ∩ (Metric.ball e ε)ᶜ
  by_cases hA : A.Nonempty
  · have hAc : IsCompact A :=
      (isCompact_energySublevel he hw 1).inter_right Metric.isOpen_ball.isClosed_compl
    have hVc : ContinuousOn (energy e w) A :=
      (energy_contDiffOn he w).continuousOn.mono fun _ hx => hx.1.1
    obtain ⟨y, hy, hmin⟩ := hAc.exists_isMinOn hA hVc
    have hne : y ≠ e := fun h => hy.2 (h ▸ Metric.mem_ball_self hε)
    have hpos : 0 < energy e w y := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => energy_term_nonneg he hy.1.1 hw i)
      (Ne.symm fun h => hne ((energy_eq_zero_iff he hy.1.1 hw).1 h))
    refine ⟨min 1 (energy e w y / 2), lt_min one_pos (by positivity), fun x hx => ?_⟩
    by_contra h
    have hxA : x ∈ A := ⟨⟨hx.1, hx.2.trans (min_le_left _ _)⟩, h⟩
    have hle : energy e w y ≤ energy e w x := hmin hxA
    linarith [hx.2.trans (min_le_right _ _)]
  · exact ⟨1, one_pos, fun x hx => by
      by_contra h
      exact hA ⟨x, hx, h⟩⟩

omit [DecidableEq ι] in
private lemma stable_of_positive_equilibrium {P : Params ι} (hP : P.Admissible)
    {e : State ι} {w : ι → ℝ} (he : e ∈ positiveStates ι) (heq : P.field e = 0)
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, ∑ j, w j * flow P e j i = ∑ j, w i * flow P e i j)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ x : ℝ → State ι,
      IsIntegralCurveOn x (fun _ => P.field) (Ici 0) → x 0 ∈ positiveStates ι →
      dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε := by
  obtain ⟨b, hb, hsub⟩ := exists_sublevel_in_ball he hw hε
  have h0 := (energy_eq_zero_iff he he hw).2 rfl
  have hev : ∀ᶠ y in 𝓝 e, energy e w y < b :=
    (energy_hasFDerivAt he w he).continuousAt.eventually (eventually_lt_nhds (h0 ▸ hb))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  exact ⟨δ, hδ, fun x hx hpos hdist t ht => hsub
    (stays_in_sublevel (sublevel_forward_invariant hP he heq hw hbal b) hx
      ⟨hpos, (hball _ hdist).le⟩ t ht)⟩

omit [DecidableEq ι] in
private lemma tendsTo_positive_equilibrium [Nonempty ι] {P : Params ι} (hP : P.Admissible)
    (hirr : P.beta.IsIrreducible) {e : State ι} {w : ι → ℝ}
    (he : e ∈ positiveStates ι) (heq : P.field e = 0)
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, ∑ j, w j * flow P e j i = ∑ j, w i * flow P e i j)
    {x : ℝ → State ι} (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0))
    (hx₀ : x 0 ∈ positiveStates ι) : Tendsto x atTop (𝓝 e) := by
  let b := energy e w (x 0)
  let K := energySublevel e w b
  have hK : IsCompact K := isCompact_energySublevel he hw b
  have hinv : MathlibExt.Analysis.ODE.IsForwardInvariant P.field K :=
    sublevel_forward_invariant hP he heq hw hbal b
  have hxK := stays_in_sublevel hinv hx ⟨hx₀, le_rfl⟩
  have hdiff : ∀ y ∈ K, HasFDerivAt (energy e w) (energySlope e w y) y :=
    fun y hy => energy_hasFDerivAt he w hy.1
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (field_contDiff P).locallyLipschitz.locallyLipschitzOn
  have hanti : AntitoneOn (fun t => energy e w (x t)) (Ici 0) := by
    have hd (t : ℝ) (ht : 0 ≤ t) :=
      (hdiff _ (hxK t ht)).comp_hasDerivWithinAt t (hx t ht)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => energySlope e w (x t)
      (P.field (x t))) (convex_Ici 0) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have hpos := (hxK t (interior_subset ht)).1
    rw [energySlope_field he hpos heq hbal]
    exact neg_nonpos.mpr (sum_dissipation_nonneg hP he hpos hw)
  have hconst (y : State ι) (_ : y ∈ K) (φ : ℝ → State ι)
      (hφ : IsIntegralCurveOn φ (fun _ => P.field) (Ici 0)) (hφ0 : φ 0 = y)
      (hφK : ∀ t, 0 ≤ t → φ t ∈ K) (hc : ∀ t, 0 ≤ t → energy e w (φ t) = energy e w y) :
      y ∈ ({e} : Set (State ι)) := by
    rw [← hφ0] at hc ⊢
    exact eq_of_constant_energy hP hirr he heq hw hbal hφ (fun t ht => (hφK t ht).1) hc
  have hL := lasalle_of_antitoneOn hK hL hinv hx hxK
    (fun y hy => (hdiff y hy).continuousAt) hanti hconst
  exact tendsto_nhds.2 fun U hU heU =>
    hL.2.2 U hU (largestForwardInvariantSubset_subset.trans (singleton_subset_iff.2 heU))

/-- **Guo–Li–Shuai theorem.** Let the index set `ι` of groups be finite and nonempty. For
admissible parameters (in particular `p_k < 1` for every `k`) with `(β_kj)` irreducible and
`R₀ > 1`, there is an endemic equilibrium `x*` (all `S_k*, I_k* > 0`; Corollary 3.2); it is the
only equilibrium with all coordinates positive, it is Lyapunov stable for the solutions on
`[0, ∞)` (integral curves of the field) starting in the interior of `Γ`, and every such solution
converges to it (Theorem 3.3). Only the positivity of `x*` is claimed, not that it lies in the
interior of `Γ` as the source has it: `S_k* + I_k* = Λ_k / d*_k` exactly when
`p_k = θ_k = γ_k = 0` and `dS_k = dI_k + ε_k ≤ dR_k`. For example, with two groups,
`Λ_k = dS_k = dI_k = dR_k = 1`, all other parameters zero and every `β_kj = 1`, `R₀ = 2` and the
equilibrium `S_k* = I_k* = 1/2` lies on that face of `Γ`.

Source: Guo, Li and Shuai (2006), Theorem 3.3. -/
public theorem exists_endemic_globallyStable [Nonempty ι] (P : Params ι) (hP : P.Admissible)
    (hirr : P.beta.IsIrreducible) (hR0 : 1 < P.R0) :
    ∃ e : (ι → ℝ) × (ι → ℝ), (∀ k, 0 < e.1 k ∧ 0 < e.2 k) ∧ P.field e = 0 ∧
      (∀ e' : (ι → ℝ) × (ι → ℝ), (∀ k, 0 < e'.1 k ∧ 0 < e'.2 k) → P.field e' = 0 → e' = e) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → (ι → ℝ) × (ι → ℝ),
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → P.InteriorFeasible (x 0) →
          dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε) ∧
      ∀ x : ℝ → (ι → ℝ) × (ι → ℝ), IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        P.InteriorFeasible (x 0) → Tendsto x atTop (𝓝 e)
    := by
  obtain ⟨e, he, heq⟩ := exists_endemic hP hirr hR0
  obtain ⟨w, hw, hbal⟩ := exists_balancing_weights hP hirr he heq
  refine ⟨e, he, heq, ?_, ?_, ?_⟩
  · intro e' he' heq'
    have hz := energySlope_field he he' heq hbal
    rw [heq', map_zero, zero_eq_neg] at hz
    exact eq_of_zero_dissipation hP hirr he he' hw heq hz (by rw [heq']; rfl)
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := stable_of_positive_equilibrium hP he heq hw hbal ε hε
    exact ⟨δ, hδ, fun x hx hx₀ => h x hx (fun i => ⟨(hx₀ i).1, (hx₀ i).2.1⟩)⟩
  · exact fun x hx hx₀ => tendsTo_positive_equilibrium hP hirr he heq hw hbal hx
      (fun i => ⟨(hx₀ i).1, (hx₀ i).2.1⟩)

end WantedExt.Biology.Epidemiology.MultigroupSIRGlobalStabilityWanted
