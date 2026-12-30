/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Equations
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The common limit of the four scalar fields

Extract the fields and their Sobolev witnesses on nested subsequences. Strong convergence of
the phase and nutrient gives one further subsequence for the nonlinear coefficients, without
any change to the pressure limit. The limiting velocity is identically zero.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (mixedDeriv_single)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Field3" => ℝ → X → ℝ
local notation "Idx" => Fin 3 → ℕ
local notation "J" => Option (Fin 3)
local notation "Form" => J → Field3

variable {M : Model 3} {χ : ℝ} {Ω : Set X} {T : ℝ} {C : ℝ≥0∞}

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "σ" => volume.restrict Ω
local notation "Q" => Measure.prod τ σ

/-- The four limiting fields and their witnesses on a common strictly increasing subsequence.
The field and derivative pairings converge against bounded tests through orders `3,1,1,2`
for phase, chemical potential, nutrient and pressure, respectively. The fields retain the
Bochner regularity of the input: `L²(H³) ∩ L^∞(H¹)`, `L²(H¹)`, `L²(H¹) ∩ L^∞(L²)` and
`L^(8/7)(H²) ∩ L^(8/5)(H¹)`. Phase and nutrient also converge almost everywhere, and each
first phase partial converges in cylinder `L²`. -/
public structure Candidate (W : Family M χ Ω T C) where
  ns : ℕ → ℕ
  mono : StrictMono ns
  φ : Field3
  μ : Field3
  nutrient : Field3
  p : Field3
  Dφ : Idx → Field3
  Dμ : Idx → Field3
  Dσ : Idx → Field3
  Dp : Idx → Field3
  phi : FieldLimit τ σ (W.φ ∘ ns) φ
  dphi : ∀ m : Idx, ∑ i, m i ≤ 3 → FieldLimit τ σ (fun n => (W.sol (ns n)).Dφ m) (Dφ m)
  chem : FieldLimit τ σ (W.μ ∘ ns) μ
  dchem : ∀ m : Idx, ∑ i, m i ≤ 1 → FieldLimit τ σ (fun n => (W.sol (ns n)).Dμ m) (Dμ m)
  nutr : FieldLimit τ σ (W.nutrient ∘ ns) nutrient
  dnutr : ∀ m : Idx, ∑ i, m i ≤ 1 → FieldLimit τ σ (fun n => (W.sol (ns n)).Dσ m) (Dσ m)
  pressure : FieldLimit τ σ (W.p ∘ ns) p
  dp : ∀ m : Idx, ∑ i, m i ≤ 2 → FieldLimit τ σ (fun n => (W.sol (ns n)).Dp m) (Dp m)
  phi3 : IsBochnerSobolev 3 2 2 Ω T φ Dφ
  phi1 : IsBochnerSobolev 1 2 ⊤ Ω T φ Dφ
  chem1 : IsBochnerSobolev 1 2 2 Ω T μ Dμ
  nutr1 : IsBochnerSobolev 1 2 2 Ω T nutrient Dσ
  nutr0 : IsBochnerSobolev 0 2 ⊤ Ω T nutrient Dσ
  pressure2 : IsBochnerSobolev 2 2 (8 / 7) Ω T p Dp
  pressure1 : IsBochnerSobolev 1 2 (8 / 5) Ω T p Dp
  pointwise : ∀ᵐ y ∂Q, Tendsto (fun n => W.φ (ns n) y.1 y.2) atTop (𝓝 (φ y.1 y.2)) ∧
    Tendsto (fun n => W.nutrient (ns n) y.1 y.2) atTop (𝓝 (nutrient y.1 y.2))
  grad : ∀ i : Fin 3, Tendsto (fun n => eLpNorm
    (Function.uncurry ((W.sol (ns n)).Dφ (Pi.single i 1)) -
      Function.uncurry (Dφ (Pi.single i 1))) 2 Q) atTop (𝓝 0)

private theorem dual_bounds (W : Family M χ Ω T C) (n : ℕ) :
    eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => (W.sol n).φt t ζ) (8 / 5) τ ≤ C ∧
    eLpNorm (fun t => dualNorm 5 Ω fun ζ _ => (W.sol n).σt t ζ) (5 / 4) τ ≤ C := by
  obtain ⟨-, -, h₁, -, h₂, -⟩ := W.estimates n
  exact ⟨h₁, h₂⟩

private theorem main_bounds (W : Family M χ Ω T C) (n : ℕ) :
    bochnerSobolevNorm 3 2 2 Ω T (W.sol n).Dφ ≤ C ∧
    bochnerSobolevNorm 1 2 2 Ω T (W.sol n).Dμ ≤ C ∧
    bochnerSobolevNorm 1 2 2 Ω T (W.sol n).Dσ ≤ C := by
  obtain ⟨-, h₁, -, -, -, h₂, h₃, -⟩ := W.estimates n
  exact ⟨h₁, h₃, h₂⟩

/-- On a bounded three-dimensional domain with `C³` boundary and positive time horizon,
every family with the uniform estimate admits a common limit candidate. -/
public theorem Family.extract (W : Family M χ Ω T C) (hΩ : IsBoundedC3Domain Ω) (hT : 0 < T) :
    Nonempty (Candidate W) := by
  have hx : 1 < (8 / 5 : ℝ≥0∞) := by
    rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  have hy : 1 < (5 / 4 : ℝ≥0∞) := by
    rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  have hz : 1 < (8 / 7 : ℝ≥0∞) := by
    rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  have hz' : (8 / 7 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  have h₂ : (1 : ℝ≥0∞) < 2 := by norm_num
  obtain ⟨a, ha, f, Df, hf, hdf, hf₃, hfa⟩ := extract_witnesses hΩ h₂ le_rfl
    (fun n => (W.sol n).φ_l2_h3) W.finite (fun n => (main_bounds W n).1)
  have hf₁ := hfa 1 (by decide) ⊤ C le_top W.finite (fun n => (W.sol n).φ_linfty_h1)
    (fun n => (W.estimates n).1)
  obtain ⟨b, hb, m, Dm, hm, hdm, hm₁, -⟩ := extract_witnesses hΩ h₂ le_rfl
    (fun n => (W.sol (a n)).μ_l2_h1) W.finite (fun n => (main_bounds W (a n)).2.1)
  let ab := a ∘ b
  obtain ⟨c, hc, g, Dg, hg, hdg, hg₁, hga⟩ := extract_witnesses hΩ h₂ le_rfl
    (fun n => (W.sol (ab n)).σ_l2_h1) W.finite (fun n => (main_bounds W (ab n)).2.2)
  have hg₀ := hga 0 (by decide) ⊤ C le_top W.finite (fun n => (W.sol (ab n)).σ_linfty_l2)
    (fun n => (W.estimates (ab n)).2.2.2.1)
  let abc := ab ∘ c
  have hbp (n) : bochnerSobolevNorm 2 2 (8 / 7) Ω T (W.sol n).Dp ≤ C ∧
      bochnerSobolevNorm 1 2 (8 / 5) Ω T (W.sol n).Dp ≤ C := by
    obtain ⟨-, -, -, -, -, -, -, -, h₁, h₂, -⟩ := W.estimates n
    exact ⟨h₂, h₁⟩
  obtain ⟨d, hd, p, Dp, hp, hdp, hp₂, hpa⟩ := extract_witnesses hΩ hz hz'
    (fun n => (W.sol (abc n)).p_h2) W.finite (fun n => (hbp (abc n)).1)
  have hp₁ := hpa 1 (by decide) _ C hx.le W.finite (fun n => (W.sol (abc n)).p_h1)
    (fun n => (hbp (abc n)).2)
  let r := abc ∘ d
  have hr := ((ha.comp hb).comp hc).comp hd
  have hφ : FieldLimit τ σ (W.φ ∘ r) f := hf.comp (hb.comp (hc.comp hd))
  have hσ : FieldLimit τ σ (W.nutrient ∘ r) g := hg.comp hd
  have hφt := fun n => (W.sol (r n)).φ_time
  have hφD := fun n => (W.sol (r n)).φ_l2_h3
  have hφb := fun n => (dual_bounds W (r n)).1
  have hφB := fun n => (main_bounds W (r n)).1
  have hfx : (8 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hfy : (5 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h₁ := hφ.strong (k := 2) hT hΩ hx hfx W.finite hφt hφb hφD hφB hf₃
  have h₂' := hσ.strong (k := 0) hT hΩ hy hfy W.finite (fun n => (W.sol (r n)).σ_time)
    (fun n => (dual_bounds W (r n)).2) (fun n => (W.sol (r n)).σ_l2_h1)
    (fun n => (main_bounds W (r n)).2.2) hg₁
  have hgrad := hφ.strong_partial (k := 1) hT hΩ hx hfx W.finite hφt hφb hφD hφB hf₃
  obtain ⟨j, hj, hej⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n =>
    Function.uncurry (W.φ (r n))) (g := Function.uncurry f) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    h₁).exists_seq_tendsto_ae
  obtain ⟨l, hl, hel⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n =>
    Function.uncurry (W.nutrient (r (j n)))) (g := Function.uncurry g)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (h₂'.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  have hlast := hj.comp hl
  have h₃ := hd.comp hlast
  have h₄ := hc.comp h₃
  have h₅ := hb.comp h₄
  refine ⟨⟨r ∘ (j ∘ l), hr.comp hlast, f, m, g, p, Df, Dm, Dg, Dp, hφ.comp hlast,
    fun i hi => (hdf i hi).comp h₅, hm.comp h₄, fun i hi => (hdm i hi).comp h₄,
    hσ.comp hlast, fun i hi => (hdg i hi).comp h₃, hp.comp hlast,
    fun i hi => (hdp i hi).comp hlast, hf₃, hf₁, hm₁, hg₁, hg₀, hp₂, hp₁, ?_,
    fun i => (hgrad i).comp hlast.tendsto_atTop⟩⟩
  filter_upwards [hej, hel] with y hy₁ hy₂ using ⟨hy₁.comp hl.tendsto_atTop, hy₂⟩

/-! ### Pairings on the extracted subsequence -/

namespace Candidate

variable {W : Family M χ Ω T C} (L : Candidate W)

local notation "Fₙ" => W.φ ∘ L.ns
local notation "Uₙ" => W.μ ∘ L.ns
local notation "Nₙ" => W.nutrient ∘ L.ns
local notation "Sₙ" => fun n => W.sol (L.ns n)
local notation "Vₙ" => W.velocity ∘ L.ns

private theorem phi_bounded (hΩ : IsBoundedC3Domain Ω) :
    (∀ n, eLpNorm (Function.uncurry ((Fₙ) n)) 2 Q ≤ C) ∧ MemLp (Function.uncurry L.φ) 2 Q := by
  exact ⟨fun n => (cylinder_bound hΩ ((Sₙ) n).φ_l2_h3).1.trans (main_bounds W _).1,
    (cylinder_bound hΩ L.phi3).1.trans_lt L.phi3.2.2.2⟩

private theorem nutrient_bounded (hΩ : IsBoundedC3Domain Ω) :
    (∀ n, eLpNorm (Function.uncurry ((Nₙ) n)) 2 Q ≤ C) ∧
      MemLp (Function.uncurry L.nutrient) 2 Q := by
  exact ⟨fun n => (cylinder_bound hΩ ((Sₙ) n).σ_l2_h1).1.trans (main_bounds W _).2.2,
    (cylinder_bound hΩ L.nutr1).1.trans_lt L.nutr1.2.2.2⟩

private theorem chem_bounded (hΩ : IsBoundedC3Domain Ω) :
    (∀ n, eLpNorm (Function.uncurry ((Uₙ) n)) 2 Q ≤ C) ∧ MemLp (Function.uncurry L.μ) 2 Q := by
  exact ⟨fun n => (cylinder_bound hΩ ((Sₙ) n).μ_l2_h1).1.trans (main_bounds W _).2.1,
    (cylinder_bound hΩ L.chem1).1.trans_lt L.chem1.2.2.2⟩

/-- On a bounded three-dimensional `C³` domain, along the common subsequence the phase
time derivatives converge against every `H¹` test and smooth compact time test supported
below `T`, provided the proposed limit derivative satisfies the `L²` weak time identity
on `H¹` with the same initial data. -/
public theorem phase_pair (hΩ : IsBoundedC3Domain Ω) {d : ℝ → (X → ℝ) → ℝ}
    (hd : IsWeakTimeDerivDual 2 2 Ω T L.φ M.φ₀ d) {ζ : X → ℝ} {P : Idx → X → ℝ}
    (hζ : IsSobolevWitness 1 2 Ω ζ P) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Iio T) :
    Tendsto (fun j => ∫ t in Ioo 0 T, θ t * ((Sₙ) j).φt t ζ) atTop
      (𝓝 (∫ t in Ioo 0 T, θ t * d t ζ)) :=
  time_pair_limit hΩ L.phi W.finite (L.phi_bounded hΩ).1 (L.phi_bounded hΩ).2 le_rfl
    (fun n => ((Sₙ) n).φ_time) hd hζ hθ hc hs

/-- On a bounded three-dimensional `C³` domain, along the common subsequence the nutrient
time derivatives converge against every `W^{1,5}` test and smooth compact time test supported
below `T`, provided the proposed limit derivative satisfies the `L²` weak time identity
on `H¹` with the same initial data. -/
public theorem nutrient_pair (hΩ : IsBoundedC3Domain Ω) {d : ℝ → (X → ℝ) → ℝ}
    (hd : IsWeakTimeDerivDual 2 2 Ω T L.nutrient M.σ₀ d) {ζ : X → ℝ} {P : Idx → X → ℝ}
    (hζ : IsSobolevWitness 1 5 Ω ζ P) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Iio T) :
    Tendsto (fun j => ∫ t in Ioo 0 T, θ t * ((Sₙ) j).σt t ζ) atTop
      (𝓝 (∫ t in Ioo 0 T, θ t * d t ζ)) :=
  time_pair_limit hΩ L.nutr W.finite (L.nutrient_bounded hΩ).1 (L.nutrient_bounded hΩ).2
    (by norm_num : (2 : ℝ≥0∞) ≤ 5) (fun n => ((Sₙ) n).σ_time) hd hζ hθ hc hs

private theorem transport (hΩ : IsBoundedC3Domain Ω) (i : Fin 3) {a : ℕ → Field3} {b : Field3}
    (h : FieldLimit τ σ a b) (hb : ∀ n, eLpNorm (Function.uncurry (a n)) 2 Q ≤ C)
    (hm : MemLp (Function.uncurry b) 2 Q) :
    FieldLimit τ σ (fun n => a n * (Vₙ) n i) 0 := by
  obtain ⟨hv, ht⟩ := W.velocity_component hΩ i
  have he : Function.uncurry (0 : Field3) = 0 := rfl
  have H := h.mul_strong (v := fun n => (Vₙ) n i) (z := 0) W.finite hb hm
    (fun n => hv (L.ns n)) (by rw [he]; exact MemLp.zero) (by rw [he]; exact measurable_zero)
    (by simp only [he, sub_zero]; exact ht.comp L.mono.tendsto_atTop)
  rwa [mul_zero] at H

private theorem source (hΩ : IsBoundedC3Domain Ω) {Λ H : ℝ → ℝ → ℝ}
    (hΛ : Continuous (Function.uncurry Λ)) (hH : Continuous (Function.uncurry H))
    {K : ℝ} (hg : ∀ a b, |Λ a b| ≤ K * (1 + |a| + |b|)) (hk : ∀ a b, |H a b| ≤ K) :
    FieldLimit τ σ (fun n t x => Λ ((Fₙ) n t x) ((Nₙ) n t x) -
      H ((Fₙ) n t x) ((Nₙ) n t x) * (Uₙ) n t x)
      (fun t x => Λ (L.φ t x) (L.nutrient t x) - H (L.φ t x) (L.nutrient t x) * L.μ t x) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  exact source_limit L.phi L.nutr L.chem W.finite (L.phi_bounded hΩ).1
    (L.nutrient_bounded hΩ).1 (L.chem_bounded hΩ).1 (L.chem_bounded hΩ).2 L.pointwise hΛ hH hg hk

/-! ### Pressure -/

private noncomputable def pressureLeft (P : Idx → Field3) : Form :=
  fun j => j.elim 0 (fun i => P (Pi.single i 1))

private noncomputable def pressureRight (χ : ℝ) (b d : Field3) (P : Idx → Field3) : Form :=
  fun j => j.elim 0 (fun i t x => (b t x + χ * d t x) * P (Pi.single i 1) t x)

private theorem pressure_product (hΩ : IsBoundedC3Domain Ω) (i : Fin 3) :
    FieldLimit τ σ
      (fun n t x => ((Uₙ) n t x + χ * (Nₙ) n t x) * ((Sₙ) n).Dφ (Pi.single i 1) t x)
      (fun t x => (L.μ t x + χ * L.nutrient t x) * L.Dφ (Pi.single i 1) t x) := by
  let m := (Pi.single i 1 : Idx)
  have hd := L.dphi m (by simp [m])
  have hs (n) : eLpNorm (Function.uncurry (((Sₙ) n).Dφ m)) 2 Q ≤ C :=
    ((cylinder_bound hΩ ((Sₙ) n).φ_l2_h3).2 m (by simp [m])).trans (main_bounds W _).1
  have h₁ (n) : MemLp (Function.uncurry (((Sₙ) n).Dφ m)) 2 Q :=
    (hs n).trans_lt (lt_top_iff_ne_top.mpr W.finite)
  have h₂ : MemLp (Function.uncurry (L.Dφ m)) 2 Q :=
    ((cylinder_bound hΩ L.phi3).2 m (by simp [m])).trans_lt L.phi3.2.2.2
  obtain ⟨hm, hm'⟩ := L.chem_bounded hΩ
  obtain ⟨hg, hg'⟩ := L.nutrient_bounded hΩ
  refine (L.chem.add (L.nutr.scale χ)).mul_strong (v := fun n => ((Sₙ) n).Dφ m)
    (z := L.Dφ m) (C := C + ‖χ‖ₑ * C)
    (ENNReal.add_ne_top.mpr ⟨W.finite, ENNReal.mul_ne_top (by simp) W.finite⟩)
    ?_ (hm'.add (hg'.const_mul χ)) h₁ h₂ hd.measurable (L.grad i)
  intro n
  change eLpNorm (Function.uncurry ((Uₙ) n) + χ • Function.uncurry ((Nₙ) n)) 2 Q ≤ _
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add (hm n) ?_)
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right (hg n) _

private theorem pressure_slices (hΩ : IsBoundedC3Domain Ω) :
    ∀ᵐ t ∂τ, ∀ j, MemLp (pressureRight χ L.μ L.nutrient L.Dφ j t) 2 σ := by
  filter_upwards [L.phi3.2.2.1, L.chem1.2.2.1, L.nutr1.2.2.1] with t hf hb hd j
  cases j with
  | none => exact MemLp.zero
  | some i =>
    have hp : MemLp (L.Dφ (Pi.single i 1) t) ⊤ σ :=
      bounded_composition hΩ (partial_witness hf i) continuous_id
    exact (hb.1.add (hd.1.const_mul χ)).mul hp

/-- If the prescribed mass source vanishes, the limiting pressure satisfies the weak
pressure equation on every `H¹` test simultaneously at almost every time on the bounded
three-dimensional `C³` domain. -/
public theorem pressure_eq (hΩ : IsBoundedC3Domain Ω) (hΓ : ∀ t x, M.Γv t x = 0) :
    ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (P : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ P →
      (∫ x in Ω, ∑ i, L.Dp (Pi.single i 1) t x * P (Pi.single i 1) x) =
        ∫ x in Ω, (1 / (0 : ℝ) * M.Γv t x * ζ x + (L.μ t x + χ * L.nutrient t x) *
          ∑ i, L.Dφ (Pi.single i 1) t x * P (Pi.single i 1) x) := by
  let A := pressureLeft L.Dp
  let B := pressureRight χ L.μ L.nutrient L.Dφ
  let As := fun n => pressureLeft ((Sₙ) n).Dp
  let Bs := fun n => pressureRight χ ((Uₙ) n) ((Nₙ) n) ((Sₙ) n).Dφ
  have ha (j) : FieldLimit τ σ (fun n => As n j) (A j) := by
    cases j with
    | none => exact fieldLimit_zero _ _
    | some i => exact L.dp (Pi.single i 1) (by simp)
  have hb (j) : FieldLimit τ σ (fun n => Bs n j) (B j) := by
    cases j with
    | none => exact fieldLimit_zero _ _
    | some i => exact L.pressure_product hΩ i
  have hA : ∀ᵐ t ∂τ, ∀ j, MemLp (A j t) 2 σ := by
    filter_upwards [L.pressure1.2.2.1] with t ht j
    cases j with
    | none => exact MemLp.zero
    | some i => exact (ht.2 (Pi.single i 1) (by simp)).1
  have he (n) : ∀ᵐ t ∂τ, ∀ ζ P, IsSobolevWitness 1 2 Ω ζ P →
      formValue Ω (As n) t ζ P = formValue Ω (Bs n) t ζ P := by
    filter_upwards [((Sₙ) n).eq_p] with t ht ζ P h
    simpa [As, Bs, formValue, pressureLeft, pressureRight, Fintype.sum_option,
      slot, hΓ, Finset.mul_sum, mul_assoc] using ht ζ P h
  simpa [A, B, formValue, pressureLeft, pressureRight, Fintype.sum_option, slot,
    Finset.mul_sum, mul_assoc] using pass_elliptic hΩ ha hb hA (L.pressure_slices hΩ) he

/-! ### Chemical potential -/

private noncomputable def chemicalLeft (b : Field3) : Form := fun j => j.elim b (fun _ => 0)

private noncomputable def chemicalRight (M : Model 3) (χ : ℝ) (a d : Field3) (P : Idx → Field3) :
    Form := fun j => j.elim (fun t x => M.A * deriv M.Ψ (a t x) - χ * d t x)
      (fun i t x => M.B * P (Pi.single i 1) t x)

private theorem chemical_form (M : Model 3) (χ : ℝ) (a d : Field3) (P : Idx → Field3)
    (t : ℝ) (ζ : X → ℝ) (D : Idx → X → ℝ) :
    formValue Ω (chemicalRight M χ a d P) t ζ D =
      ∫ x in Ω, (M.A * deriv M.Ψ (a t x) * ζ x +
        M.B * (∑ i, P (Pi.single i 1) t x * D (Pi.single i 1) x) - χ * d t x * ζ x) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fintype.sum_option, chemicalRight, slot, Option.elim_none, Option.elim_some,
    Finset.mul_sum, mul_assoc, sub_mul]
  ring

private theorem chemical_slices (hΩ : IsBoundedC3Domain Ω) (hΨ : ContDiff ℝ 2 M.Ψ) :
    ∀ᵐ t ∂τ, ∀ j, MemLp (chemicalRight M χ L.φ L.nutrient L.Dφ j t) 2 σ := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  filter_upwards [L.phi3.2.2.1, L.nutr1.2.2.1] with t hf hn j
  cases j with
  | none =>
    have hf' : IsSobolevWitness 2 2 Ω (L.φ t) (fun m => L.Dφ m t) :=
      ⟨hf.1, fun m hm => hf.2 m (hm.trans (by decide))⟩
    have hp := bounded_composition hΩ hf' (hΨ.continuous_deriv (by norm_num))
    exact ((hp.mono_exponent le_top).const_mul M.A).sub (hn.1.const_mul χ)
  | some i => exact (hf.2 (Pi.single i 1) (by simp)).1.const_mul M.B

/-- For a bounded three-dimensional `C³` domain and a `C²` potential, the limiting chemical
potential satisfies the weak identity on all `H¹` tests simultaneously at almost every time. -/
public theorem chemical_eq (hΩ : IsBoundedC3Domain Ω) (hΨ : ContDiff ℝ 2 M.Ψ) :
    ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (P : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ P →
      (∫ x in Ω, L.μ t x * ζ x) = ∫ x in Ω, (M.A * deriv M.Ψ (L.φ t x) * ζ x +
        M.B * (∑ i, L.Dφ (Pi.single i 1) t x * P (Pi.single i 1) x) -
        χ * L.nutrient t x * ζ x) := by
  let A := chemicalLeft L.μ
  let B := chemicalRight M χ L.φ L.nutrient L.Dφ
  let As := fun n => chemicalLeft ((Uₙ) n)
  let Bs := fun n => chemicalRight M χ ((Fₙ) n) ((Nₙ) n) ((Sₙ) n).Dφ
  have ha (j) : FieldLimit τ σ (fun n => As n j) (A j) := by
    cases j with
    | none => exact L.chem
    | some i => exact fieldLimit_zero _ _
  have hb (j) : FieldLimit τ σ (fun n => Bs n j) (B j) := by
    cases j with
    | none =>
      have hV : Continuous (fun y => M.A * deriv M.Ψ y) :=
        continuous_const.mul (hΨ.continuous_deriv (by norm_num))
      have hp := potential_limit (a := Fₙ) (b := Uₙ) (d := Nₙ) (D := fun n => ((Sₙ) n).Dφ)
        hΩ (fun n => ((Sₙ) n).φ_l2_h3) (fun n => (main_bounds W (L.ns n)).1)
        (L.chem_bounded hΩ).1 (L.nutrient_bounded hΩ).1 W.finite hV M.B χ
        (fun n => ((Sₙ) n).eq_μ) L.phi.measurable (L.pointwise.mono fun _ h => h.1)
      exact hp.sub (L.nutr.scale χ)
    | some i => exact (L.dphi (Pi.single i 1) (by simp)).scale M.B
  have hA : ∀ᵐ t ∂τ, ∀ j, MemLp (A j t) 2 σ := by
    filter_upwards [L.chem1.2.2.1] with t ht j
    cases j with
    | none => exact ht.1
    | some i => exact MemLp.zero
  have hl (b : Field3) (t : ℝ) (ζ : X → ℝ) (P : Idx → X → ℝ) :
      formValue Ω (chemicalLeft b) t ζ P = ∫ x in Ω, b t x * ζ x := by
    simp [formValue, Fintype.sum_option, chemicalLeft, slot]
  have he (n) : ∀ᵐ t ∂τ, ∀ ζ P, IsSobolevWitness 1 2 Ω ζ P →
      formValue Ω (As n) t ζ P = formValue Ω (Bs n) t ζ P := by
    filter_upwards [((Sₙ) n).eq_μ] with t ht ζ P h
    unfold As Bs
    rw [hl, chemical_form]
    exact ht ζ P h
  filter_upwards [pass_elliptic hΩ ha hb hA (L.chemical_slices hΩ hΨ) he] with t ht ζ P h
  rw [← hl L.μ t ζ P, ← chemical_form]
  exact ht ζ P h

/-! ### Source and flux estimates for the evolution equations -/

private theorem source_mem (hΩ : IsBoundedC3Domain Ω) {Λ H : ℝ → ℝ → ℝ}
    (hΛ : Continuous (Function.uncurry Λ)) (hH : Continuous (Function.uncurry H))
    {K : ℝ} (hg : ∀ a b, |Λ a b| ≤ K * (1 + |a| + |b|)) (hk : ∀ a b, |H a b| ≤ K) :
    MemLp (Function.uncurry fun t x => Λ (L.φ t x) (L.nutrient t x) -
      H (L.φ t x) (L.nutrient t x) * L.μ t x) 2 Q := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let f := Function.uncurry L.φ
  let g := Function.uncurry L.nutrient
  have hm := L.phi.measurable.prodMk L.nutr.measurable
  have h₁ : MemLp (fun z => Λ (f z) (g z)) 2 Q := by
    have hv := (((memLp_const (μ := Q) (p := 2) (1 : ℝ)).add (L.phi_bounded hΩ).2.norm).add
      (L.nutrient_bounded hΩ).2.norm).const_mul K
    exact hv.mono' (hΛ.measurable.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun z => hg (f z) (g z))
  have h₂ : MemLp (fun z => H (f z) (g z)) ⊤ Q :=
    memLp_top_of_bound (hH.measurable.comp hm).aestronglyMeasurable K
      (Eventually.of_forall fun z => hk (f z) (g z))
  exact h₁.sub (h₂.mul (L.chem_bounded hΩ).2)

private theorem flux (hΩ : IsBoundedC3Domain Ω) {m : ℝ → ℝ} (hm : Continuous m)
    {K : ℝ} (hk : ∀ y, |m y| ≤ K) (i : Fin 3)
    {w u : ℕ → Field3} {a b : Field3} (h : FieldLimit τ σ w a) (hu : FieldLimit τ σ u b)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hw : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ A)
    (ha : MemLp (Function.uncurry a) 2 Q) (hub : ∀ n, eLpNorm (Function.uncurry (u n)) 2 Q ≤ C)
    (hb : MemLp (Function.uncurry b) 2 Q) :
    FieldLimit τ σ (fun n t x => -1 * (w n t x * m ((Fₙ) n t x)) + u n t x * (Vₙ) n i t x)
      (fun t x => -1 * (a t x * m (L.φ t x))) ∧
    MemLp (Function.uncurry fun t x => -1 * (a t x * m (L.φ t x))) 2 Q := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have hg := hm.measurable.comp L.phi.measurable
  have hlim := h.mul_coefficient (v := fun n t x => m ((Fₙ) n t x))
    (z := fun t x => m (L.φ t x)) hA hw ha
    (fun n => hm.comp_aestronglyMeasurable (L.phi.terms n).aestronglyMeasurable) hg
    (fun _ _ _ => hk _) (L.pointwise.mono fun _ h => (hm.tendsto _).comp h.1)
  have htop : MemLp (fun z => m (Function.uncurry L.φ z)) ⊤ Q :=
    memLp_top_of_bound hg.aestronglyMeasurable K (Eventually.of_forall fun _ => hk _)
  refine ⟨?_, (ha.mul (r := 2) htop).const_mul (-1)⟩
  have H := (hlim.scale (-1)).add (L.transport hΩ i hu hub hb)
  rw [add_zero] at H
  exact H

private noncomputable def phaseForm (M : Model 3) (f u g : Field3) (P : Idx → Field3)
    (v : Fin 3 → Field3) : Form := fun j => j.elim
  (fun t x => M.Γφ (f t x) (u t x) (g t x))
  (fun i t x => -1 * (P (Pi.single i 1) t x * M.m (f t x)) + f t x * v i t x)

private noncomputable def nutrientForm (M : Model 3) (χ : ℝ) (f u g : Field3)
    (P R : Idx → Field3) (v : Fin 3 → Field3) : Form := fun j => j.elim
  (fun t x => -1 * M.S (f t x) (u t x) (g t x))
  (fun i t x => -1 * ((M.D * R (Pi.single i 1) t x - χ * P (Pi.single i 1) t x) *
    M.n (f t x)) + g t x * v i t x)

private theorem phase_form (f u g : Field3) (P : Idx → Field3) (v : Fin 3 → Field3)
    (t : ℝ) (ζ : X → ℝ) (D : Idx → X → ℝ) :
    formValue Ω (phaseForm M f u g P v) t ζ D = ∫ x in Ω,
      (-(M.m (f t x) * ∑ i, P (Pi.single i 1) t x * D (Pi.single i 1) x) +
        M.Γφ (f t x) (u t x) (g t x) * ζ x + f t x * ∑ i, v i t x * D (Pi.single i 1) x) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [phaseForm, Fintype.sum_option, slot, Option.elim_none, Option.elim_some,
    Fin.sum_univ_three]
  ring

private theorem nutrient_form (f u g : Field3) (P R : Idx → Field3) (v : Fin 3 → Field3)
    (t : ℝ) (ζ : X → ℝ) (D : Idx → X → ℝ) :
    formValue Ω (nutrientForm M χ f u g P R v) t ζ D = ∫ x in Ω,
      (-(M.n (f t x) * ∑ i, (M.D * R (Pi.single i 1) t x -
        χ * P (Pi.single i 1) t x) * D (Pi.single i 1) x) -
        M.S (f t x) (u t x) (g t x) * ζ x + g t x * ∑ i, v i t x * D (Pi.single i 1) x) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [nutrientForm, Fintype.sum_option, slot, Option.elim_none, Option.elim_some,
    Fin.sum_univ_three]
  ring

private theorem phase_coeff (hΩ : IsBoundedC3Domain Ω) (hχ : CoefficientAssumptions M χ)
    (j : J) :
    FieldLimit τ σ (fun n => phaseForm M ((Fₙ) n) ((Uₙ) n) ((Nₙ) n) ((Sₙ) n).Dμ ((Vₙ) n) j)
      (phaseForm M L.φ L.μ L.nutrient L.Dμ 0 j) ∧
    MemLp (Function.uncurry (phaseForm M L.φ L.μ L.nutrient L.Dμ 0 j)) 2 Q := by
  obtain ⟨-, -, -, -, hm, -, ⟨m₀, m₁, _, _, hm₀, -, -, -, hm'⟩, hΛ, hH, -, -, -, -,
    K, _, _, -, -, -, hK, -⟩ := hχ
  cases j with
  | none =>
    have hg := fun a b => (hK a b).2.2.2.1
    have hk := fun a b => (hK a b).2.1
    exact ⟨L.source hΩ hΛ hH hg hk, L.source_mem hΩ hΛ hH hg hk⟩
  | some i =>
    have hbound (y) : |M.m y| ≤ m₁ := by
      rw [abs_of_nonneg (hm₀.le.trans (hm' y).1)]
      exact (hm' y).2.1
    let m := (Pi.single i 1 : Idx)
    have hb (n) : eLpNorm (Function.uncurry (((Sₙ) n).Dμ m)) 2 Q ≤ C :=
      ((cylinder_bound hΩ ((Sₙ) n).μ_l2_h1).2 m (by simp [m])).trans (main_bounds W _).2.1
    have ha : MemLp (Function.uncurry (L.Dμ m)) 2 Q :=
      ((cylinder_bound hΩ L.chem1).2 m (by simp [m])).trans_lt L.chem1.2.2.2
    have h := L.flux hΩ hm hbound i (L.dchem m (by simp [m])) L.phi W.finite hb ha
      (L.phi_bounded hΩ).1 (L.phi_bounded hΩ).2
    simpa only [phaseForm, Option.elim_some, Pi.zero_apply, mul_zero, add_zero, m] using h

private theorem nutrient_coeff (hΩ : IsBoundedC3Domain Ω) (hχ : CoefficientAssumptions M χ)
    (j : J) :
    FieldLimit τ σ (fun n => nutrientForm M χ ((Fₙ) n) ((Uₙ) n) ((Nₙ) n)
      ((Sₙ) n).Dφ ((Sₙ) n).Dσ ((Vₙ) n) j)
      (nutrientForm M χ L.φ L.μ L.nutrient L.Dφ L.Dσ 0 j) ∧
    MemLp (Function.uncurry (nutrientForm M χ L.φ L.μ L.nutrient L.Dφ L.Dσ 0 j)) 2 Q := by
  obtain ⟨-, -, -, -, -, hn, ⟨_, _, n₀, n₁, -, -, hn₀, -, hn'⟩, -, -, hΛ, hH, -, -,
    K, _, _, -, -, -, hK, -⟩ := hχ
  cases j with
  | none =>
    have hg := fun a b => (hK a b).2.2.2.2
    have hk := fun a b => (hK a b).2.2.1
    exact ⟨(L.source hΩ hΛ hH hg hk).scale (-1), (L.source_mem hΩ hΛ hH hg hk).const_mul (-1)⟩
  | some i =>
    let m := (Pi.single i 1 : Idx)
    have hbound (y) : |M.n y| ≤ n₁ := by
      rw [abs_of_nonneg (hn₀.le.trans (hn' y).2.2.1)]
      exact (hn' y).2.2.2
    have hweak := ((L.dnutr m (by simp [m])).scale M.D).sub ((L.dphi m (by simp [m])).scale χ)
    have ha := ((cylinder_bound hΩ L.nutr1).2 m (by simp [m])).trans_lt L.nutr1.2.2.2
    have hb := ((cylinder_bound hΩ L.phi3).2 m (by simp [m])).trans_lt L.phi3.2.2.2
    have ha' : MemLp (Function.uncurry (L.Dσ m)) 2 Q := ha
    have hb' : MemLp (Function.uncurry (L.Dφ m)) 2 Q := hb
    have hA : ‖M.D‖ₑ * C + ‖χ‖ₑ * C ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) W.finite, ENNReal.mul_ne_top (by simp) W.finite⟩
    have he (n) : eLpNorm (M.D • Function.uncurry (((Sₙ) n).Dσ m) -
        χ • Function.uncurry (((Sₙ) n).Dφ m)) 2 Q ≤ ‖M.D‖ₑ * C + ‖χ‖ₑ * C := by
      refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul]
      exact add_le_add (mul_le_mul_right (((cylinder_bound hΩ ((Sₙ) n).σ_l2_h1).2 m
        (by simp [m])).trans (main_bounds W _).2.2) _)
        (mul_le_mul_right (((cylinder_bound hΩ ((Sₙ) n).φ_l2_h3).2 m
          (by simp [m])).trans (main_bounds W _).1) _)
    have h := L.flux hΩ hn hbound i hweak L.nutr hA he
      ((ha'.const_mul M.D).sub (hb'.const_mul χ))
      (L.nutrient_bounded hΩ).1 (L.nutrient_bounded hΩ).2
    simpa only [nutrientForm, Option.elim_some, Pi.zero_apply, mul_zero, add_zero,
      Pi.sub_apply, m] using h

/-! ### The limiting weak solution -/

private theorem phase_time (hΩ : IsBoundedC3Domain Ω) (hχ : CoefficientAssumptions M χ) :
    IsWeakTimeDerivDual 2 2 Ω T L.φ M.φ₀
      (dualAction Ω (phaseForm M L.φ L.μ L.nutrient L.Dμ 0)) := by
  have h := L.phase_coeff hΩ hχ
  refine pass_evolution hΩ L.phi W.finite (L.phi_bounded hΩ).1 (L.phi_bounded hΩ).2
    (fun n => ((Sₙ) n).φ_time) (fun j => (h j).1) (fun j => (h j).2)
    (fieldLimit_zero τ (surfaceMeasure Ω)) ?_
  intro ζ hζ hc n
  filter_upwards [((Sₙ) n).eq_φ] with t ht
  rw [phase_form, ht ζ _ (smooth_witness Ω 2 hζ hc)]
  simp

private theorem nutrient_identity (ζ : X → ℝ) (P : Idx → X → ℝ)
    (h : IsSobolevWitness 1 5 Ω ζ P) (hg : IsTraceOn 5 Ω ζ P ζ) (n : ℕ) :
    ∀ᵐ t ∂τ, ((Sₙ) n).σt t ζ = formValue Ω
      (nutrientForm M χ ((Fₙ) n) ((Uₙ) n) ((Nₙ) n) ((Sₙ) n).Dφ ((Sₙ) n).Dσ ((Vₙ) n)) t ζ P +
        ∫ x, W.b (L.ns n) * (M.σInfty t x - ((Sₙ) n).trσ t x) * ζ x ∂surfaceMeasure Ω := by
  filter_upwards [((Sₙ) n).eq_σ] with t ht
  rw [nutrient_form]
  exact ht ζ P ζ h hg

private theorem nutrient_time (hΩ : IsBoundedC3Domain Ω) (hM : DataAssumptions M Ω T)
    (hχ : CoefficientAssumptions M χ) :
    IsWeakTimeDerivDual 2 2 Ω T L.nutrient M.σ₀
      (dualAction Ω (nutrientForm M χ L.φ L.μ L.nutrient L.Dφ L.Dσ 0)) := by
  have := finite_surfaceMeasure hΩ
  have h := L.nutrient_coeff hΩ hχ
  refine pass_evolution hΩ L.nutr W.finite (L.nutrient_bounded hΩ).1 (L.nutrient_bounded hΩ).2
    (fun n => ((Sₙ) n).σ_time) (fun j => (h j).1) (fun j => (h j).2)
    ((W.exchange_limit hΩ hM).comp L.mono) ?_
  intro ζ hζ hc n
  have htr : IsTraceOn 5 Ω ζ (fun m => mixedDeriv m ζ) ζ := by
    refine ⟨hζ.continuous.memLp_of_hasCompactSupport hc, fun _ => ζ, fun _ => ⟨hζ, hc⟩,
      ?_, fun i => ?_, ?_⟩
    all_goals simp [mixedDeriv_single]
  exact L.nutrient_identity ζ _ (smooth_witness Ω 5 hζ hc) htr n

/-- For the prescribed data and coefficients with zero mass source on a bounded
three-dimensional `C³` domain, the four fields of the candidate form a regular weak solution
at zero permeability, exchange and velocity, with the candidate's spatial witnesses. Both
time derivatives use exponent two and the nutrient test space is `H¹`. The two pressure
exponents are `8/5` and `8/7`. -/
public theorem solution (hΩ : IsBoundedC3Domain Ω) (hM : DataAssumptions M Ω T)
    (hΓ : ∀ t x, M.Γv t x = 0) (hχ : CoefficientAssumptions M χ) :
    ∃ S : RegularWeakSolution M 0 χ 0 Ω T 2 2 2 (8 / 5) (8 / 7)
      L.φ L.μ L.nutrient L.p (fun _ _ _ => 0),
      S.Dφ = L.Dφ ∧ S.Dμ = L.Dμ ∧ S.Dσ = L.Dσ ∧ S.Dp = L.Dp := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  obtain ⟨g, hg, htr⟩ := measurable_trace hΩ L.nutr.measurable
  have hΨ : ContDiff ℝ 2 M.Ψ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hχ
    exact h
  refine ⟨{
    Dφ := L.Dφ
    Dμ := L.Dμ
    Dσ := L.Dσ
    Dp := L.Dp
    trσ := g
    φt := dualAction Ω (phaseForm M L.φ L.μ L.nutrient L.Dμ 0)
    σt := dualAction Ω (nutrientForm M χ L.φ L.μ L.nutrient L.Dφ L.Dσ 0)
    φ_linfty_h1 := L.phi1
    φ_l2_h3 := L.phi3
    φ_time := L.phase_time hΩ hχ
    σ_linfty_l2 := L.nutr0
    σ_l2_h1 := L.nutr1
    σ_time := L.nutrient_time hΩ hM hχ
    trσ_measurable := hg
    σ_trace := L.nutr1.2.2.1.mono fun t ht => htr t _ ht
    μ_l2_h1 := L.chem1
    p_h1 := L.pressure1
    p_mean := L.pressure.mean_zero fun n => ((Sₙ) n).p_mean
    v_l2 := fun _ => ⟨aestronglyMeasurable_zero, by simp⟩
    eq_φ := Eventually.of_forall fun t ζ D h =>
      (dualAction_eq hΩ.2.2.1 _ t h).trans (phase_form _ _ _ _ _ t ζ D)
    eq_μ := L.chemical_eq hΩ hΨ
    eq_σ := ?_
    eq_p := L.pressure_eq hΩ hΓ
    eq_v := by simp
    Dv := 0
    p_h2 := L.pressure2
    v_h1 := ?_
  }, rfl, rfl, rfl, rfl⟩
  · refine Eventually.of_forall fun t ζ D z h _ => ?_
    rw [dualAction_eq hΩ.2.2.1 _ t h, nutrient_form]
    simp
  · intro i
    refine ⟨aestronglyMeasurable_zero, fun _ _ => aestronglyMeasurable_zero,
      Eventually.of_forall fun _ => ⟨MemLp.zero, fun m _ => ⟨MemLp.zero, isWeakDerivOn_zero Ω m⟩⟩,
      ?_⟩
    simp [witnessSobolevNorm]

end Candidate

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
