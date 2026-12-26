/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Optimal two-phase conductors for the first eigenvalue (Oberwolfach Reports 57/2012)

Oberwolfach mini-workshop Geometries, Shapes and Topologies in PDE-based Applications (2012), A.
Laurain (with C. Conca and R. Mahadevan): for a bounded domain `Ω ⊆ ℝ^d`, `0 < m < |Ω|` and `0 < α <
β`, does minimizing the first Dirichlet eigenvalue of `-div((α χ_A + β χ_B) ∇u)` over measurable
partitions `Ω = A ∪ B` with `|B| = m` always have a solution?
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Graph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory
open scoped ContDiff

@[expose] public section Definitions

namespace MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted

/-!
Source: A. Laurain (with C. Conca and R. Mahadevan), in Mini-Workshop: Geometries, Shapes and
Topologies in PDE-based Applications, Oberwolfach Reports 9 (2012), no. 4 (Report 57/2012), pp.
3407-3408, DOI 10.4171/OWR/2012/57. UnsolvedMath record UM-30002244 (`OWR-12180-001`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`λ` is the infimum of the Rayleigh quotient `∫ σ |∇u|² / ∫ u²` over nonzero smooth functions with
compact support in `Ω`; they are dense in `H¹₀(Ω)` and the quotient is continuous there for bounded
`σ`, so this is the source's minimum over `H¹₀(Ω)`. The problem is stated in the form in which
Casado-Díaz resolved it: the `α`-phase `A ⊆ Ω` (his `ω`) ranges over the measurable sets with `|A| ≤
κ`, `0 < κ < |Ω|`, while the source fixes the measure `|B| = m` of the `β`-phase `B = Ω \ A`. `Ω`
ranges over bounded domains (connected open sets) as in the source, `d ≥ 1`.
-/

/-- The infimum, taken in `ℝ`, of the Rayleigh quotient `∫ σ |∇u|² / ∫ u²` over nonzero smooth
functions with compact support in `Ω` (Bochner integrals, `0` when not integrable); the infimum of
the empty family is `0`, for instance for `Ω = ∅`. For a nonempty bounded open domain `Ω` and a
bounded measurable `σ` bounded below by a positive constant, as in the two-phase problem, the test
functions are dense in `H¹₀(Ω)` and the quotient is continuous there, so this is the first Dirichlet
eigenvalue of `-div(σ ∇u)` on `Ω`; in general it need not be an eigenvalue. -/
noncomputable def firstEigenvalue {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (Fin d) → ℝ =>
      (∫ x, σ x * ‖fderiv ℝ u x‖ ^ 2) / ∫ x, u x ^ 2) ''
    {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧ u ≠ 0})

open Classical in
/-- The two-phase conductivity `σ = α χ_A + β (1 - χ_A)`: `α` on `A`, `β` elsewhere (only its
values on `Ω` matter). -/
noncomputable def twoPhase {d : ℕ} (α β : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => if x ∈ A then α else β

/-- The two-phase eigenvalue problem in the form Casado-Díaz resolved: for every bounded domain
(connected open set) `Ω ⊆ ℝ^d` (`d ≥ 1`), every `0 < κ < |Ω|` and every `0 < α < β`, the first
Dirichlet eigenvalue of `-div((α χ_A + β (1 - χ_A)) ∇u)` attains its minimum over the measurable
`A ⊆ Ω` with `|A| ≤ κ` (Casado-Díaz's `ω`). -/
def twoPhaseOptimalDesignExists : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ κ α β : ℝ, 0 < κ → κ < (volume Ω).toReal → 0 < α → α < β →
      ∃ A ⊆ Ω, MeasurableSet A ∧ (volume A).toReal ≤ κ ∧
        ∀ A' ⊆ Ω, MeasurableSet A' → (volume A').toReal ≤ κ →
          firstEigenvalue Ω (twoPhase α β A) ≤ firstEigenvalue Ω (twoPhase α β A')

end MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
end Definitions

/-!
## Attainment for fixed conductivity

After extracting a subsequence converging in the value coordinate, compare the sum of any
two members with the infimum. The parallelogram identity for the energy then gives a Cauchy
sequence of gradients, without a second extraction.
-/

open Set Filter Topology Function InnerProductSpace
open MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)

variable {Ω A : Set E} {a b : ℝ} {u : H} {g : V}

private def quotients (Ω : Set E) (a : ℝ) (A : Set E) : Set ℝ :=
  (fun v : E → ℝ => (∫ x, twoPhase a 1 A x * ‖fderiv ℝ v x‖ ^ 2) / ∫ x, v x ^ 2) ''
    {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧ v ≠ 0}

private lemma test_energy {v : E → ℝ} (hA : MeasurableSet A) (eg : g =ᵐ[volume] gradient v) :
    (∫ x, twoPhase a 1 A x * ‖fderiv ℝ v x‖ ^ 2) = ⟪flux a hA g, g⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [flux_ae a hA g, eg] with x hx hx'
  rw [hx, hx', real_inner_smul_left, real_inner_self_eq_norm_sq, ← toDual_gradient,
    LinearIsometryEquiv.norm_map]
  rfl

private lemma quotient_mem (hA : MeasurableSet A) (h : (u, g) ∈ testPairs Ω) (hu : u ≠ 0) :
    ⟪flux a hA g, g⟫ / ‖u‖ ^ 2 ∈ quotients Ω a A := by
  obtain ⟨v, hv, eu, eg⟩ := h
  have hn : v ≠ 0 := by
    intro hz
    have e : u =ᵐ[volume] v := eu
    rw [hz] at e
    exact hu (Lp.ext (e.trans (Lp.coeFn_zero _ _ _).symm))
  refine ⟨v, ⟨hv.1, hv.2.1, hv.2.2, hn⟩, ?_⟩
  exact congrArg₂ (· / ·) (test_energy (g := g) (v := v) hA eg) (mass_eq (u := u) eu).symm

private lemma normalize (hA : MeasurableSet A) (hb : b ∈ quotients Ω a A) :
    ∃ (u : H) (g : V), (u, g) ∈ dirichlet Ω ∧ ‖u‖ = 1 ∧ ⟪flux a hA g, g⟫ = b := by
  obtain ⟨v, ⟨hd, hc, ht, hn⟩, rfl⟩ := hb
  have hv : IsTestFunctionOn Ω v := ⟨hd, hc, ht⟩
  obtain ⟨u, g, eu, eg⟩ := test_lift hv
  have h : (u, g) ∈ testPairs Ω := ⟨v, hv, eu, eg⟩
  have h0 : u ≠ 0 := by
    rintro rfl
    exact hn ((hd.continuous.ae_eq_iff_eq volume continuous_zero).mp
      (eu.symm.trans (Lp.coeFn_zero ℝ 2 volume)))
  have hp := norm_pos_iff.mpr h0
  have eq := test_energy (a := a) hA eg
  refine ⟨‖u‖⁻¹ • u, ‖u‖⁻¹ • g, (dirichlet Ω).smul_mem _
    ((testPairs Ω).le_topologicalClosure h), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹), inv_mul_cancel₀ hp.ne']
  · dsimp only
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, eq, ← mass_eq eu]
    ring

private lemma bounded (ha : 0 < a) (ha' : a ≤ 1) (hA : MeasurableSet A) :
    BddBelow (quotients Ω a A) := by
  refine ⟨0, fun b hb => ?_⟩
  obtain ⟨u, g, -, -, rfl⟩ := normalize hA hb
  exact (mul_nonneg ha.le (sq_nonneg _)).trans (flux_lower ha' hA g)

/-- Every Dirichlet pair on a planar set bounds the first eigenvalue times its squared value
norm by its energy for conductivity `0 < a ≤ 1` on a measurable set and `1` elsewhere. -/
public lemma rayleigh_le (ha : 0 < a) (ha' : a ≤ 1) (hA : MeasurableSet A)
    (h : (u, g) ∈ dirichlet Ω) :
    firstEigenvalue Ω (twoPhase a 1 A) * ‖u‖ ^ 2 ≤ ⟪flux a hA g, g⟫ := by
  obtain ⟨f, G, hw, hu, hg⟩ := test_approx h
  refine le_of_tendsto_of_tendsto' ((hu.norm.pow 2).const_mul _)
    ((((flux a hA).continuous.tendsto g).comp hg).inner hg) ?_
  intro n
  by_cases hn : f n = 0
  · rw [hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact (mul_nonneg ha.le (sq_nonneg _)).trans (flux_lower ha' hA (G n))
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hn) 2)).mp
    (csInf_le (bounded ha ha' hA) (quotient_mem hA (hw n) hn))

/-- For a bounded planar set and conductivity `0 < a ≤ 1` on a measurable phase and `1`
elsewhere, any sequence of normalized Dirichlet pairs with energies tending to a common
Rayleigh lower bound has a subsequence converging in both `L²` coordinates. -/
public lemma minimizing_limit (hΩ : Bornology.IsBounded Ω) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : MeasurableSet A) (hmin : ∀ (u : H) (g : V), (u, g) ∈ dirichlet Ω →
      b * ‖u‖ ^ 2 ≤ ⟪flux a hA g, g⟫) (f : ℕ → H) (G : ℕ → V)
    (h : ∀ n, (f n, G n) ∈ dirichlet Ω) (hf : ∀ n, ‖f n‖ = 1)
    (ht : Tendsto (fun n => ⟪flux a hA (G n), G n⟫) atTop (𝓝 b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (u : H) (g : V), (u, g) ∈ dirichlet Ω ∧ ‖u‖ = 1 ∧
      ⟪flux a hA g, g⟫ = b ∧ Tendsto (f ∘ φ) atTop (𝓝 u) ∧ Tendsto (G ∘ φ) atTop (𝓝 g) := by
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  have hb (n) : ‖G n‖ ≤ Real.sqrt (C / a) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ ha, mul_comm]
    exact (flux_lower ha' hA (G n)).trans (hC (mem_range_self n))
  obtain ⟨φ, hφ, u, hu⟩ := compact_values hΩ f G h hf hb
  have eu : ‖u‖ = 1 := tendsto_nhds_unique hu.norm (by simp [hf])
  let F := flux a hA
  let W := G ∘ φ
  let v := f ∘ φ
  let q (n : ℕ) := ⟪F (W n), W n⟫
  have tq : Tendsto q atTop (𝓝 b) := ht.comp hφ.tendsto_atTop
  have est (i j : ℕ) : dist (W i) (W j) ^ 2 ≤
      (2 * (q i + q j) - b * ‖v i + v j‖ ^ 2) / a := by
    rw [dist_eq_norm, le_div_iff₀ ha, mul_comm]
    have hsum : (v i + v j, W i + W j) ∈ dirichlet Ω :=
      (dirichlet Ω).add_mem (h (φ i)) (h (φ j))
    have hpar : ⟪F (W i + W j), W i + W j⟫ + ⟪F (W i - W j), W i - W j⟫ =
        2 * (q i + q j) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, q]
      ring
    rw [← hpar]
    exact (flux_lower ha' hA _).trans (by linarith only [hmin _ _ hsum])
  have hc : CauchySeq W := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have hu' : ‖u + u‖ ^ 2 = 4 := by rw [norm_add_sq_real, real_inner_self_eq_norm_sq, eu]; norm_num
    have hlim := (((((tq.comp tendsto_fst).add (tq.comp tendsto_snd)).const_mul 2).sub
      ((((hu.comp tendsto_fst).add (hu.comp tendsto_snd)).norm.pow 2).const_mul b)).div_const
        a).sqrt
    rw [hu', show 2 * (b + b) - b * 4 = 0 by ring, zero_div, Real.sqrt_zero] at hlim
    exact squeeze_zero (fun _ => dist_nonneg) (fun z => Real.le_sqrt_of_sq_le (est z.1 z.2)) hlim
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have he := tendsto_nhds_unique (((F.continuous.tendsto _).comp hg).inner hg) tq
  have hcl : IsClosed (dirichlet Ω : Set (H × V)) := (testPairs Ω).isClosed_topologicalClosure
  exact ⟨φ, hφ, u, g, hcl.mem_of_tendsto (hu.prodMk_nhds hg)
    (Eventually.of_forall fun n => h (φ n)), eu, he, hu, hg⟩

/-- A normalized Dirichlet pair attaining the first eigenvalue for measurable phase `A` and
`0 < a ≤ 1` satisfies the weak equation against every Dirichlet pair on the same planar set. -/
public lemma weak_equation (ha : 0 < a) (ha' : a ≤ 1) (hA : MeasurableSet A)
    (h : (u, g) ∈ dirichlet Ω) (hu : ‖u‖ = 1)
    (he : ⟪flux a hA g, g⟫ = firstEigenvalue Ω (twoPhase a 1 A))
    {w : H} {k : V} (hw : (w, k) ∈ dirichlet Ω) :
    ⟪flux a hA g, k⟫ = firstEigenvalue Ω (twoPhase a 1 A) * ⟪u, w⟫ := by
  let μ := firstEigenvalue Ω (twoPhase a 1 A)
  let d := ⟪flux a hA g, k⟫ - μ * ⟪u, w⟫
  let c := ⟪flux a hA k, k⟫ - μ * ‖w‖ ^ 2
  let P (t : ℝ) := t * (2 * d) + t ^ 2 * c
  have hmin : IsLocalMin P 0 := by
    refine Eventually.of_forall fun t => ?_
    have hv : (u + t • w, g + t • k) ∈ dirichlet Ω :=
      (dirichlet Ω).add_mem h ((dirichlet Ω).smul_mem t hw)
    have e := rayleigh_le ha ha' hA hv
    rw [norm_add_sq_real, hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, he, flux_symm a hA k g, real_inner_comm (flux a hA g) k] at e
    change P 0 ≤ P t
    unfold P d c μ
    linarith only [e]
  have hd := hmin.hasDerivAt_eq_zero (((hasDerivAt_id' (0 : ℝ)).mul_const (2 * d)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const c))
  norm_num [d, μ] at hd
  linarith

/-- On a nonempty bounded open planar set the first Rayleigh infimum for conductivity
`0 < a ≤ 1` on a measurable phase and `1` elsewhere is attained by a normalized Dirichlet pair. -/
public theorem exists_minimizer (ho : IsOpen Ω) (hn : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    (ha : 0 < a) (ha' : a ≤ 1) (hA : MeasurableSet A) :
    ∃ (u : H) (g : V), (u, g) ∈ dirichlet Ω ∧ ‖u‖ = 1 ∧
      ⟪flux a hA g, g⟫ = firstEigenvalue Ω (twoPhase a 1 A) := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨v, ht, hc, hv, -, he⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  have hne : (quotients Ω a A).Nonempty := by
    refine ⟨_, v, ⟨hv, hc, ht, ?_⟩, rfl⟩
    intro h
    simp [h] at he
  obtain ⟨q, -, hq, hm⟩ := exists_seq_tendsto_sInf hne (bounded ha ha' hA)
  choose f G hfg hf hg using fun n => normalize hA (hm n)
  have heq : (fun n => ⟪flux a hA (G n), G n⟫) = q := funext hg
  rw [← heq] at hq
  obtain ⟨_, -, u, g, h, hu, e, -, -⟩ := minimizing_limit hb ha ha' hA
    (fun _ _ h => rayleigh_le ha ha' hA h) f G hfg hf hq
  exact ⟨u, g, h, hu, e⟩

end MathlibExt.Analysis.TwoPhaseSquare
