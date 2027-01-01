/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.Order
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Global convergence to zero in the partitioned hypergraph SIS model

In the mean-field system, each category of hyperedges has its own concave response.
The threshold uses the largest eigenvalue of the sum of the incidence Gram matrices,
weighted by the right derivatives of the responses at zero.
-/

open Filter Set Matrix MathlibExt.Analysis.ODE
open scoped Topology

namespace Domains.Biology.Epidemiology.PartitionedHypergraphSIS

variable {V K : Type*} [Fintype V] [Fintype K] {E : K → Type*} [∀ k, Fintype (E k)]
  (I : ∀ k, Matrix V (E k) ℝ) (f : K → ℝ → ℝ) {β δ : ℝ}

private noncomputable def pressure (x : V → ℝ) (i : V) : ℝ :=
  ∑ k, ∑ e, I k i e * f k (max (((I k)ᵀ *ᵥ x) e) 0)

private noncomputable def field (β δ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  β * pressure I f x i * (1 - x i) - δ * x i

private noncomputable def kernel : Matrix V V ℝ :=
  ∑ k, derivWithin (f k) (Ici 0) 0 • (I k * (I k)ᵀ)

private lemma locallyLipschitz_sum {ι : Type*} (s : Finset ι) (g : ι → (V → ℝ) → V → ℝ)
    (hg : ∀ j, LocallyLipschitz (g j)) : LocallyLipschitz (fun x => ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using LocallyLipschitz.const (α := V → ℝ) (0 : V → ℝ)
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hg j).add ih

private lemma response_lipschitz {g : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) g)
    (hd : ContDiffWithinAt ℝ 1 g (Ici 0) 0) : LocallyLipschitz (fun z => g (max z 0)) := by
  have h : LocallyLipschitzOn (Ici 0) g := by
    intro y hy
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
    · exact hd.exists_lipschitzOnWith (convex_Ici _)
    · have hi := hc.locallyLipschitzOn_interior
      rw [interior_Ici] at hi
      rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds h)]
      simpa only [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds h)] using hi (mem_Ioi.mpr h)
  exact h.restrict.comp ((LipschitzWith.id.max_const 0).subtype_mk
    (fun z => le_max_right z 0)).locallyLipschitz

omit [Fintype K] [∀ k, Fintype (E k)] in
private lemma edge_lipschitz (k : K) (e : E k) (hc : ConcaveOn ℝ (Ici 0) (f k))
    (hd : ContDiffWithinAt ℝ 1 (f k) (Ici 0) 0) :
    LocallyLipschitz (fun x i => I k i e * f k (max (((I k)ᵀ *ᵥ x) e) 0)) := by
  have hlin : ContDiff ℝ 1 (fun x : V → ℝ => ((I k)ᵀ *ᵥ x) e) := by
    simp only [mulVec, dotProduct]
    fun_prop
  have hout : ContDiff ℝ 1 (fun y : ℝ => fun i => I k i e * y) :=
    contDiff_pi.mpr fun i => by fun_prop
  exact hout.locallyLipschitz.comp ((response_lipschitz hc hd).comp hlin.locallyLipschitz)

private lemma pressure_lipschitz (hc : ∀ k, ConcaveOn ℝ (Ici 0) (f k))
    (hd : ∀ k, ContDiffWithinAt ℝ 1 (f k) (Ici 0) 0) : LocallyLipschitz (pressure I f) := by
  let g (k : K) (e : E k) (x : V → ℝ) (i : V) :=
    I k i e * f k (max (((I k)ᵀ *ᵥ x) e) 0)
  have heq : pressure I f = fun x => ∑ k, ∑ e, g k e x := by
    funext x i
    simp only [pressure, Finset.sum_apply, g]
  rw [heq]
  exact locallyLipschitz_sum Finset.univ (fun k x => ∑ e, g k e x) fun k =>
    locallyLipschitz_sum Finset.univ (g k) fun e => edge_lipschitz I f k e (hc k) (hd k)

private lemma field_lipschitz (β δ : ℝ) (hc : ∀ k, ConcaveOn ℝ (Ici 0) (f k))
    (hd : ∀ k, ContDiffWithinAt ℝ 1 (f k) (Ici 0) 0) :
    LocallyLipschitz (field I f β δ) := by
  have houter : ContDiff ℝ 1 (fun z : (V → ℝ) × (V → ℝ) =>
      fun i => β * z.2 i * (1 - z.1 i) - δ * z.1 i) :=
    contDiff_pi.mpr fun i => by fun_prop
  have hid : LocallyLipschitz (fun x : V → ℝ => x) := LocallyLipschitz.id
  have h := houter.locallyLipschitz.comp (hid.prodMk (pressure_lipschitz I f hc hd))
  exact h

private lemma pressure_nonneg (hI : ∀ k i e, 0 ≤ I k i e) (hf : ∀ k, MapsTo (f k) (Ici 0) (Ici 0))
    (x : V → ℝ) (i : V) : 0 ≤ pressure I f x i := by
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun e _ =>
    mul_nonneg (hI k i e) (hf k (le_max_right _ _))

private lemma pressure_le (hI : ∀ k i e, 0 ≤ I k i e) (h0 : ∀ k, f k 0 = 0)
    (hc : ∀ k, ConcaveOn ℝ (Ici 0) (f k)) (hd : ∀ k, ContDiffWithinAt ℝ 1 (f k) (Ici 0) 0)
    {x : V → ℝ} (hx : 0 ≤ x) (i : V) : pressure I f x i ≤ (kernel I f *ᵥ x) i := by
  simp only [kernel, pressure, sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply,
    smul_eq_mul, ← mulVec_mulVec]
  refine Finset.sum_le_sum fun k _ => ?_
  let y := (I k)ᵀ *ᵥ x
  change (∑ e, I k i e * f k (max (y e) 0)) ≤
    derivWithin (f k) (Ici 0) 0 * ∑ e, I k i e * y e
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hy : 0 ≤ y e := Finset.sum_nonneg fun j _ => mul_nonneg (hI k j e) (hx j)
  rw [max_eq_left hy, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hI k i e)
  rcases hy.eq_or_lt with he | he
  · rw [← he, h0, mul_zero]
  have hs := (hc k).slope_le_derivWithin (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) he
    ((hd k).differentiableWithinAt one_ne_zero)
  rw [slope_def_field, h0, sub_zero, sub_zero] at hs
  exact (div_le_iff₀ he).mp hs

open scoped MatrixOrder in
private lemma quadratic_bound [DecidableEq V] (x : V → ℝ) :
    x ⬝ᵥ (kernel I f *ᵥ x) ≤ sSup (spectrum ℝ (kernel I f)) * (x ⬝ᵥ x) := by
  have hM : (kernel I f).IsHermitian := by
    simp [kernel, IsHermitian, transpose_sum, transpose_mul]
  have hle : kernel I f ≤ algebraMap ℝ (Matrix V V ℝ) (sSup (spectrum ℝ (kernel I f))) :=
    le_algebraMap_of_spectrum_le (fun _ ht => le_csSup finite_real_spectrum.bddAbove ht)
      hM.isSelfAdjoint
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

private lemma energy_bound [DecidableEq V] (hβ : 0 < β) (δ : ℝ)
    (hI : ∀ k i e, 0 ≤ I k i e) (hf : ∀ k, MapsTo (f k) (Ici 0) (Ici 0))
    (h0 : ∀ k, f k 0 = 0) (hc : ∀ k, ConcaveOn ℝ (Ici 0) (f k))
    (hd : ∀ k, ContDiffWithinAt ℝ 1 (f k) (Ici 0) 0) {x : V → ℝ} (hx : 0 ≤ x) :
    x ⬝ᵥ field I f β δ x ≤ -(δ - β * sSup (spectrum ℝ (kernel I f))) * (x ⬝ᵥ x) := by
  calc
    _ ≤ x ⬝ᵥ (β • (kernel I f *ᵥ x) - δ • x) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i)
      refine sub_le_sub ?_ le_rfl
      exact (mul_le_of_le_one_right (mul_nonneg hβ.le (pressure_nonneg I f hI hf x i))
        (sub_le_self 1 (hx i))).trans
        (mul_le_mul_of_nonneg_left (pressure_le I f hI h0 hc hd hx i) hβ.le)
    _ = β * (x ⬝ᵥ (kernel I f *ᵥ x)) - δ * (x ⬝ᵥ x) := by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    _ ≤ β * (sSup (spectrum ℝ (kernel I f)) * (x ⬝ᵥ x)) - δ * (x ⬝ᵥ x) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (quadratic_bound I f x) hβ.le) le_rfl
    _ = _ := by ring

private lemma tends_to_zero {F : (V → ℝ) → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hb : ∀ x, 0 ≤ x → x ⬝ᵥ F x ≤ -a * (x ⬝ᵥ x)) {p : ℝ → V → ℝ}
    (hp : IsIntegralCurveOn p (fun _ => F) (Ici 0)) (hmem : ∀ t ≥ 0, 0 ≤ p t) :
    Tendsto p atTop (𝓝 0) := by
  let u (t : ℝ) := p t ⬝ᵥ p t
  have hu (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt u (2 * (p t ⬝ᵥ F (p t))) (Ici 0) t := by
    rw [dotProduct, Finset.mul_sum]
    refine HasDerivWithinAt.fun_sum (A := fun i s => p s i * p s i) fun i _ => ?_
    have hi := hasDerivWithinAt_pi.mp (hp t ht) i
    simpa only [two_mul, mul_comm (F (p t) i)] using! hi.mul hi
  have hbound (t : ℝ) (ht : 0 ≤ t) : 2 * (p t ⬝ᵥ F (p t)) ≤ -(2 * a) * u t := by
    rw [← mul_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ (hmem t ht)) zero_le_two
  have hlim : Tendsto (fun t => Real.exp (-(2 * a) * t) * u 0) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < 2 * a by positivity))
    simpa only [Function.comp_def, id_eq, neg_mul, zero_mul] using he.mul_const (u 0)
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hs : Tendsto (fun t => p t i * p t i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => mul_self_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Finset.single_le_sum (f := fun j => p t j * p t j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans
      (le_exp_mul_of_hasDerivWithinAt_Ici hu hbound ht)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Real.sqrt_mul_self_eq_abs, Real.sqrt_zero, Function.comp_def] using hs.sqrt

/-- **Global stability for partitioned hypergraph SIS.** On a finite vertex set, the finite
edge sets `E k` are indexed by finitely many categories; edge labels are pairs `(k,e)` and
`I k` is the binary incidence matrix of category `k`. Each response is nonnegative and
concave on $[0,\infty)$, vanishes at zero and is $C^1$ near zero from the right. With
positive rates $β,δ$, suppose the largest eigenvalue of $\sum_k f'_k(0) I_k I_k^\top$
times $β/δ$ is less than one (use $\sup\varnothing=0$ for no vertices).
For each initial point in the unit cube a forward solution of
$\dot p_i=β(1-p_i)\sum_{k,e} I_{kie} f_k((I_k^\top p)_e)-δp_i$ exists, and every such
solution tends to zero. The response at negative inputs is extended by its value at zero;
this extension does not change the equations on the nonnegative orthant.

Source: D. J. Higham, H.-L. de Kergorlay, *Epidemics on hypergraphs: spectral thresholds for
extinction*, Proceedings of the Royal Society A 477 (2021) 20210232, Eqs. (3.1), (3.2), (4.1),
Theorem 6.6, doi:10.1098/rspa.2021.0232, PMCID PMC8355667. -/
public theorem globalStability [DecidableEq V] (hI : ∀ k i e, I k i e = 0 ∨ I k i e = 1)
    (hf : ∀ k, MapsTo (f k) (Ici 0) (Ici 0)) (h0 : ∀ k, f k 0 = 0)
    (hc : ∀ k, ConcaveOn ℝ (Ici 0) (f k)) (hd : ∀ k, ContDiffWithinAt ℝ 1 (f k) (Ici 0) 0)
    (hβ : 0 < β) (hδ : 0 < δ)
    (hthreshold : sSup (spectrum ℝ (∑ k, derivWithin (f k) (Ici 0) 0 • (I k * (I k)ᵀ))) * β / δ < 1)
    {x₀ : V → ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    let solution := fun p : ℝ → V → ℝ => p 0 = x₀ ∧ IsIntegralCurveOn p
      (fun _ x i => β * (∑ k, ∑ e, I k i e * f k (max (((I k)ᵀ *ᵥ x) e) 0)) * (1 - x i) - δ * x i)
      (Ici 0)
    (∃ p, solution p) ∧ ∀ p, solution p → Tendsto p atTop (𝓝 0) := by
  have hI' (k i e) : 0 ≤ I k i e := by
    rcases hI k i e with h | h <;> simp [h]
  have hbox : (0 : V → ℝ) ≤ 1 := fun _ => zero_le_one
  have hlip := field_lipschitz I f β δ hc hd
  have hin (x : V → ℝ) (_ : x ∈ Icc 0 1) (i : V) :
      (x i = 0 → 0 ≤ field I f β δ x i) ∧ (x i = 1 → field I f β δ x i ≤ 0) := by
    constructor
    · intro hi
      simpa [field, hi] using mul_nonneg hβ.le (pressure_nonneg I f hI' hf x i)
    · intro hi
      simp [field, hi, hδ.le]
  constructor
  · obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc : IsCompact (Icc (0 : V → ℝ) 1)) hlip.locallyLipschitzOn
    obtain ⟨p, hp₀, -, hp⟩ := exists_forward_solution_in_Icc hbox hC hin 0 hx₀
    exact ⟨p, hp₀, fun t ht => (hp t ht).hasDerivWithinAt⟩
  · rintro p ⟨hp₀, hp⟩
    have hgap : 0 < δ - β * sSup (spectrum ℝ (kernel I f)) := by
      apply sub_pos.mpr
      rw [mul_comm]
      simpa only [kernel, one_mul] using (div_lt_iff₀ hδ).mp hthreshold
    refine tends_to_zero (F := field I f β δ) hgap
      (fun _ hx => energy_bound I f hβ δ hI' hf h0 hc hd hx) hp fun t ht => ?_
    have hp' : IsIntegralCurveOn p (fun _ => field I f β δ) (Icc 0 t) :=
      fun s hs => (hp s hs.1).mono Icc_subset_Ici_self
    exact (mapsTo_Icc_of_inward hbox hlip hin hp' (hp₀.symm ▸ hx₀) ⟨ht, le_rfl⟩).1

end Domains.Biology.Epidemiology.PartitionedHypergraphSIS
