/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Existence of an ensemble-optimal dose

For the multi-clone model of `Domains.Biology.CancerGenomics.EnsembleOptimalControl`, positive
bounds `K_min` and `D_max`, a positive horizon `T`, a continuous family of admissible parameters
over a compact metrizable space `Θ`, a probability measure `μ` on `Θ` and a nonnegative `C²`
penalty `ℓ`, the averaged ensemble cost `𝒥(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` has a minimiser over
the admissible doses (`exists_isMinOn_ensembleCost`, Theorem 2.2 of Scagliotti, Scagliotti, Locati
and Sottotetti). The proof does not use the continuity of the family, the topology of `Θ` or more
of `ℓ` than its continuity and nonnegativity, and `exists_isMinOn_ensembleCost_of_isAdmissible`
states that general form.

The proof follows the direct method.

* Every admissible dose has a trajectory for every admissible parameter. Picard iteration gives
  a Carathéodory solution of the system with the state clamped to a box, and a first-exit
  argument with the invariance of the state set (`IsSolution.mapsTo_stateSet`) shows that the
  solution never reaches the clamp.
* The admissible doses are weakly sequentially compact in `L²(0, T)`: the Riesz representation
  sends them into a closed ball of the dual of the separable Hilbert space `L²(0, T)`, which is
  weak-∗ sequentially compact, and testing against indicators keeps a weak limit in
  `[0, D_max]`.
* Along a weakly convergent sequence of doses the trajectories converge at every time of
  `[0, T]`. Their distance obeys an integral inequality whose forcing term
  `∫₀ᵗ (Dₖ - D) F₁(X)` tends to zero uniformly in `t`, and Grönwall's inequality
  (`MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral`) closes it.
* Dominated convergence in `t` and in `θ` passes the cost to the limit along a weakly
  convergent subsequence of a minimising sequence. When the inner cost of some dose is not
  integrable in `θ`, the Bochner integral assigns that dose the cost `0`, the least possible
  value, so that dose is a minimiser.

## References

* A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
  managing drug resistance in cancer therapies", arXiv:2503.08927v3 (2026), Section 2:
  Lemma 2.1 and Theorem 2.2, <https://doi.org/10.48550/arXiv.2503.08927>. Published as
  Bull. Math. Biol. 88 (2026), 92, <https://doi.org/10.1007/s11538-026-01661-z>.
-/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.EnsembleOptimalControl

@[expose] public section

namespace Domains.Biology.CancerGenomics.EnsembleOptimalControl

variable {n : ℕ}

/-! ### The clamped field -/

/-- The coordinatewise clamp of a state to the box `[-R, R]ⁿ`. -/
private def box (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (-R) (min (x i) R)

private theorem abs_box_le {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) (i : Fin n) :
    |box R x i| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem box_eq_self {R : ℝ} {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ R) : box R x = x := by
  funext i
  obtain ⟨h1, h2⟩ := abs_le.mp (hx i)
  change max (-R) (min (x i) R) = x i
  rw [min_eq_left h2, max_eq_right h1]

private theorem norm_box_sub_le (R : ℝ) (x y : Fin n → ℝ) :
    ‖box R x - box R y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  calc |box R x i - box R y i|
      = |max (min (x i) R) (-R) - max (min (y i) R) (-R)| := by
        change |max (-R) (min (x i) R) - max (-R) (min (y i) R)| = _
        rw [max_comm (-R), max_comm (-R)]
    _ ≤ |min (x i) R - min (y i) R| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x i - y i| |R - R| := abs_min_sub_min_le_max _ _ _ _
    _ = ‖(x - y) i‖ := by
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), Pi.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ := norm_le_pi_norm _ i

private theorem continuous_box (R : ℝ) : Continuous (box (n := n) R) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply i).min continuous_const)

private theorem contDiff_field (Dmax : ℝ) (p : Params n) :
    ContDiff ℝ 1 (fun q : (Fin n → ℝ) × ℝ => field Dmax p q.1 q.2) := by
  unfold field drift controlField total
  fun_prop

private theorem continuous_controlField (Dmax : ℝ) (p : Params n) :
    Continuous (controlField Dmax p) := by
  unfold controlField total
  fun_prop

/-- On the box `[-R, R]ⁿ` and for dose values in `[0, D_max]`, the field is Lipschitz in the
state and bounded. -/
private theorem exists_lipschitz_bound (Dmax : ℝ) (p : Params n) (R : ℝ) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      (∀ x y : Fin n → ℝ, (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) → ∀ c ∈ Icc 0 Dmax,
        ‖field Dmax p x c - field Dmax p y c‖ ≤ L * ‖x - y‖) ∧
      ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ R) → ∀ c ∈ Icc 0 Dmax, ‖field Dmax p x c‖ ≤ M := by
  set S : Set ((Fin n → ℝ) × ℝ) := (Set.pi univ fun _ => Icc (-R) R) ×ˢ Icc 0 Dmax with hS
  have hmem : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ R) → ∀ c ∈ Icc 0 Dmax, (x, c) ∈ S :=
    fun x hx c hc => ⟨fun i _ => abs_le.mp (hx i), hc⟩
  have hconv : Convex ℝ S := (convex_pi fun _ _ => convex_Icc _ _).prod (convex_Icc _ _)
  have hcomp : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  obtain ⟨K, hK⟩ :=
    (contDiff_field Dmax p).contDiffOn.exists_lipschitzOnWith one_ne_zero hconv hcomp
  obtain ⟨M, hM⟩ :=
    hcomp.exists_bound_of_continuousOn (contDiff_field Dmax p).continuous.continuousOn
  refine ⟨K, max M 0, K.coe_nonneg, le_max_right _ _, fun x y hx hy c hc => ?_,
    fun x hx c hc => (hM (x, c) (hmem x hx c hc)).trans (le_max_left _ _)⟩
  have h := lipschitzOnWith_iff_dist_le_mul.1 hK (x, c) (hmem x hx c hc) (y, c)
    (hmem y hy c hc)
  have hd : dist (x, c) (y, c) = dist x y := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    exact max_eq_left dist_nonneg
  rw [hd, dist_eq_norm, dist_eq_norm] at h
  exact h

/-! ### Carathéodory solutions by Picard iteration -/

/-- Picard iterates `u₀ = x₀`, `uₘ₊₁(t) = x₀ + ∫₀ᵗ G(uₘ(s), d(s)) ds`. -/
private noncomputable def picard (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (d : ℝ → ℝ)
    (x₀ : Fin n → ℝ) : ℕ → ℝ → Fin n → ℝ
  | 0 => fun _ => x₀
  | m + 1 => fun t => x₀ + ∫ s in (0 : ℝ)..t, G (picard G d x₀ m s) (d s)

private theorem picard_zero (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (d : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (t : ℝ) : picard G d x₀ 0 t = x₀ := rfl

private theorem picard_succ (G : (Fin n → ℝ) → ℝ → Fin n → ℝ) (d : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (m : ℕ) (t : ℝ) :
    picard G d x₀ (m + 1) t = x₀ + ∫ s in (0 : ℝ)..t, G (picard G d x₀ m s) (d s) := rfl

/-- **Carathéodory existence for a bounded globally Lipschitz field.** If `G` is jointly
continuous, `L`-Lipschitz in the state and bounded by `M` for control values in `[0, D_max]`, and
the control `d` is measurable with values in `[0, D_max]`, then the integral equation
`u(t) = x₀ + ∫₀ᵗ G(u(s), d(s)) ds` has a solution on `[0, T]`. -/
private theorem exists_picard_solution {G : (Fin n → ℝ) → ℝ → Fin n → ℝ} {L M Dmax T : ℝ}
    (hL : 0 ≤ L) (hGc : Continuous fun q : (Fin n → ℝ) × ℝ => G q.1 q.2)
    (hGl : ∀ x y, ∀ c ∈ Icc 0 Dmax, ‖G x c - G y c‖ ≤ L * ‖x - y‖)
    (hGb : ∀ x, ∀ c ∈ Icc 0 Dmax, ‖G x c‖ ≤ M) {d : ℝ → ℝ} (hd : Measurable d)
    (hd' : ∀ s, d s ∈ Icc 0 Dmax) (x₀ : Fin n → ℝ) :
    ∃ u : ℝ → Fin n → ℝ, AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, u t = x₀ + ∫ s in (0 : ℝ)..t, G (u s) (d s) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hGb x₀ _ (hd' 0))
  have hmeas : ∀ v : ℝ → Fin n → ℝ, Continuous v →
      AEStronglyMeasurable (fun s => G (v s) (d s)) volume := fun v hv =>
    hGc.comp_aestronglyMeasurable (hv.aestronglyMeasurable.prodMk hd.aestronglyMeasurable)
  have hii : ∀ v : ℝ → Fin n → ℝ, Continuous v → ∀ a b : ℝ,
      IntervalIntegrable (fun s => G (v s) (d s)) volume a b := fun v hv a b =>
    (intervalIntegrable_const (c := M)).mono_fun' (hmeas v hv).restrict
      (Eventually.of_forall fun s => hGb _ _ (hd' s))
  have hcont : ∀ m, Continuous (picard G d x₀ m) := by
    intro m
    induction m with
    | zero => exact continuous_const
    | succ m ih =>
      change Continuous fun t => x₀ + ∫ s in (0 : ℝ)..t, G (picard G d x₀ m s) (d s)
      exact continuous_const.add (intervalIntegral.continuous_primitive (hii _ ih) 0)
  -- The factorial estimate for successive iterates.
  have hstep : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → ‖picard G d x₀ (m + 1) t - picard G d x₀ m t‖ ≤
      M * L ^ m * t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      rw [picard_succ, picard_zero, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M)
        (f := fun s => G (picard G d x₀ 0 s) (d s)) fun s _ => hGb _ _ (hd' s)).trans
        (le_of_eq ?_)
      rw [sub_zero, abs_of_nonneg ht]
      simp
    | succ m ih =>
      intro t ht
      have h : picard G d x₀ (m + 1 + 1) t - picard G d x₀ (m + 1) t =
          ∫ s in (0 : ℝ)..t, (G (picard G d x₀ (m + 1) s) (d s) - G (picard G d x₀ m s) (d s)) := by
        rw [intervalIntegral.integral_sub (hii _ (hcont _) 0 t) (hii _ (hcont _) 0 t),
          picard_succ, picard_succ, add_sub_add_left_eq_sub]
      rw [h]
      have hfac : ((m + 1 + 1).factorial : ℝ) =
          ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
      have hf0 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      calc ‖∫ s in (0 : ℝ)..t,
              (G (picard G d x₀ (m + 1) s) (d s) - G (picard G d x₀ m s) (d s))‖
          ≤ ∫ s in (0 : ℝ)..t, L * (M * L ^ m / ((m + 1).factorial : ℝ)) * s ^ (m + 1) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht
              (Eventually.of_forall fun s hs => ?_)
              ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
            calc ‖G (picard G d x₀ (m + 1) s) (d s) - G (picard G d x₀ m s) (d s)‖
                ≤ L * ‖picard G d x₀ (m + 1) s - picard G d x₀ m s‖ := hGl _ _ _ (hd' s)
              _ ≤ L * (M * L ^ m * s ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left (ih s hs.1.le) hL
              _ = L * (M * L ^ m / ((m + 1).factorial : ℝ)) * s ^ (m + 1) := by ring
        _ = M * L ^ (m + 1) * t ^ (m + 1 + 1) / ((m + 1 + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, hfac,
              zero_pow (by omega : m + 1 + 1 ≠ 0), sub_zero]
            have h2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
            push_cast
            ring
  -- A summable majorant on `[0, T]`.
  set b : ℕ → ℝ := fun m => M * T * ((L * T) ^ m / (m.factorial : ℝ)) with hb
  have hbs : Summable b := (Real.summable_pow_div_factorial (L * T)).mul_left (M * T)
  have hstep' : ∀ m, ∀ t ∈ Icc 0 T, ‖picard G d x₀ (m + 1) t - picard G d x₀ m t‖ ≤ b m := by
    intro m t ht
    have hT : 0 ≤ T := ht.1.trans ht.2
    have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc ‖picard G d x₀ (m + 1) t - picard G d x₀ m t‖
        ≤ M * L ^ m * t ^ (m + 1) / ((m + 1).factorial : ℝ) := hstep m t ht.1
      _ ≤ M * L ^ m * T ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have ht0 : 0 ≤ t := ht.1
          have htT : t ≤ T := ht.2
          gcongr
      _ ≤ M * L ^ m * T ^ (m + 1) / (m.factorial : ℝ) := by
          gcongr
      _ = b m := by
          change _ = M * T * ((L * T) ^ m / (m.factorial : ℝ))
          ring
  obtain ⟨v, hv⟩ : ∃ v : ℝ → Fin n → ℝ,
      ∀ t ∈ Icc 0 T, Tendsto (fun m => picard G d x₀ m t) atTop (𝓝 (v t)) := by
    refine ⟨fun t => x₀ + ∑' m, (picard G d x₀ (m + 1) t - picard G d x₀ m t), fun t ht => ?_⟩
    have hs : Summable fun m => picard G d x₀ (m + 1) t - picard G d x₀ m t :=
      Summable.of_norm_bounded hbs fun m => hstep' m t ht
    refine (hs.hasSum.tendsto_sum_nat.const_add x₀).congr fun m => ?_
    rw [show (∑ i ∈ Finset.range m, (picard G d x₀ (i + 1) t - picard G d x₀ i t)) =
        picard G d x₀ m t - picard G d x₀ 0 t from
        Finset.sum_range_sub (fun j => picard G d x₀ j t) m, picard_zero, add_sub_cancel]
  refine ⟨v, aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hcont m).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hv)), fun t ht => ?_⟩
  have hlim1 : Tendsto (fun m => picard G d x₀ (m + 1) t) atTop (𝓝 (v t)) :=
    (hv t ht).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun m => picard G d x₀ (m + 1) t) atTop
      (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, G (v s) (d s))) := by
    simp only [picard_succ]
    refine tendsto_const_nhds.add ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun m => (hmeas _ (hcont m)).restrict)
      (Eventually.of_forall fun m => Eventually.of_forall fun s _ => hGb _ _ (hd' s))
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    have hsT : s ∈ Icc 0 T := by
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1.le, hs.2.trans ht.2⟩
    have hGx : Continuous fun x => G x (d s) := hGc.comp (continuous_id.prodMk continuous_const)
    exact (hGx.tendsto (v s)).comp (hv s hsT)
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Trajectories exist and stay in the state set -/

private theorem isClosed_stateSet (p : Params n) : IsClosed (stateSet p) := by
  have h : stateSet p = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | total x ≤ p.K} := by
    ext x
    simp [stateSet]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private theorem abs_le_of_mem_stateSet {p : Params n} {x : Fin n → ℝ} (hx : x ∈ stateSet p) :
    ∀ i, |x i| ≤ p.K := fun i => by
  rw [abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private theorem continuousOn_of_isSolution {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hX : IsSolution Dmax p T D x₀ X) (hT : 0 ≤ T) :
    ContinuousOn X (Icc 0 T) := by
  refine continuousOn_pi.mpr fun i => ?_
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := fun s => field Dmax p (X s) (D s) i) (by rw [uIcc_of_le hT]; exact (hX i).1)
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => (hX i).2 t ht

private theorem intervalIntegrable_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T t : ℝ} (hf : IntegrableOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hf.mono_set (Icc_subset_Icc le_rfl ht.2))

private theorem integrableOn_apply {s : Set ℝ} {g : ℝ → Fin n → ℝ} (hg : IntegrableOn g s)
    (i : Fin n) : IntegrableOn (fun x => g x i) s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hg

private theorem intervalIntegral_apply {g : ℝ → Fin n → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (i : Fin n) :
    (∫ s in a..b, g s) i = ∫ s in a..b, g s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
    hg).symm

/-- For `D_max ≥ 0`, an admissible dose agrees almost everywhere on `[0, T]` with a measurable dose
taking values in `[0, D_max]` everywhere. -/
private theorem exists_measurable_dose {T Dmax : ℝ} (hDmax : 0 ≤ Dmax) {D : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) :
    ∃ d : ℝ → ℝ, Measurable d ∧ (∀ s, d s ∈ Icc 0 Dmax) ∧
      ∀ᵐ s ∂(volume.restrict (Icc 0 T)), d s = D s := by
  obtain ⟨D₁, hD₁m, hD₁e⟩ : ∃ D₁ : ℝ → ℝ, Measurable D₁ ∧ D =ᵐ[volume.restrict (Icc 0 T)] D₁ :=
    ⟨_, hD.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hD.1.aestronglyMeasurable.ae_eq_mk⟩
  refine ⟨fun s => max (min (D₁ s) Dmax) 0, (hD₁m.min measurable_const).max measurable_const,
    fun s => ⟨le_max_right _ _, max_le (min_le_right _ _) hDmax⟩, ?_⟩
  filter_upwards [hD₁e, hD.2] with s h1 h2
  rw [← h1, min_eq_left h2.2, max_eq_left h2.1]

/-- **Every admissible dose has a trajectory.** For `K > 0`, nonnegative turnover rates,
switching matrices and an initial state in the state set, the system has a Carathéodory solution
on `[0, T]` for every admissible dose. -/
private theorem exists_isSolution {Dmax T : ℝ} (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T) {p : Params n}
    (hK : 0 < p.K) (hdT : ∀ i, 0 ≤ p.dT i) (hA : IsSwitchingMatrix p.A)
    (hAI : IsSwitchingMatrix p.AI) (h₀ : initialState p ∈ stateSet p) {D : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) : ∃ X, IsSolution Dmax p T D (initialState p) X := by
  have hR0 : 0 ≤ p.K + 1 := by linarith
  obtain ⟨L, M, hL, -, hLip, hBd⟩ := exists_lipschitz_bound Dmax p (p.K + 1)
  obtain ⟨d, hdm, hd', hdD⟩ := exists_measurable_dose hDmax hD
  have hGc : Continuous fun q : (Fin n → ℝ) × ℝ => field Dmax p (box (p.K + 1) q.1) q.2 :=
    Continuous.comp (g := fun q : (Fin n → ℝ) × ℝ => field Dmax p q.1 q.2)
      (f := fun q : (Fin n → ℝ) × ℝ => (box (p.K + 1) q.1, q.2)) (contDiff_field Dmax p).continuous
      (((continuous_box (p.K + 1)).comp continuous_fst).prodMk continuous_snd)
  have hGl : ∀ x y : Fin n → ℝ, ∀ c ∈ Icc 0 Dmax,
      ‖field Dmax p (box (p.K + 1) x) c - field Dmax p (box (p.K + 1) y) c‖ ≤ L * ‖x - y‖ :=
    fun x y c hc => (hLip _ _ (abs_box_le hR0 x) (abs_box_le hR0 y) c hc).trans
      (mul_le_mul_of_nonneg_left (norm_box_sub_le _ x y) hL)
  have hGb : ∀ x : Fin n → ℝ, ∀ c ∈ Icc 0 Dmax, ‖field Dmax p (box (p.K + 1) x) c‖ ≤ M :=
    fun x c hc => hBd _ (abs_box_le hR0 x) c hc
  obtain ⟨u, hum, hu⟩ := exists_picard_solution (T := T)
    (G := fun x c => field Dmax p (box (p.K + 1) x) c) hL hGc hGl hGb hdm hd' (initialState p)
  have hu' : ∀ t ∈ Icc 0 T,
      u t = initialState p + ∫ s in (0 : ℝ)..t, field Dmax p (box (p.K + 1) (u s)) (d s) := hu
  have hgi : IntegrableOn (fun s => field Dmax p (box (p.K + 1) (u s)) (d s)) (Icc 0 T) :=
    Integrable.mono' (integrable_const M)
      (Continuous.comp_aestronglyMeasurable
        (g := fun q : (Fin n → ℝ) × ℝ => field Dmax p (box (p.K + 1) q.1) q.2)
        (f := fun s => (u s, d s)) hGc (hum.prodMk hdm.aestronglyMeasurable))
      (Eventually.of_forall fun s => hGb _ _ (hd' s))
  have hcu : ContinuousOn u (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun s => field Dmax p (box (p.K + 1) (u s)) (d s)) (by rw [uIcc_of_le hT]; exact hgi)
    rw [uIcc_of_le hT] at hc
    exact (continuousOn_const.add hc).congr fun t ht => hu' t ht
  have hu0 : u 0 = initialState p := by
    simpa using hu' 0 ⟨le_rfl, hT⟩
  -- Where the clamp is inactive on `[0, t']`, `u` solves the original system there.
  have hsolOf : ∀ t' ∈ Icc 0 T, (∀ r ∈ Icc 0 t', box (p.K + 1) (u r) = u r) →
      IsSolution Dmax p t' D (initialState p) u := by
    intro t' ht' hbox i
    have hsub : Icc 0 t' ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht'.2
    have hcongr : ∀ᵐ s ∂(volume.restrict (Icc 0 t')),
        field Dmax p (box (p.K + 1) (u s)) (d s) i = field Dmax p (u s) (D s) i := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdD,
        ae_restrict_mem measurableSet_Icc] with s h1 h2
      rw [hbox s h2, h1]
    refine ⟨Integrable.congr ((integrableOn_apply hgi i).mono_set hsub) hcongr, fun r hr => ?_⟩
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht'.2⟩
    have hii : IntervalIntegrable (fun s => field Dmax p (box (p.K + 1) (u s)) (d s)) volume 0 r :=
      intervalIntegrable_of_integrableOn hgi hrT
    rw [hu' r hrT, Pi.add_apply, intervalIntegral_apply hii i]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hdD] with s hs hsr
    rw [uIoc_of_le hr.1] at hsr
    have hs' : s ∈ Icc 0 t' := ⟨hsr.1.le, hsr.2.trans hr.2⟩
    rw [hbox s hs', hs (hsub hs')]
  -- The first-exit argument.
  have hU : IsOpen {x : Fin n → ℝ | ∀ i, |x i| < p.K + 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
  have hinU : ∀ x ∈ stateSet p, ∀ i, |x i| < p.K + 1 := fun x hx i =>
    (abs_le_of_mem_stateSet hx i).trans_lt (by linarith)
  set S : Set ℝ := ⋂ r ∈ Icc 0 T, {t | r < t → u r ∈ stateSet p} with hS
  have hSmem : ∀ t, t ∈ S ↔ ∀ r ∈ Icc 0 T, r < t → u r ∈ stateSet p := fun t => by
    simp only [hS, mem_iInter₂, mem_ofPred_eq]
  have hleft : ∀ t ∈ Icc 0 T, t ∈ S → u t ∈ stateSet p := by
    intro t ht htS
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hu0]
      exact h₀
    · have hsub : Ioo 0 t ⊆ Icc 0 T := fun r hr => ⟨hr.1.le, hr.2.le.trans ht.2⟩
      have hlim : Tendsto u (𝓝[<] t) (𝓝 (u t)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT h0]
        exact (hcu t ht).mono hsub
      refine (isClosed_stateSet p).mem_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT h0] with r hr
      exact (hSmem t).1 htS r (hsub hr) hr.2
  have hstep : ∀ t ∈ S ∩ Ico 0 T, S ∈ 𝓝[>] t := by
    rintro t ⟨htS, ht0, htT⟩
    have htI : t ∈ Icc 0 T := ⟨ht0, htT.le⟩
    have hut : u t ∈ stateSet p := hleft t htI htS
    have hUt : ∀ᶠ r in 𝓝[>] t, u r ∈ {x : Fin n → ℝ | ∀ i, |x i| < p.K + 1} := by
      have h1 : Tendsto u (𝓝[>] t) (𝓝 (u t)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT htT]
        exact (hcu t htI).mono fun r hr => ⟨ht0.trans hr.1.le, hr.2.le⟩
      exact h1 (hU.mem_nhds (hinU _ hut))
    obtain ⟨b, hbt, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hUt.and (Ioo_mem_nhdsGT htT))
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨b, hbt, fun t' ht' => ?_⟩
    have ht'T : t' < T := (hb ht').2.2
    have hbox : ∀ r ∈ Icc 0 t', box (p.K + 1) (u r) = u r := by
      intro r hr
      refine box_eq_self fun i => le_of_lt ?_
      rcases lt_or_ge t r with htr | hrt
      · exact (hb ⟨htr, hr.2.trans_lt ht'.2⟩).1 i
      · have hrS : u r ∈ stateSet p := by
          rcases hrt.lt_or_eq with hrt | hrt
          · exact (hSmem t).1 htS r ⟨hr.1, hrt.le.trans htT.le⟩ hrt
          · rw [hrt]
            exact hut
        exact hinU _ hrS i
    have hsol := hsolOf t' ⟨ht0.trans ht'.1.le, ht'T.le⟩ hbox
    have hD' : ∀ᵐ s ∂(volume.restrict (Icc 0 t')), D s ∈ Icc 0 Dmax :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht'T.le) hD.2
    have hin := hsol.mapsTo_stateSet hK hdT hA hAI hD' h₀
    exact (hSmem t').2 fun r hr hrt' => hin r ⟨hr.1, hrt'.le⟩
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    refine IsClosed.inter ?_ isClosed_Icc
    rw [hS]
    refine isClosed_biInter fun r _ => ?_
    by_cases h : u r ∈ stateSet p
    · have he : {t : ℝ | r < t → u r ∈ stateSet p} = univ := eq_univ_of_forall fun t _ => h
      rw [he]
      exact isClosed_univ
    · have he : {t : ℝ | r < t → u r ∈ stateSet p} = Iic r := by
        ext t
        simp only [mem_ofPred_eq, mem_Iic]
        exact ⟨fun h' => not_lt.1 fun hrt => h (h' hrt), fun h' hrt => absurd hrt (not_lt.2 h')⟩
      rw [he]
      exact isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := (hSmem 0).2 fun r hr hr0 => absurd hr.1 (not_le.2 hr0)
  have hall : Icc 0 T ⊆ S := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed h0S hstep
  refine ⟨u, hsolOf T ⟨hT, le_rfl⟩ fun r hr => box_eq_self fun i => ?_⟩
  exact (hinU _ (hleft r hr (hall hr)) i).le

/-- For `T ≥ 0`, `D_max ≥ 0`, `K > 0`, nonnegative turnover rates, switching matrices and an
initial state in the state set, the trajectory of an admissible dose solves the system and stays
in the state set. -/
private theorem trajectory_spec {Dmax T : ℝ} (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T) {p : Params n}
    (hK : 0 < p.K) (hdT : ∀ i, 0 ≤ p.dT i) (hA : IsSwitchingMatrix p.A)
    (hAI : IsSwitchingMatrix p.AI) (h₀ : initialState p ∈ stateSet p) {D : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) :
    IsSolution Dmax p T D (initialState p) (trajectory Dmax p T D) ∧
      ∀ t ∈ Icc 0 T, trajectory Dmax p T D t ∈ stateSet p :=
  trajectory_mem_stateSet hK hdT hA hAI hD.2 h₀ (exists_isSolution hDmax hT hK hdT hA hAI h₀ hD)

/-! ### Trajectories along weakly convergent doses -/

/-- Pointwise convergence on `[0, T]` and a common Lipschitz bound in `t` give convergence that
is uniform on `[0, T]`. -/
private theorem eventually_forall_abs_le {g : ℕ → ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ k, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |g k t₁ - g k t₂| ≤ C * |t₁ - t₂|)
    (hlim : ∀ t ∈ Icc 0 T, Tendsto (fun k => g k t) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, |g k t| ≤ ε := by
  have hC1 : (0 : ℝ) < 2 * (C + 1) := by positivity
  obtain ⟨c, hcI, hcf, hcov⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := 0) (b := T))
    (e := ε / (2 * (C + 1))) (by positivity)
  have hev : ∀ᶠ k in atTop, ∀ x ∈ c, |g k x| < ε / 2 :=
    (eventually_all_finite hcf).2 fun x hx => by
      filter_upwards [(hlim x (hcI hx)).eventually
        (Ioo_mem_nhds (by linarith : -(ε / 2) < 0) (by linarith : (0 : ℝ) < ε / 2))] with k hk
      exact abs_lt.2 hk
  filter_upwards [hev] with k hk t ht
  obtain ⟨x, hx, hdist⟩ := mem_iUnion₂.1 (hcov ht)
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  have h1 := hlip k t ht x (hcI hx)
  have h2 := hk x hx
  have h3 : C * |t - x| ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hdist.le hC
  have h4 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hC1]
    nlinarith
  have h5 := abs_sub_abs_le_abs_sub (g k t) (g k x)
  linarith

/-- **Trajectories converge along weakly convergent doses.** If admissible doses `Dₖ` converge
weakly in `L²(0, T)` to an admissible `D`, then solutions for `Dₖ` from a common initial state
converge at every `t ∈ [0, T]` to a solution for `D`, as long as all of them stay in the box
`[-K, K]ⁿ`. -/
private theorem tendsto_of_isSolution {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 ≤ T)
    {p : Params n} {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hD : D ∈ admissibleDoses T Dmax) (hw : WeakL2Tendsto T Ds D) {x₀ : Fin n → ℝ}
    {X : ℕ → ℝ → Fin n → ℝ} {Y : ℝ → Fin n → ℝ} (hX : ∀ k, IsSolution Dmax p T (Ds k) x₀ (X k))
    (hXs : ∀ k, ∀ t ∈ Icc 0 T, ∀ i, |X k t i| ≤ p.K) (hY : IsSolution Dmax p T D x₀ Y)
    (hYs : ∀ t ∈ Icc 0 T, ∀ i, |Y t i| ≤ p.K) :
    ∀ t ∈ Icc 0 T, Tendsto (fun k => X k t) atTop (𝓝 (Y t)) := by
  obtain ⟨L, M, hL, hM, hLip, hBd⟩ := exists_lipschitz_bound Dmax p p.K
  obtain ⟨M₁, hM₁0, hcf⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ p.K) → ‖controlField Dmax p x‖ ≤ M₁ := by
    refine ⟨2 * M / Dmax, by positivity, fun x hx => ?_⟩
    have h1 : field Dmax p x Dmax - field Dmax p x 0 = Dmax • controlField Dmax p x := by
      simp only [field, zero_smul, add_zero, add_sub_cancel_left]
    have h2 : ‖field Dmax p x Dmax - field Dmax p x 0‖ ≤ 2 * M := by
      calc ‖field Dmax p x Dmax - field Dmax p x 0‖
          ≤ ‖field Dmax p x Dmax‖ + ‖field Dmax p x 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hBd x hx _ ⟨hDmax.le, le_rfl⟩) (hBd x hx _ ⟨le_rfl, hDmax.le⟩)
        _ = 2 * M := by ring
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hDmax] at h2
    rw [le_div_iff₀ hDmax]
    linarith
  have hYc := continuousOn_of_isSolution hY hT
  have hXc : ∀ k, ContinuousOn (X k) (Icc 0 T) := fun k => continuousOn_of_isSolution (hX k) hT
  have hDsI : ∀ k, ∀ᵐ s, s ∈ Icc 0 T → Ds k s ∈ Icc 0 Dmax := fun k =>
    (ae_restrict_iff' measurableSet_Icc).1 (hDs k).2
  have hDI : ∀ᵐ s, s ∈ Icc 0 T → D s ∈ Icc 0 Dmax := (ae_restrict_iff' measurableSet_Icc).1 hD.2
  -- The control field along `Y`, component by component.
  have hψc : ∀ i, ContinuousOn (fun s => controlField Dmax p (Y s) i) (Icc 0 T) := fun i =>
    Continuous.comp_continuousOn (g := fun x : Fin n → ℝ => controlField Dmax p x i)
      (Continuous.comp (g := fun y : Fin n → ℝ => y i) (f := controlField Dmax p)
        (continuous_apply i) (continuous_controlField Dmax p)) hYc
  have hψb : ∀ i, ∀ s ∈ Icc 0 T, |controlField Dmax p (Y s) i| ≤ M₁ := fun i s hs =>
    (norm_le_pi_norm (controlField Dmax p (Y s)) i).trans (hcf _ (hYs s hs))
  -- Integrability of the field along a curve in the box.
  have hfi : ∀ (Z : ℝ → Fin n → ℝ) (E : ℝ → ℝ), ContinuousOn Z (Icc 0 T) →
      (∀ s ∈ Icc 0 T, ∀ i, |Z s i| ≤ p.K) → E ∈ admissibleDoses T Dmax → ∀ i,
      IntegrableOn (fun s => field Dmax p (Z s) (E s) i) (Icc 0 T) := by
    intro Z E hZ hZb hE i
    have hc : Continuous fun q : (Fin n → ℝ) × ℝ => field Dmax p q.1 q.2 i :=
      Continuous.comp (g := fun y : Fin n → ℝ => y i)
        (f := fun q : (Fin n → ℝ) × ℝ => field Dmax p q.1 q.2)
        (continuous_apply i) (contDiff_field Dmax p).continuous
    refine Integrable.mono' (integrable_const M)
      (Continuous.comp_aestronglyMeasurable (f := fun s => (Z s, E s)) hc
        ((hZ.aestronglyMeasurable measurableSet_Icc).prodMk hE.1.aestronglyMeasurable)) ?_
    filter_upwards [hE.2, ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact (norm_le_pi_norm (field Dmax p (Z s) (E s)) i).trans (hBd _ (hZb s hsI) _ hs)
  -- The forcing term.
  set V : ℕ → ℝ → Fin n → ℝ :=
    fun k t i => ∫ s in (0 : ℝ)..t, (Ds k s - D s) * controlField Dmax p (Y s) i with hV
  have hBi : ∀ k i, IntegrableOn (fun s => (Ds k s - D s) * controlField Dmax p (Y s) i)
      (Icc 0 T) := by
    intro k i
    refine Integrable.mono' (integrable_const (Dmax * M₁))
      (((hDs k).1.aestronglyMeasurable.sub hD.1.aestronglyMeasurable).mul
        ((hψc i).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [(hDs k).2, hD.2, ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩)
      (hψb i s hs) (abs_nonneg _) (by linarith [h1.1, h1.2])
  -- The forcing term is Lipschitz in `t`, uniformly in `k`.
  have hVlip : ∀ k, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |‖V k t₁‖ - ‖V k t₂‖| ≤ Dmax * M₁ * |t₁ - t₂| := by
    intro k t₁ ht₁ t₂ ht₂
    refine (abs_norm_sub_norm_le _ _).trans ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, hV]
    dsimp only
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_integrableOn (hBi k i) ht₁)
      (intervalIntegrable_of_integrableOn (hBi k i) ht₂)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [hDsI k, hDI] with s h1 h2 hs
    have hsI : s ∈ Icc 0 T := uIcc_subset_Icc ht₂ ht₁ (uIoc_subset_uIcc hs)
    have h1 := h1 hsI
    have h2 := h2 hsI
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩)
      (hψb i s hsI) (abs_nonneg _) (by linarith [h1.1, h1.2])
  -- The forcing term tends to zero at every `t`.
  have hVlim : ∀ t ∈ Icc 0 T, Tendsto (fun k => ‖V k t‖) atTop (𝓝 0) := by
    intro t ht
    have hcomp : ∀ i, Tendsto (fun k => V k t i) atTop (𝓝 0) := by
      intro i
      set ψ : ℝ → ℝ := (Icc 0 t).indicator fun s => controlField Dmax p (Y s) i with hψ
      have hψm : MemLp ψ 2 (volume.restrict (Icc 0 T)) := by
        refine MemLp.of_bound (((hψc i).aestronglyMeasurable measurableSet_Icc).indicator
          measurableSet_Icc) M₁ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (norm_indicator_le_norm_self _ _).trans (hψb i s hs)
      have hconv : ∀ h : ℝ → ℝ, ∫ s in Icc 0 T, h s * ψ s =
          ∫ s in (0 : ℝ)..t, h s * controlField Dmax p (Y s) i := by
        intro h
        have he : (fun s => h s * ψ s) =
            (Icc 0 t).indicator fun s => h s * controlField Dmax p (Y s) i := by
          ext s
          by_cases hs : s ∈ Icc 0 t
          · rw [hψ, indicator_of_mem hs, indicator_of_mem hs]
          · simp only [hψ, Set.indicator_apply, hs, ite_false, mul_zero]
        rw [he, setIntegral_indicator measurableSet_Icc,
          inter_eq_right.2 (Icc_subset_Icc le_rfl ht.2), integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le ht.1]
      have hψi : ∀ E : ℝ → ℝ, E ∈ admissibleDoses T Dmax →
          IntervalIntegrable (fun s => E s * controlField Dmax p (Y s) i) volume 0 t := by
        intro E hE
        refine intervalIntegrable_of_integrableOn ?_ ht
        refine Integrable.mono' (integrable_const (Dmax * M₁))
          (hE.1.aestronglyMeasurable.mul ((hψc i).aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [hE.2, ae_restrict_mem measurableSet_Icc] with s h1 hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1]
        exact mul_le_mul h1.2 (hψb i s hs) (abs_nonneg _) hDmax.le
      have hlim := (hw.2 ψ hψm).sub_const (∫ s in Icc 0 T, D s * ψ s)
      rw [sub_self] at hlim
      refine hlim.congr fun k => ?_
      rw [hconv, hconv, ← intervalIntegral.integral_sub (hψi _ (hDs k)) (hψi _ hD), hV]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [sub_mul]
    have hv : Tendsto (fun k => V k t) atTop (𝓝 0) := tendsto_pi_nhds.2 hcomp
    have h := hv.norm
    rwa [norm_zero] at h
  -- The integral inequality for the distance.
  have hkey : ∀ k, ∀ t ∈ Icc 0 T,
      ‖X k t - Y t‖ ≤ ‖V k t‖ + L * ∫ s in (0 : ℝ)..t, ‖X k s - Y s‖ := by
    intro k t ht
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hL
      (intervalIntegral.integral_nonneg ht.1 fun s _ => norm_nonneg _)))).2 fun i => ?_
    have iXk := intervalIntegrable_of_integrableOn (hX k i).1 ht
    have iY := intervalIntegrable_of_integrableOn (hY i).1 ht
    have iYk := intervalIntegrable_of_integrableOn (hfi Y (Ds k) hYc hYs (hDs k) i) ht
    have iB := intervalIntegrable_of_integrableOn (hBi k i) ht
    have hsplit : X k t i - Y t i =
        (∫ s in (0 : ℝ)..t, (field Dmax p (X k s) (Ds k s) i - field Dmax p (Y s) (Ds k s) i)) +
          ∫ s in (0 : ℝ)..t, (Ds k s - D s) * controlField Dmax p (Y s) i := by
      rw [(hX k i).2 t ht, (hY i).2 t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub iXk iY, ← intervalIntegral.integral_add (iXk.sub iYk) iB]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hA : ‖∫ s in (0 : ℝ)..t,
        (field Dmax p (X k s) (Ds k s) i - field Dmax p (Y s) (Ds k s) i)‖ ≤
        L * ∫ s in (0 : ℝ)..t, ‖X k s - Y s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
        ((intervalIntegrable_of_integrableOn ((hXc k).sub hYc).norm.integrableOn_Icc
          ht).const_mul L)
      filter_upwards [hDsI k] with s hs hst
      have hsI : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
      calc ‖field Dmax p (X k s) (Ds k s) i - field Dmax p (Y s) (Ds k s) i‖
          = ‖(field Dmax p (X k s) (Ds k s) - field Dmax p (Y s) (Ds k s)) i‖ := rfl
        _ ≤ ‖field Dmax p (X k s) (Ds k s) - field Dmax p (Y s) (Ds k s)‖ := norm_le_pi_norm _ i
        _ ≤ L * ‖X k s - Y s‖ := hLip _ _ (hXs k s hsI) (hYs s hsI) _ (hs hsI)
    have hB : ‖∫ s in (0 : ℝ)..t, (Ds k s - D s) * controlField Dmax p (Y s) i‖ ≤ ‖V k t‖ :=
      norm_le_pi_norm (V k t) i
    rw [Pi.sub_apply, hsplit]
    calc ‖(∫ s in (0 : ℝ)..t,
            (field Dmax p (X k s) (Ds k s) i - field Dmax p (Y s) (Ds k s) i)) +
          ∫ s in (0 : ℝ)..t, (Ds k s - D s) * controlField Dmax p (Y s) i‖
        ≤ ‖∫ s in (0 : ℝ)..t,
            (field Dmax p (X k s) (Ds k s) i - field Dmax p (Y s) (Ds k s) i)‖ +
          ‖∫ s in (0 : ℝ)..t, (Ds k s - D s) * controlField Dmax p (Y s) i‖ := norm_add_le _ _
      _ ≤ L * (∫ s in (0 : ℝ)..t, ‖X k s - Y s‖) + ‖V k t‖ := add_le_add hA hB
      _ = ‖V k t‖ + L * ∫ s in (0 : ℝ)..t, ‖X k s - Y s‖ := add_comm _ _
  -- Grönwall.
  intro t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hE : 0 < Real.exp (L * T) := Real.exp_pos _
  have hε' : 0 < ε / 2 / Real.exp (L * T) := by positivity
  filter_upwards [eventually_forall_abs_le (g := fun k t => ‖V k t‖) (by positivity) hVlip hVlim
    hε'] with k hk
  have hg := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := fun s => ‖X k s - Y s‖)
    (a := ε / 2 / Real.exp (L * T)) hL ((hXc k).sub hYc).norm.integrableOn_Icc
    (fun s _ => norm_nonneg _)
    (fun s hs => (hkey k s hs).trans (add_le_add ((le_abs_self _).trans (hk s hs)) le_rfl)) t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖X k t - Y t‖ ≤ ε / 2 / Real.exp (L * T) * Real.exp (L * t) := hg
    _ ≤ ε / 2 / Real.exp (L * T) * Real.exp (L * T) := by
        gcongr
        exact ht.2
    _ = ε / 2 := div_mul_cancel₀ _ hE.ne'
    _ < ε := half_lt_self hε

/-! ### Weak sequential compactness of the admissible doses -/

/-- **The admissible doses are weakly sequentially compact in `L²(0, T)`.** -/
private theorem exists_weakL2Tendsto {T Dmax : ℝ} (hDmax : 0 ≤ Dmax) {Ds : ℕ → ℝ → ℝ}
    (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D ∈ admissibleDoses T Dmax,
      WeakL2Tendsto T (fun k => Ds (φ k)) D := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let v : ℕ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)) := fun k => (hDs k).1.toLp (Ds k)
  have hv : ∀ k, v k =ᵐ[volume.restrict (Icc 0 T)] Ds k := fun k => (hDs k).1.coeFn_toLp
  obtain ⟨B, hvB⟩ : ∃ B : ℝ, ∀ k, ‖v k‖ ≤ B :=
    ⟨_, fun k => Lp.norm_le_of_ae_bound hDmax (by
      filter_upwards [hv k, (hDs k).2] with a h1 h2
      rw [h1, Real.norm_eq_abs, abs_of_nonneg h2.1]
      exact h2.2)⟩
  let w : ℕ → WeakDual ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) := fun k =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (v k))
  have hw : ∀ k, w k ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)))) B := by
    intro k
    rw [mem_preimage, mem_closedBall_zero_iff]
    change ‖WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (v k)))‖ ≤ B
    rw [StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]
    exact hvB k
  obtain ⟨x', -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ
    (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)))
    (0 : StrongDual ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)))) B hw
  set D : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)) :=
    (InnerProductSpace.toDual ℝ _).symm (WeakDual.toStrongDual x') with hD
  have hinner : ∀ g : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)),
      Tendsto (fun k => inner ℝ (v (φ k)) g) atTop (𝓝 (inner ℝ D g)) := by
    intro g
    have h := ((WeakDual.eval_continuous g).tendsto x').comp hlim
    have e : inner ℝ D g = x' g := by
      rw [← InnerProductSpace.toDual_apply_apply, hD, LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [e]
    exact h
  have hpair : ∀ (f ψ : ℝ → ℝ) (F : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)))
      (hψ : MemLp ψ 2 (volume.restrict (Icc 0 T))), F =ᵐ[volume.restrict (Icc 0 T)] f →
      inner ℝ F (hψ.toLp ψ) = ∫ t in Icc 0 T, f t * ψ t := by
    intro f ψ F hψ hF
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF, hψ.coeFn_toLp] with a h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]
    ring
  have hweak : WeakL2Tendsto T (fun k => Ds (φ k)) D := by
    refine ⟨Lp.memLp D, fun ψ hψ => ?_⟩
    have h := hinner (hψ.toLp ψ)
    rw [hpair _ ψ D hψ (ae_eq_refl _)] at h
    exact h.congr fun k => hpair _ ψ _ hψ (hv (φ k))
  refine ⟨φ, hφ, D, ⟨Lp.memLp D, ?_⟩, hweak⟩
  have hDm : Measurable (D : ℝ → ℝ) := (Lp.stronglyMeasurable D).measurable
  have hDi : Integrable (D : ℝ → ℝ) (volume.restrict (Icc 0 T)) :=
    (Lp.memLp D).integrable one_le_two
  -- Lower bound: test against the indicator of `{D < 0}`.
  have hlow : ∀ᵐ a ∂(volume.restrict (Icc 0 T)), 0 ≤ D a := by
    have hS : MeasurableSet {a | D a < 0} := measurableSet_lt hDm measurable_const
    have hψ : MemLp ({a | D a < 0}.indicator fun _ => (1 : ℝ)) 2 (volume.restrict (Icc 0 T)) :=
      memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
    have heq : ∀ a, D a * {a | D a < 0}.indicator (fun _ => (1 : ℝ)) a =
        {a | D a < 0}.indicator D a := fun a => by
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    have h1 : 0 ≤ ∫ a in Icc 0 T, {a | D a < 0}.indicator D a := by
      have h := ge_of_tendsto' (hweak.2 _ hψ) fun k => integral_nonneg_of_ae (by
        filter_upwards [(hDs (φ k)).2] with a ha
        exact mul_nonneg ha.1 (indicator_nonneg (fun _ _ => zero_le_one) a))
      simp only [heq] at h
      exact h
    have hle : ∀ a, {a | D a < 0}.indicator D a ≤ 0 := fun a => by
      simp only [Set.indicator_apply, mem_ofPred_eq]
      split_ifs with h
      exacts [h.le, le_rfl]
    have h0 : ∫ a in Icc 0 T, -{a | D a < 0}.indicator D a = 0 := by
      rw [integral_neg]
      have := integral_nonpos (μ := volume.restrict (Icc 0 T)) hle
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun a => neg_nonneg.2 (hle a))
      (hDi.indicator hS).neg).1 h0
    filter_upwards [hae] with a ha
    by_contra hlt
    push Not at hlt
    have hi : {a | D a < 0}.indicator D a = D a := indicator_of_mem hlt _
    have ha' : -{a | D a < 0}.indicator D a = 0 := ha
    rw [hi, neg_eq_zero] at ha'
    linarith
  -- Upper bound: test against the indicator of `{D > D_max}`.
  have hup : ∀ᵐ a ∂(volume.restrict (Icc 0 T)), D a ≤ Dmax := by
    have hS : MeasurableSet {a | Dmax < D a} := measurableSet_lt measurable_const hDm
    have hψ : MemLp ({a | Dmax < D a}.indicator fun _ => (1 : ℝ)) 2 (volume.restrict (Icc 0 T)) :=
      memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
    have hψi := hψ.integrable one_le_two
    have heq1 : ∀ a, D a * {a | Dmax < D a}.indicator (fun _ => (1 : ℝ)) a =
        {a | Dmax < D a}.indicator D a := fun a => by
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    have heq2 : ∀ a, Dmax * {a | Dmax < D a}.indicator (fun _ => (1 : ℝ)) a =
        {a | Dmax < D a}.indicator (fun _ => Dmax) a := fun a => by
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    have h1 : ∫ a in Icc 0 T, {a | Dmax < D a}.indicator D a ≤
        ∫ a in Icc 0 T, {a | Dmax < D a}.indicator (fun _ => Dmax) a := by
      have h := le_of_tendsto' (hweak.2 _ hψ) fun k => integral_mono_of_nonneg (by
          filter_upwards [(hDs (φ k)).2] with a ha
          exact mul_nonneg ha.1 (indicator_nonneg (fun _ _ => zero_le_one) a))
        (hψi.const_mul Dmax) (by
          filter_upwards [(hDs (φ k)).2] with a ha
          exact mul_le_mul_of_nonneg_right ha.2 (indicator_nonneg (fun _ _ => zero_le_one) a))
      simp only [heq1, heq2] at h
      exact h
    have hge : ∀ a, 0 ≤ {a | Dmax < D a}.indicator (fun a => D a - Dmax) a := fun a => by
      simp only [Set.indicator_apply, mem_ofPred_eq]
      split_ifs with h
      exacts [by linarith, le_rfl]
    have hsplit : ∀ a, {a | Dmax < D a}.indicator (fun a => D a - Dmax) a =
        {a | Dmax < D a}.indicator D a - {a | Dmax < D a}.indicator (fun _ => Dmax) a :=
      fun a => by
        simp only [Set.indicator_apply]
        split_ifs <;> simp
    have hgi : Integrable (fun a => {a | Dmax < D a}.indicator (fun a => D a - Dmax) a)
        (volume.restrict (Icc 0 T)) := by
      simp only [hsplit]
      exact (hDi.indicator hS).sub ((integrable_const Dmax).indicator hS)
    have h0 : ∫ a in Icc 0 T, {a | Dmax < D a}.indicator (fun a => D a - Dmax) a = 0 := by
      refine le_antisymm ?_ (integral_nonneg hge)
      simp only [hsplit]
      rw [integral_sub (hDi.indicator hS) ((integrable_const Dmax).indicator hS)]
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg hge hgi).1 h0
    filter_upwards [hae] with a ha
    by_contra hlt
    push Not at hlt
    have hi : {a | Dmax < D a}.indicator (fun a => D a - Dmax) a = D a - Dmax :=
      indicator_of_mem hlt _
    have ha' : {a | Dmax < D a}.indicator (fun a => D a - Dmax) a = 0 := ha
    rw [hi] at ha'
    linarith
  filter_upwards [hlow, hup] with a h1 h2
  exact ⟨h1, h2⟩

/-! ### Existence of an optimal dose -/

/-- **Existence of an ensemble-optimal dose for any admissible family.** Let `μ` be a
probability measure on a measurable space `Θ`, and let every parameter vector of the family
`P : Θ → Params n` be admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with
`K_min > 0`. Let `D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative continuous penalty. Then the
averaged ensemble cost `𝒥` (`ensembleCost`) has a minimiser on the admissible doses `𝒰`
(`admissibleDoses`). The source takes a continuous family over a compact metrizable space and a
`C²` penalty; the proof uses neither the continuity of the family nor the topology of `Θ`, and of
the penalty only its continuity and nonnegativity. This form without those hypotheses is derived
here. Here `𝒥` is a Bochner integral in `θ`, which is `0` when the inner cost of a dose is not
integrable in `θ` (which can happen when `P` is not measurable); such a dose is then a minimiser,
since `𝒥 ≥ 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2 (first part),
for the source's setting. -/
theorem exists_isMinOn_ensembleCost_of_isAdmissible {Θ : Type*} [MeasurableSpace Θ]
    {P : Θ → Params n} {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ) :
    ∃ D ∈ admissibleDoses T Dmax,
      IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D := by
  have hpar : ∀ θ, 0 < (P θ).K ∧ (∀ i, 0 ≤ (P θ).dT i) ∧ IsSwitchingMatrix (P θ).A ∧
      IsSwitchingMatrix (P θ).AI ∧ initialState (P θ) ∈ stateSet (P θ) ∧ (P θ).K ≤ Kmax :=
    fun θ => by
      obtain ⟨-, -, hdT, hA, hAI, -, -, hK, -⟩ := hadm θ
      exact ⟨hKmin.trans_le hK.1, hdT, hA, hAI, initialState_mem_stateSet (hadm θ), hK.2⟩
  have htc : Continuous (total (n := n)) := continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hℓ.continuousOn (s := Icc 0 Kmax))
  -- The inner cost of a dose at a parameter.
  have hJ : ∀ D, ensembleCost (μ : Measure Θ) P Dmax T ℓ D =
      ∫ θ, (∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))) ∂(μ : Measure Θ) :=
    fun D => rfl
  have hJ0 : ∀ D, 0 ≤ ensembleCost (μ : Measure Θ) P Dmax T ℓ D := fun D =>
    integral_nonneg fun θ => intervalIntegral.integral_nonneg hT.le fun t _ => hℓ0 _
  have hbd : ∀ D ∈ admissibleDoses T Dmax, ∀ θ, ∀ t ∈ Icc 0 T,
      ‖ℓ (total (trajectory Dmax (P θ) T D t))‖ ≤ C := by
    intro D hD θ t ht
    obtain ⟨hK, hdT, hA, hAI, h₀, hKmax⟩ := hpar θ
    have hst := (trajectory_spec hDmax.le hT.le hK hdT hA hAI h₀ hD).2 t ht
    exact hC _ ⟨Finset.sum_nonneg fun i _ => hst.1 i, hst.2.trans hKmax⟩
  have hIb : ∀ D ∈ admissibleDoses T Dmax, ∀ θ,
      ‖∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))‖ ≤ C * T := by
    intro D hD θ
    calc ‖∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))‖ ≤ C * |T - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
            rw [uIoc_of_le hT.le] at ht
            exact hbd D hD θ t ⟨ht.1.le, ht.2⟩
      _ = C * T := by rw [sub_zero, abs_of_pos hT]
  by_cases hint : ∀ D ∈ admissibleDoses T Dmax,
    Integrable (fun θ => ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t)))
      (μ : Measure Θ)
  swap
  · -- A dose whose inner cost is not integrable has cost `0`, the least possible value.
    push Not at hint
    obtain ⟨D, hD, hD'⟩ := hint
    refine ⟨D, hD, isMinOn_iff.2 fun D' _ => ?_⟩
    rw [hJ D, integral_undef hD']
    exact hJ0 D'
  -- A minimising sequence and a weakly convergent subsequence.
  have h0U : (0 : ℝ → ℝ) ∈ admissibleDoses T Dmax :=
    ⟨MemLp.zero, Eventually.of_forall fun _ => ⟨le_rfl, hDmax.le⟩⟩
  have hne : (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax).Nonempty :=
    ⟨_, 0, h0U, rfl⟩
  have hbdd : BddBelow (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨D, -, rfl⟩
    exact hJ0 D
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbdd
  choose Ds hDs hDsJ using huS
  obtain ⟨φ, hφ, D, hD, hw⟩ := exists_weakL2Tendsto hDmax.le hDs
  refine ⟨D, hD, isMinOn_iff.2 fun D' hD' => ?_⟩
  have hlim' : Tendsto (fun k => ensembleCost (μ : Measure Θ) P Dmax T ℓ (Ds (φ k))) atTop
      (𝓝 (sInf (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax))) :=
    (hu.comp hφ.tendsto_atTop).congr fun k => (hDsJ (φ k)).symm
  have hlim : Tendsto (fun k => ensembleCost (μ : Measure Θ) P Dmax T ℓ (Ds (φ k))) atTop
      (𝓝 (ensembleCost (μ : Measure Θ) P Dmax T ℓ D)) := by
    simp only [hJ]
    refine tendsto_integral_of_dominated_convergence (fun _ => C * T)
      (fun k => (hint _ (hDs (φ k))).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun θ => hIb _ (hDs (φ k)) θ)
      (Eventually.of_forall fun θ => ?_)
    obtain ⟨hK, hdT, hA, hAI, h₀, -⟩ := hpar θ
    have hXk := fun k => trajectory_spec hDmax.le hT.le hK hdT hA hAI h₀ (hDs (φ k))
    have hY := trajectory_spec hDmax.le hT.le hK hdT hA hAI h₀ hD
    have hconv := tendsto_of_isSolution hDmax hT.le (fun k => hDs (φ k)) hD hw
      (X := fun k => trajectory Dmax (P θ) T (Ds (φ k))) (fun k => (hXk k).1)
      (fun k t ht => abs_le_of_mem_stateSet ((hXk k).2 t ht)) hY.1
      (fun t ht => abs_le_of_mem_stateSet (hY.2 t ht))
    have hsub : Set.uIoc (0 : ℝ) T ⊆ Icc 0 T := by
      rw [uIoc_of_le hT.le]
      exact Ioc_subset_Icc_self
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => Eventually.of_forall fun t ht => hbd _ (hDs (φ k)) θ t
        (hsub ht))
      intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
    · exact ((hℓ.comp_continuousOn (htc.comp_continuousOn
        (continuousOn_of_isSolution (hXk k).1 hT.le))).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    · exact (hℓ.tendsto _).comp ((htc.tendsto _).comp (hconv t (hsub ht)))
  rw [tendsto_nhds_unique hlim hlim']
  exact csInf_le hbdd ⟨D', hD', rfl⟩

end Domains.Biology.CancerGenomics.EnsembleOptimalControl

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

/-- **Existence of an ensemble-optimal dose** (Scagliotti et al., Theorem 2.2, first part). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Then the averaged ensemble cost
`𝒥` (`ensembleCost`) has a minimiser on the admissible doses `𝒰` (`admissibleDoses`).
The hypotheses `IsContinuousFamily P`, the compactness and metrizability of `Θ` and its Borel
σ-algebra restate the source's setting; the proof uses none of them.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
theorem exists_isMinOn_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ) :
    ∃ D ∈ admissibleDoses T Dmax,
      IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D := by
  have _ := hP
  exact exists_isMinOn_ensembleCost_of_isAdmissible hKmin hadm hDmax hT hℓ.continuous hℓ0 μ

end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted
