/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth functions on the closed unit interval

Functions are identified by their values on the interval, not by an extension to the line.
The topology is that of uniform convergence of every derivative, including order zero. Within
this topology the derivative towers form a closed subspace of a countable product: consecutive
coordinates satisfy the fundamental theorem of calculus, also at the endpoints.

Reference: F. Paulin, *Topologie, analyse et calcul différentiel*,
[§5.7, pp. 176–177](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=176).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Topology

namespace Real

local notation "J" => Icc (0 : ℝ) 1
local notation "extJ" => IccExtend (zero_le_one : (0 : ℝ) ≤ 1)

/-- $f : [0,1] \to \mathbb{R}$ whose constant extension is $C^\infty$ within $[0,1]$: derivatives of
all orders exist, one-sided at the endpoints, and are continuous. -/
structure SmoothUnitInterval where
  /-- The function on the interval itself. -/
  toFun : J → ℝ
  /-- Smoothness on the interval, with no differentiability requirement outside it. -/
  contDiffOn : ContDiffOn ℝ ∞ (extJ toFun) J

namespace SmoothUnitInterval

instance : FunLike SmoothUnitInterval J ℝ where
  coe := toFun
  coe_injective := by rintro ⟨f, hf⟩ ⟨g, hg⟩ rfl; rfl

/-- Restrict a function smooth on the interval, discarding its values off the interval. -/
def ofContDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J) : SmoothUnitInterval :=
  ⟨fun x => g x, hg.congr fun _ hx => IccExtend_of_mem zero_le_one _ hx⟩

@[simp] theorem ofContDiffOn_apply {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J) (x : J) :
    ofContDiffOn hg x = g x := rfl

/-- `jet` $f\ n$ is the $n$-th derivative of $f$ within $[0,1]$, as a continuous function;
`jet` $f\ 0 = f$. -/
noncomputable def jet (f : SmoothUnitInterval) (n : ℕ) : C(J, ℝ) :=
  ⟨fun x => iteratedDerivWithin n (extJ f) J x,
    (f.contDiffOn.continuousOn_iteratedDerivWithin (m := n) (by simp)
      uniqueDiffOn_Icc_zero_one).domRestrict⟩

@[simp] theorem jet_zero_apply (f : SmoothUnitInterval) (x : J) : jet f 0 x = f x := by
  simp [jet]

noncomputable instance : TopologicalSpace SmoothUnitInterval :=
  TopologicalSpace.induced jet inferInstance

/-- Convergence means uniform convergence on the interval at each derivative order separately. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {u : α → SmoothUnitInterval}
    {f : SmoothUnitInterval} :
    Tendsto u l (𝓝 f) ↔ ∀ n, Tendsto (fun a => jet (u a) n) l (𝓝 (jet f n)) :=
  (show IsInducing jet from ⟨rfl⟩).tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Integrate a continuous coordinate from zero to a fixed point of the interval. -/
private noncomputable def primitiveAt (x : J) (h : C(J, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..(x : ℝ), extJ h t

private theorem continuous_primitiveAt (x : J) : Continuous (primitiveAt x) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro h k
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, primitiveAt]
  rw [← intervalIntegral.integral_sub (h.continuous.Icc_extend'.intervalIntegrable _ _)
    (k.continuous.Icc_extend'.intervalIntegrable _ _)]
  calc
    _ ≤ ‖h - k‖ * |(x : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
        (h - k).norm_coe_le_norm (projIcc 0 1 zero_le_one t)
    _ ≤ ‖h - k‖ := by
      rw [sub_zero, abs_of_nonneg x.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) x.2.2

private theorem jet_hasDerivWithinAt (f : SmoothUnitInterval) (n : ℕ) (x : J) :
    HasDerivWithinAt (extJ (jet f n)) (jet f (n + 1) x) J x := by
  have hd := (f.contDiffOn.differentiableOn_iteratedDerivWithin (m := n)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n))
    uniqueDiffOn_Icc_zero_one x x.2).hasDerivWithinAt
  change HasDerivWithinAt _ (iteratedDerivWithin (n + 1) (extJ f) J x) _ _
  rw [iteratedDerivWithin_succ]
  exact hd.congr (fun t ht => IccExtend_of_mem _ _ ht) (IccExtend_val _ _ _)

private def Compatible (u : ℕ → C(J, ℝ)) : Prop :=
  ∀ n (x : J), u n x = u n ⟨0, le_rfl, zero_le_one⟩ + primitiveAt x (u (n + 1))

private theorem jet_compatible (f : SmoothUnitInterval) : Compatible (jet f) := by
  intro n x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := extJ (jet f n))
    (f' := extJ (jet f (n + 1))) x.2.1
    (jet f n).continuous.Icc_extend'.continuousOn (fun t ht => ?_)
    ((jet f (n + 1)).continuous.Icc_extend'.intervalIntegrable _ _)
  · simpa [primitiveAt, eq_comm, sub_eq_iff_eq_add', add_comm] using h
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le x.2.2⟩
    have htJ := Ioo_subset_Icc_self ht'
    rw [IccExtend_of_mem _ _ htJ]
    exact (jet_hasDerivWithinAt f n ⟨t, htJ⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

private theorem Compatible.hasDerivWithinAt {u : ℕ → C(J, ℝ)} (hu : Compatible u)
    (n : ℕ) (x : ℝ) :
    HasDerivWithinAt (extJ (u n)) (extJ (u (n + 1)) x) J x := by
  by_cases hx : x ∈ J
  · have hc := (u (n + 1)).continuous.Icc_extend' (h := (zero_le_one : (0 : ℝ) ≤ 1))
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have heq (t : ℝ) (ht : t ∈ J) :=
      (IccExtend_of_mem zero_le_one (u n) ht).trans (hu n ⟨t, ht⟩)
    exact (hd.const_add (u n ⟨0, le_rfl, zero_le_one⟩)).hasDerivWithinAt.congr heq (heq x hx)
  · -- Off the closed interval `𝓝[J] x = ⊥`, so the slope limit holds trivially.
    have hcl : x ∉ closure J := by rwa [isClosed_Icc.closure_eq]
    have hbot : 𝓝[J] x = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.mp hcl
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hle : 𝓝[J \ {x}] x = ⊥ := le_bot_iff.mp (hbot ▸ nhdsWithin_mono x sdiff_subset)
    rw [hle]
    exact tendsto_bot

private theorem Compatible.eq_iterated {u : ℕ → C(J, ℝ)} (hu : Compatible u) (n : ℕ) :
    EqOn (iteratedDerivWithin n (extJ (u 0)) J) (extJ (u n)) J := by
  induction n with
  | zero => rw [iteratedDerivWithin_zero]; exact fun _ _ => rfl
  | succ n ih =>
    intro x hx
    rw [iteratedDerivWithin_succ]
    exact ((hu.hasDerivWithinAt n x).congr ih (ih hx)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

private theorem range_jet : range jet = {u | Compatible u} := by
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    exact jet_compatible f
  · intro hu
    change Compatible u at hu
    have hs : ContDiffOn ℝ ∞ (extJ (u 0)) J := by
      apply (contDiffOn_iff_continuousOn_differentiableOn_deriv uniqueDiffOn_Icc_zero_one).2
      constructor
      · intro n _
        exact (u n).continuous.Icc_extend'.continuousOn.congr (hu.eq_iterated n)
      · intro n _ x hx
        exact ((hu.hasDerivWithinAt n x).congr (hu.eq_iterated n) (hu.eq_iterated n hx)
          ).differentiableWithinAt
    refine ⟨⟨u 0, hs⟩, ?_⟩
    funext n
    ext x
    exact (hu.eq_iterated n x.2).trans (IccExtend_val _ _ x)

/-- The derivative tower is a closed embedding in the product of uniform function spaces. -/
theorem isClosedEmbedding_jet : IsClosedEmbedding jet where
  eq_induced := rfl
  injective := by
    intro f g heq
    exact DFunLike.ext f g fun x => by simpa using congrArg (fun u : ℕ → C(J, ℝ) => u 0 x) heq
  isClosed_range := by
    rw [range_jet]
    change IsClosed {u : ℕ → C(J, ℝ) | ∀ n (x : J), _}
    simp only [ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun x => isClosed_eq ?_ ?_
    · exact (continuous_eval_const x).comp (continuous_apply n)
    · exact (((continuous_eval_const _).comp (continuous_apply n)).add
        ((continuous_primitiveAt x).comp (continuous_apply (n + 1))))

instance : TopologicalSpace.IsCompletelyMetrizableSpace SmoothUnitInterval :=
  isClosedEmbedding_jet.IsCompletelyMetrizableSpace

end SmoothUnitInterval
end Real
