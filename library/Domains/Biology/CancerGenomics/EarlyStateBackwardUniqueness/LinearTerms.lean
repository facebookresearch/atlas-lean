/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Paths

/-! # A common form for the three graph equations -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter WithLp
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ}
local notation "ν" => volume.restrict Ω
local notation "τ" => volume.restrict (Ioo 0 T)

/-- Pairing a packed `L²` field with a class integrates its product with the canonical
representative of that class, by `inner_pack`. -/
public lemma inner_value {u : E n → ℝ} (hu : MemLp u 2 ν) (w : H Ω) :
    ⟪pack ν u, w⟫ = ∫ x in Ω, u x * w x := by
  simpa only [pack_eq (Lp.memLp w), Lp.toLp_coeFn] using inner_pack hu (Lp.memLp w)

/-- For square-integrable partials the second-coordinate pairing of a jet with any
vector of the Hilbert sum integrates the pointwise sum of products of the partials
with the corresponding coordinates. -/
public lemma inner_gradient {Du : Fin n → E n → ℝ} (hd : ∀ i, MemLp (Du i) 2 ν)
    (u : E n → ℝ) (w : V Ω) :
    ⟪(jet Ω u Du).snd, w.snd⟫ = ∫ x in Ω, ∑ i, Du i x * w.snd i x := by
  rw [PiLp.inner_apply, integral_finsetSum _ (f := fun i x => Du i x * w.snd i x)
    (fun i _ => (hd i).integrable_mul (Lp.memLp (w.snd i)))]
  exact Finset.sum_congr rfl fun i _ => inner_value (hd i) (w.snd i)

/-- Multiplying a square-integrable time path's pairing with a fixed vector by a
smooth compactly supported time test gives an integrable function. -/
public lemma integrable_pair {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {u : ℝ → X} (hu : MemLp u 2 τ) (w : X) {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) :
    Integrable (fun t => θ t * ⟪u t, w⟫) τ := by
  have ht : MemLp θ 2 τ := hθ.1.continuous.memLp_of_hasCompactSupport hθ.2.1
  exact ht.integrable_mul (hu.inner_const (𝕜 := ℝ) w)

private lemma balance_zero {v r : ℝ → H Ω} {U : ℝ → V Ω} (hv : MemLp v 2 τ)
    (hr : MemLp r 2 τ) (hu : MemLp U 2 τ) {w : V Ω} (hw : w ∈ graph Ω)
    {θ : ℝ → ℝ} (hθ : IsTimeTest T θ)
    (he : (∫ t in Ioo 0 T, θ t * ⟪v t, w.fst⟫) + (∫ t in Ioo 0 T, θ t * ⟪(U t).snd, w.snd⟫) =
      ∫ t in Ioo 0 T, θ t * ⟪r t, w.fst⟫) :
    (∫ t in Ioo 0 T, θ t * ⟪J Ω (v t) + U t - J Ω (U t).fst - J Ω (r t), w⟫) = 0 := by
  have hi := integrable_pair hv w.fst hθ
  have hj : Integrable (fun t => θ t * ⟪(U t).snd, w.snd⟫) τ :=
    integrable_pair (hu.continuousLinearMap_comp (sndL 2 ℝ _ _)) w.snd hθ
  have hk := integrable_pair hr w.fst hθ
  have hsum : Integrable (fun t => θ t * ⟪v t, w.fst⟫ + θ t * ⟪(U t).snd, w.snd⟫) τ := hi.add hj
  rw [← sub_eq_zero, ← integral_add hi hj, ← integral_sub hsum hk] at he
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) he
  dsimp only
  rw [inner_sub_left, inner_sub_left, inner_add_left, J_inner _ hw, J_inner _ hw,
    J_inner _ hw, prod_inner_apply]
  change θ t * (⟪v t, w.fst⟫ + (⟪(U t).fst, w.fst⟫ + ⟪(U t).snd, w.snd⟫) -
    ⟪(U t).fst, w.fst⟫ - ⟪r t, w.fst⟫) = _
  ring

/-- Let `v,r` be square-integrable `L²(Ω)` paths and `U` a square-integrable path in
the Hilbert sum that belongs to the graph almost everywhere. If their value, gradient
and source pairings balance against every graph vector and smooth compactly supported
time test, the projected equation holds almost everywhere. -/
public theorem balance {v r : ℝ → H Ω} {U : ℝ → V Ω} (hv : MemLp v 2 τ)
    (hr : MemLp r 2 τ) (hu : MemLp U 2 τ) (hg : ∀ᵐ t ∂τ, U t ∈ graph Ω)
    (he : ∀ w ∈ graph Ω, ∀ θ, IsTimeTest T θ →
      (∫ t in Ioo 0 T, θ t * ⟪v t, w.fst⟫) + (∫ t in Ioo 0 T, θ t * ⟪(U t).snd, w.snd⟫) =
        ∫ t in Ioo 0 T, θ t * ⟪r t, w.fst⟫) :
    ∀ᵐ t ∂τ, J Ω (v t) + U t - J Ω (U t).fst = J Ω (r t) := by
  let f t := J Ω (v t) + U t - J Ω (U t).fst - J Ω (r t)
  have hf : MemLp f 2 τ :=
    (((hv.continuousLinearMap_comp (J Ω)).add hu).sub
      ((hu.continuousLinearMap_comp (fstL 2 ℝ _ _)).continuousLinearMap_comp (J Ω))).sub
      (hr.continuousLinearMap_comp (J Ω))
  have hm : ∀ᵐ t ∂τ, f t ∈ graph Ω := hg.mono fun t ht => (graph Ω).sub_mem
    ((graph Ω).sub_mem ((graph Ω).add_mem (J_mem _) ht) (J_mem _)) (J_mem _)
  exact (graph_zero (hf.integrable (by norm_num)) hm fun w hw θ hθ =>
    balance_zero hv hr hu hw hθ (he w hw θ hθ)).mono fun _ ht => sub_eq_zero.mp ht

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
