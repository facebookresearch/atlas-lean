/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.NoisyPatchSelection
public import Domains.Biology.Ecology.IdealFreeDistribution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Deterministic patch weights and selection under noise

At the sum of the positive carrying capacities, the occupied patches of the deterministic
ideal free distribution have zero payoff. The noisy model can put positive weight on a
patch that the deterministic distribution leaves empty.
-/

namespace Domains.Biology.Ecology.NoisyPatchSelection

open Finset Matrix MathlibExt.Biology.Dynamics.AsymmetricESS
open Domains.Biology.Ecology.IdealFreeDistribution

-- The normalized weights achieve the largest payoff at their own density profile.
-- The strict payoff inequality of ifd_isESS then rules out a second distribution.
private theorem equilibrium_weights {ι : Type} [Fintype ι] (L : NoisyPatchModel ι)
    (hκ : ∀ i, 0 < L.κ i) (hμ : ∃ i, 0 < L.μ i) :
    let w := fun i => max (L.μ i) 0 / L.κ i
    let M := ∑ i, w i
    0 < M ∧ ∀ p, IsIFD M (fun i x => L.μ i - L.κ i * x) p ↔ ∀ i, p i = w i / M := by
  intro w M
  have hw (i : ι) : 0 ≤ w i := div_nonneg (le_max_right _ _) (hκ i).le
  have hM : 0 < M := by
    obtain ⟨i, hi⟩ := hμ
    exact sum_pos' (fun j _ => hw j)
      ⟨i, mem_univ _, div_pos (hi.trans_le (le_max_left _ _)) (hκ i)⟩
  let q := fun i => w i / M
  let V := fun i x => L.μ i - L.κ i * x
  have hq : IsMixed q := by
    refine ⟨fun i => div_nonneg (hw i) hM.le, ?_⟩
    unfold q
    rw [← sum_div, div_self hM.ne']
  have payoff (i : ι) : V i (q i * M) = L.μ i - max (L.μ i) 0 := by
    unfold V q w
    rw [div_mul_cancel₀ _ hM.ne', mul_div_cancel₀ _ (hκ i).ne']
  have occupied (i : ι) (hi : 0 < q i) : V i (q i * M) = 0 := by
    have hpos : 0 < L.μ i := by
      by_contra! hn
      simp [q, w, max_eq_right hn] at hi
    rw [payoff, max_eq_left hpos.le, sub_self]
  have hifd : IsIFD M V q := by
    refine ⟨hq, 0, fun i => ⟨occupied i, ?_⟩⟩
    intro hi
    have hn := payoff i
    rw [hi, zero_mul] at hn
    exact hn.trans_le (sub_nonpos.mpr (le_max_left _ _))
  refine ⟨hM, fun p => ⟨?_, ?_⟩⟩
  · intro hp
    suffices q = p from fun i => congrFun this.symm i
    by_contra hne
    have hV : ∀ i, StrictAntiOn (V i) (Set.Ici 0) := fun i _ _ _ _ h =>
      sub_lt_sub_left (mul_lt_mul_of_pos_left h (hκ i)) _
    have hlt := ifd_isESS M hM V hV p hp q hq hne
    have hzero : ∑ i, q i * V i (q i * M) = 0 := by
      apply sum_eq_zero
      intro i _
      rcases (hq.1 i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul]
      · rw [occupied i hi, mul_zero]
    rw [hzero] at hlt
    exact hlt.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp.1.1 i)
      ((payoff i).trans_le (sub_nonpos.mpr (le_max_left _ _))))
  · intro hp
    have he : p = q := funext hp
    rw [he]
    exact hifd

/-- **Ideal free weights and use of a sink patch under noise.** On any finite set of patches
with positive competition strengths `κ i` and at least one positive intrinsic growth rate
`μ i`, let `w i = max (μ i) 0 / κ i`. Their sum `M` is positive. At this total abundance,
a distribution is ideal free for the deterministic payoffs `μ i - κ i * x` exactly when
its coordinates are `w i / M`.

There exists a two-patch landscape with positive competition strengths, positive definite
noise covariance and a strategy with positive stochastic growth in which a patch of
negative intrinsic growth has zero ideal free weight at this abundance and positive
weight in an evolutionarily stable strategy under noise.

Source: ATLAS, *Evolutionarily stable patch-selection strategies under environmental noise*,
deterministic comparison. The sink example is
`NoisyPatchSelection.exists_isESS_pos_weight_on_sink_patch`. Derived here: the weight
characterization at total carrying capacity and its application to that
example. -/
public theorem idealFree_weights_and_noise_comparison :
    (∀ {ι : Type} [Fintype ι] (L : NoisyPatchModel ι), (∀ i, 0 < L.κ i) →
      (∃ i, 0 < L.μ i) →
      let w := fun i => max (L.μ i) 0 / L.κ i
      let M := ∑ i, w i
      0 < M ∧ ∀ p, IsIFD M (fun i x => L.μ i - L.κ i * x) p ↔ ∀ i, p i = w i / M) ∧
    (∃ L : NoisyPatchModel (Fin 2), (∀ i, 0 < L.κ i) ∧ L.σ.PosDef ∧
      (∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) ∧
      let w := fun i => max (L.μ i) 0 / L.κ i
      let M := ∑ i, w i
      ∃ α p, L.IsESS α ∧ IsIFD M (fun i x => L.μ i - L.κ i * x) p ∧
        ∃ i, L.μ i < 0 ∧ p i = 0 ∧ 0 < α i) := by
  refine ⟨fun L => equilibrium_weights L, ?_⟩
  obtain ⟨L, hκ, hσ, hmax, α, hα, i, hi, hpos⟩ := exists_isESS_pos_weight_on_sink_patch
  have hμ : ∃ j, 0 < L.μ j := by
    obtain ⟨β, hβ, hg⟩ := hmax
    by_contra! hn
    have hmean : β ⬝ᵥ L.μ ≤ 0 :=
      sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hβ.1 j) (hn j)
    have hvar := hσ.posSemidef.dotProduct_mulVec_nonneg β
    simp only [star_trivial] at hvar
    rw [NoisyPatchModel.stochasticGrowthRate, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hg
    linarith
  refine ⟨L, hκ, hσ, hmax, ?_⟩
  intro w M
  refine ⟨α, fun j => w j / M, hα, ((equilibrium_weights L hκ hμ).2 _).mpr (fun j => rfl),
    i, hi, ?_, hpos⟩
  simp [w, max_eq_right hi.le]

end Domains.Biology.Ecology.NoisyPatchSelection
