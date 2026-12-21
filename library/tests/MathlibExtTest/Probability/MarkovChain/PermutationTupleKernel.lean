/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.PermutationTupleKernel
import Mathlib.Tactic.NormNum

/-!
# Regression tests for permutation tuple kernels

Noncommuting swaps detect reversed composition. On the two injections `Unit ↪ Bool`, the
deterministic identity law attains the two-step bound with `δ = 1/2`.
-/

open MathlibExt.Probability.MarkovMixing MathlibExt.Probability.PermutationTupleKernel
open MathlibExt.Probability.TotalVariationDistance
open scoped BigOperators ENNReal

namespace MathlibExtTest.Probability.PermutationTupleKernel

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

example :
    let e := Function.Embedding.refl (Fin 3)
    let f := act swap12 (act swap01 e)
    composedLaw [PMF.pure swap01, PMF.pure swap12] e f = 1 ∧
      composedLaw [PMF.pure swap12, PMF.pure swap01] e f = 0 := by
  dsimp only
  have hne : act swap12 (act swap01 (Function.Embedding.refl (Fin 3))) ≠
      act swap01 (act swap12 (Function.Embedding.refl (Fin 3))) := by
    intro h
    have h0 := congrArg (fun e : Fin 3 ↪ Fin 3 => e 0) h
    norm_num [swap01, swap12, Equiv.swap_apply_def] at h0
  simp [composedLaw_cons, PMF.pure_bind, PMF.pure_apply, hne]

private def singletonEmbedding (b : Bool) : Unit ↪ Bool where
  toFun _ := b
  inj' := fun _ _ _ => Subsingleton.elim _ _

private def singletonEquiv : Bool ≃ (Unit ↪ Bool) where
  toFun := singletonEmbedding
  invFun e := e ()
  left_inv _ := rfl
  right_inv e := by ext t; cases t; rfl

local instance : Nonempty (Unit ↪ Bool) := ⟨singletonEmbedding false⟩

private theorem tvDist_pure (e : Unit ↪ Bool) :
    tvDist (fun f => (PMF.pure e f).toReal) uniformRow = 1 / 2 := by
  classical
  have hcard : Fintype.card (Unit ↪ Bool) = 2 :=
    (Fintype.card_congr singletonEquiv).symm.trans Fintype.card_bool
  obtain ⟨b, rfl⟩ := singletonEquiv.surjective e
  rw [tvDist_eq_sum_abs_sub_div_two, ← singletonEquiv.sum_comp]
  cases b <;>
    norm_num [uniformRow_apply, hcard, PMF.pure_apply, Fintype.sum_bool,
      singletonEquiv.injective.eq_iff]

example (e : Unit ↪ Bool) :
    let ρ := PMF.pure (Equiv.refl Bool)
    tvDist (fun f => (composedLaw (List.replicate 2 ρ) e f).toReal) uniformRow =
      (2 * (1 / 2 : ℝ)) ^ 2 / 2 := by
  simp only [List.replicate_succ, List.replicate_zero, composedLaw_cons, stepLaw_pure,
    act_refl, PMF.pure_bind, composedLaw_nil, tvDist_pure]
  norm_num

example (e : Unit ↪ Bool) :
    let ρ := PMF.pure (Equiv.refl Bool)
    tvDist (fun f => (composedLaw (List.replicate 2 ρ) e f).toReal) uniformRow ≤
      (2 * (1 / 2 : ℝ)) ^ 2 / 2 := by
  classical
  dsimp only
  refine tvDist_composedLaw_replicate_le _ _ (fun x => ?_) (by decide) e
  have hmass : kernel (PMF.pure (Equiv.refl Bool)) x = fun f => (PMF.pure x f).toReal := by
    funext f
    rw [kernel_apply, stepLaw_pure, act_refl]
  rw [hmass, tvDist_pure]

local instance : Nonempty (Fin 0 ↪ Fin 3) :=
  ⟨⟨Fin.elim0, fun i _ _ => Fin.elim0 i⟩⟩

example (ρ : PMF (Equiv.Perm (Fin 3))) (e : Fin 0 ↪ Fin 3) :
    tvDist (fun f => (composedLaw [ρ, ρ] e f).toReal) uniformRow ≤ 0 := by
  classical
  have hs : ∀ f : Fin 0 ↪ Fin 3, f = e := fun f => by ext i; exact Fin.elim0 i
  have hu : (Finset.univ : Finset (Fin 0 ↪ Fin 3)) = {e} := by
    ext y
    rw [Finset.mem_singleton]
    exact ⟨fun _ => hs y, fun _ => Finset.mem_univ _⟩
  have hunif : uniformRow e = 1 := by
    simpa only [hu, Finset.sum_singleton] using (sum_uniformRow (T := Fin 0) (α := Fin 3))
  have hstep : ∀ x : Fin 0 ↪ Fin 3, tvDist (kernel ρ x) uniformRow ≤ 0 := by
    intro x
    have hrow := Matrix.sum_row_of_mem_rowStochastic (kernel_mem_rowStochastic ρ) x
    have he : kernel ρ x = uniformRow := by
      funext y
      rw [hs y, hunif]
      simpa only [hu, Finset.sum_singleton] using hrow
    simp [he]
  simpa [List.replicate_succ] using tvDist_composedLaw_replicate_le ρ 0 hstep (t := 2) (by decide) e

/-- Uniformly sample four outcomes, with one producing the swap and three the identity. -/
private noncomputable def biasedPerm : PMF (Equiv.Perm Bool) :=
  (PMF.uniformFintype (Fin 4)).map fun i => if i = 0 then Equiv.swap false true else Equiv.refl Bool

private theorem biasedKernel (b c : Bool) :
    kernel biasedPerm (singletonEquiv b) (singletonEquiv c) = if b = c then 3 / 4 else 1 / 4 := by
  classical
  have hact (σ : Equiv.Perm Bool) (x : Bool) : act σ (singletonEquiv x) = singletonEquiv (σ x) := by
    ext u
    rw [act_apply]
    rfl
  rw [kernel_apply, stepLaw_eq_map, biasedPerm]
  have hmap :
      ((PMF.uniformFintype (Fin 4)).map (fun i =>
        if i = 0 then Equiv.swap false true else Equiv.refl Bool)).map
          (fun σ => act σ (singletonEquiv b)) =
      (PMF.uniformFintype (Fin 4)).map (fun i =>
        act (if i = 0 then Equiv.swap false true else Equiv.refl Bool) (singletonEquiv b)) := by
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  rw [hmap, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · cases b <;> cases c <;>
      norm_num [Fin.sum_univ_succ, hact, singletonEquiv.injective.eq_iff, Equiv.swap_apply_def]
  · intro i _
    split_ifs <;> first
    | exact (PMF.uniformFintype (Fin 4)).apply_ne_top i
    | exact ENNReal.zero_ne_top

private theorem uniformSingleton (e : Unit ↪ Bool) : uniformRow e = 1 / 2 := by
  classical
  have hc : Fintype.card (Unit ↪ Bool) = 2 :=
    (Fintype.card_congr singletonEquiv).symm.trans Fintype.card_bool
  norm_num [uniformRow_apply, hc, one_div]

private theorem biasedOneStepTV (e : Unit ↪ Bool) :
    tvDist (kernel biasedPerm e) uniformRow = 1 / 4 := by
  classical
  obtain ⟨b, rfl⟩ := singletonEquiv.surjective e
  rw [tvDist_eq_sum_abs_sub_div_two, ← singletonEquiv.sum_comp]
  cases b <;> norm_num [Fintype.sum_bool, biasedKernel, uniformSingleton]

example (e : Unit ↪ Bool) :
    tvDist (fun f => (composedLaw [biasedPerm, biasedPerm] e f).toReal) uniformRow = 1 / 8 := by
  classical
  have hentry (b c : Bool) : orderedKernel [biasedPerm, biasedPerm]
      (singletonEquiv b) (singletonEquiv c) = if b = c then 5 / 8 else 3 / 8 := by
    rw [orderedKernel_cons, orderedKernel_cons, orderedKernel_nil, mul_one, Matrix.mul_apply,
      ← singletonEquiv.sum_comp]
    cases b <;> cases c <;> norm_num [Fintype.sum_bool, biasedKernel]
  obtain ⟨b, rfl⟩ := singletonEquiv.surjective e
  rw [tvDist_eq_sum_abs_sub_div_two, ← singletonEquiv.sum_comp]
  simp only [composedLaw_toReal_eq_orderedKernel]
  cases b <;> norm_num [Fintype.sum_bool, hentry, uniformSingleton]

example [MeasurableSpace (Unit ↪ Bool)] [MeasurableSingletonClass (Unit ↪ Bool)]
    (e : Unit ↪ Bool) :
    totalVariationDist (composedLaw [biasedPerm, biasedPerm] e).toMeasure
      (PMF.uniformFintype (Unit ↪ Bool)).toMeasure ≤ 1 / 8 := by
  have h (x : Unit ↪ Bool) :
      totalVariationDist (stepLaw biasedPerm x).toMeasure
        (PMF.uniformFintype (Unit ↪ Bool)).toMeasure ≤ 1 / 4 := by
    rw [totalVariationDist_toMeasure_eq_tvDist]
    have hu : (fun f => (PMF.uniformFintype (Unit ↪ Bool) f).toReal) = uniformRow := by
      funext f
      simp [uniformRow_apply]
    have hk : (fun f => (stepLaw biasedPerm x f).toReal) = kernel biasedPerm x := by
      funext f
      rw [kernel_apply]
    rw [hu, hk, biasedOneStepTV]
  have ht := totalVariationDist_composedLaw_replicate_le biasedPerm (1 / 4) h
    (t := 2) (by decide) e
  convert ht using 1 <;> norm_num [List.replicate_succ]

end MathlibExtTest.Probability.PermutationTupleKernel
