/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainConstruction

/-!
# Finite-history marginals of a Markov chain

Let `K` be a Markov kernel on a measurable space `Y` and `μ` a probability measure on `Y`.
Under `markovChainMeasure K μ`, the joint law of the first `n + 1` coordinates and the next
coordinate is obtained by drawing from `K` at the last observed state. Here the finite prefix
is indexed by `Fin (n + 1)` rather than by `Finset.Iic n`.
-/

@[expose] public section

namespace MathlibExt.Probability.MarkovChainFinitePaths
open MeasureTheory ProbabilityTheory MathlibExt.Probability.MarkovChainConstruction
open scoped ProbabilityTheory

private lemma rename_joint {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y] (μ : Measure A) [SFinite μ]
    (r : A → B) (hr : Measurable r) (K : Kernel B Y) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap r hr).map (Prod.map r id) = μ.map r ⊗ₘ K := by
  have hg : Measurable (Prod.map r (id : Y → Y)) := (hr.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hg hS, Measure.compProd_apply (hg hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hS) hr]
  rfl

/-- Histories of states in `Y` through time `n`, including the state at time zero. -/
abbrev Hist (Y : Type*) (n : ℕ) := Fin (n + 1) → Y

/-- The prefix `(z 0, …, z n)` of an infinite path. -/
def history {Y : Type*} (n : ℕ) (z : ℕ → Y) : Hist Y n := fun i => z i

/-- Taking a finite prefix is measurable for the product measurable spaces. -/
lemma meas_history {Y : Type*} [MeasurableSpace Y] (n : ℕ) : Measurable (history (Y := Y) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Apply `K` to the final coordinate of a `Fin (n + 1)`-indexed history. -/
noncomputable abbrev lastK {Y : Type*} [MeasurableSpace Y] (K : Kernel Y Y) (n : ℕ) :
    Kernel (Hist Y n) Y :=
  K.comap (fun h => h (Fin.last n)) (measurable_pi_apply _)

/-- For a Markov kernel `K` and initial probability measure `μ`, the joint distribution of
`history n` and coordinate `n + 1` is the composition-product of the prefix law and `lastK K n`. -/
lemma joint_eq {Y : Type*} [MeasurableSpace Y] (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) :
    let P := markovChainMeasure K μ
    P.map (fun z => (history n z, z (n + 1))) = P.map (history n) ⊗ₘ lastK K n := by
  let P := markovChainMeasure K μ
  let R := Preorder.frestrictLe (π := fun _ : ℕ => Y) n
  let r (h : ↥(Finset.Iic n) → Y) (i : Fin (n + 1)) :=
    h ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  let J (z : ℕ → Y) := (R z, z (n + 1))
  have hR : Measurable R := Preorder.measurable_frestrictLe _
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
  have hJ : Measurable J := hR.prodMk (measurable_pi_apply _)
  have hmap : Measurable (Prod.map r (id : Y → Y)) := (hr.comp measurable_fst).prodMk measurable_snd
  have he : P.map R ⊗ₘ markovLiftKernel K n = P.map J :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => Y) (κ := markovLiftKernel K) (μ₀ := μ)
  change P.map ((Prod.map r id) ∘ J) = P.map (r ∘ R) ⊗ₘ lastK K n
  rw [← Measure.map_map hmap hJ, ← he, ← Measure.map_map hr hR]
  exact rename_joint (P.map R) r hr (lastK K n)

end MathlibExt.Probability.MarkovChainFinitePaths
