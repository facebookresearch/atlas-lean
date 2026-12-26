/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ComputationalMechanics
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Causal states are prescient

For a stationary finite-alphabet process with finitely many causal states, the causal state
is a sufficient statistic of the past for predicting the future: every finite past block and
finite future block are conditionally independent given the causal state.

## Main results

* `WantedExt.Dynamics.CausalStatesPrescient.causalStates_prescient`: the conditional mutual
  information of the finite past and future blocks given the causal state vanishes.

## References

* C. R. Shalizi and J. P. Crutchfield, *Computational mechanics: Pattern and prediction,
  structure and simplicity*, arXiv:cond-mat/9907176v2 (2000), §V, p. 13, Theorem 1,
  eqs. (42)–(43), and Corollary 1, eq. (44) (finite-block conditional-independence
  consequence), https://arxiv.org/abs/cond-mat/9907176v2; journal edition *Journal of
  Statistical Physics* 104 (2001), no. 3–4, 817–879 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Dynamics.CausalStatesPrescient

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Dynamics.ComputationalMechanics

private theorem map_mass {Ω T D : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure Ω) (p : PMF T) (F : Ω → T)
    (hF : Measurable F) (hp : ∀ t, p t = μ (F ⁻¹' {t})) (f : T → D)
    (hf : Measurable f) (d : D) : (p.map f) d = μ ((f ∘ F) ⁻¹' {d}) := by
  have he : p.toMeasure = μ.map F := Measure.ext_of_singleton fun t => by
    rw [PMF.toMeasure_apply_singleton p t (measurableSet_singleton t),
      Measure.map_apply hF (measurableSet_singleton t), hp]
  rw [← PMF.toMeasure_apply_singleton (p.map f) d (measurableSet_singleton d),
    ← PMF.toMeasure_map f p hf, he, Measure.map_map hf hF,
    Measure.map_apply (hf.comp hF) (measurableSet_singleton d)]

private theorem consistent_fiber {S : Type*} [MeasurableSpace S] (μ : Measure (ℤ → S))
    (κ : Kernel (Past S) (Future S)) (hcons : PredictiveConsistent S μ κ)
    (hpast : Measurable fun x : ℤ → S => fun i : {t : ℤ // t < 0} => x i.val)
    (q : CausalStates S κ) (A : Set (Past S)) (B : Set (Future S))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hq : ∀ z ∈ A, Quotient.mk (causalSetoid S κ) z = q) :
    μ {x | (fun i => x i.val) ∈ A ∧ (fun j => x j.val) ∈ B} =
      κ q.out B * μ {x | (fun i => x i.val) ∈ A} := by
  let split : (ℤ → S) → Past S × Future S := fun x => (fun i => x i.val, fun j => x j.val)
  have hs : Measurable split :=
    hpast.prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val)
  have hk : Set.EqOn (fun z => κ z B) (fun _ => κ q.out B) A := by
    intro z hz
    have he : κ z = κ q.out := Quotient.exact ((hq z hz).trans (Quotient.out_eq q).symm)
    exact congrArg (fun ν : Measure (Future S) => ν B) he
  calc
    μ {x | (fun i => x i.val) ∈ A ∧ (fun j => x j.val) ∈ B}
        = (μ.map split) (A ×ˢ B) := (Measure.map_apply hs (hA.prod hB)).symm
    _ = ∫⁻ z in A, κ z B ∂(μ.map split).fst := hcons A B hA hB
    _ = κ q.out B * (μ.map split).fst A := by
      rw [setLIntegral_congr_fun hA hk, lintegral_const, Measure.restrict_apply MeasurableSet.univ]
      simp only [Set.univ_inter]
    _ = κ q.out B * μ {x | (fun i => x i.val) ∈ A} := by
      rw [Measure.fst_apply hA, Measure.map_apply hs (hA.preimage measurable_fst)]
      rfl

/-- **Causal states are prescient.** Let `μ` be the law of a stationary process over a finite
alphabet `S` (stationarity as invariance under the one-step shift), with predictive kernel `κ`
consistent with `μ` and finitely many causal states. The causal states are the states of the
epsilon-machine `epsilonMachine κ`. For any past window `L` and future window
`M`, the joint law `p` of the length-`L` past block, the length-`M` future block and the causal
state (assuming the joint cylinder-state events fixing them are measurable and match `μ`)
satisfies `I(past; future | state) = 0`: the past block and the future block are
conditionally independent given the causal state, i.e. the causal state is a sufficient
statistic of the past for predicting the future. The finite windows are the Lean surrogate for
the semi-infinite past and future; the vanishing of `finiteConditionalMutualInformation` is the
Lean surrogate for sufficiency, via `finiteConditionalMutualInformation_eq_zero_iff`. The
hypothesis `_hprob` that `μ` is a probability measure is the source's; the proof does not use it.

Source: C. R. Shalizi and J. P. Crutchfield, *Computational mechanics: Pattern and prediction,
structure and simplicity*, arXiv:cond-mat/9907176v2 (2000), §V, p. 13, Theorem 1, eqs. (42)–(43),
and Corollary 1, eq. (44) (finite-block conditional-independence consequence),
https://arxiv.org/abs/cond-mat/9907176v2; journal edition *Journal of Statistical Physics* 104
(2001), no. 3–4, 817–879 (not read; unverified). -/
public theorem causalStates_prescient {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure (ℤ → S)) [_hprob : IsProbabilityMeasure μ]
    (hstat : MeasurePreserving (fun x : ℤ → S => fun i => x (i + 1)) μ μ)
    (κ : Kernel (Past S) (Future S)) (hcons : PredictiveConsistent S μ κ)
    [Fintype (CausalStates S κ)] (L M : ℕ)
    (p : PMF ((Fin L → S) × (Fin M → S) × CausalStates S κ))
    (hmeas : ∀ (u : Fin L → S) (v : Fin M → S) (q : CausalStates S κ), MeasurableSet
      {x : ℤ → S | (∀ i : Fin L, x (-1 - (i.val : ℤ)) = u i) ∧
        (∀ j : Fin M, x (j.val : ℤ) = v j) ∧
        Quotient.mk (causalSetoid S κ) (fun e : {t : ℤ // t < 0} => x e.val) = q})
    (hp : ∀ (u : Fin L → S) (v : Fin M → S) (q : CausalStates S κ), p (u, v, q) = μ
      {x : ℤ → S | (∀ i : Fin L, x (-1 - (i.val : ℤ)) = u i) ∧
        (∀ j : Fin M, x (j.val : ℤ) = v j) ∧
        Quotient.mk (causalSetoid S κ) (fun e : {t : ℤ // t < 0} => x e.val) = q}) :
    finiteConditionalMutualInformation p = 0
    := by
  classical
  have hpast : Measurable fun x : ℤ → S => fun i : {t : ℤ // t < 0} => x i.val :=
    Measurable.of_eval fun i => by
      simpa only [Function.comp_def, sub_add_cancel] using
        (measurable_pi_apply (i.val - 1)).comp hstat.measurable
  let : MeasurableSpace (CausalStates S κ) := ⊤
  let : MeasurableSingletonClass (CausalStates S κ) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let F : (ℤ → S) → (Fin L → S) × (Fin M → S) × CausalStates S κ := fun x =>
    (fun i => x (-1 - (i.val : ℤ)), fun j => x (j.val : ℤ),
      Quotient.mk (causalSetoid S κ) (fun e => x e.val))
  have hF : Measurable F := measurable_to_countable fun x => by
    simpa only [F, Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Prod.mk.injEq, funext_iff] using hmeas (F x).1 (F x).2.1 (F x).2.2
  have hpF : ∀ t, p t = μ (F ⁻¹' {t}) := by
    rintro ⟨u, v, q⟩
    simpa only [F, Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Prod.mk.injEq, funext_iff] using hp u v q
  apply (finiteConditionalMutualInformation_eq_zero_iff p).2
  intro u v q
  let join : Past S → ℤ → S := fun z t =>
    if h : t < 0 then z ⟨t, h⟩ else q.out ⟨-1, by decide⟩
  have hj : Measurable join := Measurable.of_eval fun t => by
    by_cases h : t < 0
    · simpa only [join, dite_eq_left h] using measurable_pi_apply (⟨t, h⟩ : {t : ℤ // t < 0})
    · simpa only [join, dite_eq_right h] using
        (measurable_const : Measurable fun _ : Past S => q.out ⟨-1, by decide⟩)
  let state : Past S → CausalStates S κ := Quotient.mk (causalSetoid S κ)
  have hstate : Measurable state := by
    have he : state = (fun t => t.2.2) ∘ F ∘ join := by
      funext z
      congr 1
      funext i
      simp only [join, dite_eq_left i.property]
    rw [he]
    exact (measurable_snd.comp measurable_snd).comp (hF.comp hj)
  let A : Set (Past S) :=
    {z | (∀ i : Fin L, z ⟨-1 - (i.val : ℤ), by omega⟩ = u i) ∧ state z = q}
  let C : Set (Past S) := {z | state z = q}
  let B : Set (Future S) := {z | ∀ j : Fin M, z ⟨(j.val : ℤ), by omega⟩ = v j}
  have hA : MeasurableSet A := by
    change MeasurableSet ({z : Past S | ∀ i : Fin L,
      z ⟨-1 - (i.val : ℤ), by omega⟩ = u i} ∩ {z | state z = q})
    apply MeasurableSet.inter
    · simpa only [Set.preimage, Set.mem_singleton_iff, Set.iInter_ofPred] using
        (MeasurableSet.iInter fun i : Fin L => (measurableSet_singleton (u i)).preimage
          (measurable_pi_apply (⟨-1 - (i.val : ℤ), by omega⟩ : {t : ℤ // t < 0})))
    · exact (measurableSet_singleton q).preimage hstate
  have hC : MeasurableSet C := (measurableSet_singleton q).preimage hstate
  have hB : MeasurableSet B := by
    simpa only [B, Set.preimage, Set.mem_singleton_iff, Set.iInter_ofPred] using
      (MeasurableSet.iInter fun j : Fin M => (measurableSet_singleton (v j)).preimage
        (measurable_pi_apply (⟨(j.val : ℤ), by omega⟩ : {t : ℤ // 0 ≤ t})))
  have h_atom : p (u, v, q) = κ q.out B * μ {x | (fun i => x i.val) ∈ A} := by
    rw [hp u v q]
    convert consistent_fiber μ κ hcons hpast q A B hA hB (fun z hz => hz.2) using 1
    congr 1
    ext x
    simp only [A, B, state, Set.mem_ofPred_eq]
    tauto
  have h_ac : (p.map fun t => (t.1, t.2.2)) (u, q) =
      μ {x | (fun i => x i.val) ∈ A} := by
    convert map_mass μ p F hF hpF (fun t => (t.1, t.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (u, q) using 1
    congr 1
    ext x
    simp only [F, A, state, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
  have h_c : (p.map fun t => t.2.2) q = μ {x | (fun i => x i.val) ∈ C} := by
    convert map_mass μ p F hF hpF (fun t => t.2.2)
      (measurable_snd.comp measurable_snd) q using 1
    rfl
  have h_bc : (p.map fun t => t.2) (v, q) =
      κ q.out B * μ {x | (fun i => x i.val) ∈ C} := by
    rw [map_mass μ p F hF hpF Prod.snd measurable_snd (v, q)]
    convert consistent_fiber μ κ hcons hpast q C B hC hB (fun z hz => hz) using 1
    congr 1
    ext x
    simp only [F, B, C, state, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
    tauto
  rw [h_atom, h_ac, h_c, h_bc]
  ac_rfl

end WantedExt.Dynamics.CausalStatesPrescient
