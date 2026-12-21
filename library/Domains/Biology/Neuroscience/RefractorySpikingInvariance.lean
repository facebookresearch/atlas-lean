/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.NeuralComputability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Basic

import MathlibExt.Probability.FiniteMarkovChainConvergence

/-!
# Absolutely refractory spiking dynamics

`WantedExt.Biology.RefractorySpikingInvarianceWanted.spikeOf` and
`WantedExt.Biology.RefractorySpikingInvarianceWanted.jointDistribution` describe spike variables
and the joint mass of refractory states.
`WantedExt.Biology.RefractorySpikingInvarianceWanted.singleNeuronKernel`,
`WantedExt.Biology.RefractorySpikingInvarianceWanted.identityKernel`,
`WantedExt.Biology.RefractorySpikingInvarianceWanted.kernelComp`,
`WantedExt.Biology.RefractorySpikingInvarianceWanted.kernelPow`, and
`WantedExt.Biology.RefractorySpikingInvarianceWanted.fullKernel` describe transitions.
`WantedExt.Biology.RefractorySpikingInvarianceWanted.IsInvariantDistribution`,
`WantedExt.Biology.RefractorySpikingInvarianceWanted.IsIrreducible`, and
`WantedExt.Biology.RefractorySpikingInvarianceWanted.IsAperiodic` describe their distributional
and connectivity properties.

## Main results

The theorem
[`WantedExt.Biology.RefractorySpikingInvarianceWanted.target_distribution_invariant_under_refractory_spiking`](https://doi.org/10.1371/journal.pcbi.1002211)
states invariance, irreducibility, primitivity, uniqueness, marginal recovery, and convergence
for a positive normalized spike mass satisfying conditional log-odds with positive refractory
duration.

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211.
-/

@[expose] public section

namespace WantedExt.Biology.RefractorySpikingInvarianceWanted

def spikeOf {K τ : ℕ} (ζ : Fin K → Fin (τ + 1)) : Fin K → Bool :=
  fun k => decide (ζ k ≠ 0)

noncomputable def jointDistribution {K : ℕ} (p : (Fin K → Bool) → ℝ) (τ : ℕ)
    (ζ : Fin K → Fin (τ + 1)) : ℝ :=
  p (spikeOf ζ) / (τ : ℝ) ^ (∑ k, (spikeOf ζ k).toNat)

noncomputable def singleNeuronKernel {K : ℕ}
    (u : (Fin K → Bool) → Fin K → ℝ) (τ : ℕ) (k : Fin K)
    (ζ ζ' : Fin K → Fin (τ + 1)) : ℝ :=
  if Function.update ζ' k (ζ k) = ζ then
    let s := (ζ k).val
    let s' := (ζ' k).val
    let q := Real.sigmoid (u (spikeOf ζ) k - Real.log (τ : ℝ))
    if s = 0 ∨ s = 1 then
      if s' = τ then q else if s' = 0 then 1 - q else 0
    else
      if s' = s - 1 then 1 else 0
  else 0

def identityKernel {K τ : ℕ} (x y : Fin K → Fin (τ + 1)) : ℝ :=
  if x = y then 1 else 0

noncomputable def kernelComp {K τ : ℕ}
    (P Q : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (x z : Fin K → Fin (τ + 1)) : ℝ :=
  ∑ y, P x y * Q y z

noncomputable def kernelPow {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) :
    ℕ → (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ
  | 0 => identityKernel
  | n + 1 => kernelComp (kernelPow P n) P

noncomputable def fullKernel {K : ℕ}
    (u : (Fin K → Bool) → Fin K → ℝ) (τ : ℕ) :
    (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ :=
  List.foldl kernelComp identityKernel
    (List.ofFn (fun k : Fin K => singleNeuronKernel u τ k))

def IsInvariantDistribution {K τ : ℕ}
    (π : (Fin K → Fin (τ + 1)) → ℝ)
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) : Prop :=
  ∀ y, π y = ∑ x, π x * P x y

def IsIrreducible {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) : Prop :=
  ∀ x y, ∃ n, 0 < kernelPow P n x y

def IsAperiodic {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ x y, 0 < kernelPow P n x y

private lemma firing_probability {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ) (u : (Fin K → Bool) → Fin K → ℝ)
    (hp : ∀ z, 0 < p z)
    (hu : ∀ z k, u z k = Real.log
      (WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability p z k true /
        WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability p z k false))
    (z : Fin K → Bool) (k : Fin K) :
    Real.sigmoid (u z k - Real.log (τ : ℝ)) =
      p (Function.update z k true) /
        (p (Function.update z k true) + (τ : ℝ) * p (Function.update z k false)) := by
  have ht : (0 : ℝ) < τ := by exact_mod_cast hτ
  have ha := hp (Function.update z k true)
  have hb := hp (Function.update z k false)
  have hd : p (Function.update z k true) + p (Function.update z k false) ≠ 0 :=
    ne_of_gt (add_pos ha hb)
  rw [hu, WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability,
    WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability,
    div_div_div_cancel_right₀ hd, Real.sigmoid, neg_sub, Real.exp_sub,
    Real.exp_log ht, Real.exp_log (div_pos ha hb)]
  field_simp

private lemma spike_weight_sum (τ : ℕ) (hτ : 0 < τ) (b : Bool) :
    ∑ s : Fin (τ + 1),
      (if decide (s ≠ 0) = b then ((τ : ℝ) ^ b.toNat)⁻¹ else 0) = 1 := by
  have ht : (τ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hτ)
  cases b with
  | false => simp
  | true =>
    calc
      ∑ s : Fin (τ + 1),
          (if decide (s ≠ 0) = true then ((τ : ℝ) ^ Bool.toNat true)⁻¹ else 0)
          = ∑ s : Fin (τ + 1), ((τ : ℝ)⁻¹ - if s = 0 then (τ : ℝ)⁻¹ else 0) := by
            apply Finset.sum_congr rfl
            intro s _
            by_cases hs : s = 0 <;> simp [hs]
      _ = (τ : ℝ) * (τ : ℝ)⁻¹ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        push_cast
        ring
      _ = 1 := mul_inv_cancel₀ ht

private lemma joint_marginal {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ) (z : Fin K → Bool) :
    p z = ∑ ζ : Fin K → Fin (τ + 1),
      (if spikeOf ζ = z then jointDistribution p τ ζ else 0) := by
  classical
  have hfactor (ζ : Fin K → Fin (τ + 1)) :
      (if spikeOf ζ = z then jointDistribution p τ ζ else 0) =
        p z * ∏ k, (if decide (ζ k ≠ 0) = z k then ((τ : ℝ) ^ (z k).toNat)⁻¹ else 0) := by
    by_cases h : spikeOf ζ = z
    · simp only [h, ite_true, jointDistribution, div_eq_mul_inv]
      congr 1
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro k _
      have hk : decide (ζ k ≠ 0) = z k := congrFun h k
      simp [hk]
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, decide (ζ k ≠ 0) ≠ z k := by
        simpa only [spikeOf, funext_iff, not_forall] using h
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [ite_eq_right hk]), mul_zero]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (k : Fin K) (s : Fin (τ + 1)) =>
    if decide (s ≠ 0) = z k then ((τ : ℝ) ^ (z k).toNat)⁻¹ else 0)]
  simp only [spike_weight_sum τ hτ, Finset.prod_const_one, mul_one]

private lemma joint_normalized {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ) (hp : ∑ z, p z = 1) :
    ∑ ζ : Fin K → Fin (τ + 1), jointDistribution p τ ζ = 1 := by
  classical
  rw [← hp]
  simp_rw [joint_marginal τ hτ p]
  rw [Finset.sum_comm]
  simp

private lemma joint_positive {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ) (hp : ∀ z, 0 < p z)
    (ζ : Fin K → Fin (τ + 1)) : 0 < jointDistribution p τ ζ := by
  exact div_pos (hp _) (pow_pos (by exact_mod_cast hτ) _)

private lemma single_nonnegative {K : ℕ} (τ : ℕ)
    (u : (Fin K → Bool) → Fin K → ℝ) (k : Fin K)
    (ζ ζ' : Fin K → Fin (τ + 1)) : 0 ≤ singleNeuronKernel u τ k ζ ζ' := by
  unfold singleNeuronKernel
  split
  · dsimp
    split
    · split
      · exact Real.sigmoid_nonneg _
      · split
        · exact sub_nonneg.mpr (Real.sigmoid_le_one _)
        · exact le_rfl
    · split <;> norm_num
  · exact le_rfl

private lemma spike_update {K τ : ℕ} (ζ : Fin K → Fin (τ + 1)) (k : Fin K)
    (s : Fin (τ + 1)) :
    spikeOf (Function.update ζ k s) = Function.update (spikeOf ζ) k (decide (s ≠ 0)) := by
  classical
  funext j
  by_cases h : j = k <;> simp [spikeOf, h]

private lemma joint_update {K τ : ℕ} (p : (Fin K → Bool) → ℝ)
    (ζ : Fin K → Fin (τ + 1)) (k : Fin K) (s : Fin (τ + 1)) :
    jointDistribution p τ (Function.update ζ k s) =
      p (Function.update (spikeOf ζ) k (decide (s ≠ 0))) /
        ((τ : ℝ) ^ (∑ j ∈ Finset.univ.erase k, (spikeOf ζ j).toNat) *
          (τ : ℝ) ^ (decide (s ≠ 0)).toNat) := by
  classical
  rw [jointDistribution, spike_update]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), Function.update_self, pow_add]
  congr 3
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma sum_coordinate {K τ : ℕ} (f : (Fin K → Fin (τ + 1)) → ℝ)
    (ζ : Fin K → Fin (τ + 1)) (k : Fin K)
    (hf : ∀ x, Function.update ζ k (x k) ≠ x → f x = 0) :
    ∑ x, f x = ∑ s : Fin (τ + 1), f (Function.update ζ k s) := by
  classical
  have hinj : Function.Injective (Function.update ζ k) := by
    intro a b h
    simpa using congrFun h k
  symm
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hf x
  intro h
  apply hx
  exact Finset.mem_image.mpr ⟨x k, Finset.mem_univ _, h⟩

private lemma invariant_comp {K τ : ℕ}
    (π : (Fin K → Fin (τ + 1)) → ℝ)
    (P Q : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (hP : IsInvariantDistribution π P) (hQ : IsInvariantDistribution π Q) :
    IsInvariantDistribution π (kernelComp P Q) := by
  have hP' : Matrix.vecMul π (Matrix.of P) = π := by
    funext y
    exact (hP y).symm
  have hQ' : Matrix.vecMul π (Matrix.of Q) = π := by
    funext y
    exact (hQ y).symm
  intro z
  change π z = (Matrix.vecMul π (Matrix.of P * Matrix.of Q)) z
  rw [← Matrix.vecMul_vecMul, hP', hQ']

private lemma invariant_identity {K τ : ℕ}
    (π : (Fin K → Fin (τ + 1)) → ℝ) : IsInvariantDistribution π identityKernel := by
  intro y
  simp [identityKernel]

private lemma invariant_sweep {K τ : ℕ}
    (p : (Fin K → Bool) → ℝ) (u : (Fin K → Bool) → Fin K → ℝ)
    (h : ∀ k, IsInvariantDistribution (jointDistribution p τ) (singleNeuronKernel u τ k)) :
    IsInvariantDistribution (jointDistribution p τ) (fullKernel u τ) := by
  have hf (L : List ((Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ))
      (hL : ∀ P ∈ L, IsInvariantDistribution (jointDistribution p τ) P)
      (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
      (hP : IsInvariantDistribution (jointDistribution p τ) P) :
      IsInvariantDistribution (jointDistribution p τ) (L.foldl kernelComp P) := by
    induction L generalizing P with
    | nil => exact hP
    | cons Q L ih =>
      exact ih (fun R hR => hL R (List.mem_cons_of_mem Q hR))
        (kernelComp P Q) (invariant_comp _ _ _ hP (hL Q (List.mem_cons_self)))
  apply hf _ _ _ (invariant_identity _)
  intro P hP
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
  exact h k

private lemma countdown_stationary (τ : ℕ) (hτ : 0 < τ) (a b q : ℝ)
    (hq : (a + b) * q = b) (v : Fin (τ + 1)) :
    (if v = 0 then a else b) =
      ∑ s : Fin (τ + 1), (if s = 0 then a else b) *
        (if s.val = 0 ∨ s.val = 1 then
          if v.val = τ then q else if v.val = 0 then 1 - q else 0
        else if v.val = s.val - 1 then 1 else 0) := by
  classical
  let e := if v.val = τ then q else if v.val = 0 then 1 - q else 0
  let s₁ : Fin (τ + 1) := ⟨1, by omega⟩
  have hsplit (s : Fin (τ + 1)) :
      (if s = 0 then a else b) *
        (if s.val = 0 ∨ s.val = 1 then
          if v.val = τ then q else if v.val = 0 then 1 - q else 0
        else if v.val = s.val - 1 then 1 else 0) =
      (if s = 0 then a * e else 0) + (if s = s₁ then b * e else 0) +
        (if 2 ≤ s.val ∧ v.val + 1 = s.val then b else 0) := by
    by_cases h0 : s.val = 0
    · have hz : s = 0 := Fin.ext h0
      subst s
      have hn : (0 : Fin (τ + 1)) ≠ s₁ := by
        intro h
        have := congrArg Fin.val h
        simp [s₁] at this
      simp [e, hn]
    · by_cases h1 : s.val = 1
      · have hz : s = s₁ := Fin.ext h1
        subst s
        have hn : s₁ ≠ 0 := by intro h; have := congrArg Fin.val h; simp [s₁] at this
        simp [s₁, hn, e]
      · have h2 : 2 ≤ s.val := by omega
        have hz : s ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have ho : s ≠ s₁ := fun h => h1 (congrArg Fin.val h)
        have hpred : v.val = s.val - 1 ↔ v.val + 1 = s.val := by omega
        simp [hz, ho, h0, h1, h2, hpred]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hv0 : v.val = 0
  · have hz : v = 0 := Fin.ext hv0
    have hvτ : v.val ≠ τ := by omega
    have htail : ∑ s : Fin (τ + 1), (if 2 ≤ s.val ∧ v.val + 1 = s.val then b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      have h : ¬ (2 ≤ s.val ∧ v.val + 1 = s.val) := by omega
      simp [h]
    rw [htail]
    have he : e = 1 - q := by dsimp [e]; rw [ite_eq_right hvτ, ite_eq_left hv0]
    rw [ite_eq_left hz, he]
    nlinarith [hq]
  · by_cases hvτ : v.val = τ
    · have hz : v ≠ 0 := fun h => hv0 (congrArg Fin.val h)
      have htail : ∑ s : Fin (τ + 1), (if 2 ≤ s.val ∧ v.val + 1 = s.val then b else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        have h : ¬ (2 ≤ s.val ∧ v.val + 1 = s.val) := by have := s.isLt; omega
        simp [h]
      rw [htail]
      simp only [hz, ite_false, e, hvτ, ite_true, add_zero]
      nlinarith [hq]
    · let t : Fin (τ + 1) := ⟨v.val + 1, by have := v.isLt; omega⟩
      have hz : v ≠ 0 := fun h => hv0 (congrArg Fin.val h)
      have htail : ∑ s : Fin (τ + 1), (if 2 ≤ s.val ∧ v.val + 1 = s.val then b else 0) = b := by
        rw [Finset.sum_eq_single t]
        · simp [t, show 2 ≤ v.val + 1 by omega]
        · intro s _ hs
          have h : ¬ (2 ≤ s.val ∧ v.val + 1 = s.val) := by
            intro h
            apply hs
            exact Fin.ext h.2.symm
          simp [h]
        · simp
      rw [htail]
      simp [hz, e, hv0, hvτ]

private lemma single_invariant {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ) (u : (Fin K → Bool) → Fin K → ℝ)
    (hp : ∀ z, 0 < p z)
    (hu : ∀ z k, u z k = Real.log
      (WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability p z k true /
        WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability p z k false))
    (k : Fin K) : IsInvariantDistribution (jointDistribution p τ) (singleNeuronKernel u τ k) := by
  classical
  intro ζ
  let C := (τ : ℝ) ^ (∑ j ∈ Finset.univ.erase k, (spikeOf ζ j).toNat)
  let A := p (Function.update (spikeOf ζ) k false)
  let B := p (Function.update (spikeOf ζ) k true)
  let a := A / C
  let b := B / (C * τ)
  let q := B / (B + τ * A)
  have ht : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hC : C ≠ 0 := ne_of_gt (pow_pos ht _)
  have hA : 0 < A := hp _
  have hB : 0 < B := hp _
  have hden : B + τ * A ≠ 0 := ne_of_gt (add_pos hB (mul_pos ht hA))
  have hbal : (a + b) * q = b := by
    dsimp [a, b, q]
    field_simp [hC, ht.ne', hden]
    ring
  have hweight (s : Fin (τ + 1)) :
      jointDistribution p τ (Function.update ζ k s) = if s = 0 then a else b := by
    rw [joint_update]
    by_cases hs : s = 0 <;> simp [hs, a, b, A, B, C]
  have hq (s : Fin (τ + 1)) :
      Real.sigmoid (u (spikeOf (Function.update ζ k s)) k - Real.log (τ : ℝ)) = q := by
    rw [firing_probability τ hτ p u hp hu]
    simp [spike_update, q, B, A]
  have hkernel (s : Fin (τ + 1)) :
      singleNeuronKernel u τ k (Function.update ζ k s) ζ =
        if s.val = 0 ∨ s.val = 1 then
          if (ζ k).val = τ then q else if (ζ k).val = 0 then 1 - q else 0
        else if (ζ k).val = s.val - 1 then 1 else 0 := by
    simp only [singleNeuronKernel, Function.update_self, ite_true]
    rw [hq]
  rw [sum_coordinate _ ζ k (fun x hx => by simp [singleNeuronKernel, hx])]
  simp_rw [hweight, hkernel]
  have hζ : jointDistribution p τ ζ = if ζ k = 0 then a else b := by
    simpa using hweight (ζ k)
  rw [hζ]
  exact countdown_stationary τ hτ a b q hbal (ζ k)

private lemma countdown_row_sum (τ : ℕ) (hτ : 0 < τ) (q : ℝ) (s : Fin (τ + 1)) :
    ∑ v : Fin (τ + 1),
      (if s.val = 0 ∨ s.val = 1 then
        if v.val = τ then q else if v.val = 0 then 1 - q else 0
      else if v.val = s.val - 1 then 1 else 0) = 1 := by
  classical
  by_cases hs : s.val = 0 ∨ s.val = 1
  · simp only [hs, ite_true]
    let t : Fin (τ + 1) := ⟨τ, by omega⟩
    have hsplit (v : Fin (τ + 1)) :
        (if v.val = τ then q else if v.val = 0 then 1 - q else 0) =
          (if v = t then q else 0) + (if v = 0 then 1 - q else 0) := by
      by_cases h : v.val = τ
      · have ht : v = t := Fin.ext h
        have hz : v ≠ 0 := by
          intro hz
          have he := congrArg Fin.val hz
          simp only [Fin.val_zero] at he
          omega
        rw [ite_eq_left h, ite_eq_left ht, ite_eq_right hz, add_zero]
      · have ht : v ≠ t := fun ht => h (congrArg Fin.val ht)
        have hz : v.val = 0 ↔ v = 0 := by
          constructor
          · intro h
            exact Fin.ext h
          · exact congrArg Fin.val
        simp only [h, ite_false, ht, zero_add, hz]
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib]
  · simp only [hs, ite_false]
    let t : Fin (τ + 1) := ⟨s.val - 1, by have := s.isLt; omega⟩
    have he (v : Fin (τ + 1)) : v.val = s.val - 1 ↔ v = t := by
      constructor
      · intro h
        exact Fin.ext h
      · exact congrArg Fin.val
    simp_rw [he]
    simp

private lemma coordinate_agrees_symm {K τ : ℕ} (x y : Fin K → Fin (τ + 1)) (k : Fin K) :
    Function.update x k (y k) = y ↔ Function.update y k (x k) = x := by
  constructor <;> intro h <;> funext j
  · by_cases hj : j = k
    · simp [hj]
    · have he := congrFun h j
      simpa [hj] using he.symm
  · by_cases hj : j = k
    · simp [hj]
    · have he := congrFun h j
      simpa [hj] using he.symm

private lemma single_row_sum {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (u : (Fin K → Bool) → Fin K → ℝ) (k : Fin K) (x : Fin K → Fin (τ + 1)) :
    ∑ y, singleNeuronKernel u τ k x y = 1 := by
  classical
  rw [sum_coordinate _ x k]
  · have he (s : Fin (τ + 1)) :
        Function.update (Function.update x k s) k (x k) = x := by simp
    simp only [singleNeuronKernel, he, ite_true, Function.update_self]
    exact countdown_row_sum τ hτ _ (x k)
  · intro y hy
    have h : Function.update y k (x k) ≠ x := by
      exact fun h => hy ((coordinate_agrees_symm x y k).mpr h)
    simp [singleNeuronKernel, h]

private lemma kernel_pow_eq {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) (n : ℕ)
    (x y : Fin K → Fin (τ + 1)) :
    kernelPow P n x y = (Matrix.of P ^ n) x y := by
  induction n generalizing x y with
  | zero => simp [kernelPow, identityKernel, Matrix.one_apply]
  | succ n ih =>
    rw [kernelPow, pow_succ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [ih]; rfl

private lemma sweep_stochastic {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (u : (Fin K → Bool) → Fin K → ℝ) :
    fullKernel u τ ∈ Matrix.rowStochastic ℝ (Fin K → Fin (τ + 1)) := by
  have hid : identityKernel (K := K) (τ := τ) =
      (1 : Matrix (Fin K → Fin (τ + 1)) (Fin K → Fin (τ + 1)) ℝ) := by
    funext x y
    simp [identityKernel, Matrix.one_apply]
  have hf (L : List ((Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ))
      (hL : ∀ P ∈ L, P ∈ Matrix.rowStochastic ℝ (Fin K → Fin (τ + 1)))
      (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
      (hP : P ∈ Matrix.rowStochastic ℝ (Fin K → Fin (τ + 1))) :
      L.foldl kernelComp P ∈ Matrix.rowStochastic ℝ (Fin K → Fin (τ + 1)) := by
    induction L generalizing P with
    | nil => exact hP
    | cons Q L ih =>
      exact ih (fun R hR => hL R (List.mem_cons_of_mem Q hR))
        (kernelComp P Q) ((Matrix.rowStochastic ℝ _).mul_mem hP (hL Q List.mem_cons_self))
  refine hf _ ?_ _ ?_
  · intro P hP
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
    exact Matrix.mem_rowStochastic_iff_sum.mpr ⟨single_nonnegative τ u k, single_row_sum τ hτ u k⟩
  · rw [hid]
    exact (Matrix.rowStochastic ℝ _).one_mem

private def allowed (τ : ℕ) (s t : Fin (τ + 1)) : Prop :=
  if s.val = 0 ∨ s.val = 1 then t.val = τ ∨ t.val = 0 else t.val = s.val - 1

private lemma single_positive {K : ℕ} (τ : ℕ)
    (u : (Fin K → Bool) → Fin K → ℝ) (k : Fin K)
    (x : Fin K → Fin (τ + 1)) (s : Fin (τ + 1)) (hs : allowed τ (x k) s) :
    0 < singleNeuronKernel u τ k x (Function.update x k s) := by
  classical
  have he : Function.update (Function.update x k s) k (x k) = x := by simp
  simp only [singleNeuronKernel, he, ite_true, Function.update_self]
  unfold allowed at hs
  by_cases hl : (x k).val = 0 ∨ (x k).val = 1
  · simp only [hl, ite_true] at hs ⊢
    rcases hs with hs | hs
    · rw [ite_eq_left hs]
      exact Real.sigmoid_pos _
    · split
      · exact Real.sigmoid_pos _
      · exact sub_pos.mpr (Real.sigmoid_lt_one _)
  · simp only [hl, ite_false] at hs ⊢
    rw [ite_eq_left hs]
    exact zero_lt_one

private lemma comp_nonnegative {K τ : ℕ}
    (P Q : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) :
    ∀ x y, 0 ≤ kernelComp P Q x y := by
  intro x y
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hP x z) (hQ z y)

private lemma comp_positive {K τ : ℕ}
    (P Q : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (x y z : Fin K → Fin (τ + 1)) (hxy : 0 < P x y) (hyz : 0 < Q y z) :
    0 < kernelComp P Q x z := by
  exact lt_of_lt_of_le (mul_pos hxy hyz)
    (Finset.single_le_sum (fun w _ => mul_nonneg (hP x w) (hQ w z)) (Finset.mem_univ y))

private lemma update_list_apply {K τ : ℕ} (L : List (Fin K))
    (w y : Fin K → Fin (τ + 1)) (j : Fin K) :
    (L.foldl (fun v k => Function.update v k (y k)) w) j =
      if j ∈ L then y j else w j := by
  classical
  induction L generalizing w with
  | nil => simp
  | cons k L ih =>
    rw [List.foldl_cons, ih]
    by_cases hj : j = k <;> by_cases hL : j ∈ L <;> simp [hj, hL]

private lemma support_fold {K : ℕ} (τ : ℕ)
    (u : (Fin K → Bool) → Fin K → ℝ) (L : List (Fin K)) (hL : L.Nodup)
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (x w y : Fin K → Fin (τ + 1)) (hxw : 0 < P x w)
    (ha : ∀ k ∈ L, allowed τ (w k) (y k)) :
    0 < (L.map (singleNeuronKernel u τ)).foldl kernelComp P x
      (L.foldl (fun v k => Function.update v k (y k)) w) := by
  classical
  induction L generalizing P w with
  | nil => exact hxw
  | cons k L ih =>
    have hn := List.nodup_cons.mp hL
    have hstep := single_positive τ u k w (y k) (ha k List.mem_cons_self)
    apply ih hn.2 (kernelComp P (singleNeuronKernel u τ k))
      (comp_nonnegative _ _ hP (single_nonnegative τ u k))
      (Function.update w k (y k))
      (comp_positive _ _ hP (single_nonnegative τ u k) x w _ hxw hstep)
    intro j hj
    have hjk : j ≠ k := by intro h; subst j; exact hn.1 hj
    simpa [hjk] using ha j (List.mem_cons_of_mem k hj)

private lemma sweep_positive {K : ℕ} (τ : ℕ)
    (u : (Fin K → Bool) → Fin K → ℝ) (x y : Fin K → Fin (τ + 1))
    (ha : ∀ k, allowed τ (x k) (y k)) : 0 < fullKernel u τ x y := by
  classical
  let L := List.ofFn (fun k : Fin K => k)
  have hL : L.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have he : L.map (singleNeuronKernel u τ) =
      List.ofFn (fun k : Fin K => singleNeuronKernel u τ k) := by
    simp only [L, List.map_ofFn, Function.comp_def]
  have hw : L.foldl (fun v k => Function.update v k (y k)) x = y := by
    funext j
    rw [update_list_apply]
    simp [L]
  have hp : ∀ v w : Fin K → Fin (τ + 1), 0 ≤ identityKernel v w := by
    intro v w
    simp only [identityKernel]
    split <;> norm_num
  have hh := support_fold τ u L hL identityKernel hp x x y
    (by simp [identityKernel]) (fun k _ => ha k)
  simpa only [he, hw, fullKernel] using hh

private lemma pow_nonnegative {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) : ∀ x y, 0 ≤ kernelPow P n x y := by
  induction n with
  | zero => intro x y; simp only [kernelPow, identityKernel]; split <;> norm_num
  | succ n ih => exact comp_nonnegative _ _ ih hP

private lemma path_positive {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (f : ℕ → Fin K → Fin (τ + 1)) (n : ℕ)
    (hf : ∀ t, t < n → 0 < P (f t) (f (t + 1))) :
    0 < kernelPow P n (f 0) (f n) := by
  induction n with
  | zero => simp [kernelPow, identityKernel]
  | succ n ih =>
    exact comp_positive _ _ (pow_nonnegative P hP n) hP _ (f n) _
      (ih (fun t ht => hf t (Nat.lt_succ_of_lt ht))) (hf n (Nat.lt_succ_self n))

private def down {K τ : ℕ} (x : Fin K → Fin (τ + 1)) (n : ℕ) :
    Fin K → Fin (τ + 1) := fun k => ⟨(x k).val - n, by have := (x k).isLt; omega⟩

private lemma down_allowed {K τ : ℕ} (x : Fin K → Fin (τ + 1)) (n : ℕ) (k : Fin K) :
    allowed τ (down x n k) (down x (n + 1) k) := by
  unfold allowed down
  dsimp
  split <;> omega

private def up {K τ : ℕ} (y : Fin K → Fin (τ + 1)) (n : ℕ) :
    Fin K → Fin (τ + 1) := fun k =>
  ⟨if (y k).val = 0 ∨ n < (y k).val then 0 else τ - (n - (y k).val), by split <;> omega⟩

private lemma up_allowed {K : ℕ} (τ : ℕ)
    (y : Fin K → Fin (τ + 1)) (n : ℕ) (hn : n < τ) (k : Fin K) :
    allowed τ (up y n k) (up y (n + 1) k) := by
  unfold allowed up
  dsimp
  have hy := (y k).isLt
  split_ifs <;> omega

private lemma kernel_pow_add {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) (m n : ℕ)
    (x y : Fin K → Fin (τ + 1)) :
    kernelPow P (m + n) x y = kernelComp (kernelPow P m) (kernelPow P n) x y := by
  simp only [kernel_pow_eq, kernelComp]
  rw [pow_add, Matrix.mul_apply]

private lemma sweep_power_positive {K : ℕ} (τ : ℕ) (hτ : 0 < τ)
    (u : (Fin K → Bool) → Fin K → ℝ) (n : ℕ) (hn : τ + τ ≤ n)
    (x y : Fin K → Fin (τ + 1)) :
    0 < kernelPow (fullKernel u τ) n x y := by
  have hP : ∀ v w, 0 ≤ fullKernel u τ v w := (sweep_stochastic τ hτ u).1
  have hdown := path_positive _ hP (down x) (n - τ) (fun t _ =>
    sweep_positive τ u _ _ (down_allowed x t))
  have hup := path_positive _ hP (up y) τ (fun t ht =>
    sweep_positive τ u _ _ (up_allowed τ y t ht))
  have hd0 : down x 0 = x := by funext k; apply Fin.ext; simp [down]
  have hdτ : down x (n - τ) = 0 := by
    funext k
    apply Fin.ext
    have := (x k).isLt
    change (x k).val - (n - τ) = 0
    omega
  have hu0 : up y 0 = 0 := by
    funext k
    apply Fin.ext
    change (if (y k).val = 0 ∨ 0 < (y k).val then 0 else τ - (0 - (y k).val)) = 0
    split_ifs <;> omega
  have huτ : up y τ = y := by
    funext k
    apply Fin.ext
    have := (y k).isLt
    simp only [up]
    split_ifs <;> omega
  rw [hd0, hdτ] at hdown
  rw [hu0, huτ] at hup
  have he : n = (n - τ) + τ := by omega
  rw [he, kernel_pow_add]
  exact comp_positive _ _ (pow_nonnegative _ hP (n - τ))
    (pow_nonnegative _ hP τ) x 0 y hdown hup

/-- **Invariance of the target distribution under absolutely refractory spiking dynamics.**
Let `K` neurons have spike vectors `z : Fin K → Bool`, let `τ` be a positive integer
(`hτ : 0 < τ`), and let `p` be a mass function on spike vectors with `p z > 0` for every `z` and
`∑ z, p z = 1`. Let the membrane potentials `u` satisfy the neural computability condition:
`u z k` is the logarithm of the ratio of the conditional masses of `z k = 1` and `z k = 0` under
`p`, the other coordinates of `z` held fixed. Each neuron has an internal state
`ζ k ∈ {0, …, τ}`, and `spikeOf ζ` is the spike vector with `z k = 1` iff `ζ k ≠ 0` (that is,
`ζ k ≥ 1`). The joint law is `jointDistribution p τ ζ = p(spikeOf ζ) / τ^#{k : ζ k ≠ 0}`. The
single-neuron operator `T^k` changes only `ζ k`: from `{0, 1}` it moves to `τ` with probability
`σ(u(z)_k - log τ)`, where `z = spikeOf ζ`, and otherwise to `0`; from `≥ 2` it counts down
deterministically by one. Then each `T^k` preserves the joint law; the sweep
`T = T^K ∘ ⋯ ∘ T^1` is irreducible and aperiodic and preserves the joint law, which is its only
invariant probability distribution; the joint law's marginal on the spike variables is `p`; and
from every initial state `x`, the `n`-step law of `T` converges to the joint law, and its marginal
on the spike variables to `p`, as `n → ∞`. Aperiodicity is stated as primitivity (all
large-step transition probabilities positive).

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211. -/
public theorem target_distribution_invariant_under_refractory_spiking
    (K τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ)
    (u : (Fin K → Bool) → Fin K → ℝ)
    (hpositive : ∀ x, 0 < p x)
    (hnormalized : ∑ x : Fin K → Bool, p x = 1)
    (hNCC : ∀ z k, u z k = Real.log
      (WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
        p z k true /
        WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
        p z k false)) :
    (∀ k, IsInvariantDistribution (jointDistribution p τ)
      (singleNeuronKernel u τ k)) ∧
    IsIrreducible (fullKernel u τ) ∧
    IsAperiodic (fullKernel u τ) ∧
    IsInvariantDistribution (jointDistribution p τ) (fullKernel u τ) ∧
    (∀ π', (∀ x, 0 ≤ π' x) → ∑ x, π' x = 1 →
      IsInvariantDistribution π' (fullKernel u τ) →
      π' = jointDistribution p τ) ∧
    (∀ z, p z = ∑ ζ,
      (if spikeOf ζ = z then jointDistribution p τ ζ else 0)) ∧
    (∀ x ζ, Filter.Tendsto (fun n => kernelPow (fullKernel u τ) n x ζ)
      Filter.atTop (nhds (jointDistribution p τ ζ))) ∧
    (∀ x z, Filter.Tendsto
      (fun n => ∑ ζ,
        (if spikeOf ζ = z then kernelPow (fullKernel u τ) n x ζ else 0))
      Filter.atTop (nhds (p z)))
    := by
  classical
  have hsingle := single_invariant τ hτ p u hpositive hNCC
  have hfull := invariant_sweep p u hsingle
  have hP := sweep_stochastic τ hτ u
  have hpos := sweep_power_positive τ hτ u
  have hprim : (Matrix.of (fullKernel u τ)).IsPrimitive := by
    refine ⟨hP.1, τ + τ, by omega, ?_⟩
    intro x y
    rw [← kernel_pow_eq]
    exact hpos (τ + τ) le_rfl x y
  have hπ0 : ∀ x, 0 ≤ jointDistribution p τ x :=
    fun x => (joint_positive τ hτ p hpositive x).le
  have hπ1 := joint_normalized τ hτ p hnormalized
  have hstat : Matrix.vecMul (jointDistribution p τ) (Matrix.of (fullKernel u τ)) =
      jointDistribution p τ := by
    funext y
    exact (hfull y).symm
  have hconv : ∀ x ζ, Filter.Tendsto (fun n => kernelPow (fullKernel u τ) n x ζ)
      Filter.atTop (nhds (jointDistribution p τ ζ)) := by
    intro x ζ
    simpa only [kernel_pow_eq] using
      MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply
        (P := Matrix.of (fullKernel u τ)) hP hprim hπ0 hπ1 hstat x ζ
  refine ⟨hsingle, ?_, ?_, hfull, ?_, joint_marginal τ hτ p, hconv, ?_⟩
  · intro x y
    exact ⟨τ + τ, hpos (τ + τ) le_rfl x y⟩
  · exact ⟨τ + τ, hpos⟩
  · intro π' _ hπ1' hstat'
    have he : Matrix.vecMul π' (Matrix.of (fullKernel u τ)) = π' := by
      funext y
      exact (hstat' y).symm
    exact (MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique
      (P := Matrix.of (fullKernel u τ)) hP hprim hπ0 hπ1 hstat hπ1' he).symm
  · intro x z
    rw [joint_marginal τ hτ p z]
    apply tendsto_finsetSum
    intro ζ _
    by_cases hζ : spikeOf ζ = z
    · simpa only [hζ, ite_true] using hconv x ζ
    · simp only [hζ, ite_false]
      exact tendsto_const_nhds

end WantedExt.Biology.RefractorySpikingInvarianceWanted
