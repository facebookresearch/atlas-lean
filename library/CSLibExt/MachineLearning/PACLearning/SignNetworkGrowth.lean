/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.NetworkGrowth
public import CSLibExt.MachineLearning.PACLearning.HalfspaceVCDim

/-!
# Growth bound for sign-activation networks

The network growth lemma behind Shalev-Shwartz and Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*,
Theorem 20.6: for a fixed architecture of affine-threshold
neurons and a sample size `m` larger than the fan-in at every
layer, the growth function of the network class is at most the
product of the per-neuron Sauer bounds, hence at most
`(e * m) ^ E` where `E` counts weights and biases. Layers are
adjacent only. A hidden neuron on Boolean inputs is a halfspace
precomposed with the `{0, 1}` embedding of the Boolean cube into
Euclidean space.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The `{0, 1}` embedding of the Boolean cube into Euclidean space. -/
noncomputable def boolEmbed (k : ℕ) : (Fin k → Bool) → EuclideanSpace ℝ (Fin k) :=
  fun y => (WithLp.equiv 2 (Fin k → ℝ)).symm (fun i => if y i then (1 : ℝ) else 0)

/-- The Boolean-cube embedding is injective. -/
theorem boolEmbed_injective (k : ℕ) : Function.Injective (boolEmbed k) := by
  intro y₁ y₂ h
  funext i
  have hi := congrFun (congrArg (WithLp.equiv 2 (Fin k → ℝ)) h) i
  simp only [boolEmbed, Equiv.apply_symm_apply] at hi
  cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp_all

/-- A threshold neuron on Boolean inputs: a halfspace precomposed
with the Boolean-cube embedding. -/
noncomputable def neuronClass (k : ℕ) : ConceptClass (Fin k → Bool) Bool :=
  precompClass (boolEmbed k) (halfspaceClass k)

/-- Neuron growth is at most halfspace growth at the same fan-in. -/
theorem growthFunctionVec_neuronClass_le (k m : ℕ) :
    growthFunctionVec (neuronClass k) m ≤
      growthFunctionVec (halfspaceClass k) m :=
  growthFunctionVec_precomp_le (boolEmbed_injective k) _ _

/-- Per-neuron Sauer bound at any capped sample size `j ≤ m`, as a
real inequality with the bound taken at `m`. -/
theorem growthFunctionVec_halfspaceClass_le_real (f j m : ℕ)
    (hjm : j ≤ m) (hf : f + 1 ≤ m) :
    (growthFunctionVec (halfspaceClass f) j : ℝ) ≤
      (Real.exp 1 * (m : ℝ) / (f + 1 : ℕ)) ^ (f + 1) := by
  by_cases hcase : f + 1 ≤ j
  · have hvc := halfspaceClass_vcDim f
    have h := growthFunction_le_exp_pow (halfspaceClass f) j (halfspaceClass_hasFiniteVCDim f)
      (by omega) (by omega)
    rw [hvc, ← growthFunctionVec_bool_eq] at h
    exact h.trans (by gcongr)
  · have h1 : (1 : ℝ) ≤ m / (f + 1 : ℕ) := (one_le_div (by positivity)).2 (by exact_mod_cast hf)
    have h2 : 2 ≤ Real.exp 1 * m / (f + 1 : ℕ) := by
      rw [mul_div_assoc]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc (growthFunctionVec (halfspaceClass f) j : ℝ)
        ≤ 2 ^ j := by exact_mod_cast (by simpa using growthFunctionVec_le_pow (halfspaceClass f) j)
      _ ≤ 2 ^ (f + 1) := pow_le_pow_right₀ one_le_two (by omega)
      _ ≤ _ := pow_le_pow_left₀ two_pos.le h2 _

/-- The type of activations after `i` layers: Euclidean inputs at
layer `0`, Boolean vectors afterwards. -/
@[reducible] def layerTy (d : ℕ) (w : ℕ → ℕ) : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin d)
  | i + 1 => Fin (w i) → Bool

/-- One neuron reading layer-`i` activations. -/
noncomputable def neuronAt (d : ℕ) (w : ℕ → ℕ) :
    (i : ℕ) → ConceptClass (layerTy d w i) Bool
  | 0 => halfspaceClass d
  | i + 1 => neuronClass (w i)

/-- Fan-in of a layer-`i` neuron. -/
def fanIn (d : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => d
  | i + 1 => w i

/-- A full layer: one neuron per output coordinate. -/
noncomputable def layerAt (d : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    ConceptClass (layerTy d w i) (layerTy d w (i + 1)) :=
  piClass (fun _ => neuronAt d w i)

/-- The trunk of the first `L + 1` layers. -/
noncomputable def trunk (d : ℕ) (w : ℕ → ℕ) :
    (L : ℕ) → ConceptClass (layerTy d w 0) (layerTy d w (L + 1))
  | 0 => layerAt d w 0
  | L + 1 => compClass (trunk d w L) (layerAt d w (L + 1))

/-- The class of sign-activation networks with hidden widths
`w 0, …, w (L - 1)` and one output neuron at layer `L`. -/
noncomputable def networkClass (d : ℕ) (w : ℕ → ℕ) : (L : ℕ) →
    ConceptClass (layerTy d w 0) Bool
  | 0 => neuronAt d w 0
  | L + 1 => compClass (trunk d w L) (neuronAt d w (L + 1))

/-- Per-neuron Sauer bound at layer `i`, capped sizes included. -/
theorem growthFunctionVec_neuronAt_le_real (d : ℕ) (w : ℕ → ℕ) (i j m : ℕ)
    (hjm : j ≤ m) (hf : fanIn d w i + 1 ≤ m) :
    (growthFunctionVec (neuronAt d w i) j : ℝ) ≤
      (Real.exp 1 * (m : ℝ) / (fanIn d w i + 1 : ℕ)) ^ (fanIn d w i + 1) := by
  cases i with
  | zero => exact growthFunctionVec_halfspaceClass_le_real _ _ _ hjm hf
  | succ i =>
    exact (Nat.cast_le.2 (growthFunctionVec_neuronClass_le _ _)).trans
      (growthFunctionVec_halfspaceClass_le_real _ _ _ hjm hf)

private theorem layerTy_card_succ (d : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    Fintype.card (layerTy d w (i + 1)) = 2 ^ w i := by
  simp only [layerTy]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Composing the trunk of the first `L + 1` layers with a class `C` on its
Boolean output whose codomain `β` is finite: the growth is at most that of
`C` at sample size `min m (2 ^ w L)` times the trunk growth at `m`. -/
private theorem growthFunctionVec_comp_trunk_le {β : Type} [Fintype β]
    (d : ℕ) (w : ℕ → ℕ) (L m : ℕ) (C : ConceptClass (layerTy d w (L + 1)) β) :
    growthFunctionVec (compClass (trunk d w L) C) m ≤
      growthFunctionVec C (min m (2 ^ w L)) * growthFunctionVec (trunk d w L) m := by
  have h := growthFunctionVec_comp_le_card (trunk d w L) C m
  rwa [layerTy_card_succ] at h

/-- Trunk growth is at most the product of the layer growths; each
layer after the first is capped by the cardinality of its Boolean
input type (natural-number assembly). -/
theorem growthFunctionVec_trunk_le (d : ℕ) (w : ℕ → ℕ) (L m : ℕ) :
    growthFunctionVec (trunk d w L) m ≤
      growthFunctionVec (layerAt d w 0) m *
        ∏ i ∈ Finset.range L,
          growthFunctionVec (layerAt d w (i + 1)) (min m (2 ^ w i)) := by
  induction L with
  | zero => simp [trunk]
  | succ L ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_comm _ (growthFunctionVec (layerAt d w (L + 1)) _)]
    exact (growthFunctionVec_comp_trunk_le d w L m _).trans (Nat.mul_le_mul_left _ ih)

private theorem growthFunctionVec_layerAt_le_real (d : ℕ) (w : ℕ → ℕ)
    (i j m : ℕ) (hjm : j ≤ m) (hf : fanIn d w i + 1 ≤ m) :
    ((growthFunctionVec (layerAt d w i) j : ℕ) : ℝ) ≤
      (((Real.exp 1 * (m : ℝ) / (fanIn d w i + 1 : ℕ)) ^
        (fanIn d w i + 1) : ℝ) ^ w i) := by
  have h := growthFunctionVec_pi_le (fun _ : Fin (w i) => neuronAt d w i) j
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact (by exact_mod_cast h : _ ≤ (growthFunctionVec (neuronAt d w i) j : ℝ) ^ w i).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (growthFunctionVec_neuronAt_le_real d w i j m hjm hf) _)

/-- Network growth is at most the product of the per-neuron Sauer
bounds, one factor per neuron (hidden layers contribute `w i`
factors at fan-in `fanIn d w i`; the output neuron one factor). -/
theorem growthFunctionVec_networkClass_le (d : ℕ) (w : ℕ → ℕ) (L m : ℕ)
    (hm : ∀ i, i ≤ L → fanIn d w i + 1 ≤ m) :
    (growthFunctionVec (networkClass d w L) m : ℝ) ≤
      (∏ i ∈ Finset.range L,
        ((Real.exp 1 * (m : ℝ) / (fanIn d w i + 1 : ℕ)) ^
          (fanIn d w i + 1)) ^ w i) *
      (Real.exp 1 * (m : ℝ) / (fanIn d w L + 1 : ℕ)) ^ (fanIn d w L + 1) := by
  cases L with
  | zero =>
    simp only [networkClass, Finset.range_zero, Finset.prod_empty, one_mul]
    exact growthFunctionVec_neuronAt_le_real d w 0 m m le_rfl (hm 0 le_rfl)
  | succ L =>
    refine (Nat.cast_le.2 ((growthFunctionVec_comp_trunk_le d w L m (neuronAt d w (L + 1))).trans
      (Nat.mul_le_mul_left _ (growthFunctionVec_trunk_le d w L m)))).trans ?_
    rw [mul_comm, mul_comm (growthFunctionVec (layerAt d w 0) m), Finset.prod_range_succ']
    simp only [Nat.cast_mul, Nat.cast_prod]
    gcongr with i hi
    · exact growthFunctionVec_layerAt_le_real d w (i + 1) _ m (min_le_left _ _)
        (hm _ (Nat.succ_le_succ (Finset.mem_range.1 hi).le))
    · exact growthFunctionVec_layerAt_le_real d w 0 m m le_rfl (hm 0 (Nat.zero_le _))
    · exact growthFunctionVec_neuronAt_le_real d w (L + 1) _ m (min_le_left _ _) (hm _ le_rfl)

/-- Number of neurons at layer `i` of an `L`-hidden-layer network. -/
def widthAt (w : ℕ → ℕ) (L i : ℕ) : ℕ := if i < L then w i else 1

/-- Total weights and biases of the architecture. -/
def paramCount (d : ℕ) (w : ℕ → ℕ) (L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (L + 1), (fanIn d w i + 1) * widthAt w L i

/-- Collapsed form: network growth is at most `(e * m) ^ E`. -/
theorem growthFunctionVec_networkClass_le_exp_pow (d : ℕ) (w : ℕ → ℕ)
    (L m : ℕ) (hm : ∀ i, i ≤ L → fanIn d w i + 1 ≤ m) :
    (growthFunctionVec (networkClass d w L) m : ℝ) ≤
      (Real.exp 1 * (m : ℝ)) ^ paramCount d w L := by
  have hb (i : ℕ) : Real.exp 1 * (m : ℝ) / (fanIn d w i + 1 : ℕ) ≤ Real.exp 1 * m :=
    div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left 1 _)
  have hpc : paramCount d w L =
      (∑ i ∈ Finset.range L, (fanIn d w i + 1) * w i) + (fanIn d w L + 1) := by
    rw [paramCount, Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => by
      rw [widthAt, ite_eq_left (Finset.mem_range.1 hi)]]
    simp [widthAt]
  rw [hpc, pow_add, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [pow_mul]
  refine (growthFunctionVec_networkClass_le d w L m hm).trans ?_
  gcongr <;> exact hb _

end Cslib.MachineLearning.PACLearning
