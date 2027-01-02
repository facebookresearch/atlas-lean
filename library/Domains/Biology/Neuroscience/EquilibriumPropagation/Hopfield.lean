/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.EquilibriumPropagation.Gradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Equilibrium propagation in a continuous Hopfield network

A single parameter sets both orientations of an edge. `weight_derivative` differentiates
with respect to this shared parameter, and `force` computes the negative state derivative.
`contrastive_update` gives the limit of the local learning rule for a squared output cost.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Neuroscience.EquilibriumPropagation

open Finset Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℝ → ℝ} {W : ι → ι → ℝ}

/-- **Hopfield energy.** The units have values `a`, activation `ρ`, weights `W` and biases `b`.
The interaction term counts the two orientations of each off-diagonal edge with weight `1/2`.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §2, Eq. (1) (not read; unverified). -/
def hopfieldEnergy (ρ : ℝ → ℝ) (W : ι → ι → ℝ) (b a : ι → ℝ) : ℝ :=
  (∑ k, a k ^ 2) / 2 - (∑ k, ∑ l ∈ univ.erase k, W k l * ρ (a k) * ρ (a l)) / 2 -
    ∑ k, b k * ρ (a k)

/-- **Tied weight.** Replace both entries `W i j` and `W j i` by `w` and leave the rest of
`W` unchanged.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §2, Eq. (1) (not read; unverified). -/
def tiedWeight (W : ι → ι → ℝ) (i j : ι) (w : ℝ) (k l : ι) : ℝ :=
  if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then w else W k l

-- Isolate all terms incident to one unit. The constant is independent of both that unit's
-- value and the weights on its incident edges.
private theorem energy_slice (ρ : ℝ → ℝ) (W : ι → ι → ℝ) (b a : ι → ℝ) (i : ι) :
    ∃ c : ℝ, ∀ A : ι → ι → ℝ, (∀ k l, A k l = A l k) →
      (∀ k ≠ i, ∀ l ≠ i, A k l = W k l) → ∀ x : ℝ,
      hopfieldEnergy ρ A b (Function.update a i x) =
        x ^ 2 / 2 - ((∑ l ∈ univ.erase i, A i l * ρ (a l)) + b i) * ρ x + c := by
  refine ⟨(∑ k ∈ univ.erase i, a k ^ 2) / 2 -
    (∑ k ∈ univ.erase i, ∑ l ∈ (univ.erase k).erase i, W k l * ρ (a k) * ρ (a l)) / 2 -
    ∑ k ∈ univ.erase i, b k * ρ (a k), ?_⟩
  intro A hA heq x
  let u := Function.update a i x
  have hu (k : ι) (hk : k ∈ univ.erase i) : u k = a k :=
    Function.update_of_ne (mem_erase.mp hk).1 _ _
  have hrow (k : ι) (hk : k ∈ univ.erase i) :
      ∑ l ∈ univ.erase k, A k l * ρ (u k) * ρ (u l) =
        A i k * ρ (a k) * ρ x + ∑ l ∈ (univ.erase k).erase i, W k l * ρ (a k) * ρ (a l) := by
    have hki := (mem_erase.mp hk).1
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hki.symm, mem_univ i⟩), hA k i, hu k hk,
      show u i = x from Function.update_self ..]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hli := (mem_erase.mp hl).1
    rw [heq k hki l hli, hu l (mem_erase.mpr ⟨hli, mem_univ l⟩)]
  have hfirst : ∑ l ∈ univ.erase i, A i l * ρ (u i) * ρ (u l) =
      ∑ l ∈ univ.erase i, A i l * ρ (a l) * ρ x := by
    refine sum_congr rfl fun l hl => ?_
    rw [hu l hl, show u i = x from Function.update_self .., mul_right_comm]
  change hopfieldEnergy ρ A b u = _
  unfold hopfieldEnergy
  rw [← add_sum_erase _ (fun k => u k ^ 2) (mem_univ i),
    ← add_sum_erase _ (fun k => ∑ l ∈ univ.erase k, A k l * ρ (u k) * ρ (u l)) (mem_univ i),
    ← add_sum_erase _ (fun k => b k * ρ (u k)) (mem_univ i), hfirst,
    sum_congr rfl hrow, sum_add_distrib, ← sum_mul,
    sum_congr rfl (fun k hk => congrArg (fun v : ℝ => v ^ 2) (hu k hk)),
    sum_congr rfl (fun k hk => congrArg (fun v => b k * ρ v) (hu k hk)),
    show u i = x from Function.update_self ..]
  ring

/-- **Hopfield force.** For a differentiable activation and symmetric weights, the negative
energy derivative in coordinate `i` is the input from the other units plus the bias, scaled by
`ρ' (a i)`, minus the leak `a i`.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §2, Eq. (8) (not read; unverified). -/
theorem force (hρ : Differentiable ℝ ρ) (hW : ∀ k l, W k l = W l k) (b a : ι → ℝ) (i : ι) :
    -(fderiv ℝ (hopfieldEnergy ρ W b) a (Pi.single i 1)) =
      deriv ρ (a i) * ((∑ l ∈ univ.erase i, W i l * ρ (a l)) + b i) - a i := by
  obtain ⟨c, hc⟩ := energy_slice ρ W b a i
  have hu : HasDerivAt (fun t => Function.update a i t) (Pi.single i 1) (a i) := by
    refine hasDerivAt_pi.mpr fun k => ?_
    by_cases h : k = i
    · subst k
      simpa using hasDerivAt_id' (a i)
    · simpa [Function.update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const (a i) (a k)
  have hd : Differentiable ℝ (hopfieldEnergy ρ W b) := by unfold hopfieldEnergy; fun_prop
  have h := (hd (Function.update a i (a i))).hasFDerivAt.comp_hasDerivAt (a i) hu
  rw [Function.update_eq_self, Function.comp_def, funext (hc W hW (fun _ _ _ _ => rfl))] at h
  have he := h.unique (((((hasDerivAt_id' (a i)).pow 2).div_const 2).sub
    ((hρ (a i)).hasDerivAt.const_mul ((∑ l ∈ univ.erase i, W i l * ρ (a l)) + b i))).add_const c)
  rw [he]
  ring

/-- **Derivative of a tied weight.** With symmetric `W` and `i ≠ j`, the energy at fixed units
has derivative `-ρ(a i) ρ(a j)` in the shared weight of `i` and `j`.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §3.3, Eqs. (22)–(24) (not read; unverified). -/
theorem weight_derivative (ρ : ℝ → ℝ) (hW : ∀ k l, W k l = W l k) (b a : ι → ℝ)
    {i j : ι} (hij : i ≠ j) : HasDerivAt (fun w => hopfieldEnergy ρ (tiedWeight W i j w) b a)
      (-(ρ (a i) * ρ (a j))) (W i j) := by
  obtain ⟨c, hc⟩ := energy_slice ρ W b a i
  have h (w : ℝ) : hopfieldEnergy ρ (tiedWeight W i j w) b a =
      a i ^ 2 / 2 - (w * ρ (a j) +
        (∑ l ∈ (univ.erase i).erase j, W i l * ρ (a l)) + b i) * ρ (a i) + c := by
    have hsym (k l : ι) : tiedWeight W i j w k l = tiedWeight W i j w l k := by
      simp only [tiedWeight, hW k l, and_comm, or_comm]
    have hrest (k : ι) (hk : k ≠ i) (l : ι) (hl : l ≠ i) : tiedWeight W i j w k l = W k l := by
      simp [tiedWeight, hk, hl]
    have he := hc _ hsym hrest (a i)
    rw [Function.update_eq_self, ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)] at he
    have heq : ∀ l ∈ (univ.erase i).erase j, tiedWeight W i j w i l * ρ (a l) =
        W i l * ρ (a l) := by
      intro l hl
      simp [tiedWeight, (mem_erase.mp hl).1, hij]
    rw [sum_congr rfl heq] at he
    simpa [tiedWeight] using he
  rw [funext h]
  have hd := (((((hasDerivAt_id' (W i j)).mul_const (ρ (a j))).add_const
    (∑ l ∈ (univ.erase i).erase j, W i l * ρ (a l))).add_const (b i)).mul_const (ρ (a i)))
  exact ((hd.const_sub (a i ^ 2 / 2)).add_const c).congr_deriv (by ring)

variable {S κ : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype κ]

/-- **Contrastive update for a symmetric Hopfield network.** Fix a distinct pair `i,j` and
vary only its shared weight, keeping the biases, input and target `d` fixed. The `C²` map `a`
gives all unit values from the state (in particular, it can append fixed input coordinates)
and `y` gives the outputs. With `C²` activation and outputs, and half the squared output error
as cost, let `u` be a local equilibrium branch at `W i j`. The change in the product of the
two activations divided by the influence tends, from either side of zero, to the negative
derivative of the free cost in the shared weight.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §2, Eqs. (1)–(3) and §3.3, Eqs. (22)–(24) (not read; unverified). -/
theorem contrastive_update (hρ : ContDiff ℝ 2 ρ) (hW : ∀ k l, W k l = W l k)
    (b : ι → ℝ) {i j : ι} (hij : i ≠ j) {a : S → ι → ℝ} {y : S → κ → ℝ}
    (ha : ContDiff ℝ 2 a) (hy : ContDiff ℝ 2 y) (d : κ → ℝ) :
    let E := fun q : ℝ × S => hopfieldEnergy ρ (tiedWeight W i j q.1) b (a q.2)
    let C := fun q : ℝ × S => (∑ k, (y q.2 k - d k) ^ 2) / 2
    ∀ u, IsBranch E C (W i j) u →
      let g := fun β => ρ (a (u (W i j, β)) i) * ρ (a (u (W i j, β)) j)
      Tendsto (fun β : ℝ => (g β - g 0) / β) (𝓝[≠] 0)
        (𝓝 (-deriv (fun w => C (w, u (w, 0))) (W i j))) := by
  intro E C u hu g
  have hE : ContDiff ℝ 2 E := by
    have hw (k l : ι) : ContDiff ℝ 2 (fun q : ℝ × S => tiedWeight W i j q.1 k l) := by
      unfold tiedWeight
      split <;> fun_prop
    unfold E hopfieldEnergy
    fun_prop
  have hC : ContDiff ℝ 2 C := by unfold C; fun_prop
  have hpart (β : ℝ) :
      fderiv ℝ (fun w => totalEnergy E C (w, β) (u (W i j, β))) (W i j) 1 = -g β := by
    rw [fderiv_apply_one_eq_deriv]
    exact ((weight_derivative ρ hW b (a (u (W i j, β))) hij).add_const
      (β * C (W i j, u (W i j, β)))).deriv
  have hlim := (gradient hE hC hu).2.1
  have h := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp hlim
  rw [← fderiv_apply_one_eq_deriv]
  refine h.neg.congr' (Eventually.of_forall fun β => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply, sub_apply,
    smul_eq_mul, hpart, div_eq_mul_inv]
  ring

end Domains.Biology.Neuroscience.EquilibriumPropagation
