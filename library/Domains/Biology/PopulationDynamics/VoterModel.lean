/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local rates for voter model perturbations

A configuration assigns a Boolean spin to each site. The sites can be integer lattice points
in any dimension. The local formulas use only addition and a finite set of displacements.
We treat a perturbation at a fixed parameter, with no assumption on how the local rule varies
with that parameter. The results concern rates, not the construction of a stochastic process.

The formulas follow the setting of the ATLAS page on two-dimensional voter model perturbations
(`af_32c06e21755289b58c0f8015`). The identities and the injectivity result are derived here.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.VoterModel

noncomputable section

section Rates

variable {V : Type*} [Add V] (N : Finset V) (p : V → ℝ) (ξ : V → Bool) (x : V)

/-- The local frequency of spin `j` at `x` sums the weights `p v` of the displacements
`v ∈ N` with spin `j` at `x + v`. Only the weights on `N` are used. For a probability
kernel they are nonnegative and sum to one; the formula also admits signed weights. -/
def frequency (j : Bool) : ℝ :=
  ∑ v ∈ N, if ξ (x + v) = j then p v else 0

/-- For weights of total mass one on the finite neighbourhood, the two local frequencies
sum to one at every site of every binary configuration. -/
theorem frequency_add_frequency (hp : ∑ v ∈ N, p v = 1) :
    frequency N p ξ x false + frequency N p ξ x true = 1 := by
  unfold frequency
  rw [← Finset.sum_add_distrib, ← hp]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases ξ (x + v) <;> simp

/-- Nonnegative weights on the finite neighbourhood give nonnegative local frequencies. -/
theorem frequency_nonneg (j : Bool) (hp : ∀ v ∈ N, 0 ≤ p v) : 0 ≤ frequency N p ξ x j := by
  refine Finset.sum_nonneg fun v hv => ?_
  split
  · exact hp v hv
  · exact le_rfl

/-- With weight `1 / |N|` on each displacement, the local frequency is the proportion of
neighbours of the specified spin. Both expressions are zero for the empty neighbourhood,
using division by zero equal to zero. -/
theorem frequency_uniform (j : Bool) :
    frequency N (fun _ => 1 / (N.card : ℝ)) ξ x j =
      ((N.filter fun v => ξ (x + v) = j).card : ℝ) / N.card := by
  rw [frequency, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Complementing every spin interchanges the two frequencies for any weights. -/
theorem frequency_compl (j : Bool) :
    frequency N p (fun y => !(ξ y)) x (!j) = frequency N p ξ x j := by
  simp [frequency]

/-- The voter flip rate at `x` is the local frequency of the spin opposite to the one at `x`.
For a probability kernel this is the chance of copying an unlike neighbour at a unit clock ring. -/
def voterRate : ℝ := frequency N p ξ x (!(ξ x))

/-- The voter flip rate is unchanged under global spin complementation. -/
theorem voterRate_compl : voterRate N p (fun y => !(ξ y)) x = voterRate N p ξ x :=
  frequency_compl N p ξ x (!(ξ x))

/-- Both constant configurations have zero voter flip rate at every site for any weights. -/
@[simp] theorem voterRate_const (i : Bool) : voterRate N p (fun _ => i) x = 0 := by
  cases i <;> simp [voterRate, frequency]

variable (ε : ℝ) (g : Bool → (↥N → Bool) → ℝ)

/-- At a fixed parameter `ε`, add to the voter flip rate `ε` times the local rule `g`
evaluated at the target spin and the pattern of spins at the translated displacements in `N`.
The rule may depend on `ε`. The expression represents a spin-flip rate only when nonnegative. -/
def perturbedRate : ℝ :=
  voterRate N p ξ x + ε * g (!(ξ x)) (fun v => ξ (x + v.val))

/-- A local rule invariant under simultaneous complementation of target and pattern gives
complement-invariant perturbed rates for all weights and parameters. -/
theorem perturbedRate_compl (hg : ∀ j η, g (!j) (fun v => !(η v)) = g j η) :
    perturbedRate N p (fun y => !(ξ y)) x ε g = perturbedRate N p ξ x ε g := by
  unfold perturbedRate
  rw [voterRate_compl, hg (!(ξ x)) (fun v => ξ (x + v.val))]

/-- At a nonzero parameter the perturbed rate at any site of a constant configuration of
spin `i` vanishes exactly when the rule for the opposite spin vanishes on the constant
pattern of spin `i`. -/
theorem perturbedRate_const_eq_zero_iff (i : Bool) (hε : ε ≠ 0) :
    perturbedRate N p (fun _ => i) x ε g = 0 ↔ g (!i) (fun _ => i) = 0 := by
  simp [perturbedRate, hε]

end Rates

/-- On sites with an additive identity, if the finite neighbourhood excludes zero, the
perturbed rates at the origin over all binary configurations determine the whole local rule
for any fixed weights and nonzero parameter. -/
theorem perturbedRate_injective {V : Type*} [AddZeroClass V] (N : Finset V) (p : V → ℝ)
    (ε : ℝ) (hN : 0 ∉ N) (hε : ε ≠ 0) :
    Function.Injective (fun g ξ => perturbedRate N p ξ 0 ε g) := by
  classical
  intro g g' h
  funext j η
  -- Prescribe the pattern independently of the spin at the origin.
  let ξ : V → Bool := fun v => if hv : v ∈ N then η ⟨v, hv⟩ else !j
  have hx : (!(ξ 0)) = j := by simp [ξ, hN]
  have hη : (fun v : ↥N => ξ (0 + v.val)) = η := by
    funext v
    simp [ξ, v.property]
  have heq : perturbedRate N p ξ 0 ε g = perturbedRate N p ξ 0 ε g' := congrFun h ξ
  unfold perturbedRate at heq
  rw [hx, hη] at heq
  exact mul_left_cancel₀ hε (add_left_cancel heq)

/-- If the finite neighbourhood contains zero, different local rules can give identical
perturbed rates at every site in every binary configuration. This holds for any weights
and any parameter on sites with an additive identity. -/
theorem exists_invisible_rule {V : Type*} [AddZeroClass V] (N : Finset V) (p : V → ℝ)
    (ε : ℝ) (hN : 0 ∈ N) :
    ∃ g : Bool → (↥N → Bool) → ℝ, g ≠ 0 ∧
      ∀ ξ x, perturbedRate N p ξ x ε g = voterRate N p ξ x := by
  -- A flip never targets the current spin, which the pattern now records at offset zero.
  refine ⟨fun j η => if η ⟨0, hN⟩ = j then 1 else 0, ?_, ?_⟩
  · intro heq
    have := congrFun (congrFun heq true) (fun _ => true)
    simp at this
  · intro ξ x
    cases hx : ξ x <;> simp [perturbedRate, hx]

end

end Domains.Biology.PopulationDynamics.VoterModel
