/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ThreeTypes.Balance
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ComparablePaths
import Mathlib.Tactic.Positivity

/-!
# Irreducibility of the cyclic population chain

Every particle can reach its destination by moving forward around the cycle. Thus the
positive-rate graph is strongly connected for positive switching rate, and the normalized
product weights give the unique stationary probability row.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ThreeTypes

open Finset Matrix ProbabilityTheory Relation

/-- State space of the chain at a fixed population size. -/
abbrev State (n : ℕ) := ↥(grid n)

/-- The generator matrix, with each column obtained by testing the generator on the
indicator of the corresponding grid point. -/
def rates (a : ℝ) (n : ℕ) : Matrix (State n) (State n) ℝ :=
  Matrix.of fun x y => generator a (fun z => if z = y.val then 1 else 0) x.val

variable {n : ℕ} {a : ℝ}

private lemma transfer_mem (x : State n) (i : Fin 3) (hi : 0 < x.val i) :
    transfer x.val i ∈ grid n := by
  have h : ∑ k, (x.val - particle i + particle i) k = n := by
    rw [remove_add hi]
    exact (mem_piAntidiag.mp x.property).1
  simpa [grid, transfer, particle, Pi.single_apply, sum_add_distrib] using h

private lemma off_diagonal (x y : State n) (h : x ≠ y) :
    rates a n x y = ∑ i, if transfer x.val i = y.val then rate a x.val i else 0 := by
  simp [rates, generator, h, mul_ite]

/-- At nonnegative switching rates the matrix has nonnegative off-diagonal entries and
zero row sums, including at grid points with some empty states. -/
theorem isRateMatrix (ha : 0 ≤ a) (n : ℕ) : IsRateMatrix (rates a n) := by
  constructor
  · intro x y h
    rw [off_diagonal x y h]
    apply sum_nonneg
    intro i _
    unfold rate
    split <;> positivity
  · intro x
    have unit (z : Counts) (hz : z ∈ grid n) :
        ∑ y : State n, (if z = y.val then (1 : ℝ) else 0) = 1 := by
      rw [sum_coe_sort (grid n) (fun v => if z = v then (1 : ℝ) else 0)]
      exact sum_ite_eq_of_mem _ _ (fun _ => 1) hz
    simp only [rates, Matrix.of_apply, generator]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum, sum_sub_distrib, unit _ x.property]
    by_cases hi : x.val i = 0
    · simp [rate, hi]
    · rw [unit _ (transfer_mem x i (Nat.pos_of_ne_zero hi)), sub_self, mul_zero]

private def plus (i : Fin 3) (x : State n) : State (n + 1) :=
  ⟨x.val + particle i, add_particle x.property i⟩

private def Step (x y : State n) : Prop :=
  ∃ i, 0 < x.val i ∧ transfer x.val i = y.val

private lemma plus_step (k : Fin 3) {x y : State n} (h : Step x y) :
    Step (plus k x) (plus k y) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, lt_of_lt_of_le hi (Nat.le_add_right _ _), ?_⟩
  change transfer (x.val + particle k) i = y.val + particle k
  rw [← he, transfer, transfer, ← tsub_add_eq_add_tsub (particle_le hi), add_right_comm]

private lemma cycle_step (x : State n) (i : Fin 3) : Step (plus i x) (plus (i + 1) x) := by
  refine ⟨i, by simp [plus, particle], ?_⟩
  change transfer (x.val + particle i) i = _
  rw [transfer, add_tsub_cancel_right]
  rfl

private lemma decompose (x : State (n + 1)) : ∃ y : State n, ∃ i, x = plus i y := by
  have hx := (mem_piAntidiag.mp x.property).1
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (hx.trans_ne (Nat.succ_ne_zero n))
  have hp := Nat.pos_of_ne_zero hi
  exact ⟨⟨_, remove_particle x.property hp⟩, i, Subtype.ext (remove_add hp).symm⟩

private lemma connected (x y : State n) : ReflTransGen Step x y := by
  induction n with
  | zero =>
    have h (v : State 0) : v.val = 0 := by simpa [grid] using v.property
    rw [show x = y from Subtype.ext ((h x).trans (h y).symm)]
  | succ n ih =>
    obtain ⟨u, i, rfl⟩ := decompose x
    obtain ⟨v, j, rfl⟩ := decompose y
    have h : ReflTransGen Step (plus i u) (plus i v) :=
      ReflTransGen.lift (r := Step) (p := Step) (plus i)
        (fun _ _ hs => plus_step i hs) u v (ih u v)
    have cases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
    rcases cases i j with rfl | rfl | rfl
    · exact h
    · exact h.tail (cycle_step v i)
    · exact (h.tail (cycle_step v i)).tail (cycle_step v (i + 1))

/-- With `a > 0`, any two population counts of the same total communicate by a path of
strictly positive off-diagonal rates. -/
theorem irreducible (ha : 0 < a) (x y : State n) :
    ReflTransGen (fun u v => 0 < rates a n u v) x y := by
  refine ReflTransGen.mono (r := Step) ?_ x y (connected x y)
  rintro u v ⟨i, hi, he⟩
  have hne : u ≠ v := by
    intro h
    subst v
    have e := congrFun he i
    simp [transfer, particle] at e
    omega
  rw [off_diagonal u v hne]
  refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · unfold rate
    split <;> positivity
  · rw [ite_eq_left he, rate]
    positivity

/-- For a positive switching rate, the normalized gamma product is the unique probability
row annihilating the rate matrix of the finite chain. -/
theorem unique_stationary (ha : 0 < a) (n : ℕ) :
    let π := fun x : State n => mass a n x.val
    (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* rates a n = 0 ∧
    ∀ q : State n → ℝ, (∀ x, 0 ≤ q x) → ∑ x, q x = 1 → q ᵥ* rates a n = 0 → q = π := by
  intro π
  have hp (x : State n) : 0 ≤ π x := div_nonneg (raw_pos ha _).le (normal_pos ha _).le
  have ht : ∑ x, π x = 1 := (sum_coe_sort (grid n) (mass a n)).trans (sum_mass ha n)
  have hz : π ᵥ* rates a n = 0 := by
    funext y
    let f := fun z : Counts => if z = y.val then (1 : ℝ) else 0
    exact (sum_coe_sort (grid n) (fun z => mass a n z * generator a f z)).trans
      (stationary ha n f)
  have : Nonempty (State n) := ⟨⟨Pi.single 0 n, by simp [grid, Pi.single_apply]⟩⟩
  have hu := (isRateMatrix ha.le n).existsUnique_stationary_of_comparable_paths
    (fun x y => Or.inl (irreducible ha x y))
  exact ⟨hp, ht, hz, fun _ h₁ h₂ h₃ => hu.unique ⟨h₁, h₂, h₃⟩ ⟨hp, ht, hz⟩⟩

end Domains.Biology.PopulationDynamics.ThreeTypes
