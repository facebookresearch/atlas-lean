/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ThreeTypes.Mixture
public import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global balance on the three-state cycle

The incoming flux in one direction need not equal the outgoing flux in that direction.
After summing over all three directions the difference vanishes. Counts with no particle
available to move make no contribution.

## References

* Julien Barré, Bastien Fernandez and Grégoire Panel, *Slow-fast dynamics in stochastic
  Lotka–Volterra systems*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques
  61 (2025), 1878–1896, <https://doi.org/10.1214/24-aihp1467>, arXiv:2205.04370v1 (2022),
  Section 2.1, Proposition 2.1 and appendix (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ThreeTypes

open Finset ProbabilityTheory

/-- The unnormalized product of gamma ratios at a count vector. -/
def raw (a : ℝ) (x : Counts) := ∏ i, Real.Gamma (a + x i) / Real.Gamma ((x i : ℝ) + 1)

/-- Sum of the product weights on the grid of size `n`. -/
def normal (a : ℝ) (n : ℕ) := ∑ x ∈ grid n, raw a x

/-- The normalized product weights on counts of total size `n` for `a > 0`.
Only values on `grid n` are used. -/
def mass (a : ℝ) (n : ℕ) (x : Counts) := raw a x / normal a n

/-- For a positive switching rate the product weights are strictly positive. -/
theorem raw_pos {a : ℝ} (ha : 0 < a) (x : Counts) : 0 < raw a x :=
  prod_pos fun _ _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by positivity))

/-- For every population size the weights have positive sum when the switching rate is positive. -/
theorem normal_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < normal a n := by
  apply sum_pos (fun x _ => raw_pos ha x)
  exact ⟨Pi.single 0 n, by simp [grid, Pi.single_apply]⟩

/-- On the count grid the normalized gamma product for `a > 0` is the symmetric
Dirichlet–multinomial mass with all three parameters equal to `a`. -/
theorem mass_eq {a : ℝ} (ha : 0 < a) {n : ℕ} {x : Counts} (hx : x ∈ grid n) :
    mass a n x = dirichletMultinomialReal n (fun _ => a) x := by
  let c := (n.factorial : ℝ) * (Real.Gamma (3 * a) / Real.Gamma (3 * a + n)) / Real.Gamma a ^ 3
  have factor (y : Counts) (hy : y ∈ grid n) :
      dirichletMultinomialReal n (fun _ => a) y = c * raw a y := by
    have ht := (mem_piAntidiag.mp hy).1
    have hm : (Nat.multinomial univ y : ℝ) = (n.factorial : ℝ) / ∏ i, ((y i).factorial : ℝ) := by
      simpa [multinomialReal, ht] using multinomialReal_eq_factorial_div (p := fun _ => 1) ht
    have hs : ∑ _ : Fin 3, a = 3 * a := by simp
    rw [dirichletMultinomialReal, ite_eq_left ht, hm, dirichletMarginal, hs, ← Nat.cast_sum, ht]
    simp only [raw, c, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      Real.Gamma_nat_eq_factorial]
    simp only [div_eq_mul_inv]
    ring
  have hsum : c * normal a n = 1 := by
    rw [normal, mul_sum]
    exact (sum_congr rfl fun y hy => (factor y hy).symm).trans
      (sum_dirichletMultinomialReal (a := fun _ : Fin 3 => a) (fun _ => ha) n)
  rw [mass, div_eq_iff (normal_pos ha n).ne', factor x hx, mul_right_comm, hsum, one_mul]

/-- For `a > 0` the normalized weights sum to one. -/
theorem sum_mass {a : ℝ} (ha : 0 < a) (n : ℕ) : ∑ x ∈ grid n, mass a n x = 1 := by
  unfold mass
  rw [← sum_div]
  exact div_self (normal_pos ha n).ne'

/-- One individual in state `i`. -/
abbrev particle (i : Fin 3) : Counts := Pi.single i 1

/-- Move one particle from `i` to its cyclic successor. At an empty departure state the
rate vanishes, so the value of this totalized function is immaterial. -/
def transfer (x : Counts) (i : Fin 3) := x - particle i + particle (i + 1)

/-- Total jump rate from `i` in count coordinates for `a ≥ 0`. -/
def rate (a : ℝ) (x : Counts) (i : Fin 3) := (x i : ℝ) * (a + x (i + 1))

/-- The generator on functions of the counts, for the one-way cyclic dynamics at rate `a ≥ 0`. -/
def generator (a : ℝ) (f : Counts → ℝ) (x : Counts) :=
  ∑ i, rate a x i * (f (transfer x i) - f x)

/-- Adding a particle to a count vector on the size-`n` grid increases the total by one. -/
theorem add_particle {x : Counts} {n : ℕ} (hx : x ∈ grid n) (i : Fin 3) :
    x + particle i ∈ grid (n + 1) := by
  simpa [grid, particle, Pi.single_apply, sum_add_distrib] using (mem_piAntidiag.mp hx).1

/-- An occupied coordinate supplies one particle to remove. -/
theorem particle_le {x : Counts} {i : Fin 3} (hi : 0 < x i) : particle i ≤ x := by
  intro j
  by_cases hj : j = i
  · subst j; simpa [particle] using Nat.succ_le_of_lt hi
  · simp [particle, Pi.single_eq_of_ne hj]

/-- Removing a particle from an occupied coordinate is inverse to adding it. -/
theorem remove_add {x : Counts} {i : Fin 3} (hi : 0 < x i) : x - particle i + particle i = x :=
  tsub_add_cancel_of_le (particle_le hi)

/-- In fraction coordinates a move from an occupied state has increment
`(e_{i+1} - e_i) / n`. -/
theorem transfer_frac (n : ℕ) {x : Counts} {i : Fin 3} (hi : 0 < x i) (j : Fin 3) :
    frac n (transfer x i) j = frac n x j +
      ((particle (i + 1) j : ℝ) - particle i j) / n := by
  simp only [frac, transfer, Pi.add_apply, Pi.sub_apply, Nat.cast_add,
    Nat.cast_sub (particle_le hi j)]
  ring

/-- At positive population size, the count rate is the population times the departing
fraction times the per-particle rate. This identity holds for arbitrary real `a`. -/
theorem rate_frac (a : ℝ) {n : ℕ} (hn : 0 < n) (x : Counts) (i : Fin 3) :
    rate a x i = n * frac n x i * (a + n * frac n x (i + 1)) := by
  simp only [frac, rate, mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

/-- Removing one particle from an occupied state lowers the total population by one. -/
theorem remove_particle {x : Counts} {i : Fin 3} {n : ℕ} (hx : x ∈ grid (n + 1)) (hi : 0 < x i) :
    x - particle i ∈ grid n := by
  have h : ∑ k, (x - particle i + particle i) k = n + 1 := by
    rw [remove_add hi]
    exact (mem_piAntidiag.mp hx).1
  simpa [grid, particle, Pi.single_apply, sum_add_distrib] using h

private lemma raw_succ {a : ℝ} (ha : 0 < a) (x : Counts) (i : Fin 3) :
    raw a (x + particle i) * ((x + particle i) i : ℝ) = raw a x * (a + x i) := by
  let w := fun k : ℕ => Real.Gamma (a + k) / Real.Gamma ((k : ℝ) + 1)
  have h : (∏ j ∈ univ.erase i, w ((x + particle i) j)) = ∏ j ∈ univ.erase i, w (x j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [particle, Pi.single_eq_of_ne (ne_of_mem_erase hj)]
  change (∏ j, w ((x + particle i) j)) * _ = (∏ j, w (x j)) * _
  rw [← prod_erase_mul _ (fun j => w ((x + particle i) j)) (mem_univ i), h,
    ← prod_erase_mul _ (fun j => w (x j)) (mem_univ i), mul_assoc, mul_assoc]
  congr 1
  simp only [w, Pi.add_apply, particle, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
    ← add_assoc]
  rw [Real.Gamma_add_one (show a + (x i : ℝ) ≠ 0 by positivity),
    Real.Gamma_add_one (show (x i : ℝ) + 1 ≠ 0 by positivity)]
  field_simp

private lemma remove_sum {a : ℝ} (ha : 0 < a) (n : ℕ) (i : Fin 3) (g : Counts → ℝ) :
    ∑ x ∈ grid (n + 1), raw a x * (x i : ℝ) * g x =
      ∑ y ∈ grid n, raw a y * (a + y i) * g (y + particle i) := by
  rw [← sum_filter_of_ne (f := fun x : Counts => raw a x * (x i : ℝ) * g x)
    (p := fun x => 0 < x i) (by
      intro x _ h
      apply Nat.pos_of_ne_zero
      intro hx
      exact h (by simp [hx]))]
  symm
  refine sum_bij (fun y _ => y + particle i) (fun y hy => mem_filter.mpr
    ⟨add_particle hy i, by simp [particle]⟩) (fun _ _ _ _ h => add_right_cancel h) ?_ ?_
  · intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    exact ⟨_, remove_particle hx h, remove_add h⟩
  · intro y _
    rw [raw_succ ha]

private lemma incoming {a : ℝ} (ha : 0 < a) (n : ℕ) (i : Fin 3) (f : Counts → ℝ) :
    ∑ x ∈ grid (n + 1), raw a x * (x i : ℝ) * ((a + x (i + 1)) * f (transfer x i)) =
      ∑ x ∈ grid (n + 1), raw a x * (x (i + 1) : ℝ) * ((a + x i) * f x) := by
  rw [remove_sum ha n i (fun x => (a + x (i + 1)) * f (transfer x i)),
    remove_sum ha n (i + 1) (fun x => (a + x i) * f x)]
  refine sum_congr rfl fun x _ => ?_
  have hne : i + 1 ≠ i := (by decide : ∀ j : Fin 3, j + 1 ≠ j) i
  rw [transfer, add_tsub_cancel_right]
  simp only [Pi.add_apply, particle, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    add_zero]
  ring

/-- For `a > 0` the normalized gamma weights are invariant: the mean of the cyclic generator
is zero for every test on counts. No reverse transition is added. -/
theorem stationary {a : ℝ} (ha : 0 < a) (n : ℕ) (f : Counts → ℝ) :
    ∑ x ∈ grid n, mass a n x * generator a f x = 0 := by
  cases n with
  | zero => simp [grid, generator, rate]
  | succ n =>
    have step (i : Fin 3) :
        ∑ x ∈ grid (n + 1), raw a x * (rate a x i * (f (transfer x i) - f x)) =
          ∑ x ∈ grid (n + 1), raw a x * a * ((x (i + 1) : ℝ) - x i) * f x := by
      have h := incoming ha n i f
      rw [← sub_eq_zero, ← sum_sub_distrib] at h
      rw [← sub_eq_zero, ← sum_sub_distrib]
      apply Eq.trans _ h
      refine sum_congr rfl fun x _ => ?_
      unfold rate
      ring
    simp only [mass, div_mul_eq_mul_div, ← sum_div]
    suffices ∑ x ∈ grid (n + 1), raw a x * generator a f x = 0 by rw [this, zero_div]
    unfold generator
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [step]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [Fin.sum_univ_three]
    change raw a x * a * ((x 1 : ℝ) - x 0) * f x + raw a x * a * ((x 2 : ℝ) - x 1) * f x +
      raw a x * a * ((x 0 : ℝ) - x 2) * f x = 0
    ring

end Domains.Biology.PopulationDynamics.ThreeTypes
