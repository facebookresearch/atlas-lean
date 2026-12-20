/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Configuration.ConfigSpace
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import MathlibExt.Analysis.SpecialFunctions.Softplus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The gene-type spin Ising mean-field equation

A site is active (`true`) or inactive (`false`). Dropping the quadratic fluctuations about a
trial activity `M` and using the annealed Barabási–Albert adjacency gives a finite Gibbs sum.
We evaluate that sum in two ways, keeping `M` fixed while varying the external field. Equating
the resulting expected activity to the trial activity gives the self-consistency equation.
The degree normalization is the equality used *in the approximation*, not an identity for every
finite realization of preferential attachment.
-/

@[expose] public section

open StatMech Real Finset

namespace GeneSpinIsing

/-- **Annealed mean-field Hamiltonian.** For `N` sites, an attachment count `m`, degrees `kᵢ`,
real coupling `J`, trial activity `M`, field `h`, and zero-one configuration `s`, put
`dᵢ = ∑ⱼ kᵢ kⱼ / (2mN)`. The energy after neglecting quadratic fluctuations is
`(JM²/2) ∑ᵢ dᵢ − JM ∑ᵢ dᵢ sᵢ − h ∑ᵢ sᵢ`. The two interaction sums have been combined by
symmetry of the annealed adjacency. Real division is total; the network application has `m,N > 0`.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, *A modified Ising model of
Barabási–Albert network with gene-type spins*, J. Math. Biol. 81 (2020), 769–798,
equations (4)–(9), doi:10.1007/s00285-020-01518-6. -/
noncomputable def meanFieldHamiltonian {N : ℕ} (m : ℕ) (k : Fin N → ℕ) (J M h : ℝ)
    (s : ConfigSpace (Fin N)) : ℝ :=
  let d (i : Fin N) := ∑ j, (k i : ℝ) * k j / (2 * m * N)
  J * M ^ 2 / 2 * (∑ i, d i) - J * M * (∑ i, d i * (if s i then 1 else 0)) -
    h * ∑ i, (if s i then 1 else 0 : ℝ)

/-- **Effective local fields.** For positive site and attachment counts `N,m`, natural degrees
`kᵢ` normalized by `∑ᵢ kᵢ = 2mN`, arbitrary real coupling `J`, trial activity `M` and field `h`,
and any zero-one configuration `s`, the annealed energy is `JM²mN − ∑ᵢ (h + JMkᵢ)sᵢ`.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, J. Math. Biol. 81 (2020),
769–798, equations (8)–(10), (13), doi:10.1007/s00285-020-01518-6. -/
theorem meanFieldHamiltonian_eq {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : Fin N → ℕ)
    (hk : ∑ i, (k i : ℝ) = 2 * m * N) (J M h : ℝ) (s : ConfigSpace (Fin N)) :
    meanFieldHamiltonian m k J M h s = J * M ^ 2 * m * N -
      ∑ i, (h + J * M * k i) * (if s i then 1 else 0) := by
  have hmass : (2 * (m : ℝ) * N) ≠ 0 := by positivity
  have row (i : Fin N) : (∑ j, (k i : ℝ) * k j / (2 * m * N)) = k i := by
    rw [← sum_div, ← mul_sum, hk]
    field_simp
  have split : (∑ i, (h + J * M * k i) * (if s i then 1 else 0)) =
      h * (∑ i, (if s i then 1 else 0 : ℝ)) + J * M * ∑ i, (k i : ℝ) *
        (if s i then 1 else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [meanFieldHamiltonian, row, hk, split]
  ring

/-- **Configuration partition function.** For `N` binary sites with degrees `kᵢ`, attachment
count `m`, and real parameters `β,J,M,h`, sum `exp(−β H(s))` over all `2ᴺ` configurations,
where `H` is the annealed mean-field Hamiltonian with trial activity `M`.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, J. Math. Biol. 81 (2020),
769–798, equation (11), doi:10.1007/s00285-020-01518-6. -/
noncomputable def partitionFunction {N : ℕ} (m : ℕ) (k : Fin N → ℕ) (β J M h : ℝ) : ℝ :=
  ∑ s : ConfigSpace (Fin N), exp (-β * meanFieldHamiltonian m k J M h s)

/-- **Factorization over binary sites.** For `N,m > 0`, degrees `kᵢ` with `∑ᵢ kᵢ = 2mN`,
and all real `β,J,M,h`, the configuration sum is the product of the one-site partition
functions `1 + exp(β(h + JMkᵢ))`, times the constant factor `exp(−βJM²mN)`.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, J. Math. Biol. 81 (2020),
769–798, equations (10)–(13), doi:10.1007/s00285-020-01518-6. -/
theorem partitionFunction_eq {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : Fin N → ℕ)
    (hk : ∑ i, (k i : ℝ) = 2 * m * N) (β J M h : ℝ) :
    partitionFunction m k β J M h = exp (-β * (J * M ^ 2 * m * N)) *
      ∏ i, (1 + exp (β * (h + J * M * k i))) := by
  let w (i : Fin N) (b : Bool) := exp (β * ((h + J * M * k i) * (if b then 1 else 0)))
  have term (s : ConfigSpace (Fin N)) : exp (-β * meanFieldHamiltonian m k J M h s) =
      exp (-β * (J * M ^ 2 * m * N)) * ∏ i, w i (s i) := by
    rw [meanFieldHamiltonian_eq hN hm k hk, show ∀ a b : ℝ, -β * (a - b) = -β * a + β * b
      from fun _ _ => by ring, exp_add, mul_sum, exp_sum]
  unfold partitionFunction
  simp_rw [term]
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin N => Bool) w]
  congr 1
  exact prod_congr rfl fun i _ => by simp [w, add_comm]

/-- **Gibbs mean of the active fraction.** At the trial value `M`, weight each zero-one
configuration by `exp(−β H(s))/Z` and average its active count `∑ᵢ sᵢ` per site. The formula
is defined for any natural `m,N`, any natural degree data and all real `β,J,M,h`; for `N = 0`
Lean's division convention gives zero.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, J. Math. Biol. 81 (2020),
769–798, equations (2), (11)–(12), doi:10.1007/s00285-020-01518-6. -/
noncomputable def meanActiveFraction {N : ℕ} (m : ℕ) (k : Fin N → ℕ) (β J M h : ℝ) : ℝ :=
  ((∑ s : ConfigSpace (Fin N), exp (-β * meanFieldHamiltonian m k J M h s) *
    ∑ i, (if s i then 1 else 0 : ℝ)) / partitionFunction m k β J M h) / N

private theorem logPartition_deriv_count {N : ℕ} (m : ℕ) (k : Fin N → ℕ) (β J M h : ℝ) :
    deriv (fun x => log (partitionFunction m k β J M x)) h =
      (β * ∑ s : ConfigSpace (Fin N), exp (-β * meanFieldHamiltonian m k J M h s) *
        ∑ i, (if s i then 1 else 0 : ℝ)) / partitionFunction m k β J M h := by
  let count (s : ConfigSpace (Fin N)) := ∑ i, (if s i then 1 else 0 : ℝ)
  have energy (x : ℝ) (s : ConfigSpace (Fin N)) : meanFieldHamiltonian m k J M x s =
      meanFieldHamiltonian m k J M 0 s - x * count s := by simp [meanFieldHamiltonian, count]
  have hz : HasDerivAt (partitionFunction m k β J M)
      (β * ∑ s : ConfigSpace (Fin N), exp (-β * meanFieldHamiltonian m k J M h s) * count s) h := by
    rw [mul_sum]
    apply HasDerivAt.fun_sum
    intro s _
    have hE : HasDerivAt (fun x => meanFieldHamiltonian m k J M x s) (-(count s)) h := by
      rw [funext (fun x => energy x s)]
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id h).mul_const (count s)).const_sub (meanFieldHamiltonian m k J M 0 s))
    simpa only [neg_mul_neg, mul_left_comm] using (hE.const_mul (-β)).exp
  exact (hz.log (ne_of_gt (show 0 < partitionFunction m k β J M h from
    sum_pos (fun _ _ => exp_pos _) univ_nonempty))).deriv

private theorem logPartition_deriv_sites {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : Fin N → ℕ)
    (hk : ∑ i, (k i : ℝ) = 2 * m * N) (β J M h : ℝ) :
    deriv (fun x => log (partitionFunction m k β J M x)) h =
      β * ∑ i, sigmoid (β * (h + J * M * k i)) := by
  have logZ (x : ℝ) : log (partitionFunction m k β J M x) =
      -β * (J * M ^ 2 * m * N) + ∑ i, softplus (β * (x + J * M * k i)) := by
    rw [partitionFunction_eq hN hm k hk, log_mul (exp_ne_zero _) (by positivity), log_exp,
      log_prod (fun _ _ => by positivity)]
    rfl
  simp_rw [logZ]
  apply HasDerivAt.deriv
  apply HasDerivAt.const_add
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (hasDerivAt_softplus (β * (h + J * M * k i))).comp h
    (((hasDerivAt_id h).add_const (J * M * k i)).const_mul β)
  rw [mul_comm β (sigmoid _)]
  simpa only [Function.comp_def, id_eq, mul_one] using hd

/-- **Expected active fraction for a prescribed trial activity.** For positive site and attachment
counts `N,m`, natural degrees with `∑ᵢ kᵢ = 2mN`, positive inverse temperature `β` and real
`J,M,h`, the Gibbs mean per site at trial activity `M` is `N⁻¹ ∑ᵢ sigmoid(β(h + JMkᵢ))`.
No fixed-point assumption on `M` is needed to compute this expectation.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, J. Math. Biol. 81 (2020),
769–798, equations (11)–(16), doi:10.1007/s00285-020-01518-6. -/
theorem meanActiveFraction_eq {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : Fin N → ℕ)
    (hk : ∑ i, (k i : ℝ) = 2 * m * N) {β : ℝ} (hβ : 0 < β) (J M h : ℝ) :
    meanActiveFraction m k β J M h = (∑ i, sigmoid (β * (h + J * M * k i))) / N := by
  have hd := (logPartition_deriv_count m k β J M h).symm.trans
    (logPartition_deriv_sites hN hm k hk β J M h)
  rw [mul_div_assoc] at hd
  exact congrArg (fun t : ℝ => t / N) (mul_left_cancel₀ hβ.ne' hd)

/-- **Mean-field equation for the gene-type spin Ising model on Barabási–Albert networks.**
For positive `N,m`, natural degrees `kᵢ` with `∑ᵢ kᵢ = 2mN` in the annealed approximation,
positive inverse temperature `β`, real field `h`, signed coupling `J` and trial activity `M`,
`M` equals the Gibbs mean of the active fraction if and only if it is the arithmetic mean of
`1/(1 + exp(−β(h + JMkᵢ)))`. Thus negative coupling reverses the sign of the interaction term;
this is the equation of the approximated model, not the finite interacting network's exact law.

Sources: J. Krishnan, R. Torabi, A. Schuppert and E. Di Napoli, *A modified Ising model of
Barabási–Albert network with gene-type spins*, J. Math. Biol. 81 (2020), 769–798,
equations (11)–(16), doi:10.1007/s00285-020-01518-6. -/
theorem meanFieldEquation {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : Fin N → ℕ)
    (hk : ∑ i, (k i : ℝ) = 2 * m * N) {β : ℝ} (hβ : 0 < β) (J M h : ℝ) :
    M = meanActiveFraction m k β J M h ↔
      M = (∑ i, 1 / (1 + exp (-(β * (h + J * M * k i))))) / N := by
  rw [meanActiveFraction_eq hN hm k hk hβ]
  simp only [sigmoid_def, one_div]

end GeneSpinIsing
