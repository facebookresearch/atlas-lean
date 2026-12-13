/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-capacity and finite-source single-server queues

Two single-server queues whose number-in-system process is a continuous-time Markov chain on a
finite state space, given by its rate matrix.

* **M/M/1/K** (`mm1kRateMatrix K λ μ`): one server and a total capacity `K`, which counts the job
  in service. Arrival attempts come at rate `λ`, and those that find `K` jobs present are lost;
  services take exponential times of rate `μ`. On the states `0, 1, …, K`, the number of jobs
  present, the chain moves up at rate `λ` below `K` and down at rate `μ` above `0`.
* **M/M/1//N** (`finiteSourceRateMatrix N λ μ`): `N` machines, each failing at rate `λ` while up,
  and one repairer, who repairs one machine at a time at rate `μ`. On the states `0, 1, …, N`,
  the number of machines down, the chain moves up at rate `(N - n) λ` and down at rate `μ` above
  `0`.

The two matrices differ only in the upward rate.

## Main definitions

* `ProbabilityTheory.mm1kRateMatrix`: the matrix of the M/M/1/K queue, a rate matrix for
  `λ, μ ≥ 0`.
* `ProbabilityTheory.finiteSourceRateMatrix`: the matrix of the finite-source M/M/1//N queue, a
  rate matrix for `λ, μ ≥ 0`.
* `ProbabilityTheory.finiteBirthDeathQueueRateMatrices`: the two matrices together, the two
  queue models.

## Main results

* `isRateMatrix_mm1kRateMatrix`, `isRateMatrix_finiteSourceRateMatrix`: for `λ, μ ≥ 0` both
  matrices are rate matrices.
* `reflTransGen_mm1kRateMatrix`, `reflTransGen_finiteSourceRateMatrix`: for `λ, μ > 0` every
  state leads to every other state through transitions of positive rate, so both chains are
  irreducible.

## Implementation notes

The states are `Fin (K + 1)` and `Fin (N + 1)`, as in `finite_birth_death_stationary_law`. The
undocumented lemmas `mm1kRateMatrix_castSucc_succ`, `mm1kRateMatrix_succ_castSucc`,
`mm1kRateMatrix_self` and `mm1kRateMatrix_eq_zero`, and their `finiteSourceRateMatrix`
counterparts, give the upward, downward and diagonal entries and the vanishing of the other
entries. Of these, `…_eq_zero` is the band hypothesis of `finite_birth_death_stationary_law`, and
`…_succ_castSucc` gives its downward-rate hypothesis when `μ > 0`.

## References

* R. C. Larson and A. R. Odoni, *Urban Operations Research*, Prentice-Hall, 1981, numbering of the
  authors' online edition, 1997–99: §4.6.3 with (4.51a,b) and Figure 4.8, and §4.6 and §4.6.1
  (the single-server queue with finite capacity).
* I. Glaropoulos, *M/M/m systems with limited number of customers*, tutorial notes, KTH, 2012,
  exercise 6.6 and figure 1, pp. 1–2 (the finite-source queue).
-/

@[expose] public section

open Finset Matrix

namespace ProbabilityTheory

/-- **The M/M/1/K matrix.** For a natural number `K` and real numbers `λ` (`lam`) and `μ` (`mu`),
the matrix `Q` indexed by the states `0, 1, …, K` with `Q n (n + 1) = λ` for `n < K`,
`Q n (n - 1) = μ` for `1 ≤ n ≤ K`, `Q n n = -(λ 1{n < K} + μ 1{n ≥ 1})`, and every other entry
`0`.

The source's version: one operator and "a finite number of lines, K"; calls arriving as a
Poisson process, with negative exponential interarrival and service times of means `1/λ` and
`1/μ`; a caller who gets a busy signal "does not try again"; and the rates `λ_n = λ` for
`n = 0, 1, …, K - 1` and `μ_n = μ` for `n = 1, …, K`, both `0` otherwise.

Source: R. C. Larson and A. R. Odoni, *Urban Operations Research*, Prentice-Hall, 1981,
numbering of the authors' online edition, 1997–99 (the version read): §4.6.3 with equations
(4.51a,b) and Figure 4.8, and the assumptions of §4.6 and §4.6.1. -/
def mm1kRateMatrix (K : ℕ) (lam mu : ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun m n =>
    if (n : ℕ) = m + 1 then lam
    else if (m : ℕ) = n + 1 then mu
    else if m = n then -((if (m : ℕ) < K then lam else 0) + if 1 ≤ (m : ℕ) then mu else 0)
    else 0

/-- **The finite-source M/M/1//N matrix.** For a natural number `N` and real numbers `λ` (`lam`)
and `μ` (`mu`), the matrix `Q` indexed by the states `0, 1, …, N` with
`Q n (n + 1) = (N - n) λ` for `n < N`, `Q n (n - 1) = μ` for `1 ≤ n ≤ N`,
`Q n n = -((N - n) λ + μ 1{n ≥ 1})`, and every other entry `0`.

The source's version: `K` computers and a single repairman; each computer "breaks down after an
exponentially distributed time with parameter α", and a repair "takes an exponentially
distributed amount of time with parameter β", one computer at a time. In the states `S_i` of `i`
computers working, `i = 0, 1, …, K`, figure 1 has `S_i` move to `S_{i-1}` at rate `i α` and
`S_{i-1}` to `S_i` at rate `β`. With `N = K`, `λ = α`, `μ = β` and `i = N - n` these are the
transitions of `Q`.

Source: I. Glaropoulos, *M/M/m systems with limited number of customers*, tutorial notes, KTH,
2012, exercise 6.6 and figure 1 (pp. 1–2). -/
def finiteSourceRateMatrix (N : ℕ) (lam mu : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n =>
    if (n : ℕ) = m + 1 then ((N : ℝ) - m) * lam
    else if (m : ℕ) = n + 1 then mu
    else if m = n then -(((N : ℝ) - m) * lam + if 1 ≤ (m : ℕ) then mu else 0)
    else 0

/-- **Finite-capacity and finite-source single-server queue models.** For rates `λ` (`lam`) and
`μ` (`mu`), positive in the models, with mutually independent arrival and service processes in
the first model, mutually independent failure and repair clocks in the second, and fresh
independent clocks given the initial state, each of the two queues below is a continuous-time
Markov chain on a finite set of states, with any initial law, given by its rate matrix; this
declaration records the two rate matrices.

* **M/M/1/K** (first component): one server and total capacity `K ≥ 1`, which counts the job in
  service. Arrival attempts form a Poisson process of rate `λ`; an attempt that finds `K` jobs
  present is lost and does not return, and services are exponential of rate `μ`. On the states
  `0, 1, …, K`, the number of jobs present, the rate from `n` to `n + 1` is `λ` for
  `0 ≤ n ≤ K - 1` and the rate from `n` to `n - 1` is `μ` for `1 ≤ n ≤ K`: the matrix
  `mm1kRateMatrix K λ μ`.
* **M/M/1//N** (second component): `N ≥ 1` machines, each failing after an exponential time of
  rate `λ` while up, and one repairer who repairs one machine at a time in an exponential time
  of rate `μ`. On the states `0, 1, …, N`, the number of machines down including the one in
  repair, the rate from `n` to `n + 1` is `(N - n) λ` for `0 ≤ n ≤ N - 1` and the rate from `n`
  to `n - 1` is `μ` for `1 ≤ n ≤ N`: the matrix `finiteSourceRateMatrix N λ μ`.

In both matrices every other off-diagonal entry is `0`, and each diagonal entry is minus the sum
of the off-diagonal entries of its row, as required of a rate matrix (`IsRateMatrix`); for
`λ, μ ≥ 0` both matrices are rate matrices (`isRateMatrix_mm1kRateMatrix` and
`isRateMatrix_finiteSourceRateMatrix`).

Source: R. C. Larson and A. R. Odoni, *Urban Operations Research*, Prentice-Hall, 1981,
numbering of the authors' online edition, 1997–99 (the version read): §4.6.3, equations
(4.51a,b) and Figure 4.8, for the M/M/1/K rates and the loss of blocked callers; I. Glaropoulos,
*M/M/m systems with limited number of customers*, tutorial notes, KTH, 2012, exercise 6.6 and
Figure 1 (pp. 1–2), for the finite-source rates, whose states count working machines
`i = N - n`. -/
def finiteBirthDeathQueueRateMatrices (K N : ℕ) (lam mu : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ × Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (mm1kRateMatrix K lam mu, finiteSourceRateMatrix N lam mu)

/-! ### Matrices with one band above and one below the diagonal -/

-- The row sum of a matrix on `0, 1, …, M` whose row `m` holds `u` at `m + 1`, `d` at `m - 1` and
-- `c` on the diagonal.
private theorem sum_band {M : ℕ} (m : Fin (M + 1)) (u d c : ℝ) :
    (∑ n : Fin (M + 1),
      if (n : ℕ) = m + 1 then u else if (m : ℕ) = n + 1 then d else if m = n then c else 0) =
      ((if (m : ℕ) < M then u else 0) + if 1 ≤ (m : ℕ) then d else 0) + c := by
  have hm := m.isLt
  have hsplit (n : Fin (M + 1)) :
      (if (n : ℕ) = m + 1 then u else if (m : ℕ) = n + 1 then d else if m = n then c else 0) =
        ((if (n : ℕ) = m + 1 then u else 0) + if (m : ℕ) = n + 1 then d else 0) +
          if m = n then c else 0 := by
    by_cases h₁ : (n : ℕ) = m + 1
    · have h₂ : ¬ (m : ℕ) = n + 1 := by omega
      have h₃ : m ≠ n := fun h => by rw [h] at h₁; omega
      rw [ite_eq_left h₁, ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃]
      ring
    · by_cases h₂ : (m : ℕ) = n + 1
      · have h₃ : m ≠ n := fun h => by rw [h] at h₂; omega
        rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₃]
        ring
      · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁, ite_eq_right h₂]
        ring
  have hup : (∑ n : Fin (M + 1), if (n : ℕ) = m + 1 then u else 0) =
      if (m : ℕ) < M then u else 0 := by
    by_cases h : (m : ℕ) < M
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨m + 1, by omega⟩]
      · rw [ite_eq_left rfl]
      · intro n _ hn
        exact ite_eq_right fun h' => hn (Fin.ext h')
      · exact fun h' => absurd (mem_univ _) h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun n _ => ite_eq_right ?_
      have := n.isLt
      omega
  have hdown : (∑ n : Fin (M + 1), if (m : ℕ) = n + 1 then d else 0) =
      if 1 ≤ (m : ℕ) then d else 0 := by
    by_cases h : 1 ≤ (m : ℕ)
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · rw [ite_eq_left (by simp only; omega)]
      · intro n _ hn
        exact ite_eq_right fun h' => hn (Fin.ext (by simp only; omega))
      · exact fun h' => absurd (mem_univ _) h'
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun n _ => ite_eq_right (by omega)
  rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hup, hdown, Finset.sum_ite_eq, ite_eq_left (mem_univ m)]

-- If every upward and every downward entry of a matrix on `0, 1, …, M` is positive, every state
-- leads to every other through entries of positive rate: each state reaches `0` going down and is
-- reached from `0` going up.
private theorem reflTransGen_of_band {M : ℕ} {A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (hup : ∀ k : Fin M, 0 < A k.castSucc k.succ) (hdown : ∀ k : Fin M, 0 < A k.succ k.castSucc)
    (i j : Fin (M + 1)) : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i j := by
  have key (i : Fin (M + 1)) : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) 0 i ∧
      Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i 0 := by
    induction i using Fin.induction with
    | zero => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
      exact ⟨ih.1.tail ⟨hlt.ne, hup k⟩, Relation.ReflTransGen.head ⟨hlt.ne', hdown k⟩ ih.2⟩
  exact (key i).2.trans (key j).1

/-! ### The M/M/1/K queue -/

section MM1K

variable {K : ℕ} {lam mu : ℝ}

@[simp]
theorem mm1kRateMatrix_castSucc_succ (k : Fin K) :
    mm1kRateMatrix K lam mu k.castSucc k.succ = lam := by
  simp [mm1kRateMatrix]

@[simp]
theorem mm1kRateMatrix_succ_castSucc (k : Fin K) :
    mm1kRateMatrix K lam mu k.succ k.castSucc = mu := by
  simp only [mm1kRateMatrix, of_apply, Fin.val_succ, Fin.val_castSucc]
  rw [ite_eq_right (by omega), ite_eq_left trivial]

theorem mm1kRateMatrix_self (n : Fin (K + 1)) :
    mm1kRateMatrix K lam mu n n =
      -((if (n : ℕ) < K then lam else 0) + if 1 ≤ (n : ℕ) then mu else 0) := by
  simp [mm1kRateMatrix]

theorem mm1kRateMatrix_eq_zero {i j : Fin (K + 1)} (hij : i ≠ j) (h₁ : i.val + 1 ≠ j.val)
    (h₂ : j.val + 1 ≠ i.val) : mm1kRateMatrix K lam mu i j = 0 := by
  simp only [mm1kRateMatrix, of_apply]
  rw [ite_eq_right fun h => h₁ h.symm, ite_eq_right fun h => h₂ h.symm, ite_eq_right hij]

/-- **The M/M/1/K matrix is a rate matrix.** For every capacity `K` and all `λ, μ ≥ 0`,
`mm1kRateMatrix K λ μ` is a rate matrix: its off-diagonal entries are nonnegative and its rows
sum to `0`.

The source's version: the queue of Larson and Odoni has "a finite number of lines, K", and
interarrival and service times of means `1/λ` and `1/μ`.

Source: derived here from the definition; the queue is that of R. C. Larson and A. R. Odoni,
*Urban Operations Research*, Prentice-Hall, 1981, numbering of the authors' online edition,
1997–99 (the version read): §4.6.3. -/
theorem isRateMatrix_mm1kRateMatrix (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    IsRateMatrix (mm1kRateMatrix K lam mu) where
  nonneg_of_ne := by
    intro i j hij
    simp only [mm1kRateMatrix, of_apply]
    split_ifs <;> first | exact hlam | exact hmu | exact le_rfl
  sum_row := by
    intro i
    simp only [mm1kRateMatrix, of_apply]
    rw [sum_band]
    ring

/-- **The M/M/1/K chain is irreducible.** For every capacity `K` and all `λ, μ > 0`, every state
leads to every other through transitions of positive rate of `mm1kRateMatrix K λ μ`: for all
states `i` and `j` there are states `i = s₀, s₁, …, s_r = j` with `s_k ≠ s_{k+1}` and
`Q s_k s_{k+1} > 0` for every `k < r`.

Source: derived here: the upward rate `λ` and the downward rate `μ` connect each state to its
neighbours. -/
theorem reflTransGen_mm1kRateMatrix (hlam : 0 < lam) (hmu : 0 < mu) (i j : Fin (K + 1)) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < mm1kRateMatrix K lam mu a b) i j :=
  reflTransGen_of_band (fun k => by rw [mm1kRateMatrix_castSucc_succ]; exact hlam)
    (fun k => by rw [mm1kRateMatrix_succ_castSucc]; exact hmu) i j

end MM1K

/-! ### The finite-source M/M/1//N queue -/

section FiniteSource

variable {N : ℕ} {lam mu : ℝ}

@[simp]
theorem finiteSourceRateMatrix_castSucc_succ (k : Fin N) :
    finiteSourceRateMatrix N lam mu k.castSucc k.succ = ((N : ℝ) - k) * lam := by
  simp [finiteSourceRateMatrix]

@[simp]
theorem finiteSourceRateMatrix_succ_castSucc (k : Fin N) :
    finiteSourceRateMatrix N lam mu k.succ k.castSucc = mu := by
  simp only [finiteSourceRateMatrix, of_apply, Fin.val_succ, Fin.val_castSucc]
  rw [ite_eq_right (by omega), ite_eq_left trivial]

theorem finiteSourceRateMatrix_self (n : Fin (N + 1)) :
    finiteSourceRateMatrix N lam mu n n =
      -(((N : ℝ) - n) * lam + if 1 ≤ (n : ℕ) then mu else 0) := by
  simp [finiteSourceRateMatrix]

theorem finiteSourceRateMatrix_eq_zero {i j : Fin (N + 1)} (hij : i ≠ j)
    (h₁ : i.val + 1 ≠ j.val) (h₂ : j.val + 1 ≠ i.val) :
    finiteSourceRateMatrix N lam mu i j = 0 := by
  simp only [finiteSourceRateMatrix, of_apply]
  rw [ite_eq_right fun h => h₁ h.symm, ite_eq_right fun h => h₂ h.symm, ite_eq_right hij]

/-- **The finite-source matrix is a rate matrix.** For every number `N` of machines and all
`λ, μ ≥ 0`, `finiteSourceRateMatrix N λ μ` is a rate matrix: its off-diagonal entries are
nonnegative and its rows sum to `0`.

The source's version: the queue of Glaropoulos has `K` computers, whose lifetimes and repair
times are exponentially distributed with parameters `α` and `β`.

Source: derived here from the definition; the queue is that of I. Glaropoulos, *M/M/m systems
with limited number of customers*, tutorial notes, KTH, 2012, exercise 6.6 and figure 1
(pp. 1–2). -/
theorem isRateMatrix_finiteSourceRateMatrix (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    IsRateMatrix (finiteSourceRateMatrix N lam mu) where
  nonneg_of_ne := by
    intro i j hij
    have hi : (i : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    simp only [finiteSourceRateMatrix, of_apply]
    split_ifs <;> first | exact mul_nonneg (sub_nonneg.2 hi) hlam | exact hmu | exact le_rfl
  sum_row := by
    intro i
    simp only [finiteSourceRateMatrix, of_apply]
    rw [sum_band]
    by_cases h : (i : ℕ) < N
    · rw [ite_eq_left h]
      ring
    · have hiN : ((i : ℕ) : ℝ) = N := by
        have := i.isLt
        exact_mod_cast (by omega : (i : ℕ) = N)
      rw [ite_eq_right h, hiN, sub_self, zero_mul]
      ring

/-- **The finite-source chain is irreducible.** For every number `N` of machines and all
`λ, μ > 0`, every state leads to every other through transitions of positive rate of
`finiteSourceRateMatrix N λ μ`: for all states `i` and `j` there are states
`i = s₀, s₁, …, s_r = j` with `s_k ≠ s_{k+1}` and `Q s_k s_{k+1} > 0` for every `k < r`.

Source: derived here: the upward rate `(N - n) λ`, positive for `n < N`, and the downward rate
`μ` connect each state to its neighbours. -/
theorem reflTransGen_finiteSourceRateMatrix (hlam : 0 < lam) (hmu : 0 < mu) (i j : Fin (N + 1)) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < finiteSourceRateMatrix N lam mu a b) i j := by
  refine reflTransGen_of_band (fun k => ?_)
    (fun k => by rw [finiteSourceRateMatrix_succ_castSucc]; exact hmu) i j
  rw [finiteSourceRateMatrix_castSucc_succ]
  have hk : (k : ℝ) < N := by exact_mod_cast k.isLt
  exact mul_pos (sub_pos.2 hk) hlam

end FiniteSource

end ProbabilityTheory
