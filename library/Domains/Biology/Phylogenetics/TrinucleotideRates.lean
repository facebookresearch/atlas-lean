/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SubstitutionModels
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Context-dependent trinucleotide substitution rates from a close outgroup

Asthana et al. (2007, Methods, "Estimation of mutation rates" and "Gap model") estimate a
context-dependent mutation model from three closely related genomes (human, chimpanzee and an
outgroup such as baboon), on whose focal lineage at most one substitution per site is likely.
The state of an aligned position is its trinucleotide context `a = (A_{i-1}, A_i, A_{i+1})`,
here `a : Fin 3 → Fin 4` with `a 0`, `a 1`, `a 2` the left neighbour, the position and the right
neighbour, and the nucleotides in the order `A, C, G, T` of `SubstitutionModels`: `64` states.
From the alignment, with the ancestral states read off by parsimony and a correction for the
outgroup's non-parsimonious configurations, the source takes

* the corrected probability `p a b` of the substitution `a → b` on the focal lineage;
* the number `Na` of ancestral bases, and the numbers `ins k` and `del k` of insertions and
  deletions of size `k` on the focal lineage.

The counting, the parsimony reconstruction and the correction are not modelled here: `p`, `Na`,
`ins` and `del` are the inputs of `closeOutgroupModel`, which gives

* the rate matrix `Q a b = p a b` for `a ≠ b` and `Q a a = -∑_{b ≠ a} Q a b`, whose rows sum to
  `0`. It is `gtrRate 1 p`, the construction of `SubstitutionModels` with unit weights; `p` need
  not be symmetric, so the model is not reversible in general;
* the transition matrix `P t = exp (t • Q)` (`ctmcTransition`) over a branch of length `t`, with
  time in units of the focal lineage, on which `Q` is the instantaneous rate matrix:
  `P' 0 = Q`, so `P t a b = t * p a b + o(t)` for `a ≠ b`;
* the gap model, first order in time: along a branch of length `t`, an insertion of size `k` in
  a window of `n` positions is given probability `t * (ins k * n / Na)`, and a deletion of size
  `k` overlapping the window probability `t * ((k + n - 1) * del k / Na)`, which are
  probabilities only where they lie in `[0, 1]`.

The source computes `exp (t • Q)` by a Padé approximation; that numerical method is not modelled.

## Main definitions

* `closeOutgroupModel`: the model, as a `MutationModel`, the record of its rate matrix, its
  transition matrices and its insertion and deletion values.

## Main results

* `closeOutgroupModel_rate_apply_of_ne`, `closeOutgroupModel_rate_apply_self`,
  `sum_closeOutgroupModel_rate`: the rate matrix and its zero row sums.
* `isRateMatrix_closeOutgroupModel_rate`: it is a rate matrix when `p a b ≥ 0` for `a ≠ b`, and
  then (`closeOutgroupModel_transition_mem_rowStochastic`) `P t` is row-stochastic for `t ≥ 0`.
* `closeOutgroupModel_transition_add`: the semigroup property `P (s + t) = P s * P t`.
* `hasDerivAt_closeOutgroupModel_transition_zero`,
  `hasDerivAt_closeOutgroupModel_transition_apply_zero`: `P' 0 = Q`, and
  `(P · a b)' 0 = p a b` for `a ≠ b`.
* `closeOutgroupModel_insertion_eq_mul`, `closeOutgroupModel_deletion_eq_mul`: the indel
  probabilities are linear in `t`; `closeOutgroupModel_insertion_nonneg`,
  `closeOutgroupModel_insertion_le_one_iff` and their deletion counterparts say when they lie
  in `[0, 1]`.

## References

* S. Asthana, M. Roytberg, J. Stamatoyannopoulos and S. Sunyaev, *Analysis of sequence
  conservation at nucleotide resolution*, PLoS Comput. Biol. 3 (2007), e254, Methods
  ("Estimation of mutation rates", "Gap model").
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §2.1.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory MathlibExt.Biology.Phylogenetics.SubstitutionModels

namespace Domains.Biology.Phylogenetics.TrinucleotideRates

-- The record of a substitution-and-indel mutation model on the states `ι`: its substitution rate
-- matrix and, as functions of the branch length `t`, its substitution transition matrices and its
-- insertion and deletion probabilities by event size `k` and window length `n`. It constrains
-- nothing; `closeOutgroupModel` defines its entries. It is left without a docstring on purpose, so
-- that `closeOutgroupModel` is the one documented definition that states the model.
@[nolint docBlame]
structure MutationModel (ι : Type*) where
  /-- The substitution rate matrix. -/
  rate : Matrix ι ι ℝ
  /-- `transition t`, read as the substitution transition matrix over a branch of length `t`. -/
  transition : ℝ → Matrix ι ι ℝ
  /-- `insertion t k n`, read as the probability of an insertion of size `k` in a window of `n`
  positions along a branch of length `t`. -/
  insertion : ℝ → ℕ → ℕ → ℝ
  /-- `deletion t k n`, read as the probability of a deletion of size `k` overlapping a window of
  `n` positions along a branch of length `t`. -/
  deletion : ℝ → ℕ → ℕ → ℝ

/-- **Context-dependent trinucleotide substitution rates from a close outgroup** (Asthana et al.
2007, Methods, "Estimation of mutation rates" and "Gap model"). The states are the `64`
trinucleotides `a = (A_{i-1}, A_i, A_{i+1}) : Fin 3 → Fin 4` (left neighbour, site, right
neighbour; nucleotides in the order `A, C, G, T`). Given the corrected probabilities
`p a b` of the substitutions `a → b` on the focal lineage, the number `Na` of ancestral bases and
the numbers `ins k` and `del k` of insertions and deletions of size `k` observed on it, the model
has

* the rate matrix `Q a b = p a b` for `a ≠ b` and `Q a a = -∑_{b ≠ a} Q a b`, so that each row
  sums to `0` (`gtrRate 1 p`, with unit weights; `p a a` is not used, and `p` need not be
  symmetric);
* the transition matrix `P t = exp (t • Q)` (`ctmcTransition Q t`) over a branch of length `t`,
  in units of the focal lineage, of which `Q` is the instantaneous rate matrix (`P' 0 = Q`);
* along such a branch, to first order in `t`, the insertion value `t * (ins k * n / Na)` for an
  insertion of size `k` in a window of `n` positions, and the deletion value
  `t * ((k + n - 1) * del k / Na)` for a deletion of size `k` overlapping that window, with
  `k + n - 1` computed in `ℕ` (it is the real `k + n - 1` unless `k = n = 0`, where it is `0`).

`Q` is a rate matrix, and so `P t` is row-stochastic for `t ≥ 0`, when `p a b ≥ 0` for all
`a ≠ b`. The indel values are read as probabilities only where they lie in `[0, 1]`: they are
nonnegative for `t ≥ 0`, and for `Na > 0` they are at most `1` exactly when
`t * (ins k * n) ≤ Na`, respectively `t * ((k + n - 1) * del k) ≤ Na`. For `Na = 0` they are `0`,
by the convention `x / 0 = 0`. -/
noncomputable def closeOutgroupModel (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) (Na : ℕ)
    (ins del : ℕ → ℕ) : MutationModel (Fin 3 → Fin 4) where
  rate := gtrRate 1 p
  transition t := ctmcTransition (gtrRate 1 p) t
  insertion t k n := t * ((ins k : ℝ) * n / Na)
  deletion t k n := t * (((k + n - 1 : ℕ) : ℝ) * del k / Na)

variable (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) (Na : ℕ) (ins del : ℕ → ℕ)

/-! ### The rate matrix and the transition matrices -/

-- The rate matrix is `gtrRate 1 p`.
theorem closeOutgroupModel_rate : (closeOutgroupModel p Na ins del).rate = gtrRate 1 p :=
  rfl

-- The off-diagonal entries of the rate matrix are the substitution probabilities.
theorem closeOutgroupModel_rate_apply_of_ne {a b : Fin 3 → Fin 4} (h : a ≠ b) :
    (closeOutgroupModel p Na ins del).rate a b = p a b := by
  simp [closeOutgroupModel, gtrRate, h]

-- The diagonal entry is minus the sum of the off-diagonal entries of its row.
theorem closeOutgroupModel_rate_apply_self (a : Fin 3 → Fin 4) :
    (closeOutgroupModel p Na ins del).rate a a =
      -∑ b ∈ univ.erase a, (closeOutgroupModel p Na ins del).rate a b := by
  have h := sum_gtrRate (1 : (Fin 3 → Fin 4) → ℝ) p a
  rw [← add_sum_erase _ _ (mem_univ a)] at h
  rw [closeOutgroupModel_rate]
  linarith

-- The rows of the rate matrix sum to `0`, for every `p`.
theorem sum_closeOutgroupModel_rate (a : Fin 3 → Fin 4) :
    ∑ b, (closeOutgroupModel p Na ins del).rate a b = 0 :=
  sum_gtrRate 1 p a

variable {p} in
-- With nonnegative off-diagonal substitution probabilities, `Q` is a rate matrix.
theorem isRateMatrix_closeOutgroupModel_rate (hp : ∀ a b, a ≠ b → 0 ≤ p a b) :
    IsRateMatrix (closeOutgroupModel p Na ins del).rate :=
  isRateMatrix_gtrRate (fun _ => zero_le_one) hp

-- The transition matrix over a branch of length `t` is `exp (t • Q)`.
theorem closeOutgroupModel_transition (t : ℝ) :
    (closeOutgroupModel p Na ins del).transition t =
      ctmcTransition (closeOutgroupModel p Na ins del).rate t :=
  rfl

-- No time, no substitution: `P 0 = 1`.
theorem closeOutgroupModel_transition_zero :
    (closeOutgroupModel p Na ins del).transition 0 = 1 :=
  ctmcTransition_zero _

-- The semigroup (Chapman–Kolmogorov) property `P (s + t) = P s * P t`.
theorem closeOutgroupModel_transition_add (s t : ℝ) :
    (closeOutgroupModel p Na ins del).transition (s + t) =
      (closeOutgroupModel p Na ins del).transition s *
        (closeOutgroupModel p Na ins del).transition t :=
  ctmcTransition_add _ s t

variable {p} in
-- With nonnegative off-diagonal substitution probabilities, `P t` is row-stochastic for `t ≥ 0`.
theorem closeOutgroupModel_transition_mem_rowStochastic (hp : ∀ a b, a ≠ b → 0 ≤ p a b)
    {t : ℝ} (ht : 0 ≤ t) :
    (closeOutgroupModel p Na ins del).transition t ∈ rowStochastic ℝ (Fin 3 → Fin 4) :=
  (isRateMatrix_closeOutgroupModel_rate Na ins del hp).ctmcTransition_mem_rowStochastic ht

-- `Q` is the instantaneous rate matrix of the transition matrices: `P' 0 = Q`.
theorem hasDerivAt_closeOutgroupModel_transition_zero :
    HasDerivAt (closeOutgroupModel p Na ins del).transition
      (closeOutgroupModel p Na ins del).rate 0 := by
  have h := hasDerivAt_ctmcTransition_backward (closeOutgroupModel p Na ins del).rate 0
  rwa [ctmcTransition_zero, Matrix.mul_one] at h

-- For `a ≠ b`, the entry `P t a b` is `t * p a b + o(t)` as `t → 0`: its derivative at `0` is
-- `p a b`.
theorem hasDerivAt_closeOutgroupModel_transition_apply_zero {a b : Fin 3 → Fin 4} (h : a ≠ b) :
    HasDerivAt (fun t => (closeOutgroupModel p Na ins del).transition t a b) (p a b) 0 := by
  have h' := hasDerivAt_closeOutgroupModel_transition_zero p Na ins del
  have h'' := hasDerivAt_pi.1 (hasDerivAt_pi.1 h' a) b
  rwa [closeOutgroupModel_rate_apply_of_ne p Na ins del h] at h''

/-! ### The gap model -/

-- The insertion value, as the definition writes it.
theorem closeOutgroupModel_insertion (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p Na ins del).insertion t k n = t * ((ins k : ℝ) * n / Na) :=
  rfl

-- The deletion value, as the definition writes it.
theorem closeOutgroupModel_deletion (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p Na ins del).deletion t k n =
      t * (((k + n - 1 : ℕ) : ℝ) * del k / Na) :=
  rfl

-- For `1 ≤ k + n` the subtraction `k + n - 1` is that of the reals.
theorem closeOutgroupModel_deletion_of_one_le {k n : ℕ} (h : 1 ≤ k + n) (t : ℝ) :
    (closeOutgroupModel p Na ins del).deletion t k n = t * (((k : ℝ) + n - 1) * del k / Na) := by
  rw [closeOutgroupModel_deletion, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]

-- The insertion value scales linearly with time.
theorem closeOutgroupModel_insertion_eq_mul (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p Na ins del).insertion t k n =
      t * (closeOutgroupModel p Na ins del).insertion 1 k n := by
  simp [closeOutgroupModel_insertion]

-- The deletion value scales linearly with time.
theorem closeOutgroupModel_deletion_eq_mul (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p Na ins del).deletion t k n =
      t * (closeOutgroupModel p Na ins del).deletion 1 k n := by
  simp [closeOutgroupModel_deletion]

-- The insertion value is nonnegative for `t ≥ 0`.
theorem closeOutgroupModel_insertion_nonneg {t : ℝ} (ht : 0 ≤ t) (k n : ℕ) :
    0 ≤ (closeOutgroupModel p Na ins del).insertion t k n := by
  rw [closeOutgroupModel_insertion]
  positivity

-- The deletion value is nonnegative for `t ≥ 0`.
theorem closeOutgroupModel_deletion_nonneg {t : ℝ} (ht : 0 ≤ t) (k n : ℕ) :
    0 ≤ (closeOutgroupModel p Na ins del).deletion t k n := by
  rw [closeOutgroupModel_deletion]
  positivity

variable {Na} in
-- For `Na > 0`, the insertion value is at most `1` exactly when `t * (ins k * n) ≤ Na`.
theorem closeOutgroupModel_insertion_le_one_iff (hNa : 0 < Na) (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p Na ins del).insertion t k n ≤ 1 ↔ t * ((ins k : ℝ) * n) ≤ Na := by
  rw [closeOutgroupModel_insertion, ← mul_div_assoc, div_le_one (by exact_mod_cast hNa)]

variable {Na} in
-- For `Na > 0`, the deletion value is at most `1` exactly when
-- `t * ((k + n - 1) * del k) ≤ Na`.
theorem closeOutgroupModel_deletion_le_one_iff (hNa : 0 < Na) (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p Na ins del).deletion t k n ≤ 1 ↔
      t * (((k + n - 1 : ℕ) : ℝ) * del k) ≤ Na := by
  rw [closeOutgroupModel_deletion, ← mul_div_assoc, div_le_one (by exact_mod_cast hNa)]

-- With no ancestral bases the insertion value is `0`, by the convention `x / 0 = 0`.
theorem closeOutgroupModel_zero_insertion (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p 0 ins del).insertion t k n = 0 := by
  simp [closeOutgroupModel_insertion]

-- With no ancestral bases the deletion value is `0`, by the convention `x / 0 = 0`.
theorem closeOutgroupModel_zero_deletion (t : ℝ) (k n : ℕ) :
    (closeOutgroupModel p 0 ins del).deletion t k n = 0 := by
  simp [closeOutgroupModel_deletion]

end Domains.Biology.Phylogenetics.TrinucleotideRates
