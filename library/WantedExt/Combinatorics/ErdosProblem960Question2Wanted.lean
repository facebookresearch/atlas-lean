/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 960, question 2
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem960Question2Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-960`),
CC BY 4.0. -/
/-- The points `p`, `q`, `r` are collinear: the cross product of `q - p` and `r - p`
vanishes. -/
def collinearTriple (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- `p ≠ q` are points of `A`, and no other point of `A` is collinear with them. -/
def IsOrdinaryPair (A : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ ∀ r ∈ A, r ≠ p → r ≠ q → ¬ collinearTriple p q r

/-- Ordered-pair form of `IsOrdinaryPair A pq.1 pq.2`. -/
def IsOrdinaryOrdered (A : Finset (ℝ × ℝ)) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  pq.1 ∈ A ∧ pq.2 ∈ A ∧ pq.1 ≠ pq.2 ∧ ∀ r ∈ A, r ≠ pq.1 → r ≠ pq.2 → ¬ collinearTriple pq.1 pq.2 r

/-- The number of ordinary lines of `A`: ordinary ordered pairs, counted and halved. -/
noncomputable def ordinaryCount (A : Finset (ℝ × ℝ)) : ℕ :=
  haveI : DecidableEq (ℝ × ℝ) := Classical.decEq (ℝ × ℝ)
  haveI : DecidablePred (IsOrdinaryOrdered A) := Classical.decPred (IsOrdinaryOrdered A)
  ((Finset.product A A).filter (IsOrdinaryOrdered A)).card / 2

/-- No `k` points of `A` are collinear. -/
def NoKCollinear (A : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∀ S : Finset (ℝ × ℝ), S ⊆ A → S.card = k → ¬ (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, collinearTriple p q r)

/-- Some `r` points of `A` pairwise form ordinary pairs of `A`. -/
def HasOrdinaryClique (A : Finset (ℝ × ℝ)) (r : ℕ) : Prop :=
  ∃ A' : Finset (ℝ × ℝ), A' ⊆ A ∧ A'.card = r ∧ ∀ p ∈ A', ∀ q ∈ A', p ≠ q → IsOrdinaryPair A p q

/-- Every `n`-point set with no `k` collinear points and at least `m` ordinary lines has
`r` points pairwise spanning ordinary lines. -/
def Threshold (r k n m : ℕ) : Prop :=
  ∀ A : Finset (ℝ × ℝ), A.card = n → NoKCollinear A k → m ≤ ordinaryCount A → HasOrdinaryClique A r

/-- The least `m` with `Threshold r k n m`, or `0` if there is none. -/
@[nolint defsWithUnderscore]
noncomputable def f_threshold (r k n : ℕ) : ℕ :=
  haveI : DecidablePred (fun m => Threshold r k n m) := Classical.decPred (fun m => Threshold r
    k n m)
  haveI : Decidable (∃ m, Threshold r k n m) := Classical.propDecidable (∃ m, Threshold r k n m)
  dite (∃ m, Threshold r k n m) (fun h => Nat.find h) (fun _ => 0)

/-- For all `r, k ≥ 2`, `f_threshold r k n = O(n)`: for some `C > 0`, eventually
`f_threshold r k n ≤ C * n`. -/
def conjecture : Prop :=
  ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (f_threshold r k n : ℝ)
    ≤ C * (n : ℝ)

-- Carried source audit `UM-00002410-Q002` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): APSSV Theorem 2.1: for fixed r >= 3, k >= 4 and n >= 72, F_{r,k}(n) >= n^2/12 -
10n/3, where F is the maximum number of ordinary lines of an n-point set with at most k-1 points
per line and no r points pairwise spanning ordinary lines. That set is a witness that
Threshold(3,4,n,m) fails for every m <= F, so f_threshold(3,4,n) >= n^2/12 - 10n/3 + 1 for all n
>= 72, contradicting the Lean O(n) claim at r = 3, k = 4. The Lean NoKCollinear, ordinaryCount
and HasOrdinaryClique match the paper's definitions. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: B. Alexeev, M.
Putterman, M. Sawhney, M. Sellke, G. Valiant, Short proofs in combinatorics, probability and
number theory II, arXiv:2604.06609 (8 Apr 2026), Section 2, Theorem 2.1,
https://arxiv.org/abs/2604.06609v1; T. F. Bloom, Erdos Problem #960 (accessed 26 Nov 2026),
https://www.erdosproblems.com/960. Moved from
`OpenConjectures/Combinatorics/ErdosProblem960Question2`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.ErdosProblem960Question2Wanted
