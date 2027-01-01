/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix

/-!
# Reachability and null-controllability of discrete-time linear systems

For a discrete-time linear system `x (t + 1) = A *ᵥ x t + B *ᵥ u t` over `ℝ` or `ℂ` with
at least one input coordinate, the reachability matrix maps the reversed input blocks to the
change in the final state relative to the zero-input trajectory. Its column span stabilizes at
the state dimension. Full rank there characterizes controllability, while null-controllability
at a given horizon requires only that the column span contain the image of the zero-input
evolution.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Section 3.2, Corollaries 3.2.7 and
  3.2.10, equation (3.1), Theorem 2 and the Cayley–Hamilton argument at (3.2), pp. 86–89.
  Exercise 3.2.11 distinguishes null-controllability from controllability; Exercise 3.3.14(2),
  p. 99, gives the column-space test at the state dimension for eventual null-controllability.
-/

open Matrix BigOperators

public section

namespace MathlibExt.Analysis.Control

variable {K : Type*} [RCLike K] {n m : ℕ}
variable (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)

local notation "R" => reachabilityMatrix A B
local notation "traj" => ControlTheory.tvTraj (fun _ => A) (fun _ => B)

/-- **Reachability and null-controllability of discrete-time linear systems.** For `n` state
coordinates and `m` input coordinates over `ℝ` or `ℂ` (modeled by `RCLike`), let `R N` be
the matrix of the first `N` blocks `A ^ j * B`. At `N = 0` it has column span `⊥` and rank zero.
From `x` the trajectory at step `N` is `A ^ N *ᵥ x` plus either the convolution sum or `R N`
times the reversed first `N` inputs. The endpoints from zero are exactly the column span of `R N`.
All pairs of states can be steered in exactly `N` steps iff `R N` has rank `n`. Any right inverse
`S` supplies such a control: reverse the blocks of `S *ᵥ (z - A ^ N *ᵥ x)` and take the input to
be zero after that prefix.
The column span of `R N` equals that of `R n` for `N ≥ n`; thus all pairs can be steered in some
number of steps iff `R n` has rank `n`. Finally, every state can be steered to zero in exactly
`N` steps iff the column span of `A ^ N` is contained in that of `R N`.
Neither `n` nor `m` is required to be positive.
Sontag assumes `m ≥ 1`; the case `m = 0` is included here.

See Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
Section 3.2, Theorem 2 and equations (3.1)–(3.2), pp. 88–89, and Exercise 3.3.14(2), p. 99. -/
theorem discrete_reachability_and_null_controllability :
    (Submodule.span K (Set.range (R 0).col) = ⊥ ∧ (R 0).rank = 0) ∧
    (∀ N x u,
      traj u x N = A ^ N *ᵥ x + ∑ j : Fin N, (A ^ (N - 1 - (j : ℕ)) * B) *ᵥ u j) ∧
    (∀ N x u, traj u x N = A ^ N *ᵥ x + R N *ᵥ (fun c => u (c.1.rev : Fin N) c.2)) ∧
    (∀ N, Set.range (fun u => traj u 0 N) =
      (Submodule.span K (Set.range (R N).col) : Set (Fin n → K))) ∧
    (∀ N, (∀ x z, ∃ u, traj u x N = z) ↔ (R N).rank = n) ∧
    (∀ N (S : Matrix (Fin N × Fin m) (Fin n) K), R N * S = 1 → ∀ x z,
      traj (fun t a => if h : t < N then
        (S *ᵥ (z - A ^ N *ᵥ x)) ((⟨t, h⟩ : Fin N).rev, a) else 0) x N = z) ∧
    (∀ N, n ≤ N → Submodule.span K (Set.range (R N).col) =
      Submodule.span K (Set.range (R n).col)) ∧
    ((∀ x z, ∃ N u, traj u x N = z) ↔ (R n).rank = n) ∧
    (∀ N, (∀ x, ∃ u, traj u x N = 0) ↔
      Submodule.span K (Set.range (A ^ N).col) ≤ Submodule.span K (Set.range (R N).col)) :=
  discrete_reachability_and_null_controllability_of_field A B

end MathlibExt.Analysis.Control
