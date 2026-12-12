/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.CyclicClasses
public import MathlibExt.Combinatorics.Digraph.Spectral

/-!
# Cyclic classes and the adjacency-matrix period

The return gcd is computed on paths. Positive entries of powers of the natural adjacency
matrix record exactly the same lengths.
-/
namespace Digraph.CyclicClasses
open Quiver Quiver.CyclicClasses Finset
variable {V : Type*} (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
local notation "Spec" => @Quiver.CyclicClasses.spectrum V (arrows G)
local notation "Strong" => @IsStronglyConnected V (arrows G)

/-- **Positive adjacency powers detect exactly the attainable lengths.** The entry from
$x$ to $y$ in the $n$th power of the natural adjacency matrix is positive precisely when
there is an $n$-arc walk. This includes $n=0$, where the matrix is the identity.

Source: Kiefer and Ryzhikov, [§1, pp. 1–2](https://arxiv.org/pdf/2408.05762v1#page=2),
for adjacency powers and exact-length walks. -/
public theorem adjMatrix_pow_pos_iff (n : ℕ) (x y : V) :
    0 < (G.adjMatrix ℕ ^ n) x y ↔ n ∈ Spec x y := by
  rw [← reaches_iff]
  induction n generalizing y with
  | zero => by_cases eq : x = y <;> simp [reaches, eq]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [Finset.mem_univ, true_and, Digraph.adjMatrix_apply, reaches, decide_eq_true_eq]
    apply exists_congr; intro z
    by_cases edge : G.Adj z y <;> simp [edge, ih z]

/-- **The computed gcd characterizes the adjacency-matrix period.** On a finite strongly
connected digraph the closed-walk divisor predicate for the adjacency matrix holds at $m$
exactly when the period evaluator returns $m$. This is a gcd statement, including zero if
there is no positive return; it is not a least positive shift assertion at zero.

Source: Kiefer and Ryzhikov, [§1, pp. 1–2](https://arxiv.org/pdf/2408.05762v1#page=2),
for the closed-walk gcd and the support of adjacency powers. -/
public theorem hasPeriod_iff_computePeriod (h : Strong) (r : V) (m : ℕ) :
    G.HasPeriod m ↔ computePeriod G r = m := by
  let _ : Quiver.{0} V := arrows G
  rw [G.hasPeriod_iff, computePeriod_spec G h r, period_eq_global h r]
  let S := {n | ∃ x : V, n ∈ Spec x x}
  have divisors (d : ℕ) : d ∣ Nat.setGcd S ↔
      ∀ (x : V) (n : ℕ), 0 < (G.adjMatrix ℕ ^ n) x x → d ∣ n := by
    rw [Nat.dvd_setGcd_iff]
    exact ⟨fun hs x n pos => hs n ⟨x, (adjMatrix_pow_pos_iff G n x x).mp pos⟩,
      fun ha n ⟨x, mem⟩ => ha x n ((adjMatrix_pow_pos_iff G n x x).mpr mem)⟩
  change (∀ d : ℕ, d ∣ m ↔ _) ↔ Nat.setGcd S = m
  simp_rw [← divisors]
  constructor
  · intro iff; exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)
  · rintro rfl; simp

end Digraph.CyclicClasses
