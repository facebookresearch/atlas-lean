/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Constrained partition function of the generalized Poland–Scheraga model

The finite path sum with a reward for each contact equals an exponential endpoint
factor times the renewal mass of the tilted kernel. The identity holds for arbitrary
real weights. A separate result gives the normalization of the tilted kernel.

Model and tilt: Q. Berger, G. Giacomin and M. Khatib, *DNA melting structures in the
generalized Poland-Scheraga model*, arXiv:1703.10343 (2017), §1 (not read; unverified).
-/

@[expose] public noncomputable section

open Finset Real

namespace PolandScheraga

/-- A finite renewal path from the origin to `(N,M)`. Two ordered compositions of the
strand lengths, with the same number of parts, give the two coordinates of successive
increments. The origin has the empty path; a target with just one zero coordinate has none. -/
abbrev Path (N M : ℕ) :=
  {p : Composition N × Composition M // p.1.length = p.2.length}

variable {N M : ℕ}

/-- The positive lengths consumed on the two strands by step `i` of a path. -/
def Path.step (p : Path N M) (i : Fin p.val.1.length) : ℕ+ × ℕ+ :=
  (⟨p.val.1.blocksFun i, p.val.1.one_le_blocksFun i⟩,
   ⟨p.val.2.blocksFun (i.cast p.property), p.val.2.one_le_blocksFun _⟩)

/-- Product of the increment weights `w` along a path, with value one for the empty path. -/
def pathWeight (w : ℕ+ × ℕ+ → ℝ) (p : Path N M) : ℝ :=
  ∏ i, w (p.step i)

/-- Finite renewal mass at `(N,M)`: sum of path products over all paths ending there.
For a probability mass function `w` this is the hitting mass for independent increments. -/
def renewalMass (w : ℕ+ × ℕ+ → ℝ) (N M : ℕ) : ℝ :=
  ∑ p : Path N M, pathWeight w p

/-- Tilted weight of an increment `(n,m)` for total-length weights `K`, contact reward
parameter `h` and first-coordinate tilt `b`. Neither parameter is restricted in sign. -/
def tiltedKernel (K : ℕ → ℝ) (h b : ℝ) (z : ℕ+ × ℕ+) : ℝ :=
  K (z.1.val + z.2.val) * exp (h - z.1.val * b)

/-- If the first-coordinate Laplace sum at `b` is `exp (-h)` and the increment weights
are nonnegative, the tilted kernel is nonnegative and sums to one over positive pairs. -/
theorem tiltedKernel_isProbability (K : ℕ → ℝ) (h b : ℝ)
    (hK : ∀ z : ℕ+ × ℕ+, 0 ≤ K (z.1.val + z.2.val))
    (hb : HasSum (fun z : ℕ+ × ℕ+ => K (z.1.val + z.2.val) * exp (-(z.1.val * b)))
      (exp (-h))) :
    (∀ z, 0 ≤ tiltedKernel K h b z) ∧ HasSum (tiltedKernel K h b) 1 := by
  refine ⟨fun z => mul_nonneg (hK z) (exp_pos _).le, ?_⟩
  have hs := hb.mul_right (exp h)
  rw [← exp_add, neg_add_cancel, exp_zero] at hs
  convert hs using 1
  funext z
  rw [tiltedKernel, sub_eq_add_neg, add_comm h, exp_add, mul_assoc]

/-- Constrained partition function: sum over paths ending at `(N,M)` with weight
`K (n + m) * exp h` for each increment `(n,m)`. The origin earns no reward. -/
def constrainedPartition (K : ℕ → ℝ) (h : ℝ) (N M : ℕ) : ℝ :=
  renewalMass (fun z => K (z.1.val + z.2.val) * exp h) N M

/-- For any real weights `K` and parameters `h,b`, the contact-weighted product on a
path to `(N,M)` is `exp (N * b)` times its tilted product. -/
theorem pathWeight_eq_exp_mul_tilted (K : ℕ → ℝ) (h b : ℝ) (p : Path N M) :
    pathWeight (fun z => K (z.1.val + z.2.val) * exp h) p =
      exp (N * b) * pathWeight (tiltedKernel K h b) p := by
  have hsum : (∑ i, ((p.step i).1.val : ℝ) * b) = N * b := by
    rw [← sum_mul, ← Nat.cast_sum, show ∑ i, (p.step i).1.val = N from p.val.1.sum_blocksFun]
  rw [← hsum, exp_sum, pathWeight, pathWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [tiltedKernel, mul_left_comm, ← exp_add, add_sub_cancel]

/-- **Constrained partition identity.** For any natural strand lengths `N,M` and real
weights `K` and parameters `h,b`, the partition function equals the tilted renewal mass
at `(N,M)` multiplied by `exp (N * b)`. No tail or normalization hypothesis is needed. -/
theorem constrainedPartition_eq_exp_mul_renewalMass (K : ℕ → ℝ) (h b : ℝ) (N M : ℕ) :
    constrainedPartition K h N M = exp (N * b) * renewalMass (tiltedKernel K h b) N M := by
  unfold constrainedPartition renewalMass
  rw [mul_sum]
  exact sum_congr rfl fun p _ => pathWeight_eq_exp_mul_tilted K h b p

end PolandScheraga
