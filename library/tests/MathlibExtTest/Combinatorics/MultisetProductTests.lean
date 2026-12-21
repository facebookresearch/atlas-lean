/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MultisetProductTests
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Repeated roots, shared symbols, and agreement-seed overlap

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Lemma 2.4, p. 14, supplies a general polynomial root bound.
The small-field multiset examples below distinguish formal identity from sampled equality.
-/

open Polynomial Finset MathlibExt.MultisetProductTests

namespace MathlibExtTest.MultisetProductTests

/-- **Multiplicity two is not multiplicity one in characteristic two.** For binary bags
$\{0,0\}$ and $\{0\}$ the formal difference is nonzero, yet both field elements pass. The
seed zero is a shared root, while the seed one equates the residual products $X$ and $1$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.3, p. 13, evaluates a formal polynomial at a
sampled point. The all-collision binary multiplicity example is verified here. -/
public theorem binary :
    let A : Multiset (ZMod 2) := {0, 0}
    let B : Multiset (ZMod 2) := {0}
    poly A - poly B ≠ 0 ∧ agreements univ A B = univ ∧
      agreements univ (A - (A ∩ B)) (B - (A ∩ B)) = {1} := by
  intro A B; exact ⟨(faithful A B).2.mpr (by decide), by decide, by decide⟩

/-- **Sharp equal-length residual bound and a shared root.** Over five elements the bags
$\{0,0\}$ and $\{1,2\}$ agree only at four. Adding any positive multiplicity of $3$ to both
creates precisely one more agreement, whereas adding $4$ instead creates none. Thus the
bound of one residual root for length two is attained, and overlapping roots are counted once.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Lemma 2.4, p. 14, bounds distinct roots by degree. These
sharp residual and arbitrary-multiplicity common-root calculations are verified here. -/
public theorem shared_five (m : ℕ) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let L : Multiset (ZMod 5) := {0, 0}
    let R : Multiset (ZMod 5) := {1, 2}
    let H (a : ZMod 5) := Multiset.replicate (m + 1) a
    agreements univ L R = {4} ∧ agreements univ (L + H 3) (R + H 3) = {3, 4} ∧
      agreements univ (L + H 4) (R + H 4) = {4} := by
  intro _ L R H; have he : agreements univ L R = {4} := by decide
  refine ⟨he, ?_, ?_⟩ <;> rw [shared, he] <;> decide

end MathlibExtTest.MultisetProductTests
