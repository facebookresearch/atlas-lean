/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Field.ZMod

/-!
# Prime moduli characterize integer residue fields and domains

For a positive integer `n`, `ZMod n` is a field exactly when `n` is prime; for `n > 1`, it is an
integral domain exactly when `n` is prime.
-/

namespace MetaMathlibExt

/-- **Prime moduli characterize integer residue fields and domains.** For every positive integer
$n$, the ring $\mathbb{Z}/n\mathbb{Z}$ of integers modulo $n$ (`ZMod n`) is a field if and only if
$n$ is prime. For every integer $n > 1$, $\mathbb{Z}/n\mathbb{Z}$ is an integral domain if and
only if $n$ is prime.

Source: as stated on the repository page
[Prime moduli characterize integer residue fields and domains](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/integer-residue-fields-and-domains.md),
which credits Victor Shoup, *A Computational Introduction to Number Theory and Algebra*,
version 2 (2008), §7.1.1, Example 7.11, p. 170, and §7.1.2, Example 7.19, p. 171, and Thomas W.
Judson, *Abstract Algebra: Theory and Applications*, PreTeXt revision `a2ee960c`, Rings, example
on nonzero prime ideals in the integers (not read; unverified). -/
public theorem ZMod.isField_iff_prime_and_isDomain_iff_prime :
    (∀ n : ℕ, 0 < n → (IsField (ZMod n) ↔ n.Prime)) ∧
      ∀ n : ℕ, 1 < n → (IsDomain (ZMod n) ↔ n.Prime) := by
  refine ⟨fun n hn => ⟨fun h => ?_, fun h => ?_⟩, fun n hn => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · have : Nontrivial (ZMod n) := ⟨h.exists_pair_ne⟩
    -- `ZMod 1` is trivial, so a field `ZMod n` with `n > 0` has `n ≥ 2`.
    have hn2 : 2 ≤ n := by
      rcases n with _ | _ | n
      · omega
      · exact absurd (Subsingleton.elim (0 : ZMod 1) 1) zero_ne_one
      · omega
    let _ := h.toField
    exact CharP.char_is_prime_of_two_le (ZMod n) n hn2
  · have := Fact.mk h
    exact Field.toIsField _
  · exact CharP.char_is_prime_of_two_le (ZMod n) n hn
  · have := Fact.mk h
    infer_instance

end MetaMathlibExt
