/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Data.DFinsupp.Encodable

/-! # Cardinalities of a direct sum and product of cyclic groups -/

open scoped DirectSum

namespace SumProduct

/-- **A countable sum and an uncountable product of groups of prime order.** For a prime $p$,
the underlying set of the direct sum of countably many copies of $\mathbb Z/p\mathbb Z$ is
countable. The product, consisting of all sequences, is uncountable. Each element of the sum
has only finitely many nonzero coordinates. Index $n$ here denotes position $n+1$.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (1 September 2013,
solution to Exercise (22.19)(3), p. 235)][altman2013term] (not read; unverified). -/
public lemma distinguish (p : ℕ) [Fact p.Prime] :
    Countable (⨁ _ : ℕ, ZMod p) ∧ ¬ Countable (ℕ → ZMod p) ∧
      ∀ f : (⨁ _ : ℕ, ZMod p), {n | f n ≠ 0}.Finite := by
  refine ⟨?_, ?_, fun f => DFinsupp.finite_support f⟩
  · unfold DirectSum
    infer_instance
  · intro h
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℕ → ZMod p)
    have hi : Function.Injective (fun s : Set ℕ => s.indicator (1 : ℕ → ZMod p)) :=
      fun _ _ => Set.indicator_one_inj (ZMod p)
    exact Function.cantor_injective _ (hf.comp hi)

end SumProduct
