/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

/-! # The last possible increase in the kernel of an endomorphism power -/

open Module LinearMap

namespace Module.End

/-- **A final kernel jump forces nilpotence and determines all preceding nullities.**
Let $T$ be an endomorphism of an $n$-dimensional vector space over a division ring, with $n>0$.
If $\ker T^{n-1}\ne\ker T^n$, then $T$ is nilpotent and $\dim\ker T^k=k$ for every $0\le k\le n$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8A, Exercise 21, p. 307](https://linear.axler.net/LADR4e.pdf#page=321), for nonzero real or
complex spaces ([chapter assumptions, p. 297](https://linear.axler.net/LADR4e.pdf#page=311)).
The extension to division rings is derived here. -/
public theorem isNilpotent_and_finrank_ker_pow_of_final_jump {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V)
    (hg : ker (T ^ (finrank K V - 1)) ≠ ker (T ^ finrank K V)) :
    IsNilpotent T ∧ ∀ k ≤ finrank K V, finrank K (ker (T ^ k)) = k := by
  let n := finrank K V
  -- Equality at any earlier step would propagate to the final pair of kernels.
  have step (j : ℕ) (hj : j < n) : ker (T ^ j) < ker (T ^ (j + 1)) := by
    refine lt_of_le_of_ne ?_ fun h => hg ?_
    · rw [pow_succ']; exact ker_le_ker_comp _ _
    · have stable (m : ℕ) (hm : j ≤ m) : ker (T ^ j) = ker (T ^ m) := by
        simpa [Nat.add_sub_of_le hm] using ker_pow_constant h (m - j)
      exact (stable (n - 1) (by omega)).symm.trans (stable n hj.le)
  -- These n+1 strictly increasing nullities belong to {0,...,n}; no step can skip a value.
  let d (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨finrank K (ker (T ^ i.val)), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  have hd : StrictMono d := Fin.strictMono_iff_lt_succ.mpr fun i =>
    Submodule.finrank_lt_finrank_of_lt (step i i.isLt)
  have exactDim (k : ℕ) (hk : k ≤ n) : finrank K (ker (T ^ k)) = k :=
    congrArg Fin.val (congrFun hd.eq_id ⟨k, Nat.lt_succ_of_le hk⟩)
  exact ⟨⟨n, ker_eq_top.mp (Submodule.eq_top_of_finrank_eq (exactDim n le_rfl))⟩, exactDim⟩

end Module.End
