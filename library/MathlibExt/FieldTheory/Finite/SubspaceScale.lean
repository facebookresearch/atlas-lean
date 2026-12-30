/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Equiv.Basic

/-! # Multiplication by an extension-field scalar on a subspace -/

open scoped Pointwise

namespace SubspaceScale

/-- **Multiplication by a nonzero field element on a subspace.** Let $F/K$ be an extension of
finite fields of degree $n$, with $|K| = q$ and $|F| = q^n$. Let $V$ be a $k$-dimensional
$K$-subspace of $F$, where $2 < k < n$, and take $c \in F^\times$. The subspace $cV$ consists
exactly of the products $cx$ for $x \in V$ and has dimension $k$ over $K$. Multiplication by
$c$ gives a $K$-linear bijection from $V$ to $cV$, with inverse $y \mapsto c^{-1}y$.
The finiteness, ambient degree and dimension bounds specify the range of the statement but
are not needed to restrict a linear equivalence.

Source: [E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, *Subspace Polynomials and Cyclic
Subspace Codes* (arXiv:1404.7739v3, §I, p. 1, cyclic shifts and their dimension; §II, p. 2,
standing range, and proof of Lemma 5, p. 5,
the indexing bijection)][benSasson2016subspacev3] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Units.mulLeftLinearEquiv in Mathlib/Algebra/Module/Equiv/Basic.lean, lines 922–943,
LinearEquiv.submoduleMap in Mathlib/Algebra/Module/Submodule/Map.lean, lines 761–794,
Submodule.mem_smul_pointwise_iff_exists, LinearEquiv.finrank_eq and
LinearEquiv.bijective)][mathlib-v4-36-0] (not read; unverified). -/
public lemma scalarImage {K F : Type*} [Field K] [Field F] [_hK : Finite K] [_hF : Finite F]
    [Algebra K F] {k n : ℕ} (_hk : 2 < k) (_hkn : k < n) (_hn : Module.finrank K F = n)
    (V : Submodule K F) (hV : Module.finrank K V = k) (c : Fˣ) :
    let W := (c : F) • V
    (∀ y, y ∈ W ↔ ∃ x ∈ V, (c : F) * x = y) ∧ Module.finrank K W = k ∧
      ∃ e : V ≃ₗ[K] W, (∀ x, (e x : F) = (c : F) * x) ∧
        (∀ y, (e.symm y : F) = (c : F)⁻¹ * y) ∧ Function.Bijective e := by
  intro W
  let e : V ≃ₗ[K] W := (Units.mulLeftLinearEquiv K F c).submoduleMap V
  refine ⟨fun y => Submodule.mem_smul_pointwise_iff_exists y (c : F) V,
    e.finrank_eq.symm.trans hV, e, fun _ => rfl, ?_, e.bijective⟩
  intro y
  change ((c⁻¹ : Fˣ) : F) * (y : F) = _
  rw [Units.val_inv_eq_inv_val]

end SubspaceScale
