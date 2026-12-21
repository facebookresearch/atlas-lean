/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# A nilpotent in an inseparable tensor square

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, discussion after Example 1.19.
-/

open scoped TensorProduct
namespace Algebra.TensorProduct

/-- **A nonzero nilpotent in the tensor square of an inseparable field extension.**
Let $L/k$ be a finite extension in prime characteristic $p$. If $a$ is not in the ground
field but $a^p$ is, the element $a\otimes1-1\otimes a$ of $L\otimes_k L$ is nonzero with
zero $p$th power. In particular this tensor square is not reduced.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, p. 24, discussion immediately after Example 1.19. -/
public theorem inseparable_tensor_difference_nonzero_nilpotent {k L : Type*} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : L) (ha : a ∉ Set.range (algebraMap k L)) (hp : a ^ p ∈ Set.range (algebraMap k L)) :
    let d := a ⊗ₜ[k] (1 : L) - (1 : L) ⊗ₜ[k] a
    d ≠ 0 ∧ d ^ p = 0 ∧ ¬ IsReduced (L ⊗[k] L) := by
  intro d
  let U := LinearMap.range (Algebra.linearMap k L)
  obtain ⟨g,hga,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := U) ha inferInstance
  have hgone : g 1 = 0 := by
    have : g 1 ∈ U.map g := ⟨1,⟨1,map_one (algebraMap k L)⟩,rfl⟩
    rwa [hg,Submodule.mem_bot] at this
  have hd : d ≠ 0 := by
    intro he
    have eqn := congrArg (_root_.TensorProduct.map g (LinearMap.id : L →ₗ[k] L)) he
    have H := congrArg (_root_.TensorProduct.lid k L) eqn
    exact hga (by simpa [d,hgone,Algebra.smul_def] using H)
  obtain ⟨t,ht⟩ := hp
  have hpow : d^p=0 := by
    let : Nontrivial (L ⊗[k] L) := ⟨⟨d,0,hd⟩⟩
    let : CharP (L ⊗[k] L) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    dsimp [d]; rw [sub_pow_char,tmul_pow,tmul_pow,one_pow,←ht,tmul_one_eq_one_tmul,sub_self]
  exact ⟨hd,hpow,fun _ => hd (IsNilpotent.eq_zero ⟨p,hpow⟩)⟩

end Algebra.TensorProduct
