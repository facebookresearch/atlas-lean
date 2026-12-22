/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Module

/-! # A scalar annihilator for a cyclic quartic minus module -/

namespace MetaMathlibExt

/-- **Two annihilating operators in a cyclic quartic action give a sum-of-squares annihilator.**
Suppose a cyclic group of order four with generator $\sigma$ acts on an abelian group $M$.
If $1+\sigma^2$ and $a+b\sigma$ annihilate $M$ for integers $a,b$, then $a^2+b^2$ annihilates
$M$. The hypotheses that $\sigma$ has order four and generates the group follow the source; the
proof uses only that $1+\sigma^2$ and $a+b\sigma$ annihilate $M$.

Source: F. Lemmermeyer, [*Reciprocity Laws: From Euler to Eisenstein*, Chapter 11](https://web.archive.org/web/20170922233407id_/http://www.rzuser.uni-heidelberg.de/%7Ehb3/RL11.pdf),
§11.4, Lemma 11.17, p. 376. -/
public theorem cyclic_quartic_minus_module_norm_annihilator {G M : Type*} [Group G]
    [AddCommGroup M] [DistribMulAction G M] (σ : G) (_ho : orderOf σ = 4)
    (_gen : Subgroup.zpowers σ = ⊤) (a b : ℤ)
    (minus : ∀ x : M, x + (σ ^ 2) • x = 0) (ann : ∀ x : M, a • x + b • (σ • x) = 0) (x : M) :
    (a ^ 2 + b ^ 2) • x = 0 := by
  have sqAct : σ • σ • x = -x := by
    simpa only [sq, mul_smul] using eq_neg_of_add_eq_zero_right (minus x)
  have other := ann (σ • x); rw [sqAct] at other
  calc (a ^ 2 + b ^ 2) • x = a • (a • x + b • (σ • x)) - b • (a • (σ • x) + b • (-x)) := by
         generalize σ • x = y; module
       _ = 0 := by rw [ann,other]; simp

end MetaMathlibExt
