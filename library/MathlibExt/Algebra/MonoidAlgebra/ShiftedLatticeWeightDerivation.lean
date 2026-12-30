/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import MathlibExt.Algebra.MonoidAlgebra.WeightedDerivation

/-! # Shifted weight derivations on lattice algebras -/

@[expose] public section

namespace AddMonoidAlgebra

variable (k : Type*) [Field k] {N : Type*} [AddCommGroup N]

/-- Let $k$ be a field of characteristic zero, $N$ a free abelian group of finite rank and
$M = \operatorname{Hom}_{\mathbb Z}(N,\mathbb Z)$. In the group algebra $k[M]$, the basis
monomials satisfy $\chi^m\chi^e = \chi^{m+e}$. For $u \in N$ and $e \in M$, the shifted
weight derivation applies the weighted derivation with weight $m \mapsto m(u)$ viewed in $k$,
then multiplies by $\chi^e$. Thus it sends $\chi^m$ to $m(u)\chi^{m+e}$. The characteristic,
freeness and rank assumptions retain the source's setting for this evaluation and shift.

Source: [A. Liendo, *Affine T-varieties of complexity one and locally nilpotent derivations*
(arXiv:0812.0802v2, §1.1, p. 3 and Notation 2.1, p. 9)][liendo2011affineV2].
[Journal edition, *Transformation Groups* 15 (2010), 389–425][liendo2010affine]
(not read; unverified). -/
noncomputable def shiftedLatticeWeightDerivation [_charZero : CharZero k]
    [_free : Module.Free ℤ N] [_finite : Module.Finite ℤ N] (u : N) (e : Module.Dual ℤ N) :
    Derivation k (AddMonoidAlgebra k (Module.Dual ℤ N)) (AddMonoidAlgebra k (Module.Dual ℤ N)) :=
  single e (1 : k) •
    weightedDerivation ((Int.castAddHom k).comp (Module.Dual.eval ℤ N u).toAddMonoidHom)

/-- Over a field $k$ of characteristic zero, let $M$ be the integral dual of a free abelian group
$N$ of finite rank. For $u \in N$, $e,m \in M$ and $r \in k$, the shifted weight derivation
sends $r\chi^m$ to $m(u)r\chi^{m+e}$, with $m(u)$ cast to $k$.

Source: [A. Liendo, *Affine T-varieties of complexity one and locally nilpotent derivations*
(arXiv:0812.0802v2, Notation 2.1, p. 9)][liendo2011affineV2] for the basis formula;
the scalar multiple is derived here by linearity.
[Journal edition, *Transformation Groups* 15 (2010), 389–425][liendo2010affine]
(not read; unverified). -/
@[simp] theorem shiftedLatticeWeightDerivation_single [CharZero k] [Module.Free ℤ N]
    [Module.Finite ℤ N] (u : N) (e m : Module.Dual ℤ N) (r : k) :
    shiftedLatticeWeightDerivation k u e (single m r) = single (m + e) ((m u : k) * r) := by
  simp [shiftedLatticeWeightDerivation, smul_eq_mul, single_mul_single, add_comm e m]

end AddMonoidAlgebra
