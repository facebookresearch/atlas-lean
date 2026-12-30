/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Integrals in the linear dual of a Hopf algebra

The two integral identities use opposite factors of the coproduct. They make sense in the
full linear dual, without putting a coalgebra structure on that dual.
-/

@[expose] public section

namespace DualIntegrals

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- A **left integral** in the linear dual of a Hopf algebra $H$ over a field $k$ is a
linear form $\varphi$ such that $\sum h_1\varphi(h_2)=\varphi(h)1$ for every $h\in H$,
where $\Delta(h)=\sum h_1\otimes h_2$. It evaluates the second tensor factor. -/
def left (φ : Module.Dual k H) : Prop :=
  ∀ h : H, TensorProduct.rid k H (φ.lTensor H (Coalgebra.comul h)) = φ h • (1 : H)

/-- A **right integral** in the linear dual of a Hopf algebra $H$ over a field $k$ is a
linear form $\varphi$ such that $\sum \varphi(h_1)h_2=\varphi(h)1$ for every $h\in H$,
where $\Delta(h)=\sum h_1\otimes h_2$. It evaluates the first tensor factor. -/
def right (φ : Module.Dual k H) : Prop :=
  ∀ h : H, TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) = φ h • (1 : H)

variable (k H) in
/-- **The co-Frobenius condition in terms of integrals in the dual.** A Hopf algebra $H$
over a field $k$ is co-Frobenius if its full dual $H^*=\operatorname{Hom}_k(H,k)$ contains
a nonzero left integral. This means that some nonzero linear form $\varphi$ satisfies
$\sum h_1\varphi(h_2)=\varphi(h)1$ for all $h\in H$, writing the coproduct as
$\Delta(h)=\sum h_1\otimes h_2$. No finite-dimensionality or commutativity of $H$ is required.

Source: [M. Beattie, D. Bulacu and B. Torrecillas, *Radford’s S⁴ formula for co-Frobenius
Hopf algebras* (arXiv:math/0511535v2, 2 June 2006, §1.1, pp. 2–3, definitions immediately
before (1.7))][beattie2006radford] (not read; unverified).

Source: [M. Beattie, D. Bulacu and B. Torrecillas, *Radford’s S⁴ formula for co-Frobenius
Hopf algebras* (Journal of Algebra 307 (2007), no. 1, 330–342,
Zbl 1115.16016)][beattie2007radford] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (HopfAlgebra)][mathlib-v4-36-0]. -/
def coFrobenius : Prop :=
  ∃ φ : Module.Dual k H, φ ≠ 0 ∧ left φ

/-- Let $H$ be a Hopf algebra over a field $k$ and $\varphi\in H^*$. For every decomposition
$\Delta(h)=\sum_i a_i\otimes b_i$, the contractions on the second and first factors are
$\sum_i \varphi(b_i)a_i$ and $\sum_i \varphi(a_i)b_i$, respectively. The co-Frobenius
condition is equivalent to the existence of a nonzero functional whose contraction on the
second factor gives its value at $h$ times the unit for every $h\in H$.

Source: [The Mathlib Community, *Mathlib* (Coalgebra.Repr.eq, LinearMap.lTensor_tmul,
LinearMap.rTensor_tmul, TensorProduct.rid_tmul and TensorProduct.lid_tmul)][mathlib-v4-36-0]. -/
theorem rules (φ : Module.Dual k H) :
    (∀ (h : H) (ι : Type*) (r : Coalgebra.Repr k h ι),
      TensorProduct.rid k H (φ.lTensor H (Coalgebra.comul h)) =
        ∑ i ∈ r.index, φ (r.right i) • r.left i) ∧
    (∀ (h : H) (ι : Type*) (r : Coalgebra.Repr k h ι),
      TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) =
        ∑ i ∈ r.index, φ (r.left i) • r.right i) ∧
    (coFrobenius k H ↔ ∃ f : Module.Dual k H, f ≠ 0 ∧
      ∀ h : H, TensorProduct.rid k H (f.lTensor H (Coalgebra.comul h)) = f h • (1 : H)) := by
  refine ⟨?_, ?_, Iff.rfl⟩ <;> intro h ι r <;> simp [← r.eq, map_sum]

end DualIntegrals
