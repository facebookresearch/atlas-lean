/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.DescentCofaces
public import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatCech
public import MathlibExt.RingTheory.Flat.FaithfullyFlat.AlgebraDescent

@[expose] public noncomputable section

open scoped TensorProduct

universe u v

namespace WantedExt.AlgebraicGeometry.ExtendedAmitsur

abbrev term (R : Type u) (A M : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] : ℕ → ModuleCat.{v} R
  | 0 => ModuleCat.of R M
  | n + 1 => ModuleCat.of R (A ⊗[R] term R A M n)

def differential (R : Type u) (A M : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] :
    (n : ℕ) → term R A M n →ₗ[R] term R A M (n + 1)
  | 0 => TensorProduct.cechUnit R A M
  | n + 1 => TensorProduct.cechUnit R A (A ⊗[R] term R A M n) -
      (differential R A M n).lTensor A

/-- **Exactness of the extended Amitsur complex.** For a faithfully flat homomorphism
of commutative rings $R \to A$ and every $R$-module $M$, the extended Amitsur complex
$0 \to M \to A \otimes_R M \to A^{\otimes_R 2} \otimes_R M \to \cdots$
is exact in every degree $n \ge -1$, with no flatness assumption on $M$.

The right-associated terms are $C_0=M$ and $C_{k+1}=A\otimes_R C_k$.
The maps are $D_0(m)=1\otimes m$ and
$D_{k+1}= (x\mapsto 1\otimes x)-(\mathrm{id}_A\otimes D_k)$.
Thus $D_0=d^{-1}$ and $D_{n+1}=d^n=
\sum_{j=0}^{n+1}(-1)^j(\delta_j^n\otimes\mathrm{id}_M)$, where
$\delta_j^n$ inserts $1$ in position $j$, numbered from zero.
Exactness means $D_0$ is injective and
$\operatorname{im}D_k=\ker D_{k+1}$ for every $k\ge0$.

Source: The Stacks Project (commit `a04446e57ec1`),
[Lemma 35.3.6, Tag 023M](https://stacks.math.columbia.edu/tag/023M), for exactness in all degrees.

Source: The Stacks Project (same commit),
[Lemma 35.3.5, Tag 023L](https://stacks.math.columbia.edu/tag/023L), for the split-map case
used in the proof.

Source: A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
*Fundamental Algebraic Geometry*, AMS, 2005, Lemma 4.22, for the initial exact sequence only. -/
theorem_wanted extendedAmitsur_exact
    (R : Type u) (A M : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [Module.FaithfullyFlat R A] [AddCommGroup M] [Module R M] :
    Function.Injective (differential R A M 0) ∧
      ∀ n : ℕ, Function.Exact (differential R A M n) (differential R A M (n + 1))

end WantedExt.AlgebraicGeometry.ExtendedAmitsur
