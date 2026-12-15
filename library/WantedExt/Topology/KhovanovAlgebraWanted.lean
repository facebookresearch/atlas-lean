/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import MathlibExt.Topology.Knot.KhovanovAlgebra

/-!
# Khovanov's graded rank-two Frobenius algebra: wanted results

The identities and degrees of the structure maps of Khovanov's algebra
`MathlibExt.Topology.Knot.Khovanov.KhovanovAlgebra R` $= R[X]/(X^2)$, its graded rank over
$\mathbb{Z}$, and its description as the extension of scalars of the algebra over $\mathbb{Z}$.

* `KhovanovAlgebra.isFrobenius`: the algebra, coalgebra and Frobenius identities.
* `KhovanovAlgebra.isGraded`: the basis $1, X$, the quantum grading and the degrees of the maps.
* `KhovanovAlgebra.rank_grading_int`: $\operatorname{qdim}(A) = q + q^{-1}$.
* `KhovanovAlgebra.baseChange`: $A_R$ is $A \otimes_{\mathbb{Z}} R$ with the extended maps.
-/

@[expose] public section

open TensorProduct

namespace MathlibExt.Topology.Knot.Khovanov.KhovanovAlgebra

/-- The generator $v_- = X$ of $A_R = R[X]/(X^2)$, the class of $X$. -/
local notation "v₋[" R "]" => AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R)

/-- The unit $\iota : R \to A_R$. -/
local notation "ι[" R "]" => Algebra.linearMap R (KhovanovAlgebra R)

/-- The multiplication $m : A_R \otimes_R A_R \to A_R$. -/
local notation "m[" R "]" => LinearMap.mul' R (KhovanovAlgebra R)

/-- **Khovanov's algebra is a commutative Frobenius algebra.** Let $R$ be a commutative ring and
$A_R = R[X]/(X^2)$ with unit $\iota(1) = 1$, counit $\varepsilon(1) = 0$, $\varepsilon(X) = 1$,
multiplication $m(a \otimes b) = ab$ and comultiplication $\Delta(1) = 1 \otimes X + X \otimes 1$,
$\Delta(X) = X \otimes X$ (all tensor products over $R$). Then
1. $(A_R, m, \iota)$ is a commutative, associative, unital algebra:
   $m \circ \tau = m$ for the swap $\tau$ of the two factors,
   $m \circ (m \otimes \mathrm{id}) = m \circ (\mathrm{id} \otimes m)$ (after reassociating
   $(A_R \otimes A_R) \otimes A_R \cong A_R \otimes (A_R \otimes A_R)$), and
   $m(\iota(r) \otimes a) = r a = m(a \otimes \iota(r))$;
2. $(A_R, \Delta, \varepsilon)$ is a cocommutative, coassociative, counital coalgebra:
   $\tau \circ \Delta = \Delta$, $(\Delta \otimes \mathrm{id}) \circ \Delta =
   (\mathrm{id} \otimes \Delta) \circ \Delta$ (after reassociating), and
   $(\varepsilon \otimes \mathrm{id}) \circ \Delta = \mathrm{id} =
   (\mathrm{id} \otimes \varepsilon) \circ \Delta$ (identifying $R \otimes A_R$ and
   $A_R \otimes R$ with $A_R$);
3. the Frobenius identity holds:
   $(m \otimes \mathrm{id}) \circ (\mathrm{id} \otimes \Delta) = \Delta \circ m =
   (\mathrm{id} \otimes m) \circ (\Delta \otimes \mathrm{id})$ as maps
   $A_R \otimes A_R \to A_R \otimes A_R$ (after reassociating).

For $R = \mathbb{Z}$ this is Khovanov's algebra $A$; for a general $R$, `baseChange` identifies
$A_R$ and its maps with the extension of scalars of those of $A$.

Sources:
- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), 359-426,
  arXiv:math/9908171v2, §7.1, (149)-(151) and identity (16) (for $R = \mathbb{Z}$:
  the algebra and coalgebra symmetries, and
  $\Delta \circ m = (m \otimes \mathrm{Id}) \circ (\mathrm{Id} \otimes \Delta)$); §2.2 states the
  coassociativity of $\Delta$, over $\mathbb{Z}[c]$.
- M. Khovanov, *Link homology and Frobenius extensions*, Fund. Math. 190 (2006), 179-190,
  arXiv:math/0411447v2, Proposition 1 and formula (1) (the Frobenius system
  $(\mathbb{Z}, \mathbb{Z}[X]/(X^2), \epsilon, \Delta)$: $\Delta$ is a coassociative,
  cocommutative $A$-bimodule map with $(\epsilon \otimes \mathrm{Id})\Delta = \mathrm{Id}$) and
  "Base change" (the base change of a Frobenius system along a ring map $\mathbb{Z} \to R$ is a
  Frobenius system).

The sources do not state these identities for $R[X]/(X^2)$ over a general $R$; Khovanov (2006)
states that the extension of scalars $A \otimes_{\mathbb{Z}} R$ is a Frobenius system, which
`baseChange` identifies with $A_R$. -/
theorem_wanted isFrobenius (R : Type*) [CommRing R] :
    m[R] ∘ₗ (TensorProduct.comm R _ _).toLinearMap = m[R] ∧
    m[R] ∘ₗ (m[R]).rTensor _ =
      m[R] ∘ₗ (m[R]).lTensor _ ∘ₗ (TensorProduct.assoc R _ _ _).toLinearMap ∧
    m[R] ∘ₗ (ι[R]).rTensor _ ∘ₗ (TensorProduct.lid R _).symm.toLinearMap = LinearMap.id ∧
    m[R] ∘ₗ (ι[R]).lTensor _ ∘ₗ (TensorProduct.rid R _).symm.toLinearMap = LinearMap.id ∧
    (TensorProduct.comm R _ _).toLinearMap ∘ₗ comul R = comul R ∧
    (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ (comul R).rTensor _ ∘ₗ comul R =
      (comul R).lTensor _ ∘ₗ comul R ∧
    (TensorProduct.lid R _).toLinearMap ∘ₗ (counit R).rTensor _ ∘ₗ comul R = LinearMap.id ∧
    (TensorProduct.rid R _).toLinearMap ∘ₗ (counit R).lTensor _ ∘ₗ comul R = LinearMap.id ∧
    (m[R]).rTensor _ ∘ₗ (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ (comul R).lTensor _ =
      comul R ∘ₗ m[R] ∧
    comul R ∘ₗ m[R] =
      (m[R]).lTensor _ ∘ₗ (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ (comul R).rTensor _

/-- **Basis, quantum grading and degrees of the structure maps.** Let $R$ be a commutative ring
and $A_R = R[X]/(X^2)$ with its unit $\iota$, counit $\varepsilon$, multiplication $m$ and
comultiplication $\Delta$ (`isFrobenius`). Then
1. $A_R$ is a free $R$-module with basis $v_+ = 1$, $v_- = X$;
2. $A_R$ is the internal direct sum of the components of its quantum grading, $R \cdot 1$ in
   degree $+1$ and $R \cdot X$ in degree $-1$;
3. with $R$ graded in degree $0$ and $A_R \otimes_R A_R$ graded by
   $\deg(a \otimes b) = \deg a + \deg b$, the unit $\iota$ and the counit $\varepsilon$ are
   homogeneous of degree $+1$, and the multiplication $m$ and the comultiplication $\Delta$ are
   homogeneous of degree $-1$.

Sources:
- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), 359-426,
  arXiv:math/9908171v2, §2.2, (11) and Proposition 1, (18) ($\deg(\iota) = 1$, $\deg(m) = -1$,
  $\deg(\epsilon) = 1$, $\deg(\Delta) = -1$, over $\mathbb{Z}[c]$), and §7.1 (for $\mathbb{Z}$:
  the integral specialization, with the
  free graded abelian group $A$ on $1$ and $X$ in degrees $1$ and $-1$).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2
  (2002), 337-370, arXiv:math/0201043v3, §3.1-3.2 ($v_\pm$ of degrees $\pm 1$;
  merge and split decrease degree by one).

The sources state these for $R = \mathbb{Z}$ (and Khovanov over $\mathbb{Z}[c]$); they do not
state them for a general commutative ring $R$. -/
theorem_wanted isGraded (R : Type*) [CommRing R] :
    (∃ b : Module.Basis (Fin 2) R (KhovanovAlgebra R), b 0 = 1 ∧ b 1 = v₋[R]) ∧
    DirectSum.IsInternal (grading R) ∧
    ZGrading.IsHomogeneousOfDegree (ZGrading.base R) (grading R) 1 (ι[R]) ∧
    ZGrading.IsHomogeneousOfDegree (grading R) (ZGrading.base R) 1 (counit R) ∧
    ZGrading.IsHomogeneousOfDegree (ZGrading.tensor (grading R) (grading R)) (grading R) (-1)
      (m[R]) ∧
    ZGrading.IsHomogeneousOfDegree (grading R) (ZGrading.tensor (grading R) (grading R)) (-1)
      (comul R)

/-- **Graded rank of Khovanov's algebra.** The graded rank of $A = \mathbb{Z}[X]/(X^2)$ with its
quantum grading, $\sum_j \operatorname{rank}_{\mathbb{Z}}(A_j)\, q^j$, is
$\operatorname{qdim}(A) = q + q^{-1}$.

Source: D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom.
Topol. 2 (2002), 337-370, arXiv:math/0201043v3, §3.1.
The source states it for the graded vector space $V$ over a field; it does not state the version
over $\mathbb{Z}$ with ranks. -/
theorem_wanted rank_grading_int :
    ZGrading.rank (grading ℤ) = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)

/-- **Extension of scalars.** For every commutative ring $R$ there is an isomorphism of
$R$-algebras $e : R \otimes_{\mathbb{Z}} A \to A_R$ from the extension of scalars of
$A = \mathbb{Z}[X]/(X^2)$ to $A_R = R[X]/(X^2)$ with $e(1 \otimes X) = X$, and $e$ carries the
extended counit and comultiplication of $A$ to those of $A_R$: $\varepsilon_R \circ e$ is the
extension of scalars $\mathrm{id}_R \otimes \varepsilon$ followed by
$R \otimes_{\mathbb{Z}} \mathbb{Z} \cong R$, and $\Delta_R \circ e$ is
$\mathrm{id}_R \otimes \Delta$ followed by the canonical isomorphism
$R \otimes_{\mathbb{Z}} (A \otimes_{\mathbb{Z}} A) \cong
(R \otimes_{\mathbb{Z}} A) \otimes_R (R \otimes_{\mathbb{Z}} A)$ and $e \otimes e$; and $e$
carries the extended grading of $A$, with $R$ in degree $0$, to the quantum grading of $A_R$: for
every $j \in \mathbb{Z}$, $e$ maps $R \otimes_{\mathbb{Z}} A_j$ (the extension of scalars of the
degree-$j$ component $A_j$) onto $(A_R)_j$. Being an algebra isomorphism, $e$ also carries the
extended unit and multiplication of $A$ to those of $A_R$.

Source: M. Khovanov, *Link homology and Frobenius extensions*, Fund. Math. 190 (2006), 179-190,
arXiv:math/0411447v2, "Base change" (the Frobenius system $A' = A \otimes_R R'$ with
comultiplication and counit induced by tensoring with the identity of $R'$). The source does not
state the identification of $R \otimes_{\mathbb{Z}} A$ with $R[X]/(X^2)$ or the grading of
$A_R$. -/
theorem_wanted baseChange (R : Type*) [CommRing R] :
    ∃ e : R ⊗[ℤ] KhovanovAlgebra ℤ ≃ₐ[R] KhovanovAlgebra R,
      e (1 ⊗ₜ v₋[ℤ]) = v₋[R] ∧
      counit R ∘ₗ e.toLinearMap =
        (Algebra.TensorProduct.rid ℤ R R).toLinearMap ∘ₗ (counit ℤ).baseChange R ∧
      comul R ∘ₗ e.toLinearMap =
        TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
          (AlgebraTensorModule.distribBaseChange ℤ R _ _).toLinearMap ∘ₗ
            (comul ℤ).baseChange R ∧
      ∀ j : ℤ, Submodule.map e.toLinearMap ((grading ℤ j).baseChange R) = grading R j

end MathlibExt.Topology.Knot.Khovanov.KhovanovAlgebra
