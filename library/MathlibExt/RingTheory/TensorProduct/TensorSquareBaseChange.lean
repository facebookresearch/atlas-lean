/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of the tensor square and its multiplication map

Let `B` and `A'` be commutative algebras over a commutative semiring `A`, and let `A'` act on
`B ⊗[A] A'` and on `(B ⊗[A] B) ⊗[A] A'` through the right factor.

* `Algebra.TensorProduct.tensorSquareBaseChange`: the `A'`-algebra isomorphism from
  `(B ⊗[A] B) ⊗[A] A'` to `(B ⊗[A] A') ⊗[A'] (B ⊗[A] A')`.
* `Algebra.TensorProduct.lmul'_comp_tensorSquareBaseChange`: it turns the base change of the
  multiplication map of `B` into the multiplication map of `B ⊗[A] A'`.
* `Algebra.TensorProduct.exists_algEquiv_tensorSquare_baseChange`: both facts in one statement.

The linear counterpart, with the scalars on the left, is Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Algebra.TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A B A' : Type*) [CommSemiring A] [CommSemiring B] [CommSemiring A']
  [Algebra A B] [Algebra A A']

/-- Let $A$ be a commutative semiring and $B, A'$ commutative $A$-algebras. This is the
isomorphism of $A'$-algebras
$(B \otimes_A B) \otimes_A A' \cong (B \otimes_A A') \otimes_{A'} (B \otimes_A A')$ sending
$(b \otimes c) \otimes a'$ to $(b \otimes 1) \otimes (c \otimes a')$. Here $A'$ acts on
$(B \otimes_A B) \otimes_A A'$ and on $B \otimes_A A'$ through the right factor. -/
def tensorSquareBaseChange :
    (B ⊗[A] B) ⊗[A] A' ≃ₐ[A'] (B ⊗[A] A') ⊗[A'] (B ⊗[A] A') :=
  (commRight A A' (B ⊗[A] B)).symm.trans <|
    ((cancelBaseChange A A' A' (A' ⊗[A] B) B).trans
      (Algebra.TensorProduct.assoc A A A' A' B B)).symm.trans <|
    congr (commRight A A' B) (commRight A A' B)

variable {A B A'}

/-- The isomorphism from $(B \otimes_A B) \otimes_A A'$ to
$(B \otimes_A A') \otimes_{A'} (B \otimes_A A')$ sends $(b \otimes c) \otimes a'$ to
$(b \otimes 1) \otimes (c \otimes a')$, for commutative algebras $B, A'$ over a commutative
semiring $A$. -/
@[simp]
theorem tensorSquareBaseChange_tmul (b c : B) (a' : A') :
    tensorSquareBaseChange A B A' ((b ⊗ₜ[A] c) ⊗ₜ[A] a') =
      (b ⊗ₜ[A] (1 : A')) ⊗ₜ[A'] (c ⊗ₜ[A] a') := by
  have h (x : B) : x ⊗ₜ[A] a' = a' • (x ⊗ₜ[A] (1 : A')) := by
    simp [Algebra.smul_def, right_algebraMap_apply]
  change (b ⊗ₜ[A] a') ⊗ₜ[A'] (c ⊗ₜ[A] (1 : A')) = _
  rw [h b, h c, _root_.TensorProduct.smul_tmul]

/-- The inverse isomorphism from $(B \otimes_A A') \otimes_{A'} (B \otimes_A A')$ to
$(B \otimes_A B) \otimes_A A'$ sends $(b \otimes s) \otimes (c \otimes t)$ to
$(b \otimes c) \otimes st$, for commutative algebras $B, A'$ over a commutative semiring $A$. -/
@[simp]
theorem tensorSquareBaseChange_symm_tmul (b c : B) (s t : A') :
    (tensorSquareBaseChange A B A').symm ((b ⊗ₜ[A] s) ⊗ₜ[A'] (c ⊗ₜ[A] t)) =
      (b ⊗ₜ[A] c) ⊗ₜ[A] (s * t) := by
  rw [mul_comm]
  rfl

variable (A B A')

/-- Let $B$ and $A'$ be commutative algebras over a commutative semiring $A$, and write
$\mu : B \otimes_A B \to B$ and
$\mu' : (B \otimes_A A') \otimes_{A'} (B \otimes_A A') \to B \otimes_A A'$ for the two
multiplication maps. The isomorphism $\Phi$ from $(B \otimes_A B) \otimes_A A'$ to
$(B \otimes_A A') \otimes_{A'} (B \otimes_A A')$ that sends $(b \otimes c) \otimes a'$ to
$(b \otimes 1) \otimes (c \otimes a')$ satisfies
$\mu' \circ \Phi = \mu \otimes_A \mathrm{id}_{A'}$. -/
theorem lmul'_comp_tensorSquareBaseChange :
    ((lmul' A' (S := B ⊗[A] A')).restrictScalars A).comp
        ((tensorSquareBaseChange A B A' :
          (B ⊗[A] B) ⊗[A] A' →ₐ[A'] (B ⊗[A] A') ⊗[A'] (B ⊗[A] A')).restrictScalars A) =
      map (lmul' A (S := B)) (AlgHom.id A A') := by
  ext <;> simp [one_def]

/-- **Base change of the tensor square and its multiplication map.** Let $A$ be a commutative
semiring, for example a commutative ring, and let $B, A'$ be commutative $A$-algebras. Set
$B' = B \otimes_A A'$, $D = B \otimes_A B$ and $D' = B' \otimes_{A'} B'$, where $A'$ acts on
$B'$ and on $D \otimes_A A'$ through the right factor. Write $\mu : D \to B$ and
$\mu' : D' \to B'$ for multiplication. There is an isomorphism of $A'$-algebras
$\Phi : D \otimes_A A' \to D'$ with
$\Phi((b \otimes c) \otimes a') = (b \otimes 1) \otimes (c \otimes a')$ for all
$b, c \in B$ and $a' \in A'$, and $\mu' \circ \Phi = \mu \otimes_A \mathrm{id}_{A'}$ as maps
to $B'$.

Source: [A. Grothendieck, *Éléments de géométrie algébrique I. Le langage des schémas*
(Corollary 3.3.10 and (3.3.10.1), p. 110) (not read; unverified)][grothendieck1960egai].

Source: [A. Grothendieck, *Éléments de géométrie algébrique IV, quatrième partie*
(§16.3.7, p. 15, and the proof of Proposition 16.4.5, p. 19)
(not read; unverified)][grothendieck1967egaiv4]. -/
theorem exists_algEquiv_tensorSquare_baseChange :
    ∃ Φ : (B ⊗[A] B) ⊗[A] A' ≃ₐ[A'] (B ⊗[A] A') ⊗[A'] (B ⊗[A] A'),
      (∀ (b c : B) (a' : A'),
        Φ ((b ⊗ₜ[A] c) ⊗ₜ[A] a') = (b ⊗ₜ[A] (1 : A')) ⊗ₜ[A'] (c ⊗ₜ[A] a')) ∧
      ((lmul' A' (S := B ⊗[A] A')).restrictScalars A).comp
          ((Φ : (B ⊗[A] B) ⊗[A] A' →ₐ[A'] (B ⊗[A] A') ⊗[A'] (B ⊗[A] A')).restrictScalars A) =
        map (lmul' A (S := B)) (AlgHom.id A A') :=
  ⟨tensorSquareBaseChange A B A', tensorSquareBaseChange_tmul,
    lmul'_comp_tensorSquareBaseChange A B A'⟩

end Algebra.TensorProduct
