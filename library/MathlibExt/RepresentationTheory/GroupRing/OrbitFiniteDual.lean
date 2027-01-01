/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The identity coefficient of a regular-module-valued cochain

Use left modules throughout. The coefficient of $g$ at $x$ is the scalar cochain evaluated
at $g^{-1}x$, not at $gx$. No finite-group assumption enters the reconstruction.
-/

public noncomputable section

open MonoidAlgebra Set

namespace CoverCochains

variable {G : Type*} [Group G]
abbrev A (G : Type*) := MonoidAlgebra ℤ G
abbrev unitAt (g : G) : A G := MonoidAlgebra.of ℤ G g
variable {M : Type*} [AddCommGroup M] [Module (A G) M]

abbrev translate (g : G) (x : M) : M := unitAt g • x

lemma translate_mul (g h : G) (x : M) : translate (g*h) x = translate g (translate h x) := by
  exact (congrArg (· • x) ((MonoidAlgebra.of ℤ G).map_mul g h)).trans (mul_smul ..)

/-- **Scalar cochains with finite support along translates.** On a left $\mathbb Z[G]$-module
consider integer-valued additive functionals for which, at each $x$, the coefficients
$g\mapsto f(g^{-1}x)$ are supported on finitely many group elements. This defines an
additive subgroup of the full integer dual, also when $G$ is infinite.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed pp. 334–335, for finite
cellular cochains on the cover. The module-wide support condition is formulated here. -/
def orbitDual (G M : Type*) [Group G] [AddCommGroup M] [Module (A G) M] : AddSubgroup (M →+ ℤ) where
  carrier := {f | ∀ x : M, (Function.support (fun g : G => f (translate g⁻¹ x))).Finite}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro f h hf hh x
    apply ((hf x).union (hh x)).subset; intro g hg
    by_cases he : f (translate g⁻¹ x) = 0
    · exact Or.inr fun hh => hg (by change f _ + h _ = 0; rw [he, zero_add]; exact hh)
    · exact Or.inl he
  neg_mem' := by intro f hf x; simpa [Function.support, neg_eq_zero] using hf x

abbrev Regular (G M : Type*) [Group G] [AddCommGroup M] [Module (A G) M] := M →ₗ[A G] A G

def extract (F : Regular G M) : M →+ ℤ :=
  (Finsupp.applyAddHom 1).comp (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp F.toAddMonoidHom)

lemma extract_apply (F : Regular G M) (x : M) : extract F x = (F x).coeff 1 := by rfl

lemma coefficient (F : Regular G M) (x : M) (g : G) :
    extract F (translate g⁻¹ x) = (F x).coeff g := by
  change (F (unitAt g⁻¹ • x)).coeff 1 = _; rw [map_smul]; change (single g⁻¹ 1 * F x).coeff 1 = _
  simp [coeff_single_mul_apply]

lemma extract_finite (F : Regular G M) : extract F ∈ orbitDual G M := by
  intro x; simp_rw [coefficient]; simp

private def assembleAdd (f : orbitDual G M) : M →+ A G := AddMonoidHom.mk'
  (fun x => MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ (f.property x))) (by
    intro x y; ext g; change f.val (unitAt g⁻¹ • (x+y)) = f.val _ + f.val _; rw [smul_add, map_add])

private lemma assemble_shift (f : orbitDual G M) (x : M) (h : G) :
    assembleAdd f (translate h x) = unitAt h * assembleAdd f x := by
  ext g; rw [show unitAt h = single h 1 from rfl, coeff_single_mul_apply, one_mul]
  change f.val (translate g⁻¹ (translate h x)) = f.val (translate (h⁻¹*g)⁻¹ x)
  rw [← translate_mul]; simp

/-- **Reconstructing a group-ring cochain from its identity coefficient.** For a left
$\mathbb Z[G]$-module $M$, taking the coefficient of the identity is an additive isomorphism
from the group-ring-linear maps $M\to\mathbb Z[G]$ to the orbit-finite integer dual.
The inverse assigns coefficient $f(g^{-1}x)$ to $g$ at $x$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for cellular maps and
the inverse-translate formula. The extension to arbitrary left modules is derived here. -/
def identityCoeff : Regular G M ≃+ orbitDual G M where
  toFun F := ⟨extract F, extract_finite F⟩
  invFun f :=
    { toAddHom := assembleAdd f
      map_smul' := by
        intro a x; change assembleAdd f (a • x) = a * assembleAdd f x
        induction a using MonoidAlgebra.induction_on with
        | of g => exact assemble_shift f x g
        | add a b ha hb => rw [add_smul, map_add, ha, hb, add_mul]
        | smul z a ha =>
          rw [show (z • a) • x = z • (a • x) by exact smul_assoc .., map_zsmul, ha,
            smul_mul_assoc] }
  left_inv F := by ext x g; exact coefficient F x g
  right_inv f := by
    apply Subtype.ext; ext x; change f.val (unitAt (1 : G)⁻¹ • x) = _
    rw [inv_one, show unitAt (1 : G) = 1 from map_one _, one_smul]
  map_add' F H := by apply Subtype.ext; ext x; rfl

lemma identityCoeff_apply (F : Regular G M) (x : M) :
    (identityCoeff F).val x = (F x).coeff 1 := by rfl

lemma reconstruct_coeff (f : orbitDual G M) (x : M) (g : G) :
    (identityCoeff.symm f x).coeff g = f.val (translate g⁻¹ x) := by rfl

variable {N : Type*} [AddCommGroup N] [Module (A G) N]

def pull (u : M →ₗ[A G] N) : orbitDual G N →+ orbitDual G M := AddMonoidHom.mk'
  (fun f => ⟨f.val.comp u.toAddMonoidHom, fun x => by
    simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, translate, map_smul] using
      f.property (u x)⟩) (fun _ _ => rfl)

lemma pull_read (u : M →ₗ[A G] N) (F : Regular G N) :
    pull u (identityCoeff F) = identityCoeff (F.comp u) := by rfl

end CoverCochains
