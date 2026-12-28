/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomogeneous
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientAction
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Canonical
meta import Mathlib.Tactic.Abel

/-!
# Exterior-first Chevalley–Eilenberg chains with coefficients

Let R be commutative, L an R-Lie algebra and M a compatible left Lie
module. The chain term is Λ_R^nL⊗M, and its differential is the
homogeneous restriction of the ambient coefficient boundary. It is
the bracket term tensored with M plus signed coefficient deletion,
with action sign (−1)^{i+1}. The first boundary gives −[x,m].

Linear differential naturality holds for coefficient homomorphisms
with independent carrier universes. For literal categorical chain maps,
the coefficient modules occupy one universe w, and the chain category
has height max{u,v,w}. The component map is id_{Λ^nL}⊗f and
preserves identity and composition.

Changing to right coefficients uses m·x=−[x,m] and swaps the tensor
factors. No projectivity or finiteness assumption on the Lie module
is part of the chain construction.

References: C. A. Weibel, An Introduction to Homological Algebra,
Definition 7.7.1 and Corollary 7.7.3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w w'

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]

section ModuleOnly

variable (L : Type v) [AddCommGroup L] [Module R L]
variable (M : Type w) [AddCommGroup M] [Module R M]

/-- Let R be commutative and L, M R-modules.
The degree-n exterior-first coefficient object is Λ_R^nL⊗M
in ModuleCat over R at height max{u,v,w}. Neither a Lie bracket
on L nor a Lie action on M is needed to form this tensor object;
the chain terms of an R-Lie algebra L with coefficients in a
Lie module M are a special case. -/
abbrev coefficientChainObject (n : ℕ) : ModuleCat.{max u v w} R :=
  ModuleCat.of R ((⋀[R]^n L) ⊗[R] M)

end ModuleOnly

variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]

variable [LieRingModule L M] [LieModule R L M]

private def coefficientActionSum (n : ℕ) (v : Fin (n + 1) → L) (m : M) :
    ExteriorAlgebra R L ⊗[R] M :=
  ∑ i : Fin (n + 1), (-1 : R) ^ (i.val + 1) •
    (ExteriorAlgebra.ιMulti R n (v ∘ i.succAbove) ⊗ₜ[R] ⁅v i, m⁆)

omit [LieModule R L M] in
private theorem coefficientActionSum_cons (n : ℕ) (x : L)
    (v : Fin (n + 1) → L) (m : M) :
    coefficientActionSum R L M (n + 1) (Fin.cons x v) m =
      -(ExteriorAlgebra.ιMulti R (n + 1) v ⊗ₜ[R] ⁅x, m⁆) -
        coefficientInsertion R L M x (coefficientActionSum R L M n v m) := by
  have hzero : Fin.cons x v ∘ (0 : Fin (n + 2)).succAbove = v := by
    funext j
    rfl
  have hsucc (i : Fin (n + 1)) :
      Fin.cons x v ∘ i.succ.succAbove = Fin.cons x (v ∘ i.succAbove) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Function.comp_apply, Fin.succ_succAbove_zero]
      rfl
    · rw [Function.comp_apply, Fin.succ_succAbove_succ]
      rfl
  rw [coefficientActionSum, Fin.sum_univ_succ, hzero]
  simp only [Fin.val_zero, zero_add, pow_one, Fin.cons_zero, sub_eq_add_neg]
  congr 1
  rw [coefficientActionSum, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have htail : Matrix.vecTail (Fin.cons x (v ∘ i.succAbove)) = v ∘ i.succAbove := by
    funext j
    rfl
  rw [hsucc, ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, htail]
  simp only [Fin.cons_succ, map_smul, coefficientInsertion_tmul, Fin.val_succ]
  rw [pow_succ, mul_neg_one]
  change (((-((-1 : R) ^ (i.val + 1))) •
      (ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n (v ∘ i.succAbove)))
      ⊗ₜ[R] ⁅v i, m⁆) =
    -((((-1 : R) ^ (i.val + 1)) •
      (ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n (v ∘ i.succAbove)))
      ⊗ₜ[R] ⁅v i, m⁆)
  exact (congrArg (fun a : ExteriorAlgebra R L => a ⊗ₜ[R] ⁅v i, m⁆)
    (neg_smul ((-1 : R) ^ (i.val + 1))
      (ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n (v ∘ i.succAbove)))).trans
        (TensorProduct.neg_tmul
          (((-1 : R) ^ (i.val + 1)) •
            (ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n (v ∘ i.succAbove)))
          ⁅v i, m⁆)

private theorem coefficientBoundary_ιMulti_split (n : ℕ) :
    ∀ (v : Fin (n + 1) → L) (m : M),
      coefficientBoundary R L M (ExteriorAlgebra.ιMulti R (n + 1) v ⊗ₜ[R] m) =
        boundary R L (ExteriorAlgebra.ιMulti R (n + 1) v) ⊗ₜ[R] m +
          coefficientActionSum R L M n v m := by
  induction n with
  | zero =>
      intro v m
      have haction : coefficientActionSum R L M 0 v m =
          -((1 : ExteriorAlgebra R L) ⊗ₜ[R] ⁅v 0, m⁆) := by
        unfold coefficientActionSum
        simp only [ExteriorAlgebra.ιMulti_zero_apply]
        change (∑ i : Fin 1, (-1 : R) ^ (i.val + 1) •
          ((1 : ExteriorAlgebra R L) ⊗ₜ[R] ⁅v i, m⁆)) = _
        rw [Fin.sum_univ_one (fun i : Fin 1 => (-1 : R) ^ (i.val + 1) •
          ((1 : ExteriorAlgebra R L) ⊗ₜ[R] ⁅v i, m⁆))]
        simp only [Fin.val_zero, zero_add, pow_one]
        change (((-1 : R) • (1 : ExteriorAlgebra R L)) ⊗ₜ[R] ⁅v 0, m⁆) =
          -((1 : ExteriorAlgebra R L) ⊗ₜ[R] ⁅v 0, m⁆)
        exact (congrArg (fun a : ExteriorAlgebra R L => a ⊗ₜ[R] ⁅v 0, m⁆)
          (neg_one_smul R (1 : ExteriorAlgebra R L))).trans
            (TensorProduct.neg_tmul (1 : ExteriorAlgebra R L) ⁅v 0, m⁆)
      have hboundary : boundary R L (ExteriorAlgebra.ιMulti R 1 v) = 0 := by
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
          mul_one, boundary_ι]
      have hcoefficient :
          coefficientBoundary R L M (ExteriorAlgebra.ιMulti R 1 v ⊗ₜ[R] m) =
            -((1 : ExteriorAlgebra R L) ⊗ₜ[R] ⁅v 0, m⁆) := by
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
          mul_one, coefficientBoundary_ι_tmul]
      have hrhs : boundary R L (ExteriorAlgebra.ιMulti R 1 v) ⊗ₜ[R] m +
          coefficientActionSum R L M 0 v m =
            -((1 : ExteriorAlgebra R L) ⊗ₜ[R] ⁅v 0, m⁆) := by
        simp only [hboundary, TensorProduct.zero_tmul, zero_add, haction]
      exact hcoefficient.trans hrhs.symm
  | succ n ih =>
      intro v m
      obtain ⟨x, v, rfl⟩ := Fin.exists_cons v
      have hword : ExteriorAlgebra.ιMulti R (n + 1 + 1) (Fin.cons x v) =
          ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R (n + 1) v := by
        have htail : Matrix.vecTail (Fin.cons x v) = v := by
          funext j
          rfl
        rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, htail]
      simp only [hword]
      rw [coefficientBoundary_ι_mul_tmul, boundary_ι_mul,
        coefficientDiagonalAction_tmul,
        ih v m, map_add, coefficientInsertion_tmul, coefficientActionSum_cons]
      simp only [TensorProduct.sub_tmul, TensorProduct.neg_tmul]
      abel

/-- Over an arbitrary commutative ring, for a Lie algebra `L` and compatible left
Lie module `M`, the canonical coefficient differential is the sum of the bracket
differential tensored with `M` and the signed action/deletion term, in every nonnegative
degree. The scalar, Lie-carrier, and coefficient universes are independent. -/
theorem coefficientDifferential_eq_bracket_add_action (n : ℕ) :
    coefficientDifferential R L M n =
      (differential R L n).rTensor M + coefficientActionBoundary R L M n := by
  apply TensorProduct.ext'
  intro a m
  have h : (coefficientDifferential R L M n).comp
      ((TensorProduct.mk R (⋀[R]^(n + 1) L) M).flip m) =
    ((differential R L n).rTensor M + coefficientActionBoundary R L M n).comp
      ((TensorProduct.mk R (⋀[R]^(n + 1) L) M).flip m) := by
    apply exteriorPower.linearMap_ext (R := R) (n := n + 1) (M := L)
      (N := (⋀[R]^n L) ⊗[R] M)
    apply AlternatingMap.ext
    intro v
    change coefficientDifferential R L M n
        (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m) =
      ((differential R L n).rTensor M)
          (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m) +
        coefficientActionBoundary R L M n
          (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m)
    apply DirectSum.subtype_rTensor_injective (fun k : ℕ => ⋀[R]^k L) M n
    rw [coefficientDifferential_inclusion_apply, map_add,
      coefficientActionBoundary_apply_ιMulti_tmul]
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply,
      exteriorPower.ιMulti_apply_coe, differential_coe, map_sum, map_smul]
    exact coefficientBoundary_ιMulti_split R L M n v m
  exact LinearMap.congr_fun h a

/-- For an ordered tuple of `n+1` Lie generators and a left coefficient `m`, the
canonical differential is the bracket-first boundary tensored with `m`, plus
`∑ i, (-1)^(i+1)` times the ordered wedge with generator `i` deleted and coefficient
`[v_i,m]`. This formula requires neither a basis nor a projectivity assumption. -/
theorem coefficientDifferential_apply_ιMulti_tmul (n : ℕ)
    (v : Fin (n + 1) → L) (m : M) :
    coefficientDifferential R L M n
        (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m) =
      bracketBoundary R L n v ⊗ₜ[R] m +
        ∑ i : Fin (n + 1), (-1 : R) ^ (i.val + 1) •
          (exteriorPower.ιMulti R n (v ∘ i.succAbove) ⊗ₜ[R] ⁅v i, m⁆) := by
  rw [coefficientDifferential_eq_bracket_add_action, LinearMap.add_apply,
    LinearMap.rTensor_tmul, differential_apply_ιMulti,
    coefficientActionBoundary_apply_ιMulti_tmul]


/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
The homogeneous coefficient boundaries define the nonnegative
R-module chain complex with degree-n term Λ_R^nL⊗M. -/
def coefficientComplex : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  ChainComplex.of (coefficientChainObject R L M)
    (fun n => ModuleCat.ofHom (coefficientDifferential R L M n))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, coefficientDifferential_comp_differential,
        ModuleCat.ofHom_zero])

@[simp]
theorem coefficientComplex_X (n : ℕ) :
    (coefficientComplex R L M).X n = coefficientChainObject R L M n :=
  rfl

@[simp]
theorem coefficientComplex_d_succ (n : ℕ) :
    (coefficientComplex R L M).d (n + 1) n =
      ModuleCat.ofHom (coefficientDifferential R L M n) := by
  simp only [coefficientComplex, ChainComplex.of_d]

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
Every differential between degrees i,j with i≠j+1 is zero;
only consecutive descending degrees carry the coefficient boundary. -/
theorem coefficientComplex_d_eq_zero (i j : ℕ) (h : i ≠ j + 1) :
    (coefficientComplex R L M).d i j = 0 :=
  ChainComplex.of_d_ne (coefficientChainObject R L M)
    (fun n => ModuleCat.ofHom (coefficientDifferential R L M n)) h

section Naturality

variable {N : Type w'} [AddCommGroup N] [Module R N]
  [LieRingModule L N] [LieModule R L N]

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
For an R-Lie module homomorphism f:M→N, with N in an
independent carrier universe,
(id_{Λ^nL}⊗f)d_n^M=d_n^N(id_{Λ^{n+1}L}⊗f). -/
theorem coefficientDifferential_naturality (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    (f.toLinearMap.lTensor (⋀[R]^n L)).comp (coefficientDifferential R L M n) =
      (coefficientDifferential R L N n).comp (f.toLinearMap.lTensor (⋀[R]^(n + 1) L)) := by
  have hinclusion (k : ℕ) (p : (⋀[R]^k L) ⊗[R] M) :
      ((⋀[R]^k L).subtype.rTensor N) ((f.toLinearMap.lTensor (⋀[R]^k L)) p) =
        (f.toLinearMap.lTensor (ExteriorAlgebra R L))
          (((⋀[R]^k L).subtype.rTensor M) p) :=
    LinearMap.congr_fun
      ((LinearMap.rTensor_comp_lTensor (⋀[R]^k L) (⋀[R]^k L).subtype f.toLinearMap).trans
        (LinearMap.lTensor_comp_rTensor (⋀[R]^k L) (⋀[R]^k L).subtype f.toLinearMap).symm) p
  apply LinearMap.ext
  intro p
  apply DirectSum.subtype_rTensor_injective (fun k : ℕ => ⋀[R]^k L) N n
  change ((⋀[R]^n L).subtype.rTensor N)
      ((f.toLinearMap.lTensor (⋀[R]^n L)) (coefficientDifferential R L M n p)) =
    ((⋀[R]^n L).subtype.rTensor N)
      (coefficientDifferential R L N n ((f.toLinearMap.lTensor (⋀[R]^(n + 1) L)) p))
  rw [hinclusion, coefficientDifferential_inclusion_apply,
    coefficientDifferential_inclusion_apply, hinclusion]
  simpa only [LinearMap.lTensor_def] using
    coefficientBoundary_naturality_apply R L M f
      (((⋀[R]^(n + 1) L).subtype.rTensor M) p)

end Naturality

section Maps

-- Native chain maps live in one ModuleCat universe. The preceding linear-map
-- naturality theorem retains independent universes.
variable {N P : Type w} [AddCommGroup N] [Module R N]
  [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
For an R-Lie module map f:M→N with M,N in one coefficient
universe w, the maps id_{Λ^nL}⊗f form a chain map
C_*(L,M)→C_*(L,N) at height max{u,v,w}. -/
def coefficientComplexMap (f : M →ₗ⁅R,L⁆ N) :
    coefficientComplex R L M ⟶ coefficientComplex R L N :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (f.toLinearMap.lTensor (⋀[R]^n L)))
    (fun n => by
      simp only [coefficientComplex_d_succ]
      exact congrArg ModuleCat.ofHom (coefficientDifferential_naturality R L M f n).symm)

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
For coefficients in a common universe, the degree-n component
of the chain map induced by f:M→N is id_{Λ_R^nL}⊗f. -/
@[simp]
theorem coefficientComplexMap_f (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    (coefficientComplexMap R L M f).f n =
      ModuleCat.ofHom (f.toLinearMap.lTensor (⋀[R]^n L)) :=
  rfl

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
For a coefficient Lie-module map f:M→N in the common
coefficient universe, the chain map sends a⊗m to a⊗f(m). -/
theorem coefficientComplexMap_f_tmul (f : M →ₗ⁅R,L⁆ N) (n : ℕ)
    (a : ⋀[R]^n L) (m : M) :
    ((coefficientComplexMap R L M f).f n).hom (a ⊗ₜ[R] m) = a ⊗ₜ[R] f m := by
  change f.toLinearMap.lTensor (⋀[R]^n L) (a ⊗ₜ[R] m) = a ⊗ₜ[R] f m
  simp only [LinearMap.lTensor_tmul, LieModuleHom.coe_toLinearMap]

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
The coefficient chain map induced by id_M is the identity
of C_*(L,M). -/
@[simp]
theorem coefficientComplexMap_id :
    coefficientComplexMap R L M (LieModuleHom.id : M →ₗ⁅R,L⁆ M) =
      𝟙 (coefficientComplex R L M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext' (R := R)
  intro a m
  change ((coefficientComplexMap R L M (LieModuleHom.id : M →ₗ⁅R,L⁆ M)).f n).hom
    (a ⊗ₜ[R] m) = a ⊗ₜ[R] m
  rw [coefficientComplexMap_f_tmul, LieModuleHom.id_apply]

/-- Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
For coefficient Lie-module maps f:M→N and g:N→P,
with all coefficients in one universe, the chain maps satisfy
C(g)C(f)=C(g∘f). -/
@[simp]
theorem coefficientComplexMap_comp (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) :
    coefficientComplexMap R L M f ≫ coefficientComplexMap R L N g =
      coefficientComplexMap R L M (g.comp f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext' (R := R)
  intro a m
  change ((coefficientComplexMap R L N g).f n).hom
      (((coefficientComplexMap R L M f).f n).hom (a ⊗ₜ[R] m)) =
    ((coefficientComplexMap R L M (g.comp f)).f n).hom (a ⊗ₜ[R] m)
  rw [coefficientComplexMap_f_tmul, coefficientComplexMap_f_tmul,
    coefficientComplexMap_f_tmul, LieModuleHom.comp_apply]

end Maps

end ChevalleyEilenberg
