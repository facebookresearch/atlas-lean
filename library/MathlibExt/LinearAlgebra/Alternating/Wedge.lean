/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The wedge product of scalar-valued alternating maps

Throughout, `Alt f` denotes Mathlib's `MultilinearMap.alternatization f`, the *unnormalised*
signed sum `∑ σ, sign σ • f (v ∘ σ)` over all permutations of the index type, and `f ⊗ g`
denotes the pointwise product `v ↦ f(v ∘ inl) * g(v ∘ inr)` of scalar-valued multilinear maps.

For alternating maps `a : M [⋀^ιa]→ₗ[R] R` and `b : M [⋀^ιb]→ₗ[R] R` with finite index types,
`AlternatingMap.wedge a b : M [⋀^ιa ⊕ ιb]→ₗ[R] R` is Mathlib's `AlternatingMap.domCoprod a b`
followed by multiplication `R ⊗[R] R → R`. Explicitly, it is the shuffle product
`(a ∧ b)(v) = ∑ sign(σ) a(v ∘ σ ∘ inl) b(v ∘ σ ∘ inr)`, the sum running over the permutations of
`ιa ⊕ ιb` modulo those that preserve `ιa` and `ιb`. Its normalisation is the *determinant
convention*: `(|ιa|! |ιb|!) • (a ∧ b) = Alt(a ⊗ b)` (`factorial_mul_factorial_smul_wedge`), so
over a field of characteristic zero `a ∧ b = (|ιa|! |ιb|!)⁻¹ • Alt(a ⊗ b)`
(`wedge_eq_inv_smul_alternatization`).

Over any commutative ring `R` we prove that the wedge product is bilinear, and that the wedge
product of linear forms `φ 0, …, φ (k - 1)` evaluates to the determinant `det (φ i (v j))`. When
`R` has no additive torsion (for instance a field of characteristic zero, or `ℤ`), we prove that
the wedge product is associative and graded commutative. Indexed by sum types these two
identities hold after reindexing by `Equiv.sumAssoc` and `Equiv.sumComm`, without signs. For
alternating maps on `Fin k`, the reindexed product
`AlternatingMap.wedgeFin a b : M [⋀^Fin (k + l)]→ₗ[R] R` is associative after the identification
`Fin ((k + l) + m) = Fin (k + (l + m))`, and satisfies `a ∧ b = (-1) ^ (k * l) • (b ∧ a)` after
the identification `Fin (l + k) = Fin (k + l)`. These identities hold over every commutative
ring; the torsion-freeness hypothesis only serves the method of proof used here.

That method is this file's identity `alternatization_wedge_alternatization`,
`Alt f ∧ Alt g = Alt(f ⊗ g)` for multilinear maps `f, g`, the scalar-valued form of Mathlib's
tensor-valued `MultilinearMap.domCoprod_alternatization`. It reduces each identity between wedge
products to the corresponding pointwise identity of products, up to factorials, which are then
cancelled.

## Main declarations

* `AlternatingMap.wedge`, `AlternatingMap.wedgeₗ`: the wedge product and its bundled bilinear
  version; `AlternatingMap.wedgeFin`: the product reindexed by `finSumFinEquiv`.
* `AlternatingMap.alternatization_wedge_alternatization`: `Alt f ∧ Alt g = Alt(f ⊗ g)`, and its
  consequences `alternatization_mul'_domCoprod_alternatization_left/right`, the unnormalised
  form of `Alt(Alt(f) ⊗ g) = Alt(f ⊗ g)`.
* `AlternatingMap.factorial_mul_factorial_smul_wedge`: the normalisation of the wedge product.
* `AlternatingMap.wedge_assoc`, `AlternatingMap.wedge_comm`, `AlternatingMap.wedgeFin_assoc`,
  `AlternatingMap.wedgeFin_comm`: associativity and graded commutativity.
* `AlternatingMap.wedgeProd`: the wedge product `φ 0 ∧ ⋯ ∧ φ (k - 1)` of `k` linear forms, with
  `wedgeProd_apply` (its value at `v` is `det (φ i (v j))`), `wedgeProd_wedgeFin_wedgeProd`
  (the wedge product of two such products is the product of the concatenated family) and
  `wedgeProd_eq_alternatingMapToDual_compAlternatingMap` (the comparison with Mathlib's pairing
  between the exterior powers of `M` and of its dual).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 14.11 (a)–(c) and (e).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Equiv

noncomputable section

namespace MultilinearMap

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Alternatization commutes with reindexing: for a multilinear map `f` on `ι → M` and an
equivalence `e : ι ≃ ι'`, the alternatization of `f.domDomCongr e` is the alternatization of
`f`, reindexed by `e`. -/
theorem alternatization_domDomCongr (e : ι ≃ ι') (f : (ι → M) →ₘₗ[R] N) :
    alternatization (f.domDomCongr e) = (alternatization f).domDomCongr e := by
  ext v
  simp only [alternatization_apply, AlternatingMap.domDomCongr_apply, domDomCongr_apply]
  refine (Fintype.sum_equiv (Equiv.permCongr e) _ _ fun τ => ?_).symm
  simp [Equiv.Perm.sign_permCongr, Equiv.permCongr_apply]

end MultilinearMap

namespace AlternatingMap

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
variable {ιa ιb ιc : Type*} [Fintype ιa] [Fintype ιb] [Fintype ιc] [DecidableEq ιa]
  [DecidableEq ιb] [DecidableEq ιc]

/-- The *wedge product* of two scalar-valued alternating maps `a` on `ιa → M` and `b` on
`ιb → M`: the alternating map on `ιa ⊕ ιb → M` obtained from `AlternatingMap.domCoprod a b` by
multiplying the two factors. It is the signed sum over the permutations of `ιa ⊕ ιb` modulo
those preserving `ιa` and `ιb` of `a(v ∘ σ ∘ inl) * b(v ∘ σ ∘ inr)`; with this normalisation
`(|ιa|! * |ιb|!) • a.wedge b` is the alternatization of the pointwise product
(`factorial_mul_factorial_smul_wedge`). -/
def wedge (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) : M [⋀^ιa ⊕ ιb]→ₗ[R] R :=
  (LinearMap.mul' R R).compAlternatingMap (a.domCoprod b)

private theorem wedge_eq_domCoprod' (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    a.wedge b = (LinearMap.mul' R R).compAlternatingMap (domCoprod' (a ⊗ₜ[R] b)) :=
  rfl

/-! ### Bilinearity -/

/-- The wedge product is additive in its first argument: `(a + a') ∧ b = a ∧ b + a' ∧ b`. -/
theorem add_wedge (a a' : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    (a + a').wedge b = a.wedge b + a'.wedge b := by
  rw [wedge_eq_domCoprod', TensorProduct.add_tmul, map_add, LinearMap.compAlternatingMap_add]
  rfl

/-- The wedge product is additive in its second argument: `a ∧ (b + b') = a ∧ b + a ∧ b'`. -/
theorem wedge_add (a : M [⋀^ιa]→ₗ[R] R) (b b' : M [⋀^ιb]→ₗ[R] R) :
    a.wedge (b + b') = a.wedge b + a.wedge b' := by
  rw [wedge_eq_domCoprod', TensorProduct.tmul_add, map_add, LinearMap.compAlternatingMap_add]
  rfl

/-- The wedge product commutes with scalars in its first argument: `(r • a) ∧ b = r • (a ∧ b)`. -/
theorem smul_wedge (r : R) (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    (r • a).wedge b = r • a.wedge b := by
  rw [wedge_eq_domCoprod', ← TensorProduct.smul_tmul', map_smul]
  ext v
  simp [wedge]

/-- The wedge product commutes with scalars in its second argument: `a ∧ (r • b) = r • (a ∧ b)`. -/
theorem wedge_smul (r : R) (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    a.wedge (r • b) = r • a.wedge b := by
  rw [wedge_eq_domCoprod', TensorProduct.tmul_smul, map_smul]
  ext v
  simp [wedge]

/-- The wedge product as a bilinear map: `wedgeₗ a b = a.wedge b`. -/
def wedgeₗ : (M [⋀^ιa]→ₗ[R] R) →ₗ[R] (M [⋀^ιb]→ₗ[R] R) →ₗ[R] M [⋀^ιa ⊕ ιb]→ₗ[R] R :=
  LinearMap.mk₂ R wedge add_wedge smul_wedge wedge_add wedge_smul

/-- The bundled wedge product `wedgeₗ` sends `a` and `b` to `a.wedge b`. -/
@[simp]
theorem wedgeₗ_apply (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) : wedgeₗ a b = a.wedge b :=
  rfl

/-- The wedge product vanishes when its first argument is zero. -/
@[simp]
theorem zero_wedge (b : M [⋀^ιb]→ₗ[R] R) : (0 : M [⋀^ιa]→ₗ[R] R).wedge b = 0 := by
  rw [← wedgeₗ_apply, LinearMap.map_zero₂]

/-- The wedge product vanishes when its second argument is zero. -/
@[simp]
theorem wedge_zero (a : M [⋀^ιa]→ₗ[R] R) : a.wedge (0 : M [⋀^ιb]→ₗ[R] R) = 0 := by
  rw [← wedgeₗ_apply, LinearMap.map_zero]

/-- The wedge product commutes with natural-number multiples in its first argument. -/
theorem nsmul_wedge (n : ℕ) (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    (n • a).wedge b = n • a.wedge b := by
  rw [← wedgeₗ_apply, map_nsmul, LinearMap.smul_apply, wedgeₗ_apply]

/-- The wedge product commutes with natural-number multiples in its second argument. -/
theorem wedge_nsmul (n : ℕ) (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    a.wedge (n • b) = n • a.wedge b := by
  rw [← wedgeₗ_apply, map_nsmul, wedgeₗ_apply]

/-! ### Alternatization and normalisation -/

/-- For multilinear maps `f` on `ιa → M` and `g` on `ιb → M` with values in `R`, the wedge
product of their alternatizations is the alternatization of their pointwise product
`v ↦ f(v ∘ inl) * g(v ∘ inr)`. -/
theorem alternatization_wedge_alternatization (f : (ιa → M) →ₘₗ[R] R)
    (g : (ιb → M) →ₘₗ[R] R) :
    (MultilinearMap.alternatization f).wedge (MultilinearMap.alternatization g) =
      MultilinearMap.alternatization
        ((LinearMap.mul' R R).compMultilinearMap (MultilinearMap.domCoprod f g)) := by
  rw [LinearMap.compMultilinearMap_alternatization, MultilinearMap.domCoprod_alternatization]
  rfl

/-- **Normalisation of the wedge product.** For alternating maps `a` on `ιa → M` and `b` on
`ιb → M` with values in `R`, `(|ιa|! * |ιb|!) • (a ∧ b)` is the alternatization (the signed sum
over all permutations of `ιa ⊕ ιb`) of the pointwise product `v ↦ a(v ∘ inl) * b(v ∘ inr)`. -/
theorem factorial_mul_factorial_smul_wedge (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    ((Fintype.card ιa).factorial * (Fintype.card ιb).factorial) • a.wedge b =
      MultilinearMap.alternatization
        ((LinearMap.mul' R R).compMultilinearMap
          (MultilinearMap.domCoprod (a : (ιa → M) →ₘₗ[R] R) (b : (ιb → M) →ₘₗ[R] R))) := by
  rw [← alternatization_wedge_alternatization, coe_alternatization, coe_alternatization,
    nsmul_wedge, wedge_nsmul, smul_smul, mul_comm]

/-- The value of `(|ιa|! * |ιb|!) • (a ∧ b)` at `v` is
`∑ σ, sign(σ) • a(v ∘ σ ∘ inl) * b(v ∘ σ ∘ inr)`, the sum running over all permutations `σ` of
`ιa ⊕ ιb`. -/
theorem factorial_mul_factorial_smul_wedge_apply (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R)
    (v : ιa ⊕ ιb → M) :
    ((Fintype.card ιa).factorial * (Fintype.card ιb).factorial) • a.wedge b v =
      ∑ σ : Perm (ιa ⊕ ιb),
        Perm.sign σ • (a (fun i => v (σ (.inl i))) * b (fun i => v (σ (.inr i)))) := by
  rw [← smul_apply, factorial_mul_factorial_smul_wedge, MultilinearMap.alternatization_apply]
  rfl

/-- For a multilinear map `f` on `ιa → M` and a multilinear map `g` on `ιb → M` with values in
`R`, alternatizing the pointwise product of the alternatization of `f` with `g` gives `|ιa|!`
times the alternatization of the pointwise product of `f` and `g`. -/
theorem alternatization_mul'_domCoprod_alternatization_left (f : (ιa → M) →ₘₗ[R] R)
    (g : (ιb → M) →ₘₗ[R] R) :
    MultilinearMap.alternatization ((LinearMap.mul' R R).compMultilinearMap
        (MultilinearMap.domCoprod (MultilinearMap.alternatization f : (ιa → M) →ₘₗ[R] R) g)) =
      (Fintype.card ιa).factorial • MultilinearMap.alternatization
        ((LinearMap.mul' R R).compMultilinearMap (MultilinearMap.domCoprod f g)) := by
  rw [← alternatization_wedge_alternatization, ← alternatization_wedge_alternatization,
    coe_alternatization, nsmul_wedge]

/-- For a multilinear map `f` on `ιa → M` and a multilinear map `g` on `ιb → M` with values in
`R`, alternatizing the pointwise product of `f` with the alternatization of `g` gives `|ιb|!`
times the alternatization of the pointwise product of `f` and `g`. -/
theorem alternatization_mul'_domCoprod_alternatization_right (f : (ιa → M) →ₘₗ[R] R)
    (g : (ιb → M) →ₘₗ[R] R) :
    MultilinearMap.alternatization ((LinearMap.mul' R R).compMultilinearMap
        (MultilinearMap.domCoprod f (MultilinearMap.alternatization g : (ιb → M) →ₘₗ[R] R))) =
      (Fintype.card ιb).factorial • MultilinearMap.alternatization
        ((LinearMap.mul' R R).compMultilinearMap (MultilinearMap.domCoprod f g)) := by
  rw [← alternatization_wedge_alternatization, ← alternatization_wedge_alternatization,
    coe_alternatization, wedge_nsmul]

/-! ### Associativity and graded commutativity -/

section TorsionFree

variable [IsAddTorsionFree R]

/-- Multiplication by a nonzero natural number is injective on alternating maps with values in an
additively torsion-free ring. -/
private theorem nsmul_cancel {ι : Type*} {n : ℕ} (hn : n ≠ 0) {f g : M [⋀^ι]→ₗ[R] R}
    (h : n • f = n • g) : f = g := by
  ext v
  have := congrArg (fun F : M [⋀^ι]→ₗ[R] R => F v) h
  simp only [smul_apply] at this
  exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) this

/-- The product of the factorials of two natural numbers is nonzero. -/
private theorem factorial_mul_ne_zero (p q : ℕ) : p.factorial * q.factorial ≠ 0 :=
  Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q)

variable {ιa' ιb' : Type*} [Fintype ιa'] [Fintype ιb'] [DecidableEq ιa'] [DecidableEq ιb']

/-- Reindexing both factors of a wedge product by equivalences `e₁ : ιa ≃ ιa'` and
`e₂ : ιb ≃ ιb'` reindexes the product by `e₁.sumCongr e₂`. Here `R` has no additive torsion. -/
theorem wedge_domDomCongr_sumCongr (e₁ : ιa ≃ ιa') (e₂ : ιb ≃ ιb') (a : M [⋀^ιa]→ₗ[R] R)
    (b : M [⋀^ιb]→ₗ[R] R) :
    (a.wedge b).domDomCongr (e₁.sumCongr e₂) = (a.domDomCongr e₁).wedge (b.domDomCongr e₂) := by
  refine nsmul_cancel (factorial_mul_ne_zero (Fintype.card ιa) (Fintype.card ιb)) ?_
  rw [← domDomCongr_smul, factorial_mul_factorial_smul_wedge, Fintype.card_congr e₁,
    Fintype.card_congr e₂, factorial_mul_factorial_smul_wedge,
    ← MultilinearMap.alternatization_domDomCongr]
  rfl

/-- **Associativity of the wedge product.** For alternating maps `a`, `b`, `c` on `ιa → M`,
`ιb → M`, `ιc → M` with values in a ring `R` without additive torsion,
`(a ∧ b) ∧ c` is `a ∧ (b ∧ c)` reindexed along `(ιa ⊕ ιb) ⊕ ιc ≃ ιa ⊕ (ιb ⊕ ιc)`. -/
theorem wedge_assoc (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) (c : M [⋀^ιc]→ₗ[R] R) :
    (a.wedge b).wedge c = (a.wedge (b.wedge c)).domDomCongr (Equiv.sumAssoc ιa ιb ιc).symm := by
  have hn : (Fintype.card ιa).factorial * (Fintype.card ιb).factorial *
      (Fintype.card ιc).factorial ≠ 0 :=
    Nat.mul_ne_zero (factorial_mul_ne_zero _ _) (Nat.factorial_ne_zero _)
  refine nsmul_cancel hn ?_
  have hL : ((Fintype.card ιa).factorial * (Fintype.card ιb).factorial *
      (Fintype.card ιc).factorial) • (a.wedge b).wedge c =
      MultilinearMap.alternatization ((LinearMap.mul' R R).compMultilinearMap
        (MultilinearMap.domCoprod ((LinearMap.mul' R R).compMultilinearMap
          (MultilinearMap.domCoprod (a : (ιa → M) →ₘₗ[R] R) (b : (ιb → M) →ₘₗ[R] R)))
          (c : (ιc → M) →ₘₗ[R] R))) := by
    rw [← alternatization_wedge_alternatization, ← factorial_mul_factorial_smul_wedge,
      coe_alternatization, nsmul_wedge, wedge_nsmul, smul_smul]
  have hR : ((Fintype.card ιa).factorial * (Fintype.card ιb).factorial *
      (Fintype.card ιc).factorial) • a.wedge (b.wedge c) =
      MultilinearMap.alternatization ((LinearMap.mul' R R).compMultilinearMap
        (MultilinearMap.domCoprod (a : (ιa → M) →ₘₗ[R] R)
          ((LinearMap.mul' R R).compMultilinearMap
            (MultilinearMap.domCoprod (b : (ιb → M) →ₘₗ[R] R) (c : (ιc → M) →ₘₗ[R] R))))) := by
    rw [← alternatization_wedge_alternatization, ← factorial_mul_factorial_smul_wedge,
      coe_alternatization, nsmul_wedge, wedge_nsmul, smul_smul, mul_assoc, mul_comm]
  rw [hL, ← domDomCongr_smul, hR, ← MultilinearMap.alternatization_domDomCongr]
  congr 1
  ext v
  simp [mul_assoc]

/-- **Graded commutativity of the wedge product, sum-indexed form.** For alternating maps `a` on
`ιa → M` and `b` on `ιb → M` with values in a ring `R` without additive torsion, `a ∧ b` is
`b ∧ a` reindexed along `ιb ⊕ ιa ≃ ιa ⊕ ιb`. (No sign appears in this form: the sign of the
graded commutativity rule is the sign of this reindexing, see `wedgeFin_comm`.) -/
theorem wedge_comm (a : M [⋀^ιa]→ₗ[R] R) (b : M [⋀^ιb]→ₗ[R] R) :
    a.wedge b = (b.wedge a).domDomCongr (Equiv.sumComm ιb ιa) := by
  refine nsmul_cancel (factorial_mul_ne_zero (Fintype.card ιa) (Fintype.card ιb)) ?_
  rw [← domDomCongr_smul, factorial_mul_factorial_smul_wedge, mul_comm,
    factorial_mul_factorial_smul_wedge, ← MultilinearMap.alternatization_domDomCongr]
  congr 1
  ext v
  exact mul_comm _ _

end TorsionFree

/-! ### Alternating maps on `Fin k` -/

section Fin

variable {k l m : ℕ}

/-- The wedge product of alternating maps `a` on `Fin k → M` and `b` on `Fin l → M` with values
in `R`, as an alternating map on `Fin (k + l) → M`: the wedge product `a.wedge b` on
`Fin k ⊕ Fin l → M` reindexed by `finSumFinEquiv`, so that the first `k` arguments are those of
the first factor. -/
def wedgeFin (a : M [⋀^Fin k]→ₗ[R] R) (b : M [⋀^Fin l]→ₗ[R] R) : M [⋀^Fin (k + l)]→ₗ[R] R :=
  (a.wedge b).domDomCongr finSumFinEquiv

/-- `wedgeFin` is additive in its first argument. -/
theorem add_wedgeFin (a a' : M [⋀^Fin k]→ₗ[R] R) (b : M [⋀^Fin l]→ₗ[R] R) :
    (a + a').wedgeFin b = a.wedgeFin b + a'.wedgeFin b := by
  rw [wedgeFin, add_wedge, domDomCongr_add]
  rfl

/-- `wedgeFin` is additive in its second argument. -/
theorem wedgeFin_add (a : M [⋀^Fin k]→ₗ[R] R) (b b' : M [⋀^Fin l]→ₗ[R] R) :
    a.wedgeFin (b + b') = a.wedgeFin b + a.wedgeFin b' := by
  rw [wedgeFin, wedge_add, domDomCongr_add]
  rfl

/-- `wedgeFin` commutes with scalars in its first argument. -/
theorem smul_wedgeFin (r : R) (a : M [⋀^Fin k]→ₗ[R] R) (b : M [⋀^Fin l]→ₗ[R] R) :
    (r • a).wedgeFin b = r • a.wedgeFin b := by
  rw [wedgeFin, smul_wedge, domDomCongr_smul]
  rfl

/-- `wedgeFin` commutes with scalars in its second argument. -/
theorem wedgeFin_smul (r : R) (a : M [⋀^Fin k]→ₗ[R] R) (b : M [⋀^Fin l]→ₗ[R] R) :
    a.wedgeFin (r • b) = r • a.wedgeFin b := by
  rw [wedgeFin, wedge_smul, domDomCongr_smul]
  rfl

/-- The block-swap permutation of `Fin (k + l)` (adding `k` modulo `k + l`) has sign
`(-1) ^ (k * l)`. -/
private theorem sign_blockSwap (k l : ℕ) :
    Perm.sign (((finSumFinEquiv.trans (finCongr (Nat.add_comm l k))).symm.trans
      ((Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv)) : Perm (Fin (k + l))) =
      (-1) ^ (k * l) := by
  set σ : Perm (Fin (k + l)) := (finSumFinEquiv.trans (finCongr (Nat.add_comm l k))).symm.trans
    ((Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv) with hσ
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : σ = 1 := by
      refine Equiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_comm 0 k))).surjective x
      rcases y with i | j
      · exact i.elim0
      · apply Fin.ext
        rw [hσ, Equiv.trans_apply, Equiv.symm_apply_apply]
        simp only [Equiv.trans_apply, sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, finCongr_apply,
          Fin.val_cast, Nat.zero_add, Perm.one_apply]
    simp [this]
  · have hk : k < k + l := by omega
    have hcyc : σ = finCycle (⟨k, hk⟩ : Fin (k + l)) := by
      refine Equiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_comm l k))).surjective x
      apply Fin.ext
      rcases y with i | j
      · rw [hσ, Equiv.trans_apply, Equiv.symm_apply_apply]
        simp only [Equiv.trans_apply, sumComm_apply, Sum.swap_inl,
          finSumFinEquiv_apply_right, Fin.val_natAdd, finCycle_apply, Fin.val_add,
          finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [hσ, Equiv.trans_apply, Equiv.symm_apply_apply]
        simp only [Equiv.trans_apply, sumComm_apply, Sum.swap_inr,
          finSumFinEquiv_apply_left, Fin.val_castAdd, finCycle_apply, Fin.val_add,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rw [show l + j + k = j + (k + l) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hpow : finCycle (⟨k, hk⟩ : Fin (k + l)) = finRotate (k + l) ^ k := by
      refine Equiv.ext fun i => ?_
      rw [Equiv.Perm.coe_pow]
      exact congrFun (finCycle_eq_finRotate_iterate (k := ⟨k, hk⟩)) i
    rw [hcyc, hpow, map_pow, sign_finRotate, ← pow_mul]
    have hsplit : (k + l - 1) * k = k * l + (k - 1) * k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [show k' + 1 + l - 1 = k' + l by omega, Nat.add_sub_cancel]
        ring
    rw [hsplit, pow_add, mul_comm (k - 1) k, (Nat.even_mul_pred_self k).neg_one_pow, mul_one]

end Fin

section FinTorsionFree

variable [IsAddTorsionFree R] {k l m : ℕ}

/-- **Associativity of `wedgeFin`.** For alternating maps `a`, `b`, `c` on `Fin k → M`,
`Fin l → M`, `Fin m → M` with values in a ring `R` without additive torsion, `(a ∧ b) ∧ c` is
`a ∧ (b ∧ c)` after the identification `Fin (k + (l + m)) = Fin ((k + l) + m)` given by
`finCongr`. -/
theorem wedgeFin_assoc (a : M [⋀^Fin k]→ₗ[R] R) (b : M [⋀^Fin l]→ₗ[R] R)
    (c : M [⋀^Fin m]→ₗ[R] R) :
    (a.wedgeFin b).wedgeFin c =
      (a.wedgeFin (b.wedgeFin c)).domDomCongr (finCongr (Nat.add_assoc k l m).symm) := by
  have h₁ : ((a.wedge b).domDomCongr finSumFinEquiv).wedge c =
      ((a.wedge b).wedge c).domDomCongr (finSumFinEquiv.sumCongr (Equiv.refl (Fin m))) := by
    rw [wedge_domDomCongr_sumCongr, domDomCongr_refl]
  have h₂ : a.wedge ((b.wedge c).domDomCongr finSumFinEquiv) =
      (a.wedge (b.wedge c)).domDomCongr ((Equiv.refl (Fin k)).sumCongr finSumFinEquiv) := by
    rw [wedge_domDomCongr_sumCongr, domDomCongr_refl]
  simp only [wedgeFin]
  rw [h₁, h₂, wedge_assoc]
  simp only [← domDomCongr_trans]
  congr 1
  refine Equiv.ext fun x => Fin.ext ?_
  rcases x with i | j | j <;> simp [Nat.add_assoc]

/-- **Graded commutativity of `wedgeFin`.** For alternating maps `a` on `Fin k → M` and `b` on
`Fin l → M` with values in a ring `R` without additive torsion,
`a ∧ b = (-1) ^ (k * l) • (b ∧ a)` after the identification `Fin (l + k) = Fin (k + l)` given by
`finCongr`. -/
theorem wedgeFin_comm (a : M [⋀^Fin k]→ₗ[R] R) (b : M [⋀^Fin l]→ₗ[R] R) :
    a.wedgeFin b =
      (-1 : R) ^ (k * l) • (b.wedgeFin a).domDomCongr (finCongr (Nat.add_comm l k)) := by
  have he : (Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv =
      (finSumFinEquiv.trans (finCongr (Nat.add_comm l k))).trans
        ((finSumFinEquiv.trans (finCongr (Nat.add_comm l k))).symm.trans
          ((Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv)) := by
    ext x
    simp
  simp only [wedgeFin]
  rw [wedge_comm a b, ← domDomCongr_trans, he, domDomCongr_trans, domDomCongr_perm,
    sign_blockSwap, domDomCongr_trans, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

end FinTorsionFree

/-! ### Wedge products of linear forms -/

section LinearForms

/-- The wedge product `φ 0 ∧ φ 1 ∧ ⋯ ∧ φ (k - 1)` of a family `φ` of `k` linear forms on `M`,
bracketed from the left: for `k = 0` it is the constant alternating map `1` on `Fin 0 → M`, and
for `φ : Fin (k + 1) → (M →ₗ[R] R)` it is the `wedgeFin` product of the wedge product of the first
`k` forms with the last form, the latter viewed as an alternating map on `Fin 1 → M`. -/
def wedgeProd : {k : ℕ} → (Fin k → M →ₗ[R] R) → M [⋀^Fin k]→ₗ[R] R
  | 0, _ => constOfIsEmpty R M (Fin 0) 1
  | k + 1, φ =>
    (wedgeProd fun i => φ (Fin.castSucc i)).wedgeFin (ofSubsingleton R M R 0 (φ (Fin.last k)))

/-- The wedge product of the empty family of linear forms is the constant alternating map `1`. -/
theorem wedgeProd_zero (φ : Fin 0 → M →ₗ[R] R) :
    wedgeProd φ = constOfIsEmpty R M (Fin 0) 1 :=
  rfl

/-- The wedge product of `k + 1` linear forms is the `wedgeFin` product of the wedge product of
the first `k` forms with the last one. -/
theorem wedgeProd_succ {k : ℕ} (φ : Fin (k + 1) → M →ₗ[R] R) :
    wedgeProd φ =
      (wedgeProd fun i => φ (Fin.castSucc i)).wedgeFin (ofSubsingleton R M R 0 (φ (Fin.last k))) :=
  rfl

/-- The wedge product of `k` linear forms is the alternatization of their product
`v ↦ ∏ i, φ i (v i)` (the unnormalised signed sum over all permutations). -/
theorem wedgeProd_eq_alternatization : ∀ {k : ℕ} (φ : Fin k → M →ₗ[R] R),
    wedgeProd φ = MultilinearMap.alternatization
      ((MultilinearMap.mkPiAlgebra R (Fin k) R).compLinearMap φ)
  | 0, φ => by
    ext v
    simp [wedgeProd_zero, MultilinearMap.alternatization_apply]
  | k + 1, φ => by
    rw [wedgeProd_succ, wedgeFin, wedgeProd_eq_alternatization (fun i => φ (Fin.castSucc i))]
    set P := (MultilinearMap.mkPiAlgebra R (Fin k) R).compLinearMap fun i => φ (Fin.castSucc i)
    set ψ := ofSubsingleton R M R (0 : Fin 1) (φ (Fin.last k))
    have hψ : MultilinearMap.alternatization (ψ : (Fin 1 → M) →ₘₗ[R] R) = ψ := by
      rw [coe_alternatization, Fintype.card_fin, Nat.factorial_one, one_smul]
    rw [← hψ, alternatization_wedge_alternatization, ← MultilinearMap.alternatization_domDomCongr]
    congr 1
    ext v
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Fin.prod_univ_castSucc]
    rfl

/-- **Wedge products of linear forms are determinants.** For linear forms
`φ 0, …, φ (k - 1)` on `M` with values in `R` and vectors
`v 0, …, v (k - 1)`, the value of `φ 0 ∧ ⋯ ∧ φ (k - 1)` at `v` is the determinant of the
`k × k` matrix with entries `φ i (v j)`. -/
theorem wedgeProd_apply {k : ℕ} (φ : Fin k → M →ₗ[R] R) (v : Fin k → M) :
    wedgeProd φ v = (Matrix.of fun i j => φ i (v j)).det := by
  rw [wedgeProd_eq_alternatization, MultilinearMap.alternatization_apply,
    ← Matrix.det_transpose, Matrix.det_apply]
  rfl

/-- **Wedge products of linear forms append the families.** For families `φ` of `k` and `ψ` of
`l` linear forms on `M` with values in `R`,
`(φ 0 ∧ ⋯ ∧ φ (k - 1)) ∧ (ψ 0 ∧ ⋯ ∧ ψ (l - 1))`, formed with `wedgeFin`, is the wedge product
of the concatenated family `Fin.append φ ψ`. -/
theorem wedgeProd_wedgeFin_wedgeProd {k l : ℕ} (φ : Fin k → M →ₗ[R] R)
    (ψ : Fin l → M →ₗ[R] R) :
    (wedgeProd φ).wedgeFin (wedgeProd ψ) = wedgeProd (Fin.append φ ψ) := by
  rw [wedgeProd_eq_alternatization, wedgeProd_eq_alternatization, wedgeProd_eq_alternatization,
    wedgeFin, alternatization_wedge_alternatization, ← MultilinearMap.alternatization_domDomCongr]
  congr 1
  ext v
  simp [Fin.prod_univ_add]

end LinearForms

section ExteriorPower

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The wedge product of `k` linear forms `φ 0, …, φ (k - 1)` on `N` is the composite of the
canonical alternating map `exteriorPower.ιMulti R k : N [⋀^Fin k]→ₗ[R] ⋀[R]^k N` with the
linear form on `⋀[R]^k N` attached to `φ` by `exteriorPower.alternatingMapToDual`. -/
theorem wedgeProd_eq_alternatingMapToDual_compAlternatingMap {k : ℕ}
    (φ : Fin k → N →ₗ[R] R) :
    wedgeProd φ =
      (exteriorPower.alternatingMapToDual R N k φ).compAlternatingMap
        (exteriorPower.ιMulti R k) := by
  ext v
  rw [LinearMap.compAlternatingMap_apply, exteriorPower.alternatingMapToDual_apply_ιMulti,
    wedgeProd_apply, ← Matrix.det_transpose]
  rfl

end ExteriorPower

/-! ### Comparison with the normalised alternation over a field -/

section Field

variable {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Over a field `𝕜` of characteristic zero, the wedge product of alternating maps `a` on
`ιa → V` and `b` on `ιb → V` is `(|ιa|! * |ιb|!)⁻¹` times the alternatization of the pointwise
product `v ↦ a(v ∘ inl) * b(v ∘ inr)`. Writing `A = (1 / |ιa ⊕ ιb|!) • alternatization` for the
normalised alternation, this is the determinant convention
`a ∧ b = ((|ιa| + |ιb|)! / (|ιa|! |ιb|!)) • A(a ⊗ b)`. -/
theorem wedge_eq_inv_smul_alternatization (a : V [⋀^ιa]→ₗ[𝕜] 𝕜) (b : V [⋀^ιb]→ₗ[𝕜] 𝕜) :
    a.wedge b = (((Fintype.card ιa).factorial * (Fintype.card ιb).factorial : ℕ) : 𝕜)⁻¹ •
      MultilinearMap.alternatization
        ((LinearMap.mul' 𝕜 𝕜).compMultilinearMap
          (MultilinearMap.domCoprod (a : (ιa → V) →ₘₗ[𝕜] 𝕜) (b : (ιb → V) →ₘₗ[𝕜] 𝕜))) := by
  rw [← factorial_mul_factorial_smul_wedge, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast factorial_mul_ne_zero _ _), one_smul]

end Field

end AlternatingMap
