/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Low-degree Lie–Rinehart cochains

For an `A`-module `L`, the first cochains with coefficients in `A` are `A`, the `A`-linear forms
on `L`, and the alternating `A`-bilinear forms on `L`. The two cochain types only need `A` to be a
semiring and `L` an additive commutative monoid; the wedge product needs `A` commutative.

The coboundaries are defined for a Lie ring `L` acting on the commutative ring `A` by derivations,
with the Lie–Rinehart Leibniz identities (`LieRinehartRing A L`), and an `R`-linear action
(`LieModule R L A`). A Lie–Rinehart algebra `L` over `R → A` (`LieRinehartAlgebra R A L`, the
setting of Rinehart) is the special case: its compatibility `IsScalarTower R A L` is not needed.
The coboundaries are `R`-linear: the Lie–Rinehart Leibniz identities make their *values*
multilinear over `A`, not the coboundaries themselves. The two maps form a short complex whose
middle homology is `H¹`.

See G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc.
108 (1963), 195–222.
-/

public section

open CategoryTheory
open scoped LieRing

namespace LieRinehartCohomology

universe uA uL

section Cochains

variable {A : Type uA} {L : Type uL} [Semiring A] [AddCommMonoid L] [Module A L]

/-- A degree-one cochain on the `A`-module `L` with coefficients in `A` is a bundled
`A`-linear map `L →ₗ[A] A`. Here `A` may be any semiring and `L` any additive commutative
monoid. -/
abbrev OneCochain (A L : Type*) [Semiring A] [AddCommMonoid L] [Module A L] := L →ₗ[A] A

/-- A degree-two cochain is a bundled `AlternatingMap A L A (Fin 2)`: an `A`-bilinear map
from ordered pairs of elements of `L` to `A`. Its value on `(x, y)` is `ω ![x, y]`, and
`ω ![x, x] = 0` even in characteristic two; skew symmetry alone does not suffice. Here `A` may be
any semiring and `L` any additive commutative monoid. -/
abbrev TwoCochain (A L : Type*) [Semiring A] [AddCommMonoid L] [Module A L] :=
  L [⋀^Fin 2]→ₗ[A] A

/-- Two-cochains are determined by their values on ordered pairs. -/
lemma twoCochain_ext {ω η : TwoCochain A L} (h : ∀ x y, ω ![x, y] = η ![x, y]) : ω = η := by
  apply AlternatingMap.ext
  intro tuple
  have ht : ![tuple 0, tuple 1] = tuple := by
    funext i
    fin_cases i <;> rfl
  simpa only [ht] using h (tuple 0) (tuple 1)

/-- An alternating two-cochain vanishes on two copies of the same Lie algebra element. -/
@[simp] lemma twoCochain_apply_diag (ω : TwoCochain A L) (x : L) : ω ![x, x] = 0 :=
  ω.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private def ofBilinear (value : L → L → A)
    (add_left : ∀ x y z, value (x + y) z = value x z + value y z)
    (add_right : ∀ x y z, value x (y + z) = value x y + value x z)
    (smul_left : ∀ (a : A) x y, value (a • x) y = a • value x y)
    (smul_right : ∀ (a : A) x y, value x (a • y) = a • value x y)
    (diag : ∀ x, value x x = 0) : TwoCochain A L where
  toFun tuple := value (tuple 0) (tuple 1)
  map_update_add' tuple i x y := by
    fin_cases i
    · simpa using add_left x y (tuple 1)
    · simpa using add_right (tuple 0) x y
  map_update_smul' tuple i a x := by
    fin_cases i
    · simpa using smul_left a x (tuple 1)
    · simpa using smul_right a (tuple 0) x
  map_eq_zero_of_eq' tuple i j heq hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change tuple 0 = tuple 1 at heq
      rw [heq, diag]
    · change tuple 1 = tuple 0 at heq
      rw [heq, diag]
    · exact (hne rfl).elim

end Cochains

variable {A : Type uA} {L : Type uL} [CommRing A] [AddCommGroup L] [Module A L]

private def wedgePair (α β : OneCochain A L) : TwoCochain A L :=
  ofBilinear (fun x y ↦ α x * β y - α y * β x)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul, smul_eq_mul]; ring)
    (by intros; simp only [map_smul, smul_eq_mul]; ring)
    (by intro x; exact sub_self _)

/-- The `A`-bilinear wedge of one-cochains `α` and `β` takes values in `TwoCochain A L`.
On the ordered pair `(x, y)` its value is `α x * β y - α y * β x`. -/
def wedge₁₁ : OneCochain A L →ₗ[A] OneCochain A L →ₗ[A] TwoCochain A L where
  toFun α :=
    { toFun := wedgePair α
      map_add' := fun β γ ↦ by
        apply twoCochain_ext
        intro x y
        change α x * (β + γ) y - α y * (β + γ) x =
          (α x * β y - α y * β x) + (α x * γ y - α y * γ x)
        simp only [LinearMap.add_apply]
        ring
      map_smul' := fun a β ↦ by
        apply twoCochain_ext
        intro x y
        change α x * (a • β) y - α y * (a • β) x = a • (α x * β y - α y * β x)
        simp only [LinearMap.smul_apply, smul_eq_mul]
        ring }
  map_add' α β := by
    apply LinearMap.ext
    intro γ
    apply twoCochain_ext
    intro x y
    change (α + β) x * γ y - (α + β) y * γ x =
      (α x * γ y - α y * γ x) + (β x * γ y - β y * γ x)
    simp only [LinearMap.add_apply]
    ring
  map_smul' a α := by
    apply LinearMap.ext
    intro β
    apply twoCochain_ext
    intro x y
    change (a • α) x * β y - (a • α) y * β x = a • (α x * β y - α y * β x)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The wedge evaluated on `(x, y)` is `α(x) β(y) − α(y) β(x)`. -/
@[simp] lemma wedge₁₁_apply (α β : OneCochain A L) (x y : L) :
    wedge₁₁ α β ![x, y] = α x * β y - α y * β x := by rfl

/-- Exchanging the two one-cochains negates their wedge. -/
lemma wedge₁₁_skew (α β : OneCochain A L) : wedge₁₁ α β = -wedge₁₁ β α := by
  apply twoCochain_ext
  intro x y
  change α x * β y - α y * β x = -(β x * α y - β y * α x)
  ring

/-- A one-cochain wedged with itself is zero, also in characteristic two. -/
@[simp] lemma wedge₁₁_self (α : OneCochain A L) : wedge₁₁ α α = 0 := by
  apply twoCochain_ext
  intro x y
  simp [mul_comm]

section Differential

variable (R : Type*) [CommRing R] {A : Type uA} {L : Type uL} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieModule R L A]

/-- The degree-zero coboundary is an `R`-linear map from `A` to `OneCochain A L`.
It sends `f : A` to the `A`-linear form `x ↦ ⁅x, f⁆`, the anchor of `x` acting on `f`. -/
def d₀₁ : A →ₗ[R] OneCochain A L where
  toFun f :=
    { toFun := fun x ↦ ⁅x, f⁆
      map_add' := fun x y ↦ add_lie x y f
      map_smul' := fun a x ↦ LieRinehartRing.lie_smul_eq_mul a f x }
  map_add' f g := LinearMap.ext fun x ↦ lie_add x f g
  map_smul' r f := LinearMap.ext fun x ↦ lie_smul r x f

/-- The degree-zero coboundary of `f` evaluated at `x` is the anchor action `⁅x, f⁆`. -/
@[simp] lemma d₀₁_apply (f : A) (x : L) : d₀₁ R f x = ⁅x, f⁆ := by rfl

/-- The degree-zero coboundary obeys the product rule on the coefficient algebra. -/
lemma d₀₁_mul (f g : A) :
    d₀₁ R (f * g) = f • d₀₁ R (L := L) g + g • d₀₁ R f := by
  apply LinearMap.ext
  intro x
  change ⁅x, f * g⁆ = f * ⁅x, g⁆ + g * ⁅x, f⁆
  rw [LieRinehartRing.leibniz_mul_right, smul_eq_mul, mul_comm g]

/-- The degree-zero coboundary as a derivation into one-cochains. -/
def d₀₁Derivation : Derivation R A (OneCochain A L) :=
  Derivation.mk' (d₀₁ R) (d₀₁_mul R)

/-- The degree-zero derivation has the same values as the degree-zero coboundary. -/
@[simp] lemma d₀₁Derivation_apply (f : A) :
    d₀₁Derivation R (L := L) f = d₀₁ R f := by rfl

/-- The degree-zero coboundary of the coefficient-algebra unit is zero. -/
@[simp] lemma d₀₁_one : d₀₁ R (A := A) (L := L) 1 = 0 :=
  (d₀₁Derivation R).map_one_eq_zero

private def dValue (α : OneCochain A L) (x y : L) : A :=
  ⁅x, α y⁆ - ⁅y, α x⁆ - α ⁅x, y⁆

omit [LieRinehartRing A L] in
private lemma dValue_skew (α : OneCochain A L) (x y : L) : dValue α x y = -dValue α y x := by
  unfold dValue
  rw [← lie_skew x y, map_neg]
  abel

private lemma dValue_smul_right (α : OneCochain A L) (a : A) (x y : L) :
    dValue α x (a • y) = a • dValue α x y := by
  simp only [dValue, map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
    LieRinehartRing.lie_smul_eq_mul, LieRinehartRing.leibniz_smul_right, map_add]
  ring

private def dForm (α : OneCochain A L) : TwoCochain A L :=
  ofBilinear (dValue α)
    (by intros; simp only [dValue, map_add, add_lie, lie_add]; abel)
    (by intros; simp only [dValue, map_add, add_lie, lie_add]; abel)
    (fun a x y ↦ by
      rw [dValue_skew α (a • x) y, dValue_smul_right, dValue_skew α y x, smul_neg, neg_neg])
    (dValue_smul_right α)
    (by intro x; simp [dValue])

/-- The degree-one coboundary is an `R`-linear map `OneCochain A L →ₗ[R] TwoCochain A L`.
On a one-cochain `α` and an ordered pair `(x, y)` it gives
`⁅x, α y⁆ - ⁅y, α x⁆ - α ⁅x, y⁆`, using the anchor on the coefficient values and the Lie
bracket on `L`. The resulting form is `A`-linear in each input and vanishes on `(x, x)`. -/
def d₁₂ : OneCochain A L →ₗ[R] TwoCochain A L where
  toFun := dForm
  map_add' α β := by
    apply twoCochain_ext
    intro x y
    change dValue (α + β) x y = dValue α x y + dValue β x y
    simp only [dValue, LinearMap.add_apply, lie_add]
    abel
  map_smul' r α := by
    apply twoCochain_ext
    intro x y
    change dValue (r • α) x y = r • dValue α x y
    simp only [dValue, LinearMap.smul_apply, lie_smul, smul_sub]

/-- The degree-one coboundary evaluated on `(x, y)` is the difference of the anchor
derivatives `⁅x, α y⁆ − ⁅y, α x⁆`, minus `α` evaluated on the Lie bracket `⁅x, y⁆`. -/
@[simp] lemma d₁₂_apply (α : OneCochain A L) (x y : L) :
    d₁₂ R α ![x, y] = ⁅x, α y⁆ - ⁅y, α x⁆ - α ⁅x, y⁆ := by rfl

/-- The first two coboundaries compose to zero by the Lie module identity for the anchor. -/
lemma d₁₂_comp_d₀₁ : (d₁₂ R).comp (d₀₁ R (A := A) (L := L)) = 0 := by
  apply LinearMap.ext
  intro f
  apply twoCochain_ext
  intro x y
  change ⁅x, ⁅y, f⁆⁆ - ⁅y, ⁅x, f⁆⁆ - ⁅⁅x, y⁆, f⁆ = 0
  rw [leibniz_lie x y f]
  abel

/-- The product rule in degree one, with the term measuring failure of `A`-linearity. -/
lemma d₁₂_smul (f : A) (α : OneCochain A L) :
    d₁₂ R (f • α) = wedge₁₁ (d₀₁ R f) α + f • d₁₂ R α := by
  apply twoCochain_ext
  intro x y
  change ⁅x, f * α y⁆ - ⁅y, f * α x⁆ - f * α ⁅x, y⁆ =
    (⁅x, f⁆ * α y - ⁅y, f⁆ * α x) + f * (⁅x, α y⁆ - ⁅y, α x⁆ - α ⁅x, y⁆)
  simp only [LieRinehartRing.leibniz_mul_right, smul_eq_mul]
  ring

/-- The Lie–Rinehart short complex in degrees zero through two. Degree zero is lifted to the
common carrier universe of the forms. -/
@[expose] def lowDegreeShortComplex : ShortComplex (ModuleCat.{max uA uL} R) :=
  ShortComplex.moduleCatMk
    ((d₀₁ R (A := A) (L := L)).comp (ULift.moduleEquiv (R := R) (M := A)).toLinearMap)
    (d₁₂ R) (by rw [← LinearMap.comp_assoc, d₁₂_comp_d₀₁, LinearMap.zero_comp])

/-- On a lifted coefficient `ULift.up f`, the first arrow gives the coboundary of `f`. -/
@[simp] lemma lowDegreeShortComplex_f (f : A) :
    (lowDegreeShortComplex R (A := A) (L := L)).f (ULift.up f) = d₀₁ R f := rfl

/-- On a one-cochain `α`, the second arrow gives its alternating two-cochain coboundary. -/
@[simp] lemma lowDegreeShortComplex_g (α : OneCochain A L) :
    (lowDegreeShortComplex R (A := A) (L := L)).g α = d₁₂ R α := rfl

/-- Degree-one Lie–Rinehart cohomology with coefficients in the coefficient algebra. -/
noncomputable abbrev lowDegreeH1 : ModuleCat.{max uA uL} R :=
  (lowDegreeShortComplex R (A := A) (L := L)).homology

/-- Exactness is equivalent to every closed one-cochain being a coboundary. -/
lemma lowDegreeShortComplex_exact_iff :
    (lowDegreeShortComplex R (A := A) (L := L)).Exact ↔
      ∀ α : OneCochain A L, d₁₂ R α = 0 → ∃ f : A, d₀₁ R f = α := by
  rw [ShortComplex.moduleCat_exact_iff]
  change (∀ α : OneCochain A L, d₁₂ R α = 0 →
    ∃ f : ULift.{uL} A, d₀₁ R f.down = α) ↔ _
  exact ⟨fun h α hα ↦ let ⟨f, hf⟩ := h α hα; ⟨f.down, hf⟩,
    fun h α hα ↦ let ⟨f, hf⟩ := h α hα; ⟨ULift.up f, hf⟩⟩

/-- Exactness at degree one is equivalent to vanishing of `H¹`. -/
lemma lowDegreeShortComplex_exact_iff_isZero_H1 :
    (lowDegreeShortComplex R (A := A) (L := L)).Exact ↔
      Limits.IsZero (lowDegreeH1 R (A := A) (L := L)) :=
  ShortComplex.exact_iff_isZero_homology _

/-- `H¹` vanishes precisely when every closed one-cochain is a coboundary. -/
lemma isZero_lowDegreeH1_iff :
    Limits.IsZero (lowDegreeH1 R (A := A) (L := L)) ↔
      ∀ α : OneCochain A L, d₁₂ R α = 0 → ∃ f : A, d₀₁ R f = α :=
  (lowDegreeShortComplex_exact_iff_isZero_H1 R).symm.trans (lowDegreeShortComplex_exact_iff R)

end Differential

end LieRinehartCohomology
