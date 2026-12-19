/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorPowers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Noncommuting coefficient order on a genuine residue-module CRT

Let $V=(\mathbb Z/6)^2$ and let $R=\operatorname{End}_{\mathbb Z}(V)$ act by the
native evaluation module. The original integer representation in
$\operatorname{End}_R(V)$ gives Chinese remainder and primary-kernel
comparisons for $2$ and $3$. The actual off-diagonal endomorphisms $E_{12}$ and
$E_{21}$ have different products on the vector $(1,0)$, and this order remains
visible in both nonzero primary components and in the original quotient.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace MathlibExtTest.CoprimeResidueEndomorphism

open LinearMap.CoprimeOperators

/-- **The original residue coefficient module.** Use $V=(\mathbb Z/6)^2$.

Source: derived here.
-/
abbrev V := ZMod 6 × ZMod 6
/-- **The actual noncommutative coefficient ring.** Integer-linear
endomorphisms of $V$ act through the native evaluation module.

Source: derived here.
-/
abbrev R := Module.End ℤ V
/-- **The original central integer operators.** Use the native integer ring
map into the $R$-linear endomorphisms of the evaluation module $V$.

Source: derived here.
-/
def ρ : ℤ →+* Module.End R V := Int.castRingHom _

/-- **Integer operators retain their original multiples.** For $r\in\mathbb Z$
and $x\in V$, the original representation has value $\rho(r)x=rx$.

Source: derived here.
-/
theorem scalar_value (r : ℤ) (x : V) : ρ r x = r • x := by
  change (r : Module.End R V) x = r • x
  rw [Module.End.intCast_def]
  rfl

/-- **The actual coprime integer pair.** The original identity $(-1)2+1\cdot3=1$
gives coprimality of $2$ and $3$.

Source: derived here.
-/
theorem coprime : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩

/-- **The original basis vector.** Use $(1,0)$ in the actual residue module.

Source: derived here.
-/
def vector : V := (1, 0)
/-- **The original off-diagonal coefficient $E_{12}$.** The integer-linear map
$(x,y)\mapsto(y,0)$ is an element of the actual coefficient ring $R$.

Source: derived here.
-/
def E12 : R := (LinearMap.snd ℤ (ZMod 6) (ZMod 6)).prod 0
/-- **The original off-diagonal coefficient $E_{21}$.** The integer-linear map
$(x,y)\mapsto(0,x)$ is an element of the actual coefficient ring $R$.

Source: derived here.
-/
def E21 : R := (0 : V →ₗ[ℤ] ZMod 6).prod (LinearMap.fst ℤ (ZMod 6) (ZMod 6))

/-- **The first original coefficient order fixes the basis vector.** The actual
composition $E_{12}E_{21}$ sends $(1,0)$ to itself under native evaluation.

Source: derived here.
-/
theorem left_order : (E12 * E21) • vector = vector := rfl
/-- **The reverse original coefficient order kills the basis vector.** The
actual composition $E_{21}E_{12}$ sends $(1,0)$ to zero.

Source: derived here.
-/
theorem right_order : (E21 * E12) • vector = 0 := rfl

/-- **The actual coefficient products are different.** Their native actions on
$(1,0)$ distinguish the two ordered products in $R$.

Source: derived here.
-/
theorem coefficients_noncommute : E12 * E21 ≠ E21 * E12 := by
  intro h
  have he := congrArg (fun r : R => r • vector) h
  rw [left_order, right_order] at he
  exact (by decide : vector ≠ 0) he

/-- **The original basis vector belongs to the six-kernel.** Its actual
integer-six multiple is zero in the residue module.

Source: derived here.
-/
def vectorKernel : kernel ρ ((2 : ℤ) * 3) :=
  ⟨vector, by
    change ρ ((2 : ℤ) * 3) vector = 0
    rw [scalar_value]
    decide⟩

/-- **The actual primary component pair.** Apply the canonical $R$-linear
kernel equivalence to the original vector in $K_6$.

Source: derived here.
-/
def primary := kernelEquiv ρ (2 : ℤ) 3 coprime vectorKernel

/-- **Both primary components have genuine computed values.** The two
original components are $(3,0)$ and $(4,0)$, respectively.

Source: derived here.
-/
theorem primary_values : (primary.1 : V) = (3, 0) ∧ (primary.2 : V) = (4, 0) := by
  change ((kernelEquiv ρ (2 : ℤ) 3 coprime vectorKernel).1 : V) = (3, 0) ∧
    ((kernelEquiv ρ (2 : ℤ) 3 coprime vectorKernel).2 : V) = (4, 0)
  rw [kernelEquiv_apply ρ (2 : ℤ) 3 coprime (-1) 1 (by norm_num)]
  constructor
  · change ρ 1 (ρ 3 vector) = (3, 0)
    rw [scalar_value, scalar_value]
    decide
  · change ρ (-1) (ρ 2 vector) = (4, 0)
    rw [scalar_value, scalar_value]
    decide

/-- **Both actual primary components are nonzero.** The computed values $(3,0)$
and $(4,0)$ are nonzero in the original residue module.

Source: derived here.
-/
theorem primary_components_nonzero : primary.1 ≠ 0 ∧ primary.2 ≠ 0 := by
  constructor
  · intro h
    have hv := congrArg (fun x => (x : V)) h
    rw [primary_values.1] at hv
    exact (by decide : (3, 0 : V) ≠ 0) hv
  · intro h
    have hv := congrArg (fun x => (x : V)) h
    rw [primary_values.2] at hv
    exact (by decide : (4, 0 : V) ≠ 0) hv

/-- **Coefficient order remains visible in the first primary component.**
The actual products $E_{12}E_{21}$ and $E_{21}E_{12}$ respectively fix and kill
its nonzero value $(3,0)$.

Source: derived here.
-/
theorem first_primary_order : ((E12 * E21) • primary.1 : V) = (3, 0) ∧
    ((E21 * E12) • primary.1 : V) = 0 := by
  constructor
  · change E12 (E21 (primary.1 : V)) = (3, 0)
    rw [primary_values.1]
    rfl
  · change E21 (E12 (primary.1 : V)) = 0
    rw [primary_values.1]
    rfl

/-- **The canonical primary equivalence is coefficient-linear.** For every
actual $r\in R$, its native action commutes with the primary-kernel equivalence
on the original vector, retaining the original coefficient multiplication.

Source: derived here.
-/
theorem primary_coefficient (r : R) :
    kernelEquiv ρ (2 : ℤ) 3 coprime (r • vectorKernel) = r • primary :=
  map_smul (kernelEquiv ρ (2 : ℤ) 3 coprime) r vectorKernel

/-- **The first original quotient reading is nonzero.** No two-fold multiple
of a residue has first coordinate $1$, so $[(1,0)]$ is nonzero in $Q_2$.

Source: derived here.
-/
theorem first_quotient_nonzero : (image ρ (2 : ℤ)).mkQ vector ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_eq_zero.1 h
  change ρ (2 : ℤ) x = vector at hx
  have he := congrArg Prod.fst hx
  rw [scalar_value] at he
  change (2 : ℤ) • x.1 = (1 : ZMod 6) at he
  exact (by decide : ∀ z : ZMod 6, (2 : ℤ) • z ≠ 1) x.1 he

/-- **The second original quotient reading is nonzero.** No three-fold
multiple of a residue has first coordinate $1$, so $[(1,0)]$ is nonzero in $Q_3$.

Source: derived here.
-/
theorem second_quotient_nonzero : (image ρ (3 : ℤ)).mkQ vector ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_eq_zero.1 h
  change ρ (3 : ℤ) x = vector at hx
  have he := congrArg Prod.fst hx
  rw [scalar_value] at he
  change (3 : ℤ) • x.1 = (1 : ZMod 6) at he
  exact (by decide : ∀ z : ZMod 6, (3 : ℤ) • z ≠ 1) x.1 he

/-- **The actual original quotient class.** Read $(1,0)$ in the quotient by
its original integer-six operator image.

Source: derived here.
-/
def vectorClass : quotient ρ ((2 : ℤ) * 3) := (image ρ ((2 : ℤ) * 3)).mkQ vector

/-- **Chinese remainder reads both original nonzero quotient coordinates.**
The canonical $R$-linear equivalence sends the original class of $(1,0)$ to
its actual classes in $Q_2$ and $Q_3$.

Source: derived here.
-/
theorem quotient_reads : quotientEquiv ρ (2 : ℤ) 3 coprime vectorClass =
    ((image ρ (2 : ℤ)).mkQ vector, (image ρ (3 : ℤ)).mkQ vector) := rfl

/-- **The first coefficient order fixes the original quotient class.** Native
coefficient-linearity of the original quotient projection retains the actual
order $E_{12}E_{21}$ on the residue vector class.

Source: derived here.
-/
theorem quotient_left_order : (E12 * E21) • vectorClass = vectorClass := by
  change (E12 * E21) • (image ρ ((2 : ℤ) * 3)).mkQ vector = _
  rw [← map_smul, left_order]

/-- **The reverse coefficient order kills the original quotient class.** The
same native quotient projection retains the actual order $E_{21}E_{12}$.

Source: derived here.
-/
theorem quotient_right_order : (E21 * E12) • vectorClass = 0 := by
  change (E21 * E12) • (image ρ ((2 : ℤ) * 3)).mkQ vector = 0
  rw [← map_smul, right_order, map_zero]

end MathlibExtTest.CoprimeResidueEndomorphism
