/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Multipliers between fractional ideals -/

namespace MetaMathlibExt
open FractionalIdeal
open scoped nonZeroDivisors

variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (I J : FractionalIdeal R⁰ K)

-- Multiplication `x, y ↦ x * y` from `(I : J)` to the `R`-linear maps from `J` to `I`.
private noncomputable def colonMul (hJ : J ≠ 0) : (I / J) →ₗ[R] (J →ₗ[R] I) :=
  { toFun := fun x ↦
      { toFun := fun y ↦ ⟨(x : K)*y, (mem_div_iff_of_ne_zero hJ).mp x.property y y.property⟩
        map_add' := fun _ _ ↦ Subtype.ext (mul_add ..)
        map_smul' := fun a y ↦ by
          let : SMul R J := (inferInstance : Module R J).toSMul
          let : SMul R I := (inferInstance : Module R I).toSMul
          exact Subtype.ext (mul_smul_comm ..) }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_mul ..)
    map_smul' := fun _ _ ↦ by
      let : SMul R J := (inferInstance : Module R J).toSMul
      let : SMul R I := (inferInstance : Module R I).toSMul
      exact LinearMap.ext fun _ ↦ Subtype.ext (smul_mul_assoc ..) }

private theorem colonMul_bijective (hJ : J ≠ 0) : Function.Bijective (colonMul R K I J hJ) := by
  let : SMul R J := (inferInstance : Module R J).toSMul
  let : SMul R I := (inferInstance : Module R I).toSMul
  let μ := colonMul R K I J hJ
  obtain ⟨d,hd,hd0⟩ := (Submodule.ne_bot_iff (J : Submodule R K)).mp (by
    intro e; exact hJ (FractionalIdeal.coeToSubmodule_eq_bot.mp e))
  let v : J := ⟨d,hd⟩
  have inj : Function.Injective μ := by
    intro x x' eq; apply Subtype.ext; apply mul_right_cancel₀ hd0
    exact congrArg (fun g : J →ₗ[R] I ↦ (g v : K)) eq
  have surj : Function.Surjective μ := by
    intro f; let c := (f v : K) / d
    have repr (y : J) : c * y = (f y : K) := by
      obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R ((y : K)/d)
      have bn : algebraMap R K b ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) hb
      have eq := (div_eq_div_iff bn hd0).mp hab
      have rel : (a • v : ↥(J : Submodule R K)) = b • y := by
        apply Subtype.ext; change a • d = b • (y:K); simpa [Algebra.smul_def, mul_comm] using eq
      have fr := congrArg (fun z : I ↦ (z : K))
        (show a • f v = b • f y by simpa using congrArg f rel)
      change a • (f v : K) = b • (f y : K) at fr
      simp only [Algebra.smul_def] at fr
      dsimp only [c]; field_simp; apply mul_left_cancel₀ bn
      linear_combination (norm := ring) d * fr - (f v : K) * eq
    have hc : c ∈ I/J := (mem_div_iff_of_ne_zero hJ).mpr fun z hz ↦ by
      have H := repr ⟨z,hz⟩; rw [show c*z = _ from H]; exact (f ⟨z,hz⟩).property
    exact ⟨⟨c,hc⟩,LinearMap.ext fun y ↦ Subtype.ext (repr y)⟩
  exact ⟨inj,surj⟩

/-- **The ideal quotient represents linear maps into a fractional ideal.**
Let $I,J$ be fractional ideals of a domain $R$ in its fraction field $K$, with $J\ne0$. This is
the $R$-linear equivalence from $(I:J)$ to the module of $R$-linear maps from $J$ to $I$ that
sends $x$ to the map $y\mapsto xy$; `colonMulEquiv_apply` states this formula.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 19, Proposition 19.2, p. 326, for nonzero $I$ and $J$. The proof is assigned as
Exercise 19.2 and derived here; the case $I=0$ is included here. -/
public noncomputable def colonMulEquiv (hJ : J ≠ 0) : (I / J) ≃ₗ[R] (J →ₗ[R] I) :=
  LinearEquiv.ofBijective (colonMul R K I J hJ) (colonMul_bijective R K I J hJ)

/-- **The multiplier equivalence multiplies.** For fractional ideals $I,J$ of a domain in its
fraction field with $J\ne0$, `colonMulEquiv` sends $x\in(I:J)$ and $y\in J$ to $xy$. -/
@[simp] public theorem colonMulEquiv_apply (hJ : J ≠ 0) (x : I / J) (y : J) :
    (colonMulEquiv R K I J hJ x y : K) = (x : K) * y := by
  rw [colonMulEquiv, LinearEquiv.ofBijective_apply]; rfl

/-- **The ideal quotient represents linear maps from a nonzero fractional ideal.**
Let $I$ and $J$ be fractional ideals of a domain $R$ in its fraction field with $J \ne 0$ (at
$I = 0$, both $(0 : J)$ and $\operatorname{Hom}_R(J, 0)$ are zero). There is an
$R$-linear equivalence from $(I:J)$ to the module of $R$-linear maps from $J$ to $I$ sending
each $x$ to the map $y\mapsto xy$.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 19, Proposition 19.2, p. 326. The proof is assigned as Exercise 19.2 and derived here. -/
public theorem fractional_ideal_hom_colon_multiplication (hJ : J ≠ 0) :
    ∃ e : (I / J) ≃ₗ[R] (J →ₗ[R] I), ∀ x y, (e x y : K) = (x : K) * y :=
  ⟨colonMulEquiv R K I J hJ, colonMulEquiv_apply R K I J hJ⟩

end MetaMathlibExt
