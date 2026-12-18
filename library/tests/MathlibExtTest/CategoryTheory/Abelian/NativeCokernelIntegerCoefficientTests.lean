/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelCriterionTransport
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Nonzero integer cokernel coefficients for the original quotient square

Use the actual native cokernel of $6:\mathbb Z\to\mathbb Z$. Reduction
modulo six descends through its original projection and detects nonzero
classes. The actual scalar-two quotient map is nonzero but kills the nonzero
class of three. Scalar three is nonzero and differs from the identity; the
composite scalar-two/scalar-three quotient map is zero.

These are genuine controls of the native cokernel coefficient mechanism used
by the general injective-cokernel charts. This client does not call the integer
middle object injective and does not infer a derived comparison for it.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NativeCokernelIntegerCoefficient

/-- **The original integer module.** Let $Z=\operatorname{ModuleCat}_{\mathbb Z}(\mathbb Z)$.

Source: derived here. -/
abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- **The original multiplication-six map.** $p:Z\to Z$ is $z\mapsto6z$.

Source: derived here. -/
def p : Z ⟶ Z := ModuleCat.ofHom ((6 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **The actual native cokernel.** $Q=\operatorname{coker}(p)$ retains the chosen
native quotient and original cokernel projection.

Source: derived here. -/
abbrev Q : ModuleCat ℤ := cokernel p

/-- **The original quotient class.** $[z]=\pi_p(z)$ is the actual native projection.

Source: derived here. -/
def q (z : ℤ) : Q := cokernel.π p z

/-- **The original mod-six readout.** $r:Z\to\mathbb Z/6$ is integer reduction.

Source: derived here. -/
def reduction : Z ⟶ ModuleCat.of ℤ (ZMod 6) :=
  ModuleCat.ofHom
    { toFun := fun z => (z : ZMod 6)
      map_add' := fun x y => by simp
      map_smul' := fun a z => by simp [smul_eq_mul] }

/-- **Reduction kills the actual multiplication-six map.** $p;r=0$.

Source: derived here. -/
lemma p_reduction : p ≫ reduction = 0 := by
  ext z
  change ((6 * z : ℤ) : ZMod 6) = 0
  simp

/-- **The actual native readout descends to the cokernel.**
$\bar r:Q\to\mathbb Z/6$ is the native descent of integer reduction.

Source: derived here. -/
def readout : Q ⟶ ModuleCat.of ℤ (ZMod 6) := cokernel.desc p reduction p_reduction

/-- **Original quotient classes retain their integer residue.**
$\bar r([z])=z\pmod6$.

Source: derived here. -/
lemma readout_q (z : ℤ) : readout (q z) = (z : ZMod 6) := by
  have h := congrArg (fun f : Z ⟶ ModuleCat.of ℤ (ZMod 6) => f z)
    (cokernel.π_desc p reduction p_reduction)
  exact h

/-- **The original class of one is nonzero.** $[1]\ne0$ by its mod-six readout.

Source: derived here. -/
lemma q_one_ne_zero : q 1 ≠ 0 := by
  intro h
  have hh := readout_q 1
  rw [h, map_zero] at hh
  exact (by decide : (0 : ZMod 6) ≠ 1) hh

/-- **The original class of three is nonzero.** $[3]\ne0$ by the same actual readout.

Source: derived here. -/
lemma q_three_ne_zero : q 3 ≠ 0 := by
  intro h
  have hh := readout_q 3
  rw [h, map_zero] at hh
  exact (by decide : (0 : ZMod 6) ≠ 3) hh

/-- **The actual multiplication-six class vanishes.** $[6z]=0$.

Source: derived here. -/
lemma q_six_mul (z : ℤ) : q (6 * z) = 0 := by
  have h := congrArg (fun f : Z ⟶ Q => f z) (cokernel.condition p)
  exact h

/-- **The original scalar coefficient map.** $s_a:Z\to Z$ is multiplication by $a$.

Source: derived here. -/
def scalar (a : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom (a • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **Scalar coefficients form an actual square on multiplication six.**
$p;s_a=s_a;p$ uses the original integer multiplication.

Source: derived here. -/
lemma scalar_square (a : ℤ) : p ≫ scalar a = scalar a ≫ p := by
  ext z
  change a * (6 * z) = 6 * (a * z)
  ring

/-- **The actual quotient scalar is the native cokernel map.**
$Q(s_a):Q\to Q$ is induced by the original commuting coefficient square.

Source: derived here. -/
def quotientScalar (a : ℤ) : Q ⟶ Q :=
  cokernel.map p p (scalar a) (scalar a) (scalar_square a)

/-- **The native quotient scalar has its original residue action.**
$Q(s_a)([z])=[az]$.

Source: derived here. -/
lemma quotientScalar_q (a z : ℤ) : quotientScalar a (q z) = q (a * z) := by
  have h := congrArg (fun f : Z ⟶ Q => f z)
    (cokernel.π_desc p (scalar a ≫ cokernel.π p) _)
  exact h

/-- **Scalar two is a nonzero original quotient map.** $Q(s_2)\ne0$ since its
actual value on $[1]$ has residue two.

Source: derived here. -/
lemma quotientScalar_two_ne_zero : quotientScalar 2 ≠ 0 := by
  intro h
  have hh := quotientScalar_q 2 1
  rw [h] at hh
  have hr := congrArg (fun z : Q => readout z) hh
  change readout 0 = readout (q (2 * 1)) at hr
  rw [map_zero, readout_q] at hr
  exact (by decide : (0 : ZMod 6) ≠ 2) hr

/-- **Scalar two kills the nonzero original class of three.** $Q(s_2)([3])=0$.

Source: derived here. -/
lemma quotientScalar_two_q_three : quotientScalar 2 (q 3) = 0 := by
  rw [quotientScalar_q]
  exact q_six_mul 1

/-- **Scalar two is not monic on the actual native cokernel.** The nonzero
class $[3]$ lies in the kernel of $Q(s_2)$.

Source: derived here. -/
lemma quotientScalar_two_not_mono : ¬ Mono (quotientScalar 2) := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective (quotientScalar 2)).1 h
  exact q_three_ne_zero (hi (quotientScalar_two_q_three.trans (map_zero _).symm))

/-- **Scalar three differs from the original quotient identity.** Its actual
value on $[1]$ has residue three, rather than one.

Source: derived here. -/
lemma quotientScalar_three_ne_id : quotientScalar 3 ≠ 𝟙 Q := by
  intro h
  have hh := quotientScalar_q 3 1
  rw [h] at hh
  have hr := congrArg (fun z : Q => readout z) hh
  change readout (q 1) = readout (q (3 * 1)) at hr
  rw [readout_q, readout_q] at hr
  exact (by decide : (1 : ZMod 6) ≠ 3) hr

/-- **Composing quotient scalars retains multiplication in the original square.**
$Q(s_a);Q(s_b)=Q(s_{ba})$.

Source: derived here. -/
lemma quotientScalar_comp (a b : ℤ) : quotientScalar a ≫ quotientScalar b =
    quotientScalar (b * a) := by
  apply (cancel_epi (cokernel.π p)).1
  ext z
  change quotientScalar b (quotientScalar a (q z)) = quotientScalar (b * a) (q z)
  rw [quotientScalar_q, quotientScalar_q, quotientScalar_q, mul_assoc]

/-- **The actual scalar-six quotient map is zero.** $Q(s_6)=0$ because
$s_6=p$ factors through the original multiplication-six presentation.

Source: derived here. -/
lemma quotientScalar_six_eq_zero : quotientScalar 6 = 0 := by
  apply (cancel_epi (cokernel.π p)).1
  ext z
  change quotientScalar 6 (q z) = 0
  rw [quotientScalar_q]
  exact q_six_mul z

/-- **The two nonidentity quotient coefficients have zero composite.**
$Q(s_2);Q(s_3)=0$ follows from the actual scalar-six equation.

Source: derived here. -/
lemma quotientScalar_two_three_eq_zero : quotientScalar 2 ≫ quotientScalar 3 = 0 := by
  rw [quotientScalar_comp]
  exact quotientScalar_six_eq_zero

end MathlibExtTest.NativeCokernelIntegerCoefficient
