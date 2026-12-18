/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Native end-ring operators on actual Hom groups

An endomorphism of the target object acts on its Hom groups by the native
postcomposition action. These operators are integer-linear, and their
multiplication follows the native End-ring convention: multiplication is
reverse categorical composition. Powers give actual ascending kernels and
descending ranges. A proved nilpotent endomorphism kills the corresponding
power operator.

No scalar-linear functor over a noncommutative end-ring is postulated. The
native End action and canonical integer-linear composition are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The native endomorphism acts by actual postcomposition.**
For \(e\in\operatorname{End}(Y)\), the integer-linear operator is
\(P_e:\operatorname{Hom}(X,Y)\to\operatorname{Hom}(X,Y)\), \(f\mapsto f\gg e\).

**Context.** The category is preadditive. The scalar ring of the linear
map is \(\mathbb Z\); its end-ring action is the existing native one.

Source: derived here. -/
def postOperator (X : E) (e : End Y) : (X ⟶ Y) →ₗ[ℤ] (X ⟶ Y) :=
  CategoryTheory.Linear.rightComp ℤ X e.asHom

/-- **The operator retains its original native endomorphism.**
Its value is \(P_e(f)=f\gg e.asHom\), with the same source and target objects.

Source: derived here. -/
@[simp] theorem postOperator_apply (e : End Y) (f : X ⟶ Y) :
    postOperator X e f = f ≫ e.asHom := rfl

/-- **The end-ring identity acts as the Hom identity.**
For the native identity endomorphism, \(P_1=1\) on \(\operatorname{Hom}(X,Y)\).

Source: derived here. -/
@[simp] theorem postOperator_one : postOperator X (1 : End Y) = LinearMap.id := by
  ext f
  exact Category.comp_id f

/-- **The native zero endomorphism acts by zero.**
One has \(P_0=0\) on the canonical integer Hom module.

Source: derived here. -/
@[simp] theorem postOperator_zero : postOperator X (0 : End Y) = 0 := by
  ext f
  exact comp_zero

/-- **End-ring multiplication retains the native reversed categorical order.**
For \(e,d\in\operatorname{End}(Y)\), one has \(P_{ed}=P_e\circ P_d\),
because \((ed).asHom=d.asHom\gg e.asHom\).

**Context.** Both endomorphisms are native End values, and the operator
composition is composition of actual integer-linear maps.

Source: derived here. -/
theorem postOperator_mul (e d : End Y) :
    postOperator X (e * d) = (postOperator X e).comp (postOperator X d) := by
  ext f
  exact (Category.assoc f d.asHom e.asHom).symm

/-- **Native endomorphism powers are actual Hom-operator powers.**
For every \(n\), one has \(P_{e^n}=P_e^n\) in the integer-linear endomorphism ring.

**Context.** The native End-ring and native module-endomorphism ring
conventions are both retained; identity and multiplication earn the power law.

Source: derived here. -/
theorem postOperator_pow (e : End Y) (n : ℕ) :
    postOperator X (e ^ n) = (postOperator X e) ^ n := by
  induction n with
  | zero => simp only [pow_zero, postOperator_one] <;> rfl
  | succ n ih => rw [pow_succ, postOperator_mul, ih, pow_succ] <;> rfl

/-- **A proved nilpotent endomorphism kills its actual Hom-operator power.**
If \(e^k=0\), then \(P_e^k=0\) on every \(\operatorname{Hom}(X,Y)\).

**Context.** The actual endomorphism equation is the algebraic nilpotency
datum; no desired vanishing of Hom operators is assumed.

Source: derived here. -/
theorem postOperator_pow_zero (e : End Y) (k : ℕ) (hk : e ^ k = 0) :
    (postOperator X e) ^ k = 0 := by
  rw [← postOperator_pow, hk, postOperator_zero]

/-- **Actual power kernels form an ascending family.**
For every \(n\), one has \(\ker(P_e^n)\subseteq\ker(P_e^{n+1})\).

**Context.** The kernels are native submodules of the integer Hom group,
and the next actual power is obtained by one more endomorphism application.

Source: derived here. -/
theorem ker_postOperator_pow_le_succ (e : End Y) (n : ℕ) :
    ((postOperator X e) ^ n).ker ≤ ((postOperator X e) ^ (n + 1)).ker := by
  intro f hf
  change ((postOperator X e) ^ n) f = 0 at hf
  change ((postOperator X e) ^ (n + 1)) f = 0
  rw [pow_succ']
  change postOperator X e (((postOperator X e) ^ n) f) = 0
  rw [hf, map_zero]

/-- **Actual power ranges form a descending family.**
For every \(n\), \(\operatorname{range}(P_e^{n+1})\subseteq
\operatorname{range}(P_e^n)\).

**Context.** An actual element \(P_e(g)\) supplies the retained
preimage for the lower power, without a chosen range-comparison factory.

Source: derived here. -/
theorem range_postOperator_pow_succ_le (e : End Y) (n : ℕ) :
    ((postOperator X e) ^ (n + 1)).range ≤ ((postOperator X e) ^ n).range := by
  rintro f ⟨g, rfl⟩
  refine ⟨postOperator X e g, ?_⟩
  rw [pow_succ]
  rfl

/-- **Nilpotency gives the full kernel and zero range at the actual exponent.**
If \(e^k=0\), then \(\ker(P_e^k)=\top\) and
\(\operatorname{range}(P_e^k)=\bot\).

**Context.** Both conclusions follow from the proved actual operator
zero equation, with no flatness or scalar-ring commutativity condition.

Source: derived here. -/
theorem postOperator_pow_kernel_range (e : End Y) (k : ℕ) (hk : e ^ k = 0) :
    ((postOperator X e) ^ k).ker = ⊤ ∧ ((postOperator X e) ^ k).range = ⊥ := by
  rw [postOperator_pow_zero e k hk, LinearMap.ker_zero, LinearMap.range_zero]
  exact ⟨rfl, rfl⟩

/-- **An actual native end-ring periodicity relation propagates above its start.**
If \(e^{p+q}=e^p\), then \(e^{n+q}=e^n\) for every \(n\ge p\).

**Context.** The native end ring need not be commutative. All powers
belong to the same actual endomorphism, retaining the original categorical order.

Source: derived here. -/
theorem power_periodic_above (e : End Y) (p q n : ℕ)
    (hpq : e ^ (p + q) = e ^ p) (hn : p ≤ n) : e ^ (n + q) = e ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_right_comm p j q, pow_add, hpq, ← pow_add]

end MathlibExt.EndHom
