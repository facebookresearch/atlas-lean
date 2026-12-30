/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Words
public import MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22.Periodic

/-!
# Reading translated commutators by two bilinear forms

Weighting the regular module by a linear observation of the translation coordinate
multiplies the translated diagonal of the symmetrized form by that observation. A second
form needs just two binary coordinates, the parity and its weighted counterpart.
`Lift (QuasivarietyTests.twist f)` has the same multiplication as `QuasivarietyTests.Cell f`.
-/

@[expose] public noncomputable section

namespace GroupLawSeparation

open scoped commutatorElement

variable {M : Type} [AddCommGroup M] [Module F M]

/-- The central extension of a binary vector space by a bilinear form `B`.
The correction to the scalar coordinate of a product is `B` on the two vectors. -/
@[ext] structure Lift (B : M →ₗ[F] M →ₗ[F] F) where
  /-- Vector in the base space. -/
  v : M
  /-- Binary coordinate in the central direction. -/
  z : F

namespace Lift

variable {B : M →ₗ[F] M →ₗ[F] F}

/-- Group law with bilinear correction and the same correction on the diagonal for inversion. -/
instance instGroup : Group (Lift B) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.v + y.v, x.z + y.z + B x.v y.v⟩
  inv x := ⟨x.v, x.z + B x.v x.v⟩
  mul_assoc x y w := by
    apply Lift.ext (add_assoc ..)
    change x.z + y.z + B x.v y.v + w.z + B (x.v + y.v) w.v =
      x.z + (y.z + w.z + B y.v w.v) + B x.v (y.v + w.v)
    simp only [map_add, LinearMap.add_apply]
    ac_rfl
  one_mul x := by
    change Lift.mk (0 + x.v) (0 + x.z + B 0 x.v) = x
    simp
  mul_one x := by
    change Lift.mk (x.v + 0) (x.z + 0 + B x.v 0) = x
    simp
  inv_mul_cancel x := by
    apply Lift.ext (add_twice _)
    change x.z + B x.v x.v + x.z + B x.v x.v = 0
    rw [add_right_comm, CharTwo.add_cancel_right, add_twice]

/-- The extension is finite when the vector space is finite. -/
instance instFinite [Finite M] : Finite (Lift B) :=
  Finite.of_injective (fun x : Lift B => (x.v, x.z)) fun _ _ h =>
    Lift.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The central element with the given scalar. -/
def center (B : M →ₗ[F] M →ₗ[F] F) (c : F) : Lift B := ⟨0, c⟩

/-- Addition in the central coordinate agrees with multiplication. -/
theorem center_add (B : M →ₗ[F] M →ₗ[F] F) (c d : F) :
    center B (c + d) = center B c * center B d := by
  change Lift.mk 0 (c + d) = (Lift.mk (0 + 0) (c + d + B 0 0) : Lift B)
  simp

/-- The commutator is given by the symmetrized bilinear form. -/
theorem comm (x y : Lift B) : ⁅x, y⁆ = center B (B x.v y.v + B y.v x.v) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  apply Lift.ext
  · exact (add_comm x.v y.v).trans (zero_add _).symm
  · change x.z + y.z + B x.v y.v =
      B x.v y.v + B y.v x.v + (y.z + x.z + B y.v x.v) + B 0 (y.v + x.v)
    rw [map_zero, LinearMap.zero_apply, add_zero, add_add_add_comm, add_twice, add_zero]
    ac_rfl

private def proj (B : M →ₗ[F] M →ₗ[F] F) : Lift B →* Multiplicative M where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every additive coordinate on a free group lifts through the extension. -/
theorem exists_hom {G : Type} [Group G] [IsFreeGroup G] (B : M →ₗ[F] M →ₗ[F] F)
    (v : G → M) (h : ∀ x y, v (x * y) = v x + v y) :
    ∃ f : G →* Lift B, ∀ x, (f x).v = v x := by
  let f : G →* Lift B := IsFreeGroup.lift fun i => ⟨v (IsFreeGroup.of i), 0⟩
  let g : G →* Multiplicative M :=
    { toFun x := Multiplicative.ofAdd (v x)
      map_one' := by
        have e := h 1 1
        rw [one_mul, add_twice] at e
        exact congrArg Multiplicative.ofAdd e
      map_mul' x y := congrArg Multiplicative.ofAdd (h x y) }
  have hf : (proj B).comp f = g := IsFreeGroup.ext_hom fun i => by
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    rfl
  exact ⟨f, fun x => congrArg Multiplicative.toAdd (DFunLike.congr_fun hf x)⟩

end Lift

end GroupLawSeparation

end

public noncomputable section

namespace GroupLawSeparation

private def weight (r : A → F) : V →ₗ[F] V :=
  Finsupp.linearCombination F fun i : Q => r i.a • basis i

private theorem weight_basis (r : A → F) (i : Q) :
    weight r (basis i) = r i.a • basis i := by
  simp [weight, basis, Finsupp.linearCombination_single]

private theorem weight_translate (r : A → F) (hr : ∀ a b, r (a + b) = r a + r b)
    (a : A) (v : V) : weight r (act (translate a) v) =
      act (translate a) (weight r v) + r a • act (translate a) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]; ac_rfl
  | single i c =>
    rw [show Finsupp.single i c = c • basis i by simp [basis]]
    simp only [map_smul, act_basis, weight_basis, translate_mul_a, hr, add_smul]
    rw [smul_add, smul_comm c (r a), add_comm]

private def symmForm : V →ₗ[F] V →ₗ[F] F :=
  let B := β (fun _ => 1) 1
  B + B.flip

private theorem symm_diag (a : A) (v : V) :
    symmForm v (act (translate a) v) = parity 1 v * observe (fun _ => 1) a :=
  translated_diag _ _ _ _

private theorem cross (a : A) (v w : V) :
    symmForm w (act (translate a) v) + symmForm (act (translate a) w) v = 0 := by
  have h := symm_diag a (w + v)
  have e (x y : V) : symmForm x y = symmForm y x := add_comm _ _
  simp only [map_add, LinearMap.add_apply, symm_diag, add_mul] at h
  rw [e _ v]
  apply add_left_cancel (a := parity 1 w * observe (fun _ => 1) a +
    parity 1 v * observe (fun _ => 1) a)
  rw [add_zero]
  exact Eq.trans (by ac_rfl) h

variable (l : K →ₗ[F] F)

/-- The symmetrized slope form at the identity with all prime bits set, weighted on its
first input by the sum of two successive readings. -/
def slopeForm : V →ₗ[F] V →ₗ[F] F :=
  symmForm.comp (weight fun a => pulse l a 0 + pulse l a 1)

/-- On a vector and its translate, the symmetrization of the weighted slope form gives
the selected observation of the translation times the parity at the identity. -/
theorem slope_diag (a : A) (v : V) :
    slopeForm l v (act (translate a) v) + slopeForm l (act (translate a) v) v =
      parity 1 v * selected l a := by
  let r := fun b => pulse l b 0 + pulse l b 1
  have hr (x y : A) : r (x + y) = r x + r y := by simp only [r, pulse_add]; ac_rfl
  change symmForm (weight r v) (act (translate a) v) +
    symmForm (weight r (act (translate a) v)) v = _
  rw [weight_translate r hr, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ← add_assoc, cross, zero_add]
  rw [show symmForm (act (translate a) v) v = symmForm v (act (translate a) v) from add_comm _ _,
    symm_diag, mul_left_comm]
  rfl

/-- Parity on the identity slice and the same sum weighted by the linear reading. -/
def moments : V →ₗ[F] F × F :=
  (parity 1).prod ((parity 1).comp (weight fun a => l a.1))

/-- A basis vector contributes its mass and reading exactly on the identity slice. -/
theorem moments_basis (i : Q) : moments l (basis i) = if i.s = 1 then (1, l i.a.1) else 0 := by
  change (parity 1 (basis i), parity 1 (weight (fun a => l a.1) (basis i))) = _
  rw [weight_basis, map_smul, parity_basis, Q.one_s, smul_eq_mul]
  split <;> simp

/-- The cross term multiplying the first coordinate of one pair by the second of another. -/
def pairForm : (F × F) →ₗ[F] (F × F) →ₗ[F] F :=
  (LinearMap.lsmul F F).compl₁₂ (LinearMap.fst ..) (LinearMap.snd ..)

private theorem parity_translate (a : A) (v : V) : parity 1 (act (translate a) v) = parity 1 v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single i c =>
    rw [show Finsupp.single i c = c • basis i by simp [basis]]
    simp

/-- The corresponding translated commutator in two binary coordinates reads just the
linear observation of the translation, multiplied by the parity of the vector. -/
theorem pair_diag (a : A) (v : V) :
    pairForm (moments l v) (moments l (act (translate a) v)) +
      pairForm (moments l (act (translate a) v)) (moments l v) = parity 1 v * l a.1 := by
  let w := weight fun b => l b.1
  change parity 1 v * parity 1 (w (act (translate a) v)) +
    parity 1 (act (translate a) v) * parity 1 (w v) = _
  rw [show w (act (translate a) v) = act (translate a) (w v) + l a.1 • act (translate a) v from
    weight_translate _ (fun _ _ => map_add l _ _) a v, map_add, map_smul, parity_translate,
    parity_translate, smul_eq_mul, ← mul_add, add_right_comm, add_twice, zero_add, mul_left_comm,
    ← sq, show parity 1 v ^ 2 = parity 1 v from
      (by decide +kernel : ∀ x : ZMod 2, x ^ 2 = x) _, mul_comm]

end GroupLawSeparation
