/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.CokernelCompositionIntegralOrder
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Nonflat tensor coefficients distinguish the two original cokernel rows

Tensor-left by `ZMod 2` acts on the original integer maps. The forward native
cokernel row has a zero first map with a nonzero source, and its mapped second
integer map is not mono. Reversing the same original maps gives a short-exact
native image row through the actual common obstruction criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CokernelCompositionTensorLoss

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CokernelCompositionIntegralOrder
open scoped TensorProduct

/-- The actual nonflat integer coefficient functor is tensor-left by `ZMod 2`. -/
def H : C ⥤ C := tensorLeft (ModuleCat.of ℤ (ZMod 2))

/-- Tensor-left has its native additive functor structure. -/
instance H_additive : H.Additive := by
  dsimp [H]
  infer_instance

/-- The actual coefficient module is killed by two. -/
lemma mod_two_add_self (t : ZMod 2) : t + t = 0 := by
  calc
    _ = (2 : ZMod 2) * t := by ring
    _ = 0 := by
      have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [htwo, zero_mul]

/-- Tensor coefficients kill the actual sum of two identities on the integer middle module. -/
lemma map_double_identity_zero : H.map (𝟙 M + 𝟙 M) = 0 := by
  simp only [H.map_add, H.map_id]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro t x
  change t ⊗ₜ[ℤ] x + t ⊗ₜ[ℤ] x = 0
  rw [← TensorProduct.add_tmul, mod_two_add_self, TensorProduct.zero_tmul]

/-- The original first-coordinate scalar pairing is bilinear over the integers. -/
def firstBilinear : ZMod 2 →ₗ[ℤ] ((ℤ × ℤ) →ₗ[ℤ] ZMod 2) where
  toFun t :=
    { toFun := fun x => x.1 • t
      map_add' x y := by change (x.1 + y.1) • t = _; simp only [add_smul]
      map_smul' n x := by
        change (n * x.1) • t = n • (x.1 • t)
        exact mul_smul n x.1 t }
  map_add' t u := by
    apply LinearMap.ext
    intro x
    change x.1 • (t + u) = x.1 • t + x.1 • u
    exact smul_add _ _ _
  map_smul' n t := by
    apply LinearMap.ext
    intro x
    change x.1 • (n • t) = n • (x.1 • t)
    exact smul_comm _ _ _

/-- The actual tensor middle module has the first-coordinate coefficient readout. -/
def tensorFirstRead : H.obj M ⟶ Two := ModuleCat.ofHom (TensorProduct.lift firstBilinear)

/-- The tensor readout retains the original first-coordinate integer action. -/
@[simp]
lemma tensorFirstRead_tmul (t : ZMod 2) (x : ℤ × ℤ) :
    tensorFirstRead.hom (t ⊗ₜ[ℤ] x) = x.1 • t := rfl

/-- The tensor readout kills the actual coefficient image of the first map. -/
lemma mapped_f_tensorFirstRead_zero : H.map f ≫ tensorFirstRead = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro t x
  change (2 * x.1) • t = 0
  calc
    _ = x.1 • ((2 : ℤ) • t) := by rw [smul_smul]; congr 1 <;> ring
    _ = 0 := by simp only [two_smul, mod_two_add_self, smul_zero]

/-- The actual first coefficient cokernel has its earned nonzero tensor readout. -/
def mappedFirstCokernelRead : cokernel (H.map f) ⟶ Two :=
  cokernel.desc (H.map f) tensorFirstRead mapped_f_tensorFirstRead_zero

/-- The actual first coefficient cokernel has a nonzero identity. -/
theorem mapped_first_cokernel_identity_ne_zero :
    (𝟙 (cokernel (H.map f)) : cokernel (H.map f) ⟶ cokernel (H.map f)) ≠ 0 := by
  intro h
  have hz : cokernel.π (H.map f) ≫
      (𝟙 (cokernel (H.map f)) ≫ mappedFirstCokernelRead) = 0 := by
    rw [h, zero_comp, comp_zero]
  have hr : tensorFirstRead = 0 := by
    simpa only [Category.id_comp, mappedFirstCokernelRead, cokernel.π_desc] using hz
  have he := congrArg (fun a : H.obj M ⟶ Two => a.hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1, 0))) hr
  change (1 : ℤ) • (1 : ZMod 2) = 0 at he
  rw [one_smul] at he
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) he

/-- The original integer lift used in the forward coefficient factorization. -/
def forwardLiftLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (0, x.1 + x.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' n x := by apply Prod.ext <;> dsimp <;> ring

/-- The actual original module lift for the forward image factorization. -/
def forwardLift : M ⟶ M := ModuleCat.ofHom forwardLiftLinear

/-- The original integer correction sends the first coordinate to the second. -/
def firstToSecondLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (0, x.1)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' n x := by apply Prod.ext <;> dsimp <;> ring

/-- The actual original module correction in the forward factorization. -/
def firstToSecond : M ⟶ M := ModuleCat.ofHom firstToSecondLinear

/-- The original forward factorization has an explicit twice-identity correction. -/
lemma original_forward_factor :
    forwardLift ≫ (f ≫ g) = g + (𝟙 M + 𝟙 M) ≫ firstToSecond := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (2 * 0 + (x + y), 2 * (x + y)) = ((x + y) + 0, 2 * y + (x + x))
  apply Prod.ext <;> ring

/-- Actual tensor coefficients turn the original factorization into a genuine image factor. -/
lemma mapped_forward_factor :
    H.map forwardLift ≫ (H.map f ≫ H.map g) = H.map g := by
  calc
    _ = H.map (forwardLift ≫ (f ≫ g)) := by rw [H.map_comp, H.map_comp]
    _ = H.map (g + (𝟙 M + 𝟙 M) ≫ firstToSecond) :=
      congrArg (fun a : M ⟶ M => H.map a) original_forward_factor
    _ = H.map g + H.map ((𝟙 M + 𝟙 M) ≫ firstToSecond) := H.map_add
    _ = H.map g + H.map (𝟙 M + 𝟙 M) ≫ H.map firstToSecond := by rw [H.map_comp]
    _ = _ := by rw [map_double_identity_zero, zero_comp, add_zero]

/-- The actual forward native coefficient cokernel row has zero first map. -/
theorem mapped_forward_row_first_zero :
    (cokernelCompShortComplex (H.map f) (H.map g)).f = 0 := by
  apply (cancel_epi (cokernel.π (H.map f))).mp
  calc
    _ = H.map g ≫ cokernel.π (H.map f ≫ H.map g) :=
      cokernelCompShortComplex_f_π (H.map f) (H.map g)
    _ = (H.map forwardLift ≫ (H.map f ≫ H.map g)) ≫
        cokernel.π (H.map f ≫ H.map g) :=
      congrArg (fun a : H.obj M ⟶ H.obj M =>
        a ≫ cokernel.π (H.map f ≫ H.map g)) mapped_forward_factor.symm
    _ = H.map forwardLift ≫ ((H.map f ≫ H.map g) ≫
        cokernel.π (H.map f ≫ H.map g)) := Category.assoc _ _ _
    _ = 0 := by rw [cokernel.condition, comp_zero]
    _ = _ := by rw [comp_zero]

/-- The actual forward coefficient row loses short exactness through its nonzero first object. -/
theorem mapped_forward_row_not_shortExact :
    ¬ (cokernelCompShortComplex (H.map f) (H.map g)).ShortExact := by
  intro h
  haveI : Mono (cokernelCompShortComplex (H.map f) (H.map g)).f := h.mono_f
  have hi : (𝟙 (cokernel (H.map f)) : cokernel (H.map f) ⟶ cokernel (H.map f)) = 0 := by
    apply (cancel_mono (cokernelCompShortComplex (H.map f) (H.map g)).f).mp
    rw [Category.id_comp, zero_comp]
    exact mapped_forward_row_first_zero
  exact mapped_first_cokernel_identity_ne_zero hi

/-- The same actual coefficient functor loses monicity of the original monomorphic second map. -/
theorem mapped_g_not_mono : ¬ Mono (H.map g) := by
  intro h
  letI := h
  exact mapped_forward_row_not_shortExact
    (cokernelCompShortComplex_shortExact (H.map f) (H.map g))

/-- The original correction used in the reversed coefficient identity. -/
def reverseCorrectionLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.2, 0)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' n x := by apply Prod.ext <;> dsimp <;> ring

/-- The actual original module correction in the reversed identity. -/
def reverseCorrection : M ⟶ M := ModuleCat.ofHom reverseCorrectionLinear

/-- The original reversed identity retains its explicit twice-identity correction. -/
lemma original_reverse_identity :
    g + f = 𝟙 M + f ≫ reverseCorrection + (𝟙 M + 𝟙 M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change ((x + y) + 2 * x, 2 * y + y) = ((x + y) + (x + x), (y + 0) + (y + y))
  apply Prod.ext <;> ring

/-- Tensor coefficients retain the exact original reversed identity. -/
lemma mapped_reverse_identity :
    H.map g + H.map f = 𝟙 (H.obj M) + H.map f ≫ H.map reverseCorrection := by
  calc
    _ = H.map (g + f) := H.map_add.symm
    _ = H.map (𝟙 M + f ≫ reverseCorrection + (𝟙 M + 𝟙 M)) :=
      congrArg (fun a : M ⟶ M => H.map a) original_reverse_identity
    _ = H.map (𝟙 M + f ≫ reverseCorrection) + H.map (𝟙 M + 𝟙 M) := H.map_add
    _ = (H.map (𝟙 M) + H.map (f ≫ reverseCorrection)) + H.map (𝟙 M + 𝟙 M) := by
      rw [H.map_add]
    _ = _ := by rw [H.map_id, H.map_comp, map_double_identity_zero, add_zero]

/-- The reversed native coefficient row has zero actual kernel-to-cokernel obstruction. -/
lemma mapped_reverse_obstruction_zero :
    kernelCokernelCompObstruction (H.map g) (H.map f) = 0 := by
  have he := congrArg (fun a : H.obj M ⟶ H.obj M => kernel.ι (H.map f) ≫ a)
    mapped_reverse_identity
  have hk : kernel.ι (H.map f) ≫ H.map g = kernel.ι (H.map f) := by
    simpa only [Preadditive.comp_add, ← Category.assoc, kernel.condition,
      zero_comp, Category.comp_id, add_zero] using he
  unfold kernelCokernelCompObstruction
  rw [← hk, Category.assoc, cokernel.condition, comp_zero]

/-- Reversing the same original maps gives a short-exact native coefficient row. -/
theorem mapped_reverse_row_shortExact :
    (cokernelCompShortComplex (H.map g) (H.map f)).ShortExact :=
  (cokernelCompShortComplex_shortExact_iff_obstruction (H.map g) (H.map f)).mpr
    mapped_reverse_obstruction_zero

/-- Original short exactness, nonflat monicity loss and the two different image rows coexist. -/
theorem integral_nonflat_order_sensitive_rows :
    (cokernelCompShortComplex f g).ShortExact ∧
      ¬ Mono (H.map g) ∧
      ¬ (cokernelCompShortComplex (H.map f) (H.map g)).ShortExact ∧
      (cokernelCompShortComplex (H.map g) (H.map f)).ShortExact :=
  ⟨original_row_shortExact, mapped_g_not_mono, mapped_forward_row_not_shortExact,
    mapped_reverse_row_shortExact⟩

end CokernelCompositionTensorLoss
