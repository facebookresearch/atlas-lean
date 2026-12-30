/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFlatCells
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public meta import Mathlib.Tactic.NormNum

/-!
# Nonflat nonsplit coefficients in an actual negative product model

The input coefficient sequence is the actual nonsplit sequence ℤ --3→ ℤ → ZMod 3.
Each mixed weight is the constant integer cochain complex with four coefficient
coordinates and internal differential 3N. Its mixed operator is explicitly zero.
The normalized negative degree is the full product of all closing coordinates,
with the same coordinatewise 3N differential. The coefficient model is constructed,
not labeled by an assumed cyclic invariant.

Native exact products and exact finite coordinate functors earn the full negative
coefficient short exact sequence, even though ZMod 3 is not flat and the sequence
has no splitting. A first-coordinate cycle and an everywhere-supported product
cycle have actual integral lifts and divided boundaries. The native connecting
map has the same nonzero positive readout on every closing coordinate of the
latter class. The first-coefficient projection and coefficient maps preserve
connecting naturality. No periodic or derived-limit outcome is asserted.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.MonoidalCategory
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open scoped TensorProduct

namespace MathlibExtTest.NegativeProductNonsplitCoefficients

/-!
## Integral coefficient data

The pair and four-coordinate maps are the original nonsplit Bockstein model's coordinate
data. Here they are used only for the integer quotient and the weighted product fixture.
-/

universe u

section CoordinateTerms

variable (M : ModuleCat.{u} ℤ)

/-- The lower coordinate pair. -/
private abbrev pair : ModuleCat.{u} ℤ := ModuleCat.of ℤ (M × M)

/-- The four-coordinate positive-degree term. -/
private abbrev quad : ModuleCat.{u} ℤ := ModuleCat.of ℤ ((M × M) × (M × M))

/-- The nilpotent vertical coordinate operator. -/
private def N : quad M ⟶ quad M :=
  ModuleCat.ofHom ((LinearMap.inl ℤ (M × M) (M × M)).comp
    (LinearMap.snd ℤ (M × M) (M × M)))

private theorem N_apply (x : quad M) : (N M).hom x = (x.2, 0) := rfl

private theorem N_sq : N M ≫ N M = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  rfl

/-- The actual connective terms, with an unbounded four-coordinate tail. -/
private abbrev objects : ℕ → ModuleCat.{u} ℤ
  | 0 => ModuleCat.of ℤ (Fin 0 → M)
  | 1 => pair M
  | _ + 2 => quad M

end CoordinateTerms

/-- Coefficient maps act on the actual coordinate terms. -/
private def coefficientComponent {M L : ModuleCat.{u} ℤ} (g : M ⟶ L) :
    ∀ n : ℕ, objects M n ⟶ objects L n
  | 0 => ModuleCat.ofHom
      { toFun p := fun i => g.hom (p i)
        map_add' := by intro p q; ext i; simp
        map_smul' := by intro r p; ext i; simp }
  | 1 => ModuleCat.ofHom
      { toFun p := (g.hom p.1, g.hom p.2)
        map_add' := by intro p q; ext <;> simp
        map_smul' := by intro r p; ext <;> simp }
  | _ + 2 => ModuleCat.ofHom
      { toFun p := ((g.hom p.1.1, g.hom p.1.2), (g.hom p.2.1, g.hom p.2.2))
        map_add' := by intro p q; ext <;> simp
        map_smul' := by intro r p; ext <;> simp }


/-- The pair-coordinate coefficient functor. -/
private def pairFunctor : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} ℤ where
  obj M := pair M
  map g := coefficientComponent g 1
  map_id M := by apply ModuleCat.hom_ext; ext p <;> rfl
  map_comp g h := by apply ModuleCat.hom_ext; ext p <;> rfl

private instance pairFunctor_additive : (pairFunctor.{u}).Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl

/-- Finite pair coordinates preserve exact coefficient sequences. -/
private theorem pairFunctor_shortExact (S : ShortComplex (ModuleCat.{u} ℤ)) (hS : S.ShortExact) :
    (S.map pairFunctor).ShortExact where
  exact := by
    have h := hS.exact
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
    intro p
    constructor
    · intro hp
      have h₁ : S.g.hom p.1 = 0 := congrArg Prod.fst hp
      have h₂ : S.g.hom p.2 = 0 := congrArg Prod.snd hp
      obtain ⟨x₁, hx₁⟩ := (h p.1).1 h₁
      obtain ⟨x₂, hx₂⟩ := (h p.2).1 h₂
      exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
    · rintro ⟨x, hx⟩
      have hx₁ : S.f.hom x.1 = p.1 := congrArg Prod.fst hx
      have hx₂ : S.f.hom x.2 = p.2 := congrArg Prod.snd hx
      exact Prod.ext ((h p.1).2 ⟨x.1, hx₁⟩) ((h p.2).2 ⟨x.2, hx₂⟩)
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    have h := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
    intro p q hpq
    exact Prod.ext (h (congrArg Prod.fst hpq)) (h (congrArg Prod.snd hpq))
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    have h := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
    intro p
    obtain ⟨x₁, hx₁⟩ := h p.1
    obtain ⟨x₂, hx₂⟩ := h p.2
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

private abbrev integers : ModuleCat ℤ := ModuleCat.of ℤ ℤ
private abbrev modThree : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)

private theorem cast_three_mul_zero (z : ℤ) : (((3 : ℤ) * z : ℤ) : ZMod 3) = 0 := by
  rw [Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul]

private theorem three_smul_modThree (z : ZMod 3) : (3 : ℤ) • z = 0 := by
  rw [zsmul_eq_mul]
  change ((3 : ℤ) : ZMod 3) * z = 0
  rw [show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul]

/-- The original integral multiplication-by-three map. -/
private def multiplyThree : integers ⟶ integers := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)

/-- The actual quotient coefficient map. -/
private def reduction : integers ⟶ modThree := ModuleCat.ofHom
  { toFun z := (z : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

/-- Multiplication by three followed by reduction is zero. -/
@[reassoc (attr := simp)]
private theorem multiplyThree_reduction : multiplyThree ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (((3 : ℤ) * z : ℤ) : ZMod 3) = 0
  exact cast_three_mul_zero z

/-- The actual nonsplit coefficient short complex. -/
private abbrev coefficientThree : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk multiplyThree reduction multiplyThree_reduction

/-- Exactness of multiplication by three and reduction modulo three. -/
private theorem coefficientThree_shortExact : coefficientThree.ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact multiplyThree.hom reduction.hom
    intro z
    constructor
    · intro hz
      change (z : ZMod 3) = 0 at hz
      obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 hz
      refine ⟨x, ?_⟩
      change (3 : ℤ) * x = z
      exact hx.symm
    · rintro ⟨x, hx⟩
      change (z : ZMod 3) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).2
      refine ⟨x, ?_⟩
      change (3 : ℤ) * x = z at hx
      exact hx.symm
  mono_f := by
    change Mono multiplyThree
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    change (3 : ℤ) * x = (3 : ℤ) * y at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)) h
  epi_g := by
    change Epi reduction
    rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (fun z : ℤ => (z : ZMod 3))
    exact ZMod.intCast_surjective

/-- No integral linear right inverse exists for the coefficient quotient. -/
private theorem reduction_no_section : ¬ ∃ s : modThree ⟶ integers, s ≫ reduction = 𝟙 modThree := by
  rintro ⟨s, hs⟩
  have hzero : (3 : ℤ) • s.hom (1 : ZMod 3) = 0 := by
    rw [← s.hom.map_smul]
    have h : (3 : ℤ) • (1 : ZMod 3) = 0 := three_smul_modThree 1
    rw [h, map_zero]
  have hvalue : s.hom (1 : ZMod 3) = 0 := by
    change (3 : ℤ) * s.hom (1 : ZMod 3) = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hread := congrArg (fun f : modThree ⟶ modThree => f.hom (1 : ZMod 3)) hs
  change (s.hom (1 : ZMod 3) : ZMod 3) = 1 at hread
  rw [hvalue] at hread
  norm_num at hread

/-- The coefficient short exact sequence is genuinely nonsplit. -/
private theorem coefficientThree_not_split : ¬ Nonempty coefficientThree.Splitting := by
  rintro ⟨h⟩
  exact reduction_no_section ⟨h.s, h.s_g⟩

private theorem scaledN_square (M : ModuleCat.{0} ℤ) :
    ((3 : ℤ) • N M) ≫ ((3 : ℤ) • N M) = 0 := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, N_sq, smul_zero, smul_zero]

private abbrev factor (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => quad M) (fun _ => (3 : ℤ) • N M) (fun _ => scaledN_square M)

private theorem coordinateN_naturality {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) :
    coefficientComponent g 2 ≫ N L = N M ≫ coefficientComponent g 2 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change ((g.hom p.2.1, g.hom p.2.2), (0, 0)) =
    ((g.hom p.2.1, g.hom p.2.2), (g.hom 0, g.hom 0))
  simp only [map_zero]

private theorem coordinateDifferential_naturality {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) :
    coefficientComponent g 2 ≫ ((3 : ℤ) • N L) =
      ((3 : ℤ) • N M) ≫ coefficientComponent g 2 := by
  let q : quad M ⟶ quad L := coefficientComponent g 2
  have h : q ≫ N L = N M ≫ q := coordinateN_naturality g
  change q ≫ ((3 : ℤ) • N L) = ((3 : ℤ) • N M) ≫ q
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, h]

private def factorMap {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) : factor M ⟶ factor L :=
  CochainComplex.ofHom (fun _ => coefficientComponent g 2) (fun _ => by
    simp only [factor, CochainComplex.of_d]
    exact coordinateDifferential_naturality g)

private abbrev gradedCoefficients (M : ModuleCat.{0} ℤ) : GradedMixed ℤ where
  weight _ := factor M
  epsilon _ := 0
  closed _ := by simp
  square _ := by simp

private def gradedCoefficientMap {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) :
    MixedMap (gradedCoefficients M) (gradedCoefficients L) where
  map _ := factorMap g
  epsilon _ _ _ _ := by
    simp [gradedCoefficients, CochainComplex.HomComplex.Cochain.zero_v]

private def gradedFunctor : ModuleCat.{0} ℤ ⥤ GradedMixed ℤ where
  obj M := gradedCoefficients M
  map g := gradedCoefficientMap g
  map_id M := by
    apply mixedMap_ext
    intro w
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext p <;> rfl
  map_comp g h := by
    apply mixedMap_ext
    intro w
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext p <;> rfl

private instance (w : ℤ) : (gradedFunctor ⋙ weightFunctor w).Additive where
  map_add {M L g h} := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext p <;> rfl

private abbrev productTerm (M : ModuleCat.{0} ℤ) := ModuleCat.of ℤ (ℕ → quad M)

private def productDifferential (M : ModuleCat.{0} ℤ) : productTerm M ⟶ productTerm M :=
  ModuleCat.ofHom (LinearMap.pi (fun i : ℕ => (((3 : ℤ) • N M).hom).comp (LinearMap.proj i)))

private theorem productDifferential_square (M : ModuleCat.{0} ℤ) :
    productDifferential M ≫ productDifferential M = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  exact ConcreteCategory.congr_hom (scaledN_square M) (x i)

private abbrev negativeComplex (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => productTerm M) (fun _ => productDifferential M)
    (fun _ => productDifferential_square M)

private def productCoefficientMap {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) :
    productTerm M ⟶ productTerm L :=
  ModuleCat.ofHom (LinearMap.pi (fun i : ℕ => (coefficientComponent g 2).hom.comp (LinearMap.proj i)))

private theorem productCoefficientMap_differential {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) :
    productCoefficientMap g ≫ productDifferential L =
      productDifferential M ≫ productCoefficientMap g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  exact ConcreteCategory.congr_hom (coordinateDifferential_naturality g) (x i)

private def negativeMap {M L : ModuleCat.{0} ℤ} (g : M ⟶ L) :
    negativeComplex M ⟶ negativeComplex L :=
  CochainComplex.ofHom (fun _ => productCoefficientMap g) (fun _ => by
    simp only [negativeComplex, CochainComplex.of_d]
    exact productCoefficientMap_differential g)

private abbrev negativeFunctor : ModuleCat.{0} ℤ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ where
  obj M := negativeComplex M
  map g := negativeMap g
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    rfl
  map_comp g h := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    rfl

private theorem incoming_zero (M : ModuleCat.{0} ℤ) (p n : ℤ) (i : ℕ) :
    incoming (gradedCoefficients M) p n i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [incoming, gradedCoefficients, CochainComplex.HomComplex.Cochain.zero_v,
      ModuleCat.hom_zero, LinearMap.zero_comp, LinearMap.comp_zero]

private abbrev actualNegativeDiagram (p : ℤ) : NegativeCyclicDiagram gradedFunctor p where
  complex := negativeFunctor
  termIso _ _ := Iso.refl _
  differential_eq M n := by
    simp only [negativeFunctor, negativeComplex, CochainComplex.of_d, Iso.refl_hom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    let incomingValue : quad M := incoming (gradedCoefficients M) p n i x
    have hZero : incomingValue = 0 := by
      dsimp only [incomingValue]
      rw [incoming_zero, LinearMap.zero_apply]
    change (((3 : ℤ) • N M).hom (x i)) =
      (factor M).d (n - 2 * (i : ℤ)) (n + 1 - 2 * (i : ℤ)) (x i) + incomingValue
    have h : n + 1 - 2 * (i : ℤ) = (n - 2 * (i : ℤ)) + 1 := by omega
    rw [h, hZero]
    simp only [factor, CochainComplex.of_d, add_zero]
  map_eq M L g n := by
    simp only [Iso.refl_hom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    rfl

private abbrev cell :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor gradedFunctor

private theorem cell_shortExact (S : ShortComplex (ModuleCat.{0} ℤ))
    (hS : S.ShortExact) (w n : ℤ) : (S.map (cell w n)).ShortExact := by
  change ((S.map pairFunctor).map pairFunctor).ShortExact
  exact pairFunctor_shortExact (S.map pairFunctor) (pairFunctor_shortExact S hS)

private theorem cell_exact (w n : ℤ) :
    PreservesFiniteLimits (cell w n) ∧ PreservesFiniteColimits (cell w n) :=
  ((Functor.exact_tfae (cell w n)).out 1 4).mp (fun S hS => cell_shortExact S hS w n)

private instance (w n : ℤ) : PreservesFiniteLimits (cell w n) := (cell_exact w n).1
private instance (w n : ℤ) : PreservesFiniteColimits (cell w n) := (cell_exact w n).2

private abbrev groundQuad := quad integers

private instance : Module.Free ℤ groundQuad := inferInstance
private instance : Module.Flat ℤ groundQuad := inferInstance

private def pairTensorEquiv (M : ModuleCat.{0} ℤ) :=
  (TensorProduct.prodLeft ℤ ℤ ℤ ℤ M).trans
    ((TensorProduct.lid ℤ M).prodCongr (TensorProduct.lid ℤ M))

private theorem pairTensorEquiv_tmul (M : ModuleCat.{0} ℤ) (a b : ℤ) (y : M) :
    pairTensorEquiv M ((a, b) ⊗ₜ[ℤ] y) = (a • y, b • y) := by
  change ((TensorProduct.lid ℤ M).prodCongr (TensorProduct.lid ℤ M))
    (TensorProduct.prodLeft ℤ ℤ ℤ ℤ M ((a, b) ⊗ₜ[ℤ] y)) = _
  simp only [TensorProduct.prodLeft_tmul, LinearEquiv.prodCongr_apply, TensorProduct.lid_tmul]
  exact Prod.ext (int_smul_eq_zsmul M.isModule a y) (int_smul_eq_zsmul M.isModule b y)

private def quadTensorEquiv (M : ModuleCat.{0} ℤ) :
    (groundQuad ⊗[ℤ] M) ≃ₗ[ℤ] quad M := by
  let p := TensorProduct.prodLeft ℤ ℤ (ℤ × ℤ) (ℤ × ℤ) M
  let a := pairTensorEquiv M
  let forward : (groundQuad ⊗[ℤ] M) → quad M := fun x => (a (p x).1, a (p x).2)
  let backward : quad M → (groundQuad ⊗[ℤ] M) :=
    fun y => p.symm (a.symm y.1, a.symm y.2)
  let addForward : (groundQuad ⊗[ℤ] M) →+ quad M :=
    { toFun := forward
      map_zero' := by
        change (a (p 0).1, a (p 0).2) = (0, 0)
        simp only [map_zero, Prod.fst_zero, Prod.snd_zero]
      map_add' := by
        intro x y
        change (a (p (x + y)).1, a (p (x + y)).2) =
          (a (p x).1 + a (p y).1, a (p x).2 + a (p y).2)
        rw [p.map_add x y]
        exact Prod.ext (a.map_add (p x).1 (p y).1) (a.map_add (p x).2 (p y).2) }
  have hLeft : Function.LeftInverse backward forward := by
    intro x
    change p.symm (a.symm (a (p x).1), a.symm (a (p x).2)) = x
    rw [a.symm_apply_apply (p x).1, a.symm_apply_apply (p x).2]
    exact p.symm_apply_apply x
  have hRight : Function.RightInverse backward forward := by
    intro y
    let v := (a.symm y.1, a.symm y.2)
    change (a (p (p.symm v)).1, a (p (p.symm v)).2) = y
    rw [p.apply_symm_apply v]
    exact Prod.ext (a.apply_symm_apply y.1) (a.apply_symm_apply y.2)
  let sourceModule : Module ℤ (groundQuad ⊗[ℤ] M) := inferInstance
  have hSmul (k : ℤ) (x : groundQuad ⊗[ℤ] M) :
      forward (sourceModule.smul k x) = (quad M).isModule.smul k (forward x) :=
    (congrArg forward (int_smul_eq_zsmul sourceModule k x)).trans
      ((addForward.map_zsmul k x).trans
        (int_smul_eq_zsmul (quad M).isModule k (forward x)).symm)
  exact
    { toFun := forward
      invFun := backward
      left_inv := hLeft
      right_inv := hRight
      map_add' := addForward.map_add
      map_smul' := hSmul }

private theorem quadTensorEquiv_tmul (M : ModuleCat.{0} ℤ) (a b c d : ℤ) (y : M) :
    quadTensorEquiv M ((((a, b), (c, d)) : groundQuad) ⊗ₜ[ℤ] y) =
      ((a • y, b • y), (c • y, d • y)) := by
  let p := TensorProduct.prodLeft ℤ ℤ (ℤ × ℤ) (ℤ × ℤ) M
  let v : groundQuad := ((a, b), (c, d))
  change (pairTensorEquiv M (p (v ⊗ₜ[ℤ] y)).1,
    pairTensorEquiv M (p (v ⊗ₜ[ℤ] y)).2) = _
  have hp : p (v ⊗ₜ[ℤ] y) = ((a, b) ⊗ₜ[ℤ] y, (c, d) ⊗ₜ[ℤ] y) :=
    TensorProduct.prodLeft_tmul ℤ ℤ (ℤ × ℤ) (ℤ × ℤ) M (a, b) (c, d) y
  rw [hp]
  exact Prod.ext (pairTensorEquiv_tmul M a b y) (pairTensorEquiv_tmul M c d y)

/-- The fixed ground cell is free; its tensor chart is natural in the actual four coefficient maps. -/
private def cellTensorChart (w n : ℤ) : tensorLeft groundQuad ≅ cell w n :=
  NatIso.ofComponents (fun M => (quadTensorEquiv M).toModuleIso) (by
    intro M L g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    let v : groundQuad := ((a, b), (c, d))
    change quadTensorEquiv L (v ⊗ₜ[ℤ] g.hom y) =
      (coefficientComponent g 2).hom (quadTensorEquiv M (v ⊗ₜ[ℤ] y))
    have hL : quadTensorEquiv L (v ⊗ₜ[ℤ] g.hom y) =
        ((a • g.hom y, b • g.hom y), (c • g.hom y, d • g.hom y)) :=
      quadTensorEquiv_tmul L a b c d (g.hom y)
    have hM : quadTensorEquiv M (v ⊗ₜ[ℤ] y) = ((a • y, b • y), (c • y, d • y)) :=
      quadTensorEquiv_tmul M a b c d y
    rw [hL, hM]
    change ((a • g.hom y, b • g.hom y), (c • g.hom y, d • g.hom y)) =
      ((g.hom (a • y), g.hom (b • y)), (g.hom (c • y), g.hom (d • y)))
    exact Prod.ext
      (Prod.ext (g.hom.toAddMonoidHom.map_zsmul a y).symm
        (g.hom.toAddMonoidHom.map_zsmul b y).symm)
      (Prod.ext (g.hom.toAddMonoidHom.map_zsmul c y).symm
        (g.hom.toAddMonoidHom.map_zsmul d y).symm))

private abbrev model := actualNegativeDiagram 0

private instance : negativeFunctor.Additive :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.diagram_additive gradedFunctor 0 model

private abbrev S := coefficientThree.map model.complex
private abbrev cellsExact := cell_shortExact coefficientThree coefficientThree_shortExact

private theorem product_shortExact : S.ShortExact :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.sequence_shortExact_of_cells
    gradedFunctor 0 model coefficientThree cellsExact

example : S.ShortExact := product_shortExact

example : exactFunctor (ModuleCat.{0} ℤ) (CochainComplex (ModuleCat.{0} ℤ) ℤ) negativeFunctor :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.diagram_exact_of_exact_cells
    gradedFunctor 0 model

example : S.ShortExact := by
  let _ : ∀ w n : ℤ, Module.Flat ℤ ((fun _ _ : ℤ => groundQuad) w n) :=
    fun _ _ => inferInstance
  exact MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFlatCells.sequence_shortExact_of_flat_cells
    gradedFunctor 0 model (fun _ _ => groundQuad) cellTensorChart
    coefficientThree coefficientThree_shortExact

example : exactFunctor (ModuleCat.{0} ℤ) (CochainComplex (ModuleCat.{0} ℤ) ℤ) negativeFunctor := by
  let _ : ∀ w n : ℤ, Module.Flat ℤ ((fun _ _ : ℤ => groundQuad) w n) :=
    fun _ _ => inferInstance
  exact MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFlatCells.diagram_exact_of_flat_cells
    gradedFunctor 0 model (fun _ _ => groundQuad) cellTensorChart

/-- The torsion coefficient is not flat; the actual injective scalar map 3 detects this. -/
private theorem right_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro hflat
  let _ : Module.Flat ℤ (ZMod 3) := hflat
  have hinj : Function.Injective (multiplyThree.hom.lTensor (ZMod 3)) :=
    Module.Flat.lTensor_preserves_injective_linearMap multiplyThree.hom
      ((ModuleCat.mono_iff_injective multiplyThree).1 coefficientThree_shortExact.mono_f)
  let x := (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)
  have hz : multiplyThree.hom.lTensor (ZMod 3) x = 0 := by
    change (1 : ZMod 3) ⊗ₜ[ℤ] ((3 : ℤ) • (1 : ℤ)) = 0
    rw [← TensorProduct.smul_tmul]
    have h : (3 : ℤ) • (1 : ZMod 3) = 0 := three_smul_modThree 1
    rw [h, TensorProduct.zero_tmul]
  have hx : x = 0 := hinj (hz.trans (map_zero _).symm)
  have hr := congrArg (fun t : ZMod 3 ⊗[ℤ] ℤ => TensorProduct.rid ℤ (ZMod 3) t) hx
  have hOne : (1 : ZMod 3) = 0 := by
    simpa only [x, TensorProduct.rid_tmul, one_smul, map_zero] using hr
  exact (by decide : (1 : ZMod 3) ≠ 0) hOne

example : ¬ Module.Flat ℤ (ZMod 3) := right_not_flat
example : ¬ Nonempty coefficientThree.Splitting := coefficientThree_not_split

example : ¬ PreservesFiniteLimits (tensorLeft modThree) := by
  intro h
  exact right_not_flat ((Module.Flat.iff_preservesFiniteLimits_tensorLeft modThree).2 h)

private def firstInput : modThree ⟶ productTerm modThree := ModuleCat.ofHom
  { toFun z i := if i = 0 then ((z, 0), (0, 0)) else 0
    map_add' := by intro x y; funext i; by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by intro r x; funext i; by_cases hi : i = 0 <;> simp [hi] }

private def firstInteger : productTerm integers ⟶ integers := ModuleCat.ofHom
  { toFun x := (x 0).1.1
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private theorem product_degree_not_split (n : ℤ) :
    ¬ Nonempty (S.map (HomologicalComplex.eval (ModuleCat ℤ) (.up ℤ) n)).Splitting := by
  rintro ⟨s⟩
  apply reduction_no_section
  let sec : productTerm modThree ⟶ productTerm integers := s.s
  have hSec : sec ≫ productCoefficientMap reduction = 𝟙 (productTerm modThree) := s.s_g
  refine ⟨firstInput ≫ sec ≫ firstInteger, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz := congrArg (fun a : productTerm modThree ⟶ productTerm modThree =>
    a.hom (firstInput.hom z)) hSec
  exact congrArg (fun x : productTerm modThree => (x 0).1.1) hz

example : ¬ Nonempty (S.map (HomologicalComplex.eval (ModuleCat ℤ) (.up ℤ) 0)).Splitting :=
  product_degree_not_split 0

private abbrev L := negativeComplex integers
private abbrev K := negativeComplex modThree
private abbrev δ : K.homology (0 : ℤ) ⟶ L.homology 1 :=
  HomologicalComplex.coefficientProductConnecting S product_shortExact 0

private theorem negativeDifferential_succ (M : ModuleCat.{0} ℤ) (n : ℤ) :
    (negativeComplex M).d n (n + 1) = productDifferential M := by
  let X (_ : ℤ) : ModuleCat.{0} ℤ := productTerm M
  let d (j : ℤ) : X j ⟶ X (j + 1) := productDifferential M
  exact CochainComplex.of_d (V := ModuleCat.{0} ℤ) X d n

private theorem productDifferential_apply (M : ModuleCat.{0} ℤ) (x : productTerm M) (i : ℕ) :
    (productDifferential M).hom x i = ((3 : ℤ) • (x i).2, 0) := by
  change ((3 : ℤ) • N M).hom (x i) = _
  change (3 : ℤ) • (N M).hom (x i) = _
  rw [N_apply]
  change ((3 : ℤ) • (x i).2, (3 : ℤ) • (0 : M × M)) = ((3 : ℤ) • (x i).2, 0)
  have hZero : (3 : ℤ) • (0 : M × M) = 0 := zsmul_zero (3 : ℤ)
  exact Prod.ext rfl hZero

private theorem productCoefficientMap_apply {M L : ModuleCat.{0} ℤ} (g : M ⟶ L)
    (x : productTerm M) (i : ℕ) :
    (productCoefficientMap g).hom x i =
      ((g.hom (x i).1.1, g.hom (x i).1.2), (g.hom (x i).2.1, g.hom (x i).2.2)) := rfl

private theorem right_d_zero (n : ℤ) : K.d n (n + 1) = 0 := by
  rw [negativeDifferential_succ modThree n]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  change (productDifferential modThree).hom x i = 0
  rw [productDifferential_apply]
  change (((3 : ℤ) • (x i).2.1, (3 : ℤ) • (x i).2.2), (0, 0)) = ((0, 0), (0, 0))
  rw [three_smul_modThree, three_smul_modThree]

private def rightCycle : integers ⟶ K.X 0 := ModuleCat.ofHom
  { toFun z i := if i = 0 then ((0, 0), ((z : ZMod 3), 0)) else 0
    map_add' := by intro x y; funext i; by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by intro r x; funext i; by_cases hi : i = 0 <;>
      simp [hi, smul_eq_mul, zsmul_eq_mul] }

private def middleLift : integers ⟶ L.X 0 := ModuleCat.ofHom
  { toFun z i := if i = 0 then ((0, 0), (z, 0)) else 0
    map_add' := by intro x y; funext i; by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by intro r x; funext i; by_cases hi : i = 0 <;> simp [hi] }

private def dividedBoundary : integers ⟶ L.X 1 := ModuleCat.ofHom
  { toFun z i := if i = 0 then ((z, 0), (0, 0)) else 0
    map_add' := by intro x y; funext i; by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by intro r x; funext i; by_cases hi : i = 0 <;> simp [hi] }

private theorem rightCycle_closed : rightCycle ≫ K.d 0 1 = 0 := by
  rw [show K.d (0 : ℤ) 1 = 0 from right_d_zero 0, comp_zero]

private theorem dividedBoundary_closed : dividedBoundary ≫ L.d 1 2 = 0 := by
  rw [show L.d (1 : ℤ) 2 = productDifferential integers from negativeDifferential_succ integers 1]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change (productDifferential integers).hom (dividedBoundary.hom z) i = 0
  rw [productDifferential_apply]
  by_cases hi : i = 0 <;>
    simp [hi, dividedBoundary, ModuleCat.hom_ofHom, LinearMap.coe_mk]

private theorem middle_projection :
    middleLift ≫ S.g.f 0 = rightCycle := by
  change middleLift ≫ productCoefficientMap reduction = rightCycle
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change (productCoefficientMap reduction).hom (middleLift.hom z) i = rightCycle.hom z i
  rw [productCoefficientMap_apply]
  by_cases hi : i = 0 <;>
    simp [hi, middleLift, rightCycle, reduction, ModuleCat.hom_ofHom, LinearMap.coe_mk]

private theorem divided_boundary :
    dividedBoundary ≫ S.f.f 1 = middleLift ≫ L.d 0 1 := by
  rw [show L.d (0 : ℤ) 1 = productDifferential integers from negativeDifferential_succ integers 0]
  change dividedBoundary ≫ productCoefficientMap multiplyThree = middleLift ≫ productDifferential integers
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change (productCoefficientMap multiplyThree).hom (dividedBoundary.hom z) i =
    (productDifferential integers).hom (middleLift.hom z) i
  rw [productCoefficientMap_apply, productDifferential_apply]
  by_cases hi : i = 0 <;>
    simp [hi, dividedBoundary, middleLift, multiplyThree, ModuleCat.hom_ofHom,
      LinearMap.coe_mk, zsmul_eq_mul]

private def rightClass : integers ⟶ K.homology 0 :=
  coefficientProductCycleClass K 0 rightCycle rightCycle_closed

private theorem product_bockstein_class : rightClass ≫ δ =
    coefficientProductCycleClass L 1 dividedBoundary dividedBoundary_closed :=
  coefficientProductConnecting_cycleClass S product_shortExact 0 rightCycle rightCycle_closed
    middleLift middle_projection dividedBoundary divided_boundary dividedBoundary_closed

private def rawRead : L.X 1 ⟶ modThree := ModuleCat.ofHom
  { toFun x := ((x 0).1.1 : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

private theorem rawRead_boundary : L.d ((ComplexShape.up ℤ).prev 1) 1 ≫ rawRead = 0 := by
  rw [(ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (0 : ℤ) 1 rfl)]
  rw [show L.d (0 : ℤ) 1 = productDifferential integers from negativeDifferential_succ integers 0]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((productDifferential integers).hom x 0).1.1 : ZMod 3) = 0
  rw [productDifferential_apply]
  change (((3 : ℤ) * (x 0).2.1 : ℤ) : ZMod 3) = 0
  exact cast_three_mul_zero (x 0).2.1

private def readClass : L.homology 1 ⟶ modThree :=
  coefficientProductClassReadout L 1 rawRead rawRead_boundary

private theorem connecting_read : rightClass ≫ δ ≫ readClass = reduction := by
  rw [← Category.assoc, product_bockstein_class]
  dsimp only [readClass]
  rw [coefficientProductCycleClass_readout]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (((z : ℤ) : ZMod 3)) = reduction.hom z
  rfl

example : readClass.hom (δ.hom (rightClass.hom (1 : ℤ))) = 1 := by
  have h := ConcreteCategory.congr_hom connecting_read (1 : ℤ)
  change readClass.hom (δ.hom (rightClass.hom (1 : ℤ))) = reduction.hom 1 at h
  simpa [reduction] using h

example : δ ≠ 0 := by
  intro hz
  have h := connecting_read
  simp only [hz, comp_zero, zero_comp] at h
  have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
  change (0 : ZMod 3) = reduction.hom 1 at h1
  norm_num [reduction] at h1

/-- This cycle has a nonzero lower coordinate at every index of the actual infinite product. -/
private def fullRightCycle : integers ⟶ K.X 0 := ModuleCat.ofHom
  { toFun z _ := ((0, 0), ((z : ZMod 3), 0))
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro r x; funext i; simp [smul_eq_mul, zsmul_eq_mul] }

private def fullMiddleLift : integers ⟶ L.X 0 := ModuleCat.ofHom
  { toFun z _ := ((0, 0), (z, 0))
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro r x; funext i; simp }

private def fullDividedBoundary : integers ⟶ L.X 1 := ModuleCat.ofHom
  { toFun z _ := ((z, 0), (0, 0))
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro r x; funext i; simp }

private theorem fullRightCycle_closed : fullRightCycle ≫ K.d 0 1 = 0 := by
  rw [show K.d (0 : ℤ) 1 = 0 from right_d_zero 0, comp_zero]

private theorem fullDividedBoundary_closed : fullDividedBoundary ≫ L.d 1 2 = 0 := by
  rw [show L.d (1 : ℤ) 2 = productDifferential integers from negativeDifferential_succ integers 1]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change (productDifferential integers).hom (fullDividedBoundary.hom z) i = 0
  rw [productDifferential_apply]
  simp [fullDividedBoundary, ModuleCat.hom_ofHom, LinearMap.coe_mk]

private theorem fullMiddle_projection :
    fullMiddleLift ≫ S.g.f 0 = fullRightCycle := by
  change fullMiddleLift ≫ productCoefficientMap reduction = fullRightCycle
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change (productCoefficientMap reduction).hom (fullMiddleLift.hom z) i = fullRightCycle.hom z i
  rw [productCoefficientMap_apply]
  simp [fullMiddleLift, fullRightCycle, reduction, ModuleCat.hom_ofHom, LinearMap.coe_mk]

private theorem fullDivided_boundary :
    fullDividedBoundary ≫ S.f.f 1 = fullMiddleLift ≫ L.d 0 1 := by
  rw [show L.d (0 : ℤ) 1 = productDifferential integers from negativeDifferential_succ integers 0]
  change fullDividedBoundary ≫ productCoefficientMap multiplyThree = fullMiddleLift ≫ productDifferential integers
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change (productCoefficientMap multiplyThree).hom (fullDividedBoundary.hom z) i =
    (productDifferential integers).hom (fullMiddleLift.hom z) i
  rw [productCoefficientMap_apply, productDifferential_apply]
  simp [fullDividedBoundary, fullMiddleLift, multiplyThree, ModuleCat.hom_ofHom,
      LinearMap.coe_mk, zsmul_eq_mul]

private def fullRightClass : integers ⟶ K.homology 0 :=
  coefficientProductCycleClass K 0 fullRightCycle fullRightCycle_closed

/-- The actual native connecting map carries an infinite-product cycle to its divided integral boundary. -/
private theorem full_product_bockstein_class : fullRightClass ≫ δ =
    coefficientProductCycleClass L 1 fullDividedBoundary fullDividedBoundary_closed :=
  coefficientProductConnecting_cycleClass S product_shortExact 0 fullRightCycle fullRightCycle_closed
    fullMiddleLift fullMiddle_projection fullDividedBoundary fullDivided_boundary fullDividedBoundary_closed

private def rawReadAt (i : ℕ) : L.X 1 ⟶ modThree := ModuleCat.ofHom
  { toFun x := ((x i).1.1 : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

private theorem rawReadAt_boundary (i : ℕ) :
    L.d ((ComplexShape.up ℤ).prev 1) 1 ≫ rawReadAt i = 0 := by
  rw [(ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (0 : ℤ) 1 rfl)]
  rw [show L.d (0 : ℤ) 1 = productDifferential integers from negativeDifferential_succ integers 0]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((productDifferential integers).hom x i).1.1 : ZMod 3) = 0
  rw [productDifferential_apply]
  change (((3 : ℤ) * (x i).2.1 : ℤ) : ZMod 3) = 0
  exact cast_three_mul_zero (x i).2.1

private def readClassAt (i : ℕ) : L.homology 1 ⟶ modThree :=
  coefficientProductClassReadout L 1 (rawReadAt i) (rawReadAt_boundary i)

/-- Every closing coordinate detects the same positive cohomological Bockstein class. -/
private theorem full_connecting_read (i : ℕ) : fullRightClass ≫ δ ≫ readClassAt i = reduction := by
  rw [← Category.assoc, full_product_bockstein_class]
  dsimp only [readClassAt]
  rw [coefficientProductCycleClass_readout]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (((z : ℤ) : ZMod 3)) = reduction.hom z
  rfl

example : ∀ i : ℕ, (fullRightCycle.hom (1 : ℤ) i).2.1 = 1 := by
  intro i
  change ((1 : ℤ) : ZMod 3) = 1
  decide

example (i : ℕ) : readClassAt i (δ (fullRightClass (1 : ℤ))) = 1 := by
  have h := ConcreteCategory.congr_hom (full_connecting_read i) (1 : ℤ)
  change readClassAt i (δ (fullRightClass (1 : ℤ))) = reduction (1 : ℤ) at h
  simpa [reduction] using h

example : fullRightClass ≫ δ ≠ 0 := by
  intro hzero
  have h := full_connecting_read 0
  rw [← Category.assoc, hzero, zero_comp] at h
  have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
  norm_num [reduction] at h1

private def coefficientScale (a : ℤ) : coefficientThree ⟶ coefficientThree where
  τ₁ := a • 𝟙 integers
  τ₂ := a • 𝟙 integers
  τ₃ := a • 𝟙 modThree
  comm₁₂ := by
    change (a • 𝟙 integers) ≫ multiplyThree = multiplyThree ≫ (a • 𝟙 integers)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
  comm₂₃ := by
    change (a • 𝟙 integers) ≫ reduction = reduction ≫ (a • 𝟙 modThree)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

example (n : ℤ) :
    MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting gradedFunctor 0 model
      coefficientThree cellsExact n ≫ homologyMap (negativeFunctor.map (coefficientScale 2).τ₁) (n + 1) =
    homologyMap (negativeFunctor.map (coefficientScale 2).τ₃) n ≫
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting gradedFunctor 0 model
        coefficientThree cellsExact n :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting_naturality
    gradedFunctor 0 model cellsExact cellsExact (coefficientScale 2) n

example (n : ℤ) :
    MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting gradedFunctor 0 model
      coefficientThree cellsExact n ≫
        homologyMap (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap
          gradedFunctor 0 model coefficientThree).τ₁ (n + 1) =
    homologyMap (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap
      gradedFunctor 0 model coefficientThree).τ₃ n ≫
      (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeight_sequence_shortExact
        gradedFunctor 0 coefficientThree cellsExact).δ n (n + 1) (by rfl) :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting_firstWeight
    gradedFunctor 0 model coefficientThree cellsExact n

end MathlibExtTest.NegativeProductNonsplitCoefficients
