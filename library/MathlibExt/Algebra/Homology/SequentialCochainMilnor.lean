/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainHomologyProducts
public import MathlibExt.Algebra.Homology.ShortComplex.CokernelKernelMiddleExact

/-!
# The native sequential cochain Milnor short exact sequence

For a tower of integer cochain complexes with degreewise split-epi bonding
maps, the original limit, product and identity-minus-shift difference form
a native short exact sequence of complexes. Exact countable products
identify its product homology with the product of the original homology
objects. The native long exact sequence then gives

`lim¹ Hⁿ⁻¹(T) → Hⁿ(limit T) → lim Hⁿ(T)`.

The first map is the native connecting map descended through the concrete
Roos cokernel. The last map retains every original limit projection. The
chosen degreewise sections occur only in the proof of short exactness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
  (s : ∀ (n : ℕ) (i : ℤ),
    (T.obj (op n)).X i ⟶ (T.obj (op (n + 1))).X i)
  (hs : ∀ (n : ℕ) (i : ℤ),
    s n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _)

local instance sequentialMilnorHomologyHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- The native connecting map of the original Roos short exact sequence.
Its sign is the native cochain snake-lemma sign. -/
def sequentialCochainConnecting (n : ℤ) :
    (sequentialProduct T).homology (n - 1) ⟶ (limit T).homology n :=
  (sequentialCochainRoos_shortExact T s hs).δ (n - 1) n (by
    change (n - 1) + 1 = n
    omega)

/-- The original limit inclusion and difference have zero composite in homology. -/
theorem sequentialCochainHomologyLimit_compDifference (n : ℤ) :
    homologyMap (sequentialLimitToProduct T) n ≫
        homologyMap (sequentialDifference T) n = 0 := by
  rw [← homologyMap_comp, sequentialLimitToProduct_comp_difference, homologyMap_zero]

/-- The middle short complex of the original native long exact sequence,
before its endpoint objects are read by the Roos homology comparisons. -/
def sequentialCochainMilnorRaw (n : ℤ) : ShortComplex C :=
  ShortComplex.cokernelKernelMiddle
    (homologyMap (sequentialDifference T) (n - 1))
    (sequentialCochainConnecting T s hs n)
    (homologyMap (sequentialLimitToProduct T) n)
    (homologyMap (sequentialDifference T) n)
    ((sequentialCochainRoos_shortExact T s hs).comp_δ (n - 1) n (by
      change (n - 1) + 1 = n
      omega))
    ((sequentialCochainRoos_shortExact T s hs).δ_comp (n - 1) n (by
      change (n - 1) + 1 = n
      omega))
    (sequentialCochainHomologyLimit_compDifference T n)

/-- Native long exactness makes the original middle cokernel/kernel
sequence short exact. -/
theorem sequentialCochainMilnorRaw_shortExact (n : ℤ) :
    (sequentialCochainMilnorRaw T s hs n).ShortExact := by
  let hS := sequentialCochainRoos_shortExact T s hs
  exact ShortComplex.cokernelKernelMiddle_shortExact _ _ _ _ _ _ _
    (hS.homology_exact₃ (n - 1) n (by change (n - 1) + 1 = n; omega))
    (hS.homology_exact₁ (n - 1) n (by change (n - 1) + 1 = n; omega))
    (hS.homology_exact₂ n)

/-- The raw first map descends precisely the original native connecting map. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorRaw_π_f (n : ℤ) :
    cokernel.π (homologyMap (sequentialDifference T) (n - 1)) ≫
        (sequentialCochainMilnorRaw T s hs n).f =
      sequentialCochainConnecting T s hs n :=
  cokernel.π_desc _ _ _

/-- The raw last map lifts precisely homology of the original limit inclusion. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorRaw_g_ι (n : ℤ) :
    (sequentialCochainMilnorRaw T s hs n).g ≫
        kernel.ι (homologyMap (sequentialDifference T) n) =
      homologyMap (sequentialLimitToProduct T) n :=
  kernel.lift_ι _ _ _

/-- The actual product-homology comparison identifies the raw left
cokernel with the concrete lim¹ of the original homology tower. -/
def sequentialCochainMilnorLeftIso (n : ℤ) :
    cokernel (homologyMap (sequentialDifference T) (n - 1)) ≅
      sequentialLimOne (sequentialCochainHomologyTower T (n - 1)) :=
  cokernel.mapIso (homologyMap (sequentialDifference T) (n - 1))
    (sequentialDifference (sequentialCochainHomologyTower T (n - 1)))
    (sequentialCochainProductHomologyIso T (n - 1))
    (sequentialCochainProductHomologyIso T (n - 1))
    (sequentialCochainProductHomologyIso_difference T (n - 1))

/-- The left comparison retains the original cokernel projection. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorLeftIso_π_hom (n : ℤ) :
    cokernel.π (homologyMap (sequentialDifference T) (n - 1)) ≫
        (sequentialCochainMilnorLeftIso T n).hom =
      (sequentialCochainProductHomologyIso T (n - 1)).hom ≫
        sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)) := by
  dsimp only [sequentialCochainMilnorLeftIso, cokernel.mapIso, sequentialLimOneπ, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- The inverse left comparison retains the same original projected class. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorLeftIso_π_inv (n : ℤ) :
    sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)) ≫
        (sequentialCochainMilnorLeftIso T n).inv =
      (sequentialCochainProductHomologyIso T (n - 1)).inv ≫
        cokernel.π (homologyMap (sequentialDifference T) (n - 1)) := by
  apply (cancel_mono (sequentialCochainMilnorLeftIso T n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialCochainMilnorLeftIso_π_hom, Iso.inv_hom_id_assoc]

/-- The actual product-homology comparison reads the raw right kernel. -/
def sequentialCochainMilnorKernelIso (n : ℤ) :
    kernel (homologyMap (sequentialDifference T) n) ≅
      kernel (sequentialDifference (sequentialCochainHomologyTower T n)) :=
  kernel.mapIso (homologyMap (sequentialDifference T) n)
    (sequentialDifference (sequentialCochainHomologyTower T n))
    (sequentialCochainProductHomologyIso T n)
    (sequentialCochainProductHomologyIso T n)
    (sequentialCochainProductHomologyIso_difference T n)

/-- The kernel comparison retains the actual original inclusion. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorKernelIso_hom_ι (n : ℤ) :
    (sequentialCochainMilnorKernelIso T n).hom ≫
        kernel.ι (sequentialDifference (sequentialCochainHomologyTower T n)) =
      kernel.ι (homologyMap (sequentialDifference T) n) ≫
        (sequentialCochainProductHomologyIso T n).hom := by
  dsimp only [sequentialCochainMilnorKernelIso, kernel.mapIso, kernel.map]
  exact kernel.lift_ι _ _ _

/-- The raw right kernel is the actual chosen limit of the original
homology tower, through the native limiting kernel cone. -/
def sequentialCochainMilnorRightIso (n : ℤ) :
    kernel (homologyMap (sequentialDifference T) n) ≅
      limit (sequentialCochainHomologyTower T n) :=
  sequentialCochainMilnorKernelIso T n ≪≫
    (sequentialLimitKernelIso (sequentialCochainHomologyTower T n)).symm

/-- The right comparison retains the original homology-product inclusion. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorRightIso_hom_toProduct (n : ℤ) :
    (sequentialCochainMilnorRightIso T n).hom ≫
        sequentialLimitToProduct (sequentialCochainHomologyTower T n) =
      kernel.ι (homologyMap (sequentialDifference T) n) ≫
        (sequentialCochainProductHomologyIso T n).hom := by
  simp only [sequentialCochainMilnorRightIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, sequentialLimitKernelIso_inv_comp_toProduct,
    sequentialCochainMilnorKernelIso_hom_ι]

/-- The native Milnor short complex with its concrete lim¹ and actual
homology-limit endpoint objects. -/
def sequentialCochainMilnor (n : ℤ) : ShortComplex C :=
  let R := sequentialCochainMilnorRaw T s hs n
  let eL : R.X₁ ≅ sequentialLimOne (sequentialCochainHomologyTower T (n - 1)) :=
    sequentialCochainMilnorLeftIso T n
  let eR : R.X₃ ≅ limit (sequentialCochainHomologyTower T n) := sequentialCochainMilnorRightIso T n
  have hz : R.f ≫ (R.g ≫ eR.hom) = 0 :=
    (Category.assoc R.f R.g eR.hom).symm.trans
      ((congrArg (fun f => f ≫ eR.hom) R.zero).trans zero_comp)
  have hzero : (eL.inv ≫ R.f) ≫ (R.g ≫ eR.hom) = 0 :=
    (Category.assoc eL.inv R.f (R.g ≫ eR.hom)).trans
      ((congrArg (fun f => eL.inv ≫ f) hz).trans comp_zero)
  ShortComplex.mk (eL.inv ≫ R.f) (R.g ≫ eR.hom) hzero

/-- The native endpoint comparisons identify the original raw middle
short complex with the actual Milnor short complex. -/
def sequentialCochainMilnorIso (n : ℤ) :
    sequentialCochainMilnorRaw T s hs n ≅ sequentialCochainMilnor T s hs n :=
  let R := sequentialCochainMilnorRaw T s hs n
  let S := sequentialCochainMilnor T s hs n
  let eL : R.X₁ ≅ S.X₁ := sequentialCochainMilnorLeftIso T n
  let eM : R.X₂ ≅ S.X₂ := Iso.refl R.X₂
  let eR : R.X₃ ≅ S.X₃ := sequentialCochainMilnorRightIso T n
  have hf : S.f = eL.inv ≫ R.f := rfl
  have hg : S.g = R.g ≫ eR.hom := rfl
  have hCancel : eL.hom ≫ (eL.inv ≫ R.f) = R.f :=
    (Category.assoc eL.hom eL.inv R.f).symm.trans
      ((congrArg (fun f => f ≫ R.f) eL.hom_inv_id).trans (Category.id_comp R.f))
  have hLeft : eL.hom ≫ S.f = R.f ≫ eM.hom :=
    (congrArg (fun f => eL.hom ≫ f) hf).trans
      (hCancel.trans (Category.comp_id R.f).symm)
  have hRight : eM.hom ≫ S.g = R.g ≫ eR.hom := (Category.id_comp S.g).trans hg
  ShortComplex.isoMk (S₁ := R) (S₂ := S) eL eM eR hLeft hRight

/-- Exact countable products and the structural degreewise sections
give the canonical native Milnor short exact sequence. -/
theorem sequentialCochainMilnor_shortExact (n : ℤ) :
    (sequentialCochainMilnor T s hs n).ShortExact :=
  ShortComplex.shortExact_of_iso (sequentialCochainMilnorIso T s hs n)
    (sequentialCochainMilnorRaw_shortExact T s hs n)

/-- The first Milnor map sends the original projected class to the
native connecting map, with its native cochain sign. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnor_π_f (n : ℤ) :
    sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)) ≫
        (sequentialCochainMilnor T s hs n).f =
      (sequentialCochainProductHomologyIso T (n - 1)).inv ≫
        sequentialCochainConnecting T s hs n := by
  let R := sequentialCochainMilnorRaw T s hs n
  let A := sequentialCochainHomologyTower T (n - 1)
  let e : R.X₁ ≅ sequentialLimOne A := sequentialCochainMilnorLeftIso T n
  let π := sequentialLimOneπ A
  let q : (sequentialProduct T).homology (n - 1) ⟶ R.X₁ :=
    cokernel.π (homologyMap (sequentialDifference T) (n - 1))
  let h := (sequentialCochainProductHomologyIso T (n - 1)).inv
  have hπ : π ≫ e.inv = h ≫ q := sequentialCochainMilnorLeftIso_π_inv T n
  have hf : q ≫ R.f = sequentialCochainConnecting T s hs n := sequentialCochainMilnorRaw_π_f T s hs n
  exact (Category.assoc π e.inv R.f).symm.trans
    ((congrArg (fun f => f ≫ R.f) hπ).trans
      ((Category.assoc h q R.f).trans (congrArg (fun f => h ≫ f) hf)))

/-- The last Milnor map retains every original tower limit projection. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnor_g_π (n : ℤ) (k : ℕ) :
    (sequentialCochainMilnor T s hs n).g ≫
        limit.π (sequentialCochainHomologyTower T n) (op k) =
      homologyMap (limit.π T (op k)) n := by
  let R := sequentialCochainMilnorRaw T s hs n
  let A := sequentialCochainHomologyTower T n
  let H := homologyFunctor C (ComplexShape.up ℤ) n
  let e : R.X₃ ≅ limit A := sequentialCochainMilnorRightIso T n
  let ι : R.X₃ ⟶ H.obj (sequentialProduct T) := kernel.ι (homologyMap (sequentialDifference T) n)
  let p := sequentialLimitToProduct A
  let π : sequentialProduct A ⟶ H.obj (T.obj (op k)) := Pi.π (fun j : ℕ => A.obj (op j)) k
  let h := (sequentialCochainProductHomologyIso T n).hom
  let a := sequentialLimitToProduct T
  let aH : R.X₂ ⟶ H.obj (sequentialProduct T) := H.map a
  let q : sequentialProduct T ⟶ T.obj (op k) := Pi.π (fun j : ℕ => T.obj (op j)) k
  have hπ : p ≫ π = limit.π A (op k) := sequentialLimitToProduct_π A k
  have he : e.hom ≫ p = ι ≫ h := sequentialCochainMilnorRightIso_hom_toProduct T n
  have hg : R.g ≫ ι = aH := sequentialCochainMilnorRaw_g_ι T s hs n
  have hq : h ≫ π = H.map q := sequentialCochainProductHomologyIso_hom_π T n k
  have ha : a ≫ q = limit.π T (op k) := sequentialLimitToProduct_π T k
  have hTransport : (R.g ≫ e.hom) ≫ p = aH ≫ h :=
    (Category.assoc R.g e.hom p).trans
      ((congrArg (fun f => R.g ≫ f) he).trans
        ((Category.assoc R.g ι h).symm.trans (congrArg (fun f => f ≫ h) hg)))
  have hToProduct : (R.g ≫ e.hom) ≫ limit.π A (op k) = (aH ≫ h) ≫ π :=
    (congrArg (fun f => (R.g ≫ e.hom) ≫ f) hπ.symm).trans
      ((Category.assoc (R.g ≫ e.hom) p π).symm.trans (congrArg (fun f => f ≫ π) hTransport))
  have hCoordinate : (aH ≫ h) ≫ π = H.map (a ≫ q) :=
    (Category.assoc aH h π).trans
      ((congrArg (fun f => aH ≫ f) hq).trans (H.map_comp a q).symm)
  exact hToProduct.trans
    (hCoordinate.trans (congrArg (fun f : limit T ⟶ T.obj (op k) => H.map f) ha))

/-- The chosen sections affect only the short-exactness proof: the
canonical Milnor maps and their native endpoints are independent of them. -/
theorem sequentialCochainMilnor_independent_sections
    (s' : ∀ (k : ℕ) (i : ℤ),
      (T.obj (op k)).X i ⟶ (T.obj (op (k + 1))).X i)
    (hs' : ∀ (k : ℕ) (i : ℤ),
      s' k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
    (n : ℤ) :
    sequentialCochainMilnor T s hs n = sequentialCochainMilnor T s' hs' n := rfl

end HomologicalComplex
