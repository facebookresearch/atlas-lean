/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Retraction
public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Category
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Augmentation to the linearized poset

The linearized poset has one copy of the field in degree zero for each comparable pair,
and zero in every other case. On each morphism complex the multiplicative augmentation
is a homotopy equivalence. Its section picks the identity or the direct edge.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open _root_.CategoryTheory DGCoherentIndexModels DGModelContracts

universe u
variable {k J : Type u} [Field k] [PartialOrder J] {a b : J} {p : ℤ}

open scoped Classical in
/-- The coefficient space of the linearized poset at one degree and pair of endpoints. -/
def line (k : Type u) [Field k] (a b : J) (p : ℤ) : Submodule k k :=
  if p = 0 ∧ a ≤ b then ⊤ else ⊥

omit [PartialOrder J] in
private theorem augmentation_of_countP_ne_zero (l : List (J ⊕ J)) (h : l.countP Sum.isLeft ≠ 0) :
    augmentation (atom (k := k) l) = 0 := by
  induction l with
  | nil => exact (h rfl).elim
  | cons v t ih =>
    rw [show atom (k := k) (v :: t) = atom [v] * atom t from
      map_mul (MonoidAlgebra.of k _) (FreeMonoid.of v) (.ofList t), map_mul, augmentation_letter]
    cases v with
    | inl v => exact zero_mul _
    | inr v => simpa only [Sum.elim_inr, one_mul] using ih (by simpa using h)

/-- Augmentation vanishes outside comparable pairs in degree zero. -/
theorem augmentation_mem {x : Strings k J} (hx : x ∈ space k a b p) :
    augmentation x ∈ line k a b p := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, rfl⟩, rfl⟩ := hx
    by_cases h : w.degree = 0
    · simp [line, endpoints_le w, h]
    · simp only [line, h, false_and, ite_false, Submodule.mem_bot]
      exact augmentation_of_countP_ne_zero (encode w) fun hc ↦
        h (by simp [degree_eq_neg_countP, hc])
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (line k a b p).add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using (line k a b p).smul_mem r hx

/-- Multiplication by the representative lifts a scalar from its permitted degree. -/
theorem section_mem {z : k} (hz : z ∈ line k a b p) :
    z • representative a b ∈ space k a b p := by
  classical
  by_cases h : p = 0 ∧ a ≤ b
  · obtain ⟨rfl, hab⟩ := h
    exact (space k a b 0).smul_mem z (representative_mem hab)
  · have hzero : z = 0 := by simpa [line, h] using hz
    simp [hzero]

omit [PartialOrder J] in
/-- Both the empty word and a single cut are closed. -/
theorem representative_closed (a b : J) : boundary (representative (k := k) a b) = 0 := by
  unfold representative
  split
  · exact boundary_one
  · exact boundary_cut b

/-- The Hom complex of the linearized poset, with zero differential. -/
abbrev linearizedHom (k : Type u) [Field k] (a b : J) : Cochains k where
  X p := ModuleCat.of k (line k a b p)
  d _ _ := 0

/-- On a homogeneous Hom space the augmentation is the restriction of the algebra map. -/
def augmentationMap (k : Type u) [Field k] (a b : J) : hom k a b ⟶ linearizedHom k a b := by
  let f (p : ℤ) : space k a b p →ₗ[k] line k a b p :=
    (augmentation.toLinearMap.comp (space k a b p).subtype).codRestrict _
      fun x ↦ augmentation_mem x.property
  refine CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (f p)) fun p ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change 0 = augmentation (((hom k a b).d p (p + 1)).hom x : space k a b _).val
  rw [hom_d_val, augmentation_boundary]

/-- A section on each complex, not asserted to preserve composition. -/
def sectionMap (k : Type u) [Field k] (a b : J) : linearizedHom k a b ⟶ hom k a b := by
  let f (p : ℤ) : line k a b p →ₗ[k] space k a b p := {
    toFun := fun x ↦ ⟨x.val • representative a b, section_mem x.property⟩
    map_add' := fun x y ↦ Subtype.ext (add_smul x.val y.val _)
    map_smul' := fun r x ↦ Subtype.ext (mul_smul r x.val _) }
  refine CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (f p)) fun p ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((hom k a b).d p (p + 1)).hom _ : space k a b _).val = _
  rw [hom_d_val]
  change boundary (x.val • representative a b) = (0 : k) • _
  rw [map_smul, representative_closed, smul_zero, zero_smul]

/-- The degree-minus-one components of the contracting homotopy. -/
def homotopyComponent (k : Type u) [Field k] (a b : J) (i j : ℤ) :
    (hom k a b).X i ⟶ (hom k a b).X j :=
  if h : j + 1 = i then ModuleCat.ofHom <|
    ((cone b).comp (space k a b i).subtype).codRestrict _ fun x ↦ by
      change cone b x.val ∈ space k a b j
      simpa only [show j = i - 1 by omega] using cone_mem x.property
  else 0

private theorem component_val (i j : ℤ) (h : j + 1 = i) (x : space k a b i) :
    ((homotopyComponent k a b i j).hom x : space k a b j).val = cone b x.val := by
  simp only [homotopyComponent, dite_eq_left h]
  rfl

/-- The multiplicative augmentation is a homotopy equivalence on each morphism complex. -/
def augmentationEquivalence (k : Type u) [Field k] (a b : J) :
    HomotopyEquiv (hom k a b) (linearizedHom k a b) where
  hom := augmentationMap k a b
  inv := sectionMap k a b
  homotopyInvHomId := Homotopy.ofEq <| by
    apply HomologicalComplex.Hom.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change augmentation (x.val • representative a b) = x.val
    simp [augmentation_representative]
  homotopyHomInvId := Homotopy.symm <| {
    hom := homotopyComponent k a b
    zero := fun i j h ↦ by
      change ¬j + 1 = i at h
      simp [homotopyComponent, h]
    comm := fun i ↦ by
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by change i - 1 + 1 = i; omega)]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change x.val = ((homotopyComponent k a b (i + 1) i).hom
        (((hom k a b).d i (i + 1)).hom x) : space k a b i).val +
        (((hom k a b).d (i - 1) i).hom ((homotopyComponent k a b i (i - 1)).hom x) :
          space k a b i).val + augmentation x.val • representative a b
      have hd {p q : ℤ} (h : p + 1 = q) (z : space k a b p) :
          (((hom k a b).d p q).hom z : space k a b q).val = boundary z.val := by
        subst q; exact hom_d_val k a b _ _
      rw [component_val _ _ rfl, hd rfl, hd (by omega), component_val _ _ (by omega)]
      linear_combination (norm := abel) -(contraction_space x.property) }

/-- Augmentation to the linearized poset is a quasi-isomorphism on every Hom complex. -/
theorem augmentation_quasiIso (a b : J) : QuasiIso (augmentationMap k a b) :=
  (augmentationEquivalence k a b).quasiIso_hom

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
