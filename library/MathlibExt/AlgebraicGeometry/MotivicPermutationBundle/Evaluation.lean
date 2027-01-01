/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.LocalTriviality
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The torsor-pullback frame

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k` and an action
`r : H →* Equiv.Perm (Fin n)`, evaluation identifies the torsor pullback of the invariant
module with the free sheaf on `Fin n`.
-/

set_option autoImplicit false
noncomputable section

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.CurveVectorBundles (trivialBundle)
namespace MotivicPermutationDescent

variable {k H : Type} [Field k] [Group H] [Finite H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))
  {N : P.total.scheme.left.Modules}

private abbrev push (N : P.total.scheme.left.Modules) := (Scheme.Modules.pushforward
    P.projection.left).obj N
private abbrev func (g : invariantModule P r ⟶ push P N) (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) :
    (Fin n → upstairs P U) →ₗ[upstairs P U] Γ(N, V P U) := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  let am := Module.compHom Γ(N, V P U) ab.algebraMap
  have tw : IsScalarTower (downstairs P U) (upstairs P U) Γ(N, V P U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let L : sections P r U →ₗ[downstairs P U] Γ(N, V P U) := (g.val.app (op U)).hom
  exact (coords_baseChange P r U hU).lift L

private lemma func_spec (g : invariantModule P r ⟶ push P N) (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U)
    (s : sections P r U) : func P r g U hU (coords P r U s) = g.app U s := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  let am := Module.compHom Γ(N, V P U) ab.algebraMap
  have tw : IsScalarTower (downstairs P U) (upstairs P U) Γ(N, V P U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let L : sections P r U →ₗ[downstairs P U] Γ(N, V P U) := (g.val.app (op U)).hom
  exact (coords_baseChange P r U hU).lift_eq L s

private lemma func_res (g : invariantModule P r ⟶ push P N) {U W : P.base.scheme.left.Opens}
    (i : W ⟶ U)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (v : Fin n → upstairs P U) :
    N.presheaf.map ((TopologicalSpace.Opens.map P.projection.left.base).map i).op
      (func P r g U hU v) =
      func P r g W hW (fun j ↦ P.total.scheme.left.presheaf.map
        ((TopologicalSpace.Opens.map P.projection.left.base).map i).op (v j)) := by
  let a := (TopologicalSpace.Opens.map P.projection.left.base).map i
  let t := P.total.scheme.left.presheaf.map a.op
  let ab := (P.projection.left.app U).hom.toAlgebra
  let bd := t.hom.toAlgebra
  let bn := Module.compHom Γ(N, V P W) t.hom
  let bdn : IsScalarTower (upstairs P U) (upstairs P W) Γ(N, V P W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let m₁ := (moduleRes N a).comp (func P r g U hU)
  let m₂ := ((func P r g W hW).restrictScalars (upstairs P U)).comp
    ((Algebra.linearMap (upstairs P U) (upstairs P W)).compLeft (Fin n))
  suffices m₁ = m₂ from LinearMap.congr_fun this v
  apply (coords_baseChange P r U hU).algHom_ext
  intro s
  change N.presheaf.map a.op (func P r g U hU (coords P r U s)) =
    func P r g W hW (fun j ↦ t (coords P r U s j))
  have nat (j : Fin n) : t (coords P r U s j) = coords P r W
    ((invariantModule P r).presheaf.map i.op s) j :=
    (PresheafOfModules.naturality_apply (invariantCoordinate P r j).val i.op s).symm
  rw [funext nat, func_spec, func_spec]
  exact (PresheafOfModules.naturality_apply g.val i.op s).symm

private lemma glueColumn (g : invariantModule P r ⟶ push P N) (j : Fin n) :
    ∃! s : Γ(N, ⊤), ∀ (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U),
      N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op s = func P r g U hU (Pi.single j 1) := by
  let E := push P N
  let Sh : TopCat.Sheaf Ab P.base.scheme.left := ⟨E.presheaf, E.isSheaf⟩
  let A := P.base.scheme.left.affineOpens
  let v (i : A) : Γ(E, i.val) := func P r g i.val i.property (Pi.single j 1)
  have compat : TopCat.Presheaf.IsCompatible Sh.obj (fun i : A ↦ i.val) v := by
    intro a b
    have hab : IsAffineOpen (a.val ⊓ b.val) := (isAffineHom_diagonal_iff
      (f := P.base.scheme.hom)).mp
      (inferInstance : IsAffineHom (pullback.diagonal P.base.scheme.hom))
      ⊤ (isAffineOpen_top _) a.val le_top b.val le_top a.property b.property
    have hr (U : A) (i : a.val ⊓ b.val ⟶ U.val) : E.presheaf.map i.op (v U) =
        func P r g _ hab (Pi.single j 1) := by
      refine (func_res P r g i U.property hab _).trans ?_
      apply congrArg (func P r g _ hab)
      funext l
      by_cases e : l = j <;> simp [e]
    exact (hr a (homOfLE inf_le_left)).trans (hr b (homOfLE inf_le_right)).symm
  obtain ⟨s, hs, hu⟩ := Sh.existsUnique_gluing' (fun i : A ↦ i.val) ⊤ (fun _ ↦ homOfLE le_top)
    (iSup_affineOpens_eq_top P.base.scheme.left).ge v compat
  exact ⟨s, fun U hU ↦ hs ⟨U, hU⟩, fun s' h ↦ hu s' fun U ↦ h U.val U.property⟩

end MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
namespace MotivicPermutationDescent

/-- Evaluating a finite sum of sheaf morphisms is pointwise addition. -/
public lemma app_sum {X : Scheme.{0}} {M N : X.Modules} {I : Type} [Fintype I] (t : I → (M ⟶ N))
    (U : X.Opens) (x : Γ(M, U)) : (∑ i, t i).app U x = ∑ i, (t i).app U x := by
  let F : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op U)
  have addF : F.Additive := ⟨rfl⟩
  change (F.map (∑ i, t i)).hom x = ∑ i, (F.map (t i)).hom x
  rw [F.map_sum, ModuleCat.hom_sum]
  exact LinearMap.sum_apply Finset.univ (fun i ↦ (F.map (t i)).hom) (show F.obj M from x)

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm
    (Fin n)) {N : P.total.scheme.left.Modules}

private abbrev col (l : trivialBundle P.total.scheme.left n ⟶ N) (j : Fin n) :
    (SheafOfModules.unit P.total.scheme.left.ringCatSheaf : P.total.scheme.left.Modules) ⟶ N :=
  SheafOfModules.ιFree j ≫ l

private abbrev forward (l : trivialBundle P.total.scheme.left n ⟶ N) :
    invariantModule P r ⟶ push P N :=
  (Scheme.Modules.pullbackPushforwardAdjunction P.projection.left).homEquiv _ _ (frameMap P r ≫ l)

private lemma fromCoords_comp {X : Scheme.{0}} {M N : SheafOfModules.{0} X.ringCatSheaf} {n : ℕ}
    (v : Fin n → (M ⟶ SheafOfModules.unit X.ringCatSheaf)) (l : SheafOfModules.free (Fin n) ⟶ N) :
    fromCoords M v ≫ l = ∑ j, v j ≫ SheafOfModules.ιFree j ≫ l := by
  simp only [fromCoords, Preadditive.sum_comp, Category.assoc]

private lemma forward_eq (l : trivialBundle P.total.scheme.left n ⟶ N) : forward P r l =
    ∑ i : Fin n, invariantCoordinate P r i ≫ (Scheme.Modules.pushforward P.projection.left).map
      (col P l i) := by
  let p := P.projection.left
  let M := invariantModule P r
  let F := Scheme.Modules.pullback p
  let A := Scheme.Modules.pullbackPushforwardAdjunction p
  let q (j : Fin n) : F.obj M ⟶ N := evaluation P r j ≫ col P l j
  have eqn : frameMap P r ≫ l = ∑ j, q j := fromCoords_comp (X := P.total.scheme.left)
    (evaluation P r) l
  change A.homEquiv M N (frameMap P r ≫ l) = _
  rw [eqn, ← Adjunction.homAddEquiv_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change A.homEquiv M N (evaluation P r i ≫ col P l i) = _
  refine (A.homEquiv_naturality_right (evaluation P r i) (col P l i)).trans ?_
  exact congrArg (· ≫ _) (A.homEquiv M _ |>.apply_symm_apply (invariantCoordinate P r i))

private abbrev colMap (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens) :
    (Fin n → upstairs P U) →ₗ[upstairs P U] Γ(N, V P U) :=
  ∑ j, ((col P l j).val.app (op (V P U))).hom ∘ₗ LinearMap.proj j

private lemma forward_app (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens)
    (s : sections P r U) :
    (forward P r l).app U s = colMap P l U (coords P r U s) := by
  rw [forward_eq, app_sum, colMap, LinearMap.sum_apply]
  rfl

variable [Finite H]

private lemma func_forward (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) :
    func P r (forward P r l) U hU = colMap P l U := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  apply (coords_baseChange P r U hU).algHom_ext
  intro s
  exact (func_spec P r _ U hU s).trans (forward_app P r l U s)

end MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
namespace MotivicPermutationDescent

/-- Maps of module sheaves are determined by their values on affine opens. -/
public lemma affine_hom_ext {X : Scheme.{0}} {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(M, U), f.app U s = g.app U s) : f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  refine TopCat.Presheaf.section_ext (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab X) U _ _ fun x hx
    ↦ ?_
  obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset hx
  change N.presheaf.germ U x hx (f.app U s) = N.presheaf.germ U x hx (g.app U s)
  rw [← TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE hw) x hxW]
  exact congrArg (N.presheaf.germ W x hxW)
    ((PresheafOfModules.naturality_apply f.val (homOfLE hw).op s).symm.trans
      ((h W hW _).trans (PresheafOfModules.naturality_apply g.val _ _))) |>.trans
        (TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE hw) x hxW (g.app U s))

variable {k H : Type} [Field k] [Group H] [Finite H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm
    (Fin n)) {N : P.total.scheme.left.Modules}

private abbrev columnAt (l : trivialBundle P.total.scheme.left n ⟶ N) (j : Fin n)
    (W : P.total.scheme.left.Opens)
    (x : Γ(P.total.scheme.left, W)) : Γ(N, W) := ((col P l j).val.app (op W)).hom x

omit [Finite H] in
private lemma colMap_single (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens)
    (j : Fin n) :
    colMap P l U (Pi.single j 1) = columnAt P l j (V P U) 1 := by
  rw [colMap, LinearMap.sum_apply]
  change ∑ i : Fin n, columnAt P l i (V P U) ((Pi.single (M := fun _ : Fin n ↦ ↑(upstairs P U)) j
    1) i) = _
  calc
    _ = ((col P l j).val.app (op (V P U))).hom ((Pi.single (M := fun _ : Fin n ↦ ↑(upstairs P U))
      j 1) j) :=
      Finset.sum_eq_single (s := Finset.univ) (f := fun i : Fin n ↦
        ((col P l i).val.app (op (V P U))).hom ((Pi.single (M := fun _ : Fin n ↦ ↑(upstairs P U))
          j 1) i)) j
        (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij]; exact ((col P l i).val.app _).hom.map_zero)
          (by simp)
    _ = _ := by rw [Pi.single_eq_same]

private abbrev topColumn (l : trivialBundle P.total.scheme.left n ⟶ N) (j : Fin n) : Γ(N, ⊤) :=
  columnAt P l j ⊤ 1

omit [Finite H] in
private lemma res_topColumn (l : trivialBundle P.total.scheme.left n ⟶ N) (j : Fin n)
    (W : P.total.scheme.left.Opens) :
    N.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (topColumn P l j) = columnAt P l j W 1 := by
  refine (PresheafOfModules.naturality_apply (col P l j).val (homOfLE (le_top : W ≤ ⊤)).op
    (1 : Γ(P.total.scheme.left, ⊤))).symm.trans ?_
  exact congrArg (fun a ↦ columnAt P l j W a) (PresheafOfModules.unit_map_one _ _)

private lemma column_property (l : trivialBundle P.total.scheme.left n ⟶ N) (j : Fin n)
    (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U) :
    N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op (topColumn P l j) = func P r
      (forward P r l) U hU (Pi.single j 1) := by
  rw [func_forward]
  exact (res_topColumn P l j _).trans (colMap_single P l U j).symm

private lemma forward_injective : Function.Injective (forward P r (N := N)) := by
  intro f g eqn
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan
    (R := P.total.scheme.left.ringCatSheaf) (Fin n))
  intro j
  have eqj : topColumn P f j = topColumn P g j := (glueColumn P r (forward P r g) j).unique
    (eqn ▸ column_property P r f j) (column_property P r g j)
  change col P f j = col P g j
  let T := Over.mk P.total.scheme.left.toSpecΓ
  exact (sectionHom_homSection T N _).symm.trans ((congrArg (sectionHom T N) eqj).trans
    (sectionHom_homSection T N _))

private lemma forward_surjective : Function.Surjective (forward P r (N := N)) := by
  intro g
  choose s hs using fun j ↦ (glueColumn P r g j).exists
  let R := P.total.scheme.left.ringCatSheaf
  let l : trivialBundle P.total.scheme.left n ⟶ N := Cofan.IsColimit.desc
    (SheafOfModules.isColimitFreeCofan
    (R := R) (Fin n)) (fun j ↦ topSectionHom P.total.scheme.left N (s j))
  have cj (j : Fin n) : col P l j = topSectionHom P.total.scheme.left N
    (s j) := Sigma.ι_comp_desc _ _
  have lj (j : Fin n) : topColumn P l j = s j := (congrArg
    (homSection (Over.mk P.total.scheme.left.toSpecΓ)) (cj j)).trans (homSection_sectionHom _ _ _)
  refine ⟨l, affine_hom_ext fun U hU m ↦ ?_⟩
  have e : colMap P l U = func P r g U hU := by
    apply (Pi.basisFun (upstairs P U) (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact (colMap_single P l U j).trans ((res_topColumn P l j _).symm.trans
      ((congrArg (fun z ↦ N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op z) (lj j)).trans
        (hs j U hU)))
  rw [forward_app, e]
  exact func_spec P r g U hU m

/-- The canonical evaluation map trivializes the invariant module on the torsor. -/
public theorem frame_iso : IsIso (frameMap P r) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (Scheme.Modules.pullbackPushforwardAdjunction P.projection.left).homEquiv
    (invariantModule P r) N
  exact (e.bijective.of_comp_iff' _).mp ⟨forward_injective P r, forward_surjective P r⟩

end MotivicPermutationDescent
