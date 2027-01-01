/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalPartCohomology
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm

/-!
# Rational coordinates of line bundles and their powers

A frame on a nonempty open gives a coordinate on the generic stalk. In this
coordinate a frame near a closed point spans an order lattice. Taking tensor
powers of both frames raises the transition coefficient to the same power.
For a nonzero global section we can also normalize the coordinate by that
section, giving nonnegative divisor coefficients.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry TopologicalSpace AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}

private theorem frame_at (hM : IsLineBundle M) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(M, U), IsFrameOn s U := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hM x
  exact ⟨U, hU, exists_isFrameOn_of_pullback_iso_unit U e⟩

private theorem iso_frame (e : M ≅ N) {s : Γ(M, U)} (h : IsFrameOn s U) :
    IsFrameOn (e.hom.app U s) U := by
  intro W hW _
  have he : Function.Bijective (e.hom.app W) :=
    ⟨app_injective _ _, fun t => ⟨e.inv.app W t, by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.inv_hom_id,
        Hom.id_app, ConcreteCategory.id_apply]⟩⟩
  have eq : N.presheaf.map (homOfLE hW).op (e.hom.app U s) =
      e.hom.app W (M.presheaf.map (homOfLE hW).op s) :=
    (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE hW).op) s).symm
  rw [eq]
  simpa only [Function.comp_def, Hom.app_smul] using he.comp (h.bijective hW hW)

private def powerSection (s : Γ(M, U)) : (n : ℕ) → Γ(power M n, U)
  | 0 => (1 : Γ(X, U))
  | n + 1 => (moduleTensorIso (power M n) M).inv.app U (tensorSections (powerSection s n) s)

private theorem power_frame {s : Γ(M, U)} (h : IsFrameOn s U) (n : ℕ) :
    IsFrameOn (powerSection s n) U := by
  induction n with
  | zero =>
    intro W hW _
    change Function.Bijective (fun a : Γ(X, W) => a * X.presheaf.map (homOfLE hW).op 1)
    simp only [homOfLE_leOfHom, map_one, mul_one]
    exact Function.bijective_id
  | succ n ih => exact iso_frame (moduleTensorIso _ _).symm (ih.tensorSections h)

private theorem power_restrict {s : Γ(M, U)} {t : Γ(M, V)} (j : V ⟶ U) (a : Γ(X, V))
    (he : M.presheaf.map j.op s = a • t) (n : ℕ) :
    (power M n).presheaf.map j.op (powerSection s n) = a ^ n • powerSection t n := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    exact map_one (X.presheaf.map j.op).hom
  | succ n ih =>
    let e := (moduleTensorIso (power M n) M).inv
    have hn (v : Γ(power M n ⊗ M, U)) :
        (power M (n + 1)).presheaf.map j.op (e.app U v) =
          e.app V ((power M n ⊗ M).presheaf.map j.op v) :=
      (ConcreteCategory.congr_hom (e.mapPresheaf.naturality j.op) v).symm
    rw [powerSection, hn, map_tensorSections, ih, he, tensorSections_smul_left,
      tensorSections_smul_right, smul_smul, pow_succ, Hom.app_smul, powerSection]

private def frameStalk {s : Γ(M, U)} (hs : IsFrameOn s U) {x : X} (hx : x ∈ U) :
    X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M.presheaf.stalk x :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (M.presheaf.germ U x hx s))
    ((Function.bijective_iff_existsUnique _).mpr
      (existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq M s
        (fun _ hw => hs.existsUnique hw hw) hx))

variable [IsIntegral X]

private def coordinate {s : Γ(M, U)} [Nonempty U] (hs : IsFrameOn s U) :
    M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField :=
  (frameStalk hs (genericPoint_mem U)).symm

private theorem coordinate_self {s : Γ(M, U)} [Nonempty U] (hs : IsFrameOn s U) :
    coordinate hs (M.presheaf.germ U _ (genericPoint_mem U) s) = 1 := by
  symm
  apply (coordinate hs).symm_apply_eq.mp
  exact one_smul X.functionField (M.presheaf.germ U _ (genericPoint_mem U) s)

private theorem power_coordinate [Nonempty U] [Nonempty V] {s : Γ(M, U)} (hs : IsFrameOn s U)
    (t : Γ(M, V)) (n : ℕ) :
    coordinate (power_frame hs n)
        ((power M n).presheaf.germ V _ (genericPoint_mem V) (powerSection t n)) =
      (coordinate hs (M.presheaf.germ V _ (genericPoint_mem V) t)) ^ n := by
  let W := V ⊓ U
  have hw : genericPoint X ∈ W := ⟨genericPoint_mem V, genericPoint_mem U⟩
  let j : W ⟶ V := homOfLE inf_le_left
  let l : W ⟶ U := homOfLE inf_le_right
  obtain ⟨a, ha⟩ := (hs.bijective l.le l.le).surjective (M.presheaf.map j.op t)
  have he := power_restrict j a ha.symm n
  have hh := power_restrict (s := s) (t := M.presheaf.map l.op s) l 1 (one_smul _ _).symm n
  rw [one_pow, one_smul] at hh
  rw [← (power M n).presheaf.germ_res_apply j _ hw, he, ← hh, Scheme.Modules.germ_smul,
    TopCat.Presheaf.germ_res_apply, _root_.map_smul, coordinate_self,
    ← M.presheaf.germ_res_apply j _ hw, ← ha, Scheme.Modules.germ_smul,
    TopCat.Presheaf.germ_res_apply, _root_.map_smul, coordinate_self]
  simp

private theorem mono_coordinate (hM : IsLineBundle M)
    (φ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    Mono (toRational φ.toLinearMap) := by
  constructor
  intro N f g e
  apply Scheme.Modules.hom_ext
  intro U
  ext t
  apply TopCat.Presheaf.section_ext (⟨_, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
  intro x hx
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  have he := ConcreteCategory.congr_hom (congrArg (fun a => a.app U) e) t
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
  have h := congrArg (rationalFunctionsEquiv U) he
  rw [toRational_apply, toRational_apply] at h
  congr 1
  apply sub_eq_zero.mp
  apply eq_zero_of_germ_eq_zero ((isVectorBundle_one_iff M).mpr hM) _ (genericPoint_mem U)
  rw [map_sub, sub_eq_zero]
  exact φ.injective h

private theorem stalk_frame {s : Γ(M, U)} [Nonempty U] (x : X) (hx : x ∈ U)
    (φ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    stalkLinear (toRational φ.toLinearMap) x (M.presheaf.germ U x hx s) =
      rationalStalk x (φ (M.presheaf.germ U _ (genericPoint_mem U) s)) := by
  rw [stalkLinear_germ, ← rationalStalk_apply hx, toRational_apply]
  rfl

private theorem stalk_onto (φ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField]
    X.functionField) : Function.Surjective
      (stalkLinear (toRational φ.toLinearMap) (genericPoint X)) := by
  intro t
  obtain ⟨z, rfl⟩ := (rationalStalk _).surjective t
  obtain ⟨v, rfl⟩ := φ.surjective z
  obtain ⟨U, hu, s, rfl⟩ := M.presheaf.exists_germ_eq v
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  exact ⟨_, stalk_frame (s := s) _ hu φ⟩

private theorem frame_ne [Nonempty U] {s : Γ(M, U)} (hs : IsFrameOn s U)
    (φ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    φ (M.presheaf.germ U _ (genericPoint_mem U) s) ≠ 0 := by
  intro he
  have h := coordinate_self hs
  rw [(map_eq_zero_iff _ φ.injective).mp he, map_zero] at h
  exact zero_ne_one h

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {L : C.left.Modules}

private theorem lattice_span (x : Point C) {b : C.left.functionField} (hb : b ≠ 0)
    (z : C.left.functionField) : z ∈ lattice x (Scheme.ord b x.val) ↔
      ∃ a : C.left.presheaf.stalk x.val, a • b = z := by
  by_cases hz : z = 0
  · exact ⟨fun _ => ⟨0, by simp [hz]⟩, fun _ => by simp [hz]⟩
  rw [mem_lattice, or_iff_right hz, ← sub_nonneg, ← Scheme.ord_div _ hz hb,
    ← Scheme.exists_algebraMap_eq_iff_ord_nonneg]
  simp only [eq_div_iff hb, Algebra.smul_def]

private theorem frame_image {W : C.left.Opens} [Nonempty W] {t : Γ(L, W)}
    (ht : IsFrameOn t W) (x : Point C) (hx : x.val ∈ W)
    (φ : L.presheaf.stalk (genericPoint C.left) ≃ₗ[C.left.functionField] C.left.functionField)
    (z : C.left.functionField) :
    rationalStalk x.val z ∈ LinearMap.range (stalkLinear (toRational φ.toLinearMap) x.val) ↔
      z ∈ lattice x (Scheme.ord (φ (L.presheaf.germ W _ (genericPoint_mem W) t)) x.val) := by
  rw [lattice_span x (frame_ne ht φ)]
  have he (a : C.left.presheaf.stalk x.val) :
      stalkLinear (toRational φ.toLinearMap) x.val (frameStalk ht hx a) =
        rationalStalk x.val (a • φ (L.presheaf.germ W _ (genericPoint_mem W) t)) := by
    change stalkLinear _ _ (a • L.presheaf.germ W x.val hx t) = _
    rw [_root_.map_smul, stalk_frame, _root_.map_smul]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, rfl⟩ := (frameStalk ht hx).surjective v
    rw [he] at hv
    exact ⟨a, (rationalStalk _).injective hv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, he a⟩

/-- A module on a smooth proper integral curve admits a monomorphism into
rational functions with stalk images given by the specified divisor. -/
@[expose] public def Represented (L : C.left.Modules) (d : Point C →₀ ℤ) : Prop :=
  ∃ i : L ⟶ rationalFunctions C.left, Mono i ∧ Presents i d

private theorem make_divisor (hL : IsLineBundle L)
    (φ : L.presheaf.stalk (genericPoint C.left) ≃ₗ[C.left.functionField] C.left.functionField) :
    ∃ d : Point C →₀ ℤ, ∀ x : Point C, ∃ W : C.left.Opens, ∃ hw : x.val ∈ W,
      ∃ t : Γ(L, W), IsFrameOn t W ∧
        letI : Nonempty W := ⟨⟨_, hw⟩⟩;
        -d x = Scheme.ord (φ (L.presheaf.germ W _ (genericPoint_mem W) t)) x.val := by
  obtain ⟨U, hu, s, hs⟩ := frame_at hL (genericPoint C.left)
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  let b := φ (L.presheaf.germ U _ hu s)
  have aux (x : Point C) : ∃ a : ℤ, (x.val ∈ U → a = -Scheme.ord b x.val) ∧
      ∃ W : C.left.Opens, ∃ hw : x.val ∈ W, ∃ t : Γ(L, W), IsFrameOn t W ∧
        letI : Nonempty W := ⟨⟨_, hw⟩⟩;
        -a = Scheme.ord (φ (L.presheaf.germ W _ (genericPoint_mem W) t)) x.val := by
    by_cases hx : x.val ∈ U
    · exact ⟨-Scheme.ord b x.val, fun _ => rfl, U, hx, s, hs, neg_neg _⟩
    obtain ⟨V, hv, t, ht⟩ := frame_at hL x.val
    let : Nonempty V := ⟨⟨_, hv⟩⟩
    exact ⟨-Scheme.ord (φ (L.presheaf.germ V _ (genericPoint_mem V) t)) x.val,
      fun h => (hx h).elim, V, hv, t, ht, neg_neg _⟩
  choose d hd e using aux
  have hfin : (Function.support d).Finite := by
    refine ((finite_compl U).union (finite_orders b)).subset fun x hx => ?_
    by_cases he : x.val ∈ U
    · right
      intro eq
      exact hx (by rw [hd x he, eq, neg_zero])
    exact .inl he
  exact ⟨Finsupp.ofSupportFinite d hfin, e⟩

private theorem present (hL : IsLineBundle L)
    (φ : L.presheaf.stalk (genericPoint C.left) ≃ₗ[C.left.functionField] C.left.functionField) :
    ∃ d : Point C →₀ ℤ, Presents (toRational φ.toLinearMap) d := by
  obtain ⟨d, hd⟩ := make_divisor hL φ
  refine ⟨d, stalk_onto φ, fun x z => ?_⟩
  obtain ⟨W, hw, t, ht, he⟩ := hd x
  let : Nonempty W := ⟨⟨_, hw⟩⟩
  rw [he]
  exact frame_image ht x hw φ z

/-- For a line bundle on a smooth proper integral curve there is a divisor
representing the bundle whose multiples represent all natural tensor powers,
including the structure module in degree zero. -/
public theorem represented_powers (hL : IsLineBundle L) :
    ∃ d : Point C →₀ ℤ, Represented L d ∧ ∀ n : ℕ, Represented (power L n) (n • d) := by
  obtain ⟨U, hu, s, hs⟩ := frame_at hL (genericPoint C.left)
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  obtain ⟨d, hd⟩ := make_divisor hL (coordinate hs)
  refine ⟨d, ⟨_, mono_coordinate hL (coordinate hs), stalk_onto _, ?_⟩, fun n =>
    ⟨_, mono_coordinate (hL.power n) (coordinate (power_frame hs n)), stalk_onto _, ?_⟩⟩
  · intro x z
    obtain ⟨W, hw, t, ht, he⟩ := hd x
    let : Nonempty W := ⟨⟨_, hw⟩⟩
    rw [he]
    exact frame_image ht x hw _ z
  · intro x z
    obtain ⟨W, hw, t, ht, he⟩ := hd x
    let : Nonempty W := ⟨⟨_, hw⟩⟩
    rw [frame_image (power_frame ht n) x hw, power_coordinate hs, Scheme.ord_pow,
      ← he, Finsupp.smul_apply, nsmul_eq_mul, mul_neg]

/-- If a line bundle on a smooth proper integral curve has a nonzero global
section it admits a representing divisor with every coefficient nonnegative. -/
public theorem represented_effective (hL : IsLineBundle L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ d : Point C →₀ ℤ, Represented L d ∧ ∀ x, 0 ≤ d x := by
  obtain ⟨U, hu, t, ht⟩ := frame_at hL (genericPoint C.left)
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  let a := coordinate ht (L.presheaf.germ ⊤ (genericPoint C.left) trivial s)
  have ha : a ≠ 0 := fun eq => hs (eq_zero_of_germ_eq_zero
    ((isVectorBundle_one_iff L).mpr hL) s (genericPoint_mem ⊤)
    ((map_eq_zero_iff _ (coordinate ht).injective).mp eq))
  let φ := (coordinate ht).trans
    (LinearEquiv.smulOfNeZero _ C.left.functionField a⁻¹ (inv_ne_zero ha))
  obtain ⟨d, hd⟩ := present hL φ
  refine ⟨d, ⟨_, mono_coordinate hL φ, hd⟩, fun x => ?_⟩
  have he : φ (L.presheaf.germ ⊤ _ (genericPoint_mem ⊤) s) = 1 := inv_mul_cancel₀ ha
  have hm : (1 : C.left.functionField) ∈ lattice x (-d x) := by
    rw [← hd.point, ← he]
    exact ⟨_, stalk_frame (s := s) _ trivial φ⟩
  simpa [mem_lattice] using hm

/-- The zero divisor represents the structure module on a smooth proper integral
curve by the zeroth power case of `represented_powers`. -/
public theorem represented_zero (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] :
    Represented (structureModule C.left) (0 : Point C →₀ ℤ) := by
  obtain ⟨d, _, h⟩ := represented_powers (C := C) (isLineBundle_structureModule C.left)
  simpa only [power, zero_smul] using h 0

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
