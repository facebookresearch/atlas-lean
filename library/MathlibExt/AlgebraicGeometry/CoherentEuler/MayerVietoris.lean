/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Extension
public import MathlibExt.AlgebraicGeometry.SphericalTwists.ProductBaseChange

/-!
# Mayer-Vietoris arguments for the cohomology of sheaves of modules

* `affine_union_induction`: on a quasi-compact scheme on which intersections of affine open subsets
  are affine, a property of open subsets that holds for the affine ones and passes from `U`, `V` and
  `U ⊓ V` to `U ⊔ V` holds for the whole scheme.
* `IsQC.exists_bound`: on such a scheme, the cohomology of a quasi-coherent sheaf vanishes in large
  degrees.
* `locAt_top`: on such a scheme, let `φ : F ⟶ G` be a morphism of quasi-coherent sheaves that
  commutes with endomorphisms `g` of `F` and `g'` of `G`. Suppose that, on the sections over affine
  open subsets, powers of `g` kill the elements of the kernel of `φ` and powers of `g'` move every
  element into the image of `φ`. Then this also holds on the cohomology.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open SectionExt AffineVanishing FlatBaseChange

universe u

variable {X : Scheme.{u}}

/-! ### The Mayer-Vietoris sequence -/

section MV

/-- **Restriction of cohomology classes.** Let `V ≤ U` be open subsets of a scheme `X` and `F` a
sheaf of modules on `X`. The restriction to `V` of a cohomology class of `F` over `U` (`HOn`), in
any degree. -/
def resOn {V U : X.Opens} (i : V ≤ U) {F : X.Modules} {n : ℕ} (x : HOn U F n) :
    HOn V F n := (Ext.mk₀ (resZ i)).comp x (zero_add n)

private theorem resOn_comp {V U : X.Opens} (i : V ≤ U) {F G : X.Modules} {n m k : ℕ} (x : HOn U F n)
    (y : Ext F G m) (h : n + m = k) : resOn i (x.comp y h) = (resOn i x).comp y h :=
  (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

/-- **Transitivity of the restriction of cohomology classes.** Let `W ≤ V ≤ U` be open subsets of a
scheme `X` and `F` a sheaf of modules on `X`. Restricting a cohomology class of `F` over `U` to `V`,
and then to `W`, is restricting it to `W`. -/
theorem resOn_resOn {W V U : X.Opens} (j : W ≤ V) (i : V ≤ U) {F : X.Modules} {n : ℕ}
    (x : HOn U F n) : resOn j (resOn i x) = resOn (j.trans i) x := by
  rw [resOn, resOn, resOn, ← resZ_comp j i, Ext.mk₀_comp_mk₀_assoc]

/-- **Restriction of the zero class.** Let `V ≤ U` be open subsets of a scheme `X` and `F` a sheaf
of modules on `X`. The zero cohomology class of `F` over `U` restricts to zero on `V`. -/
theorem resOn_zero {V U : X.Opens} (i : V ≤ U) {F : X.Modules} {n : ℕ} :
    resOn i (0 : HOn U F n) = 0 := Ext.comp_zero _ _ _ _ _

variable {U V : X.Opens} {F : X.Modules} {n : ℕ}

/-- **Restriction of a difference of cohomology classes.** Let `V ≤ U` be open subsets of a scheme
`X` and `F` a sheaf of modules on `X`. For cohomology classes `x` and `y` of `F` over `U` in the
same degree, the restriction of `x - y` to `V` is the difference of the restrictions. -/
theorem resOn_sub (i : V ≤ U) (x y : HOn U F n) :
    resOn i (x - y) = resOn i x - resOn i y := by
  have h (x y : HOn U F n) : resOn i (x + y) = resOn i x + resOn i y := Ext.comp_add _ _ _ _
  rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]

/-- **Restriction to the first open subset.** Let `U` and `V` be open subsets of a scheme `X` and
`F` a sheaf of modules on `X`. The restriction to `U` of a cohomology class of `F` over `U ⊔ V`. -/
abbrev resL (U V : X.Opens) (x : HOn (U ⊔ V) F n) : HOn U F n := resOn le_sup_left x

/-- **Restriction to the second open subset.** Let `U` and `V` be open subsets of a scheme `X` and
`F` a sheaf of modules on `X`. The restriction to `V` of a cohomology class of `F` over `U ⊔ V`. -/
abbrev resR (U V : X.Opens) (x : HOn (U ⊔ V) F n) : HOn V F n := resOn le_sup_right x

/-- **Difference of the restrictions to the intersection.** Let `U` and `V` be open subsets of a
scheme `X` and `F` a sheaf of modules on `X`. For a cohomology class `a` of `F` over `U` and a class
`b` over `V` in the same degree, the restriction of `a` to `U ⊓ V` minus that of `b`. -/
def mvDiff (a : HOn U F n) (b : HOn V F n) : HOn (U ⊓ V) F n :=
  resOn inf_le_left a - resOn inf_le_right b

variable (U V) in
-- The Mayer-Vietoris sequence of `U` and `V`.
private abbrev mv : ShortComplex X.Modules := mvSC (U₁ := U) (U₂ := V) rfl rfl

private theorem mv_f_comp (z : Ext (Zf U ⊞ Zf V) F n) :
    (Ext.mk₀ (mv U V).f).comp z (zero_add n) =
      mvDiff ((Ext.mk₀ biprod.inl).comp z (zero_add n))
        ((Ext.mk₀ biprod.inr).comp z (zero_add n)) := by
  have h : (biprod.lift (resZ inf_le_left) (-resZ inf_le_right) : Zf (U ⊓ V) ⟶ Zf U ⊞ Zf V) =
      resZ inf_le_left ≫ biprod.inl + -(resZ inf_le_right ≫ biprod.inr) := by
    apply biprod.hom_ext <;> simp
  refine (congrArg (fun a ↦ Ext.comp (Ext.mk₀ a) z (zero_add n)) h).trans ?_
  rw [Ext.mk₀_add, Ext.mk₀_neg, Ext.add_comp, Ext.neg_comp, ← Ext.mk₀_comp_mk₀_assoc,
    ← Ext.mk₀_comp_mk₀_assoc, ← sub_eq_add_neg]
  rfl

private theorem inl_mv_g_comp (x : HOn (U ⊔ V) F n) :
    (Ext.mk₀ (biprod.inl : Zf U ⟶ Zf U ⊞ Zf V)).comp
      ((Ext.mk₀ (mv U V).g).comp x (zero_add n)) (zero_add n) = resL U V x :=
  (Ext.mk₀_comp_mk₀_assoc _ _ _).trans
    (congrArg (fun a ↦ Ext.comp (Ext.mk₀ a) x (zero_add n)) (biprod.inl_desc _ _))

private theorem inr_mv_g_comp (x : HOn (U ⊔ V) F n) :
    (Ext.mk₀ (biprod.inr : Zf V ⟶ Zf U ⊞ Zf V)).comp
      ((Ext.mk₀ (mv U V).g).comp x (zero_add n)) (zero_add n) = resR U V x :=
  (Ext.mk₀_comp_mk₀_assoc _ _ _).trans
    (congrArg (fun a ↦ Ext.comp (Ext.mk₀ a) x (zero_add n)) (biprod.inr_desc _ _))

-- A pair of classes on `U` and `V` as a class on the sum.
private theorem exists_pair (a : HOn U F n) (b : HOn V F n) : ∃ z : Ext (Zf U ⊞ Zf V) F n,
    (Ext.mk₀ biprod.inl).comp z (zero_add n) = a ∧
      (Ext.mk₀ biprod.inr).comp z (zero_add n) = b := by
  obtain ⟨z, hz⟩ := Ext.biprodAddEquiv.surjective (a, b)
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- **Gluing of cohomology classes.** Let `U` and `V` be open subsets of a scheme `X` and `F` a
sheaf of modules on `X`. Let `a` be a cohomology class of `F` over `U` and `b` a class over `V` in
the same degree. If they have the same restriction to `U ⊓ V`, then `a` and `b` are the restrictions
of a class over `U ⊔ V`. -/
theorem exists_resOn_eq (a : HOn U F n) (b : HOn V F n) (h : mvDiff a b = 0) :
    ∃ x : HOn (U ⊔ V) F n, resL U V x = a ∧ resR U V x = b := by
  obtain ⟨z, rfl, rfl⟩ := exists_pair a b
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₂
    (mvSC_shortExact (U₁ := U) (U₂ := V) rfl rfl) F z ((mv_f_comp z).trans h)
  exact ⟨x, (inl_mv_g_comp x).symm, (inr_mv_g_comp x).symm⟩

/-- **Connecting map of the Mayer-Vietoris sequence.** Let `U` and `V` be open subsets of a scheme
`X` and `F` a sheaf of modules on `X`. The connecting map sends a cohomology class of `F` over
`U ⊓ V` in degree `n` to a class over `U ⊔ V` in degree `n + 1`. -/
def mvδ (U V : X.Opens) (x : HOn (U ⊓ V) F n) : HOn (U ⊔ V) F (n + 1) :=
  (mvSC_shortExact (U₁ := U) (U₂ := V) rfl rfl).extClass.comp x (add_comm 1 n)

/-- **Exactness of the Mayer-Vietoris sequence at the union.** Let `U` and `V` be open subsets of a
scheme `X` and `F` a sheaf of modules on `X`. A cohomology class of `F` over `U ⊔ V` in a positive
degree `n + 1` which restricts to zero on `U` and on `V` is the image under the connecting map of a
class over `U ⊓ V` in degree `n`. -/
theorem exists_mvδ_eq (x : HOn (U ⊔ V) F (n + 1)) (hU : resL U V x = 0)
    (hV : resR U V x = 0) : ∃ y : HOn (U ⊓ V) F n, mvδ U V y = x :=
  Ext.contravariant_sequence_exact₃ (mvSC_shortExact (U₁ := U) (U₂ := V) rfl rfl) F x
    (Ext.biprod_ext ((inl_mv_g_comp x).trans (hU.trans (Ext.comp_zero _ _ _ _ _).symm))
      ((inr_mv_g_comp x).trans (hV.trans (Ext.comp_zero _ _ _ _ _).symm))) (add_comm 1 n)

/-- **Exactness of the Mayer-Vietoris sequence at the intersection.** Let `U` and `V` be open
subsets of a scheme `X` and `F` a sheaf of modules on `X`. The connecting map sends a cohomology
class of `F` over `U ⊓ V` to zero if and only if this class is the difference of the restrictions of
a class over `U` and of a class over `V`. -/
theorem mvδ_eq_zero_iff (y : HOn (U ⊓ V) F n) :
    mvδ U V y = 0 ↔ ∃ (a : HOn U F n) (b : HOn V F n), mvDiff a b = y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁
      (mvSC_shortExact (U₁ := U) (U₂ := V) rfl rfl) F y (add_comm 1 n) h
    exact ⟨_, _, (mv_f_comp z).symm.trans hz⟩
  · rintro ⟨a, b, rfl⟩
    obtain ⟨z, rfl, rfl⟩ := exists_pair a b
    rw [← mv_f_comp]
    exact (mvSC_shortExact (U₁ := U) (U₂ := V) rfl rfl).extClass_comp_assoc z

private theorem mvδ_zero : mvδ U V (0 : HOn (U ⊓ V) F n) = 0 := Ext.comp_zero _ _ _ _ _

/-- **Classes of degree zero on a union.** Let `U` and `V` be open subsets of a scheme `X` and `F` a
sheaf of modules on `X`. A cohomology class of `F` over `U ⊔ V` in degree zero which restricts to
zero on `U` and on `V` is zero. -/
theorem eq_zero_of_resOn_zero (x : HOn (U ⊔ V) F 0) (hU : resL U V x = 0)
    (hV : resR U V x = 0) : x = 0 := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h (W : X.Opens) (i : W ≤ U ⊔ V) (h : resOn i (Ext.mk₀ φ) = 0) : resZ i ≫ φ = 0 := by
    rwa [resOn, Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at h
  have hφ : φ = 0 := by
    refine (secEquiv (U ⊔ V) F).injective (unique₂ rfl F _ _ ?_ ?_)
    · rw [← secEquiv_resZ, ← secEquiv_resZ, h _ _ hU, comp_zero]
    · rw [← secEquiv_resZ, ← secEquiv_resZ, h _ _ hV, comp_zero]
  rw [hφ, Ext.mk₀_zero]

end MV

/-! ### Induction on finite unions of affine open subsets -/

/-- **Induction on unions of affine open subsets.** Let `X` be a quasi-compact scheme on which the
intersection of any two affine open subsets is affine, and `P` a property of open subsets of `X`.
Suppose that `P` holds for every affine open subset, and that it holds for the union of two open
subsets as soon as it holds for both of them and for their intersection. Then `P` holds for `X`. -/
theorem affine_union_induction (hX : AffInf X) (P : X.Opens → Prop)
    (affine : ∀ U : X.Opens, IsAffineOpen U → P U)
    (union : ∀ U V : X.Opens, P U → P V → P (U ⊓ V) → P (U ⊔ V)) [CompactSpace X] : P ⊤ := by
  have key (n : ℕ) : ∀ V : Fin n → X.Opens, (∀ i, IsAffineOpen (V i)) → P (⨆ i, V i) := by
    induction n with
    | zero => exact fun V _ ↦ iSup_of_empty V ▸ affine ⊥ (isAffineOpen_bot X)
    | succ n ih =>
      intro V hV
      have h : ⨆ i, V i = V 0 ⊔ ⨆ i : Fin n, V i.succ := le_antisymm
        (iSup_le (Fin.cases le_sup_left fun i ↦ le_sup_of_le_right (le_iSup (V ·.succ) i)))
        (sup_le (le_iSup V 0) (iSup_le fun i ↦ le_iSup V i.succ))
      rw [h]
      refine union _ _ (affine _ (hV 0)) (ih _ fun i ↦ hV i.succ) ?_
      rw [inf_iSup_eq]
      exact ih _ fun i ↦ hX _ _ (hV 0) (hV i.succ)
  obtain ⟨n, V, hV, hV'⟩ := ProductBaseChange.exists_affine_cover X
  exact hV' ▸ key n V hV

/-- **Vanishing of cohomology in large degrees.** Let `X` be a quasi-compact scheme on which the
intersection of any two affine open subsets is affine, and `F` a sheaf of modules on `X` whose
sections over affine open subsets localize as those of a quasi-coherent sheaf (`IsQC`). There is an
`N` such that `Extⁿ(Zf ⊤, F)` is zero for every `n ≥ N`, where `Zf ⊤` is the sheaf of modules that
represents the global sections. -/
theorem IsQC.exists_bound (hX : AffInf X) [CompactSpace X] {F : X.Modules} (hF : IsQC F) :
    ∃ N, ∀ n ≥ N, Subsingleton (HOn (⊤ : X.Opens) F n) := by
  refine affine_union_induction hX (fun U ↦ ∃ N, ∀ n ≥ N, Subsingleton (HOn U F n))
    (fun U hU ↦ ⟨1, fun n hn ↦ ?_⟩) ?_
  · exact subsingleton_of_forall_eq 0 (acy_of_isAffineOpen F hF.isQuasicoherent hU n hn)
  · rintro U V ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ⟨N₃, h₃⟩
    refine ⟨N₁ + N₂ + N₃ + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 1 _).trans hn)
    have := h₁ (m + 1) (by omega)
    have := h₂ (m + 1) (by omega)
    have := h₃ m (by omega)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := exists_mvδ_eq x (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, mvδ_zero]

/-! ### Localization of cohomology -/

/-- **The zero morphism and the zero section.** Let `U` be an open subset of a scheme `X` and `F` a
sheaf of modules on `X`. Under the bijection `secEquiv` from the morphisms `Zf U ⟶ F` to the
sections of `F` over `U`, where `Zf U` is the sheaf of modules that represents the sections over
`U`, the zero morphism corresponds to the zero section. -/
theorem secEquiv_zero (U : X.Opens) (F : X.Modules) :
    secEquiv U F (0 : Zf U ⟶ F) = 0 := by
  rw [secEquiv_eq]
  rfl

section Localization

-- Functoriality of the cohomology over `U` in the sheaf.
def post {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (n : ℕ) : HOn U F n →+ HOn U G n where
  toFun x := x.comp (Ext.mk₀ φ) (add_zero n)
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Ext.add_comp _ _ _ _

theorem post_apply {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (n : ℕ) (x : HOn U F n) :
    post φ U n x = x.comp (Ext.mk₀ φ) (add_zero n) := rfl

theorem post_comp {F G E : X.Modules} (φ : F ⟶ G) (ψ : G ⟶ E) (U : X.Opens) (n : ℕ)
    (x : HOn U F n) : post (φ ≫ ψ) U n x = post ψ U n (post φ U n x) := by
  rw [post_apply, post_apply, post_apply, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

theorem post_id {F : X.Modules} (U : X.Opens) (n : ℕ) (x : HOn U F n) :
    post (𝟙 F) U n x = x := Ext.comp_mk₀_id x

/-- **Restriction of cohomology classes and morphisms of sheaves.** Let `φ : F ⟶ G` be a morphism of
sheaves of modules on a scheme `X`, and `V ≤ U` open subsets of `X`. The maps induced by `φ` on the
cohomology over `U` and over `V` (`post`) commute with the restriction from `U` to `V`. -/
theorem resOn_post {F G : X.Modules} (φ : F ⟶ G) {V U : X.Opens} (i : V ≤ U) {n : ℕ}
    (x : HOn U F n) : resOn i (post φ U n x) = post φ V n (resOn i x) :=
  resOn_comp i x _ (add_zero n)

/-- **The connecting map and morphisms of sheaves.** Let `φ : F ⟶ G` be a morphism of sheaves of
modules on a scheme `X`, and `U` and `V` open subsets of `X`. The maps induced by `φ` on the
cohomology over `U ⊓ V` in degree `n` and over `U ⊔ V` in degree `n + 1` (`post`) commute with the
connecting maps for `F` and for `G`. -/
theorem mvδ_post {F G : X.Modules} (φ : F ⟶ G) {U V : X.Opens} {n : ℕ}
    (y : HOn (U ⊓ V) F n) : mvδ U V (post φ _ n y) = post φ _ (n + 1) (mvδ U V y) :=
  (Ext.comp_assoc _ _ _ (add_comm 1 n) (add_zero n) (by lia)).symm

/-- **Differences of restrictions and morphisms of sheaves.** Let `φ : F ⟶ G` be a morphism of
sheaves of modules on a scheme `X`, and `U` and `V` open subsets of `X`. Let `a` be a cohomology
class of `F` over `U` and `b` a class over `V` in the same degree. The map induced by `φ` on the
cohomology over `U ⊓ V` (`post`) sends the difference of the restrictions of `a` and `b` to that of
their images. -/
theorem mvDiff_post {F G : X.Modules} (φ : F ⟶ G) {U V : X.Opens} {n : ℕ} (a : HOn U F n)
    (b : HOn V F n) : mvDiff (post φ _ n a) (post φ _ n b) = post φ _ n (mvDiff a b) := by
  rw [mvDiff, mvDiff, resOn_post, resOn_post, map_sub]

-- The iterates of an endomorphism.
def it {F : X.Modules} (g : F ⟶ F) : ℕ → (F ⟶ F)
  | 0 => 𝟙 F
  | n + 1 => it g n ≫ g

private theorem it_add {F : X.Modules} (g : F ⟶ F) (m n : ℕ) : it g (m + n) = it g m ≫ it g n := by
  induction n with
  | zero => simp [it]
  | succ n ih => rw [← add_assoc, it, ih, Category.assoc]; rfl

private theorem it_comm {F G : X.Modules} {g : F ⟶ F} {g' : G ⟶ G} {φ : F ⟶ G} (h : g ≫ φ = φ ≫ g')
    (n : ℕ) : it g n ≫ φ = φ ≫ it g' n := by
  induction n with
  | zero => simp [it]
  | succ n ih => rw [it, Category.assoc, h, ← Category.assoc, ih, Category.assoc]; rfl

variable {F G : X.Modules} (g : F ⟶ F) (g' : G ⟶ G) (φ : F ⟶ G)

-- `φ` induces a localization at the endomorphism `g` on the cohomology over `U`.
def LocAt (U : X.Opens) (n : ℕ) : Prop :=
  (∀ x : HOn U F n, post φ U n x = 0 → ∃ k, post (it g k) U n x = 0) ∧
  ∀ x : HOn U G n, ∃ (k : ℕ) (y : HOn U F n), post φ U n y = post (it g' k) U n x

variable {g g' φ}

private theorem post_it_mono {U : X.Opens} {n k l : ℕ} (x : HOn U F n)
    (h : post (it g k) U n x = 0) : post (it g (k + l)) U n x = 0 := by
  rw [it_add, post_comp, h, map_zero]

variable (h : g ≫ φ = φ ≫ g')
include h

private theorem post_φ_it {U : X.Opens} {n : ℕ} (k : ℕ) (x : HOn U F n) :
    post φ U n (post (it g k) U n x) = post (it g' k) U n (post φ U n x) := by
  rw [← post_comp, ← post_comp, it_comm h]

private theorem LocAt.surj_add {U : X.Opens} {n : ℕ} {k : ℕ} {y : HOn U F n} {x : HOn U G n}
    (hy : post φ U n y = post (it g' k) U n x) (l : ℕ) :
    ∃ y : HOn U F n, post φ U n y = post (it g' (k + l)) U n x :=
  ⟨post (it g l) U n y, by rw [post_φ_it h, hy, ← post_comp, ← it_add]⟩

private theorem LocAt.union {U V : X.Opens} (hU : ∀ n, LocAt g g' φ U n)
    (hV : ∀ n, LocAt g g' φ V n) (hUV : ∀ n, LocAt g g' φ (U ⊓ V) n) (n : ℕ) :
    LocAt g g' φ (U ⊔ V) n := by
  -- after a power of `g`, classes over `U` and `V` lift simultaneously
  have lift₂ (n : ℕ) (a : HOn U G n) (b : HOn V G n) : ∃ (k : ℕ) (a' : HOn U F n)
      (b' : HOn V F n), post φ U n a' = post (it g' k) U n a ∧
        post φ V n b' = post (it g' k) V n b := by
    obtain ⟨k, a', ha⟩ := (hU n).2 a
    obtain ⟨l, b', hb⟩ := (hV n).2 b
    obtain ⟨a'', ha''⟩ := LocAt.surj_add h ha l
    obtain ⟨b'', hb''⟩ := LocAt.surj_add h hb k
    exact ⟨k + l, a'', b'', ha'', by rw [hb'', add_comm]⟩
  constructor
  · intro x hx
    obtain ⟨k₁, hk₁⟩ := (hU n).1 (resL U V x) (by rw [← resOn_post, hx, resOn_zero])
    obtain ⟨k₂, hk₂⟩ := (hV n).1 (resR U V x) (by rw [← resOn_post, hx, resOn_zero])
    have e₁ : resL U V (post (it g (k₁ + k₂)) _ n x) = 0 := by
      rw [resL, resOn_post, post_it_mono _ hk₁]
    have e₂ : resR U V (post (it g (k₁ + k₂)) _ n x) = 0 := by
      rw [resR, resOn_post, add_comm, post_it_mono _ hk₂]
    obtain _ | n := n
    · exact ⟨k₁ + k₂, eq_zero_of_resOn_zero _ e₁ e₂⟩
    · obtain ⟨y, hy⟩ := exists_mvδ_eq _ e₁ e₂
      have h₁ : mvδ U V (post φ _ n y) = 0 := by
        rw [mvδ_post, hy, post_φ_it h, hx, map_zero]
      obtain ⟨a, b, hab⟩ := (mvδ_eq_zero_iff _).1 h₁
      obtain ⟨l, a', b', ha', hb'⟩ := lift₂ n a b
      obtain ⟨r, hr⟩ := (hUV n).1 (post (it g l) _ n y - mvDiff a' b') (by
        rw [map_sub, post_φ_it h, ← hab, ← mvDiff_post, ← mvDiff_post, ha', hb', sub_self])
      refine ⟨k₁ + k₂ + (l + r), ?_⟩
      rw [it_add, post_comp, ← hy, ← mvδ_post, it_add, post_comp]
      rw [map_sub, sub_eq_zero] at hr
      rw [hr, ← mvDiff_post]
      exact (mvδ_eq_zero_iff _).2 ⟨_, _, rfl⟩
  · intro x
    obtain ⟨l, a, b, ha, hb⟩ := lift₂ n (resL U V x) (resR U V x)
    obtain ⟨r, hr⟩ := (hUV n).1 (mvDiff a b) (by
      rw [← mvDiff_post, ha, hb, mvDiff_post, mvDiff, resL, resR, resOn_resOn, resOn_resOn]
      rw [sub_self, map_zero])
    rw [← mvDiff_post] at hr
    obtain ⟨y, hy₁, hy₂⟩ := exists_resOn_eq _ _ hr
    have e₁ : resL U V (post φ _ n y - post (it g' (l + r)) _ n x) = 0 := by
      rw [resL, resOn_sub, resOn_post, resOn_post, sub_eq_zero]
      refine (congrArg (post φ U n) hy₁).trans ?_
      rw [post_φ_it h, ha, it_add, post_comp]
    have e₂ : resR U V (post φ _ n y - post (it g' (l + r)) _ n x) = 0 := by
      rw [resR, resOn_sub, resOn_post, resOn_post, sub_eq_zero]
      refine (congrArg (post φ V n) hy₂).trans ?_
      rw [post_φ_it h, hb, it_add, post_comp]
    obtain _ | n := n
    · exact ⟨l + r, y, sub_eq_zero.1 (eq_zero_of_resOn_zero _ e₁ e₂)⟩
    · obtain ⟨z, hz⟩ := exists_mvδ_eq _ e₁ e₂
      obtain ⟨s, w, hw⟩ := (hUV n).2 z
      refine ⟨l + r + s, post (it g s) _ _ y - mvδ U V w, ?_⟩
      rw [map_sub, post_φ_it h, ← mvδ_post, hw, mvδ_post, hz, ← map_sub, sub_sub_cancel,
        it_add g' (l + r) s, post_comp]

-- If `φ` is a localization at `g` on sections over affine open subsets, it is one on
-- cohomology.
theorem locAt_top (hX : AffInf X) [CompactSpace X] (hF : IsQC F) (hG : IsQC G)
    (h₁ : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(F, U), φ.app U s = 0 →
      ∃ k, (it g k).app U s = 0)
    (h₂ : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(G, U), ∃ (k : ℕ) (t : Γ(F, U)),
      φ.app U t = (it g' k).app U s) (n : ℕ) : LocAt g g' φ ⊤ n := by
  refine affine_union_induction hX (fun U ↦ ∀ n, LocAt g g' φ U n) (fun U hU n ↦ ?_)
    (fun U V hU hV hUV ↦ LocAt.union h hU hV hUV) n
  obtain _ | n := n
  · have key {A B : X.Modules} (ψ : A ⟶ B) (α : Zf U ⟶ A) :
        post ψ U 0 (Ext.addEquiv₀.symm α) = Ext.addEquiv₀.symm (α ≫ ψ) := Ext.mk₀_comp_mk₀ _ _
    constructor
    · intro x hx
      obtain ⟨α, rfl⟩ := Ext.addEquiv₀.symm.surjective x
      rw [key, map_eq_zero_iff _ (AddEquiv.injective _)] at hx
      obtain ⟨k, hk⟩ := h₁ U hU (secEquiv U F α) (by
        rw [← secEquiv_comp, hx, secEquiv_zero])
      refine ⟨k, ?_⟩
      rw [key, map_eq_zero_iff _ (AddEquiv.injective _)]
      refine (secEquiv U F).injective ?_
      rw [secEquiv_comp, hk, secEquiv_zero]
    · intro x
      obtain ⟨α, rfl⟩ := Ext.addEquiv₀.symm.surjective x
      obtain ⟨k, t, ht⟩ := h₂ U hU (secEquiv U G α)
      refine ⟨k, Ext.addEquiv₀.symm ((secEquiv U F).symm t), ?_⟩
      rw [key, key]
      congr 1
      refine (secEquiv U G).injective ?_
      rw [secEquiv_comp, Equiv.apply_symm_apply, ht, secEquiv_comp]
  · have hF' := acy_of_isAffineOpen F hF.isQuasicoherent hU (n + 1) (by omega)
    have hG' := acy_of_isAffineOpen G hG.isQuasicoherent hU (n + 1) (by omega)
    exact ⟨fun x _ ↦ ⟨0, hF' _⟩, fun x ↦ ⟨0, 0, (hG' _).trans (hG' _).symm⟩⟩

end Localization

end MathlibExt.AlgebraicGeometry.ModulesCohomology
