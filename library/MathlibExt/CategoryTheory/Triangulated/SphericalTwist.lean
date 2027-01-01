/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Spherical twists on a class of objects of a triangulated category

Twist data for the shifts of a spherical object with respect to a class `D` of objects of a
triangulated category (`TwistData`), and the theorem that the twist functor of such data is an
equivalence from `D` to `D` when it sends `D` to `D` (`TwistData.isEquivalence_lift`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace MathlibExt.CategoryTheory.Triangulated.SphericalTwist

universe v u w

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]

/-- **Twist data for a family of objects.** Let `C` be a pretriangulated category that is linear
over a field `k`, `D` a class of objects of `C` and `d` an integer. Twist data consist of objects
`E m` in `D`, for all integers `m`, that behave like the shifts of one `d`-spherical object with
respect to `D`, of functors `P` and `T` from the full subcategory `D` to `C` with natural
distinguished triangles `P M ⟶ M ⟶ T M ⟶ (P M)⟦1⟧`, and of maps `u m : E m ⟶ P (E m)` through which
the identity of every `P M` factors in the way described by `decomp`. -/
structure TwistData (D : ObjectProperty C) (d : ℤ) where
  /-- The objects `E m`. -/
  E : ℤ → C
  /-- The objects `E m` belong to `D`. -/
  memE : ∀ m, D (E m)
  /-- The object `E (m + 1)` is isomorphic to the shift by `1` of `E m`. -/
  shiftE : ∀ m, Nonempty ((E m)⟦(1 : ℤ)⟧ ≅ E (m + 1))
  /-- The integer `d` is nonzero. -/
  d_ne : d ≠ 0
  /-- Every endomorphism of `E m` is a scalar. -/
  scalar : ∀ m (f : E m ⟶ E m), ∃ c : k, f = c • 𝟙 _
  /-- A map from `E m` to `E (m + d)`. -/
  ε : ∀ m, E m ⟶ E (m + d)
  /-- The maps `ε m` are nonzero. -/
  ε_ne : ∀ m, ε m ≠ 0
  /-- Every map from `E m` to `E (m + d)` is a multiple of `ε m`. -/
  top : ∀ m (f : E m ⟶ E (m + d)), ∃ c : k, f = c • ε m
  /-- The maps from `E m` to `E n` are zero for `n ≠ m` and `n ≠ m + d`. -/
  other : ∀ m n (f : E m ⟶ E n), n ≠ m → n ≠ m + d → f = 0
  /-- The spaces of maps from `E m` to the objects of `D` are finite-dimensional. -/
  finite : ∀ (M : D.FullSubcategory) m, Module.Finite k (E m ⟶ M.obj)
  /-- A map `g` from an object of `D` to `E (m + d)` is zero if `e ≫ g = 0` for every map `e` from
  `E m`. -/
  left_nondeg : ∀ (M : D.FullSubcategory) m (g : M.obj ⟶ E (m + d)),
    (∀ e : E m ⟶ M.obj, e ≫ g = 0) → g = 0
  /-- A map `e` from `E m` to an object of `D` is zero if `e ≫ g = 0` for every map `g` to
  `E (m + d)`. -/
  right_nondeg : ∀ (M : D.FullSubcategory) m (e : E m ⟶ M.obj),
    (∀ g : M.obj ⟶ E (m + d), e ≫ g = 0) → e = 0
  /-- The first functor of the evaluation triangles. -/
  P : D.FullSubcategory ⥤ C
  /-- The twist functor. -/
  T : D.FullSubcategory ⥤ C
  /-- The twist functor is additive on morphisms. -/
  T_add : ∀ {M N : D.FullSubcategory} (f g : M ⟶ N), T.map (f + g) = T.map f + T.map g
  /-- The first map of the evaluation triangles. -/
  c : P ⟶ D.ι
  /-- The second map of the evaluation triangles. -/
  η : D.ι ⟶ T
  /-- The third map of the evaluation triangles. -/
  δ : T ⟶ P ⋙ shiftFunctor C (1 : ℤ)
  /-- The evaluation triangles `P M ⟶ M ⟶ T M ⟶ (P M)⟦1⟧` are distinguished. -/
  dist : ∀ M, Triangle.mk (c.app M) (η.app M) (δ.app M) ∈ distTriang C
  /-- A map from `E m` to `P (E m)`. -/
  u : ∀ m, E m ⟶ P.obj ⟨E m, memE m⟩
  /-- The maps `u m` are sections of the first map of the evaluation triangles. -/
  u_c : ∀ m, u m ≫ c.app ⟨E m, memE m⟩ = 𝟙 _
  /-- The map `e ↦ u m ≫ P.map e` is additive on the morphisms `e` from `E m` to an object of
  `D`. -/
  φ_add : ∀ m (M : D.FullSubcategory) (e e' : E m ⟶ M.obj),
    u m ≫ P.map (ObjectProperty.homMk (e + e') : (⟨E m, memE m⟩ : D.FullSubcategory) ⟶ M) =
      u m ≫ P.map (ObjectProperty.homMk e : (⟨E m, memE m⟩ : D.FullSubcategory) ⟶ M) +
      u m ≫ P.map (ObjectProperty.homMk e' : (⟨E m, memE m⟩ : D.FullSubcategory) ⟶ M)
  /-- The map `e ↦ u m ≫ P.map e` commutes with scalars. -/
  φ_smul : ∀ m (M : D.FullSubcategory) (r : k) (e : E m ⟶ M.obj),
    u m ≫ P.map (ObjectProperty.homMk (r • e) : (⟨E m, memE m⟩ : D.FullSubcategory) ⟶ M) =
      r • (u m ≫ P.map (ObjectProperty.homMk e : (⟨E m, memE m⟩ : D.FullSubcategory) ⟶ M))
  /-- For every object `M` of `D` there are finitely many maps `e a : E (n a) ⟶ M` such that the
  maps `u (n a) ≫ P.map (e a)` and suitable maps `p a : P M ⟶ E (n a)` exhibit `P M` as the direct
  sum of the objects `E (n a)`; the composite of `u m ≫ P.map e'` with `p a` is zero for every
  `e' : E m ⟶ M` with `m ≠ n a`. -/
  decomp : ∀ M : D.FullSubcategory, ∃ (A : Type) (_ : Fintype A) (n : A → ℤ)
    (e : ∀ a, E (n a) ⟶ M.obj) (p : ∀ a, P.obj M ⟶ E (n a)),
    (∑ a, p a ≫ u (n a) ≫
      P.map (ObjectProperty.homMk (e a) : (⟨E (n a), memE (n a)⟩ : D.FullSubcategory) ⟶ M) = 𝟙 _) ∧
    (∀ a m (e' : E m ⟶ M.obj), m ≠ n a → u m ≫
      P.map (ObjectProperty.homMk e' : (⟨E m, memE m⟩ : D.FullSubcategory) ⟶ M) ≫ p a = 0) ∧
    (∀ a, u (n a) ≫
      P.map (ObjectProperty.homMk (e a) : (⟨E (n a), memE (n a)⟩ : D.FullSubcategory) ⟶ M) ≫
        p a = 𝟙 _) ∧
    (∀ a b, a ≠ b → u (n a) ≫
      P.map (ObjectProperty.homMk (e a) : (⟨E (n a), memE (n a)⟩ : D.FullSubcategory) ⟶ M) ≫
        p b = 0)
  /-- For every map `x : N ⟶ Q` between objects of `D` there is a map `i : M ⟶ N` from an object of
  `D` such that `T.map i` and `T.map x` are the first two maps of a distinguished triangle. -/
  exact : ∀ {N Q : D.FullSubcategory} (x : N ⟶ Q), ∃ (M : D.FullSubcategory) (i : M ⟶ N)
    (h : T.obj Q ⟶ (T.obj M)⟦(1 : ℤ)⟧), Triangle.mk (T.map i) (T.map x) h ∈ distTriang C

namespace TwistData

variable {k} {D : ObjectProperty C} {d : ℤ} (S : TwistData k D d)

abbrev EE (m : ℤ) : D.FullSubcategory := ⟨S.E m, S.memE m⟩

-- The scalar part of the maps into `P M`.
def φ {m : ℤ} {M : D.FullSubcategory} : (S.E m ⟶ M.obj) →ₗ[k] (S.E m ⟶ S.P.obj M) where
  toFun e := S.u m ≫ S.P.map (ObjectProperty.homMk e : S.EE m ⟶ M)
  map_add' := S.φ_add m M
  map_smul' := S.φ_smul m M

lemma φ_c {m : ℤ} {M : D.FullSubcategory} (e : S.E m ⟶ M.obj) : S.φ e ≫ S.c.app M = e := by
  have := S.c.naturality (ObjectProperty.homMk e : S.EE m ⟶ M)
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]
  rw [this, ← Category.assoc, S.u_c]
  exact Category.id_comp _

lemma φ_P {m : ℤ} {M N : D.FullSubcategory} (e : S.E m ⟶ M.obj) (f : M ⟶ N) :
    S.φ e ≫ S.P.map f = S.φ (e ≫ f.hom) := by
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, ← S.P.map_comp]
  rfl

lemma E_η {m : ℤ} {M : D.FullSubcategory} (e : S.E m ⟶ M.obj) : e ≫ S.η.app M = 0 := by
  rw [← S.φ_c e, Category.assoc]
  have := comp_distTriang_mor_zero₁₂ _ (S.dist M)
  dsimp at this
  rw [this, comp_zero]

lemma E1_η {m : ℤ} {M : D.FullSubcategory} (e : (S.E m)⟦(1 : ℤ)⟧ ⟶ M.obj) :
    e ≫ S.η.app M = 0 := by
  obtain ⟨i⟩ := S.shiftE m
  have := S.E_η (i.inv ≫ e)
  rw [Category.assoc] at this
  rw [← cancel_epi i.inv, this, comp_zero]

lemma δ_c (M : D.FullSubcategory) : S.δ.app M ≫ (S.c.app M)⟦(1 : ℤ)⟧' = 0 :=
  comp_distTriang_mor_zero₃₁ _ (S.dist M)

lemma T_δ {M N : D.FullSubcategory} (f : M ⟶ N) :
    S.T.map f ≫ S.δ.app N = S.δ.app M ≫ (S.P.map f)⟦(1 : ℤ)⟧' := S.δ.naturality f

lemma exists_κ (m : ℤ) : ∃ κ : (S.E m)⟦(1 : ℤ)⟧ ⟶ S.T.obj (S.EE (m + d)),
    κ ≫ S.δ.app _ = (S.φ (M := S.EE (m + d)) (S.ε m) -
      S.ε m ≫ S.φ (M := S.EE (m + d)) (𝟙 (S.E (m + d))))⟦(1 : ℤ)⟧' := by
  have h1 : (S.φ (M := S.EE (m + d)) (S.ε m) -
      S.ε m ≫ S.φ (M := S.EE (m + d)) (𝟙 (S.E (m + d)))) ≫ S.c.app _ = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, φ_c, φ_c, Category.comp_id, sub_self]
  obtain ⟨κ, h⟩ := Triangle.coyoneda_exact₁ _ (S.dist (S.EE (m + d)))
    ((S.φ (M := S.EE (m + d)) (S.ε m) -
      S.ε m ≫ S.φ (M := S.EE (m + d)) (𝟙 (S.E (m + d))))⟦(1 : ℤ)⟧')
    (by
      change _ ≫ (S.c.app _)⟦(1 : ℤ)⟧' = 0
      rw [← Functor.map_comp, h1, Functor.map_zero])
  exact ⟨κ, h.symm⟩

noncomputable def κ (m : ℤ) : (S.E m)⟦(1 : ℤ)⟧ ⟶ S.T.obj (S.EE (m + d)) := (S.exists_κ m).choose

lemma κ_δ (m : ℤ) : S.κ m ≫ S.δ.app _ = (S.φ (M := S.EE (m + d)) (S.ε m) -
      S.ε m ≫ S.φ (M := S.EE (m + d)) (𝟙 (S.E (m + d))))⟦(1 : ℤ)⟧' := (S.exists_κ m).choose_spec

-- Maps to `T M` are detected by `δ` when `η` kills the source.
lemma ext_δ {X : C} {M : D.FullSubcategory} (hX : ∀ f : X ⟶ M.obj, f ≫ S.η.app M = 0)
    {f g : X ⟶ S.T.obj M} (h : f ≫ S.δ.app M = g ≫ S.δ.app M) : f = g := by
  rw [← sub_eq_zero]
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₃ _ (S.dist M) (f - g) (by
    change _ ≫ S.δ.app M = 0
    rw [Preadditive.sub_comp, h, sub_self])
  rw [ha]
  exact hX a

lemma φ_κ {m : ℤ} {N : D.FullSubcategory} (e : S.E (m + d) ⟶ N.obj) :
    S.κ m ≫ S.T.map (ObjectProperty.homMk e : S.EE (m + d) ⟶ N) ≫ S.δ.app N =
      (S.φ (S.ε m ≫ e) - S.ε m ≫ S.φ e)⟦(1 : ℤ)⟧' := by
  rw [S.T_δ, ← Category.assoc, S.κ_δ, ← Functor.map_comp, Preadditive.sub_comp, Category.assoc,
    φ_P, φ_P]
  congr 3
  exact congrArg S.φ (Category.id_comp _)

lemma φ_ext {M : D.FullSubcategory} {X : C} {f g : S.P.obj M ⟶ X}
    (h : ∀ m (e : S.E m ⟶ M.obj), S.φ e ≫ f = S.φ e ≫ g) : f = g := by
  obtain ⟨A, _, n, e, p, h1, -, -, -⟩ := S.decomp M
  rw [← Category.id_comp f, ← Category.id_comp g, ← h1, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := h _ (e a)
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] at this ⊢
  rw [this]

-- The trace of a map between consecutive degrees.
noncomputable def tr (m : ℤ) (f : S.E m ⟶ S.E (m + d)) : k := (S.top m f).choose

lemma tr_spec (m : ℤ) (f : S.E m ⟶ S.E (m + d)) : f = S.tr m f • S.ε m := (S.top m f).choose_spec

lemma tr_unique (m : ℤ) {c c' : k} (h : c • S.ε m = c' • S.ε m) : c = c' := by
  rw [← sub_eq_zero, ← sub_smul] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (S.ε_ne m))

lemma tr_eq (m : ℤ) {f : S.E m ⟶ S.E (m + d)} {c : k} (h : f = c • S.ε m) : S.tr m f = c :=
  S.tr_unique m ((S.tr_spec m f).symm.trans h)

-- The pairing.
noncomputable def pair (M : D.FullSubcategory) (m : ℤ) :
    (S.E m ⟶ M.obj) →ₗ[k] (M.obj ⟶ S.E (m + d)) →ₗ[k] k :=
  LinearMap.mk₂ k (fun e g => S.tr m (e ≫ g))
    (fun e e' g => S.tr_eq m (by rw [Preadditive.add_comp, add_smul, ← tr_spec, ← tr_spec]))
    (fun r e g => S.tr_eq m (by rw [Linear.smul_comp, smul_assoc, ← tr_spec]))
    (fun e g g' => S.tr_eq m (by rw [Preadditive.comp_add, add_smul, ← tr_spec, ← tr_spec]))
    (fun r e g => S.tr_eq m (by rw [Linear.comp_smul, smul_assoc, ← tr_spec]))

lemma pair_spec {M : D.FullSubcategory} {m : ℤ} (e : S.E m ⟶ M.obj) (g : M.obj ⟶ S.E (m + d)) :
    e ≫ g = S.pair M m e g • S.ε m := S.tr_spec m _

lemma exists_dual (M : D.FullSubcategory) (m : ℤ) (l : (S.E m ⟶ M.obj) →ₗ[k] k) :
    ∃ g : M.obj ⟶ S.E (m + d), ∀ e : S.E m ⟶ M.obj, e ≫ g = l e • S.ε m := by
  have := S.finite M m
  have h1 : Function.Injective (S.pair M m) := by
    rw [injective_iff_map_eq_zero]
    intro e he
    refine S.right_nondeg M m e fun g => ?_
    rw [pair_spec, he, LinearMap.zero_apply, zero_smul]
  have h2 : Function.Injective (S.pair M m).flip := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    refine S.left_nondeg M m g fun e => ?_
    have : S.pair M m e g = 0 := congr($hg e)
    rw [pair_spec, this, zero_smul]
  have h3 : (S.pair M m).IsPerfPair := LinearMap.IsPerfPair.of_injective h1 h2
  obtain ⟨g, hg⟩ := h3.bijective_right.2 l
  refine ⟨g, fun e => ?_⟩
  rw [pair_spec]
  congr 1
  exact congr($hg e)

-- The transpose of a map to `E`.
lemma exists_sharp {M : D.FullSubcategory} {m : ℤ} (g : M.obj ⟶ S.E (m + d)) :
    ∃ g' : S.P.obj M ⟶ S.E m, (∀ e : S.E m ⟶ M.obj, S.φ e ≫ g' = S.pair M m e g • 𝟙 _) ∧
      ∀ m' (e : S.E m' ⟶ M.obj), m' ≠ m → S.φ e ≫ g' = 0 := by
  classical
  obtain ⟨A, _, n, e, p, h1, h2, -, -⟩ := S.decomp M
  have h2' : ∀ a m (e' : S.E m ⟶ M.obj), m ≠ n a → S.φ e' ≫ p a = 0 := by
    intro a m e' h
    have := h2 a m e' h
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using this
  let q : ∀ a, S.P.obj M ⟶ S.E m := fun a =>
    if h : n a = m then
      S.pair M m (eqToHom (by rw [h]) ≫ e a) g • (p a ≫ eqToHom (by rw [h])) else 0
  refine ⟨∑ a, q a, fun e' => ?_, fun m' e' hm' => ?_⟩
  · have key : S.φ e' ≫ ∑ a, q a =
        S.pair M m (S.φ e' ≫ (∑ a, p a ≫ S.φ (e a)) ≫ S.c.app M) g • 𝟙 _ := by
      rw [Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_sum, map_sum,
        LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : n a = m
      · subst h
        simp only [q, dite_eq_left, eqToHom_refl, Category.id_comp, Category.comp_id,
          Category.assoc, φ_c]
        obtain ⟨r, hr⟩ := S.scalar _ (S.φ e' ≫ p a)
        rw [Linear.comp_smul, hr, ← Category.assoc (S.φ e'), hr, Linear.smul_comp, Category.id_comp,
          map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, mul_comm]
      · simp only [q, dite_eq_right h, comp_zero]
        rw [Category.assoc, ← Category.assoc (S.φ e'), h2' a m e' (Ne.symm h)]
        simp
    rw [key]
    have h1' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h1
    rw [h1', Category.id_comp, φ_c]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : n a = m
    · subst h
      simp only [q, dite_eq_left, eqToHom_refl, Category.comp_id, Linear.comp_smul, h2' a m' e' hm',
        smul_zero]
    · simp only [q, dite_eq_right h, comp_zero]

-- The value of `T` on a map to `E`.
lemma T_map_sharp {M : D.FullSubcategory} {m : ℤ} (g : M.obj ⟶ S.E (m + d))
    (g' : S.P.obj M ⟶ S.E m) (h1 : ∀ e : S.E m ⟶ M.obj, S.φ e ≫ g' = S.pair M m e g • 𝟙 _)
    (h2 : ∀ m' (e : S.E m' ⟶ M.obj), m' ≠ m → S.φ e ≫ g' = 0) :
    S.T.map (ObjectProperty.homMk g : M ⟶ S.EE (m + d)) =
      S.δ.app M ≫ g'⟦(1 : ℤ)⟧' ≫ S.κ m := by
  refine S.ext_δ (M := S.EE (m + d)) (fun f => ?_) ?_
  · rw [← Category.comp_id f]
    have := S.E_η (M := S.EE (m + d)) (𝟙 _)
    rw [Category.assoc]
    exact (congrArg (f ≫ ·) this).trans comp_zero
  · rw [S.T_δ, Category.assoc, Category.assoc, S.κ_δ, ← Functor.map_comp]
    have key : S.P.map (ObjectProperty.homMk g : M ⟶ S.EE (m + d)) =
        g' ≫ (S.φ (M := S.EE (m + d)) (S.ε m) - S.ε m ≫ S.φ (M := S.EE (m + d)) (𝟙 _)) +
          S.c.app M ≫ g ≫ S.φ (M := S.EE (m + d)) (𝟙 _) := by
      refine S.φ_ext fun m' e => ?_
      rw [S.φ_P, Preadditive.comp_add, ← Category.assoc (S.φ e) (S.c.app M), S.φ_c,
        ← Category.assoc (S.φ e) g', Preadditive.comp_sub]
      change S.φ (M := S.EE (m + d)) (e ≫ g) = _
      by_cases hm : m' = m
      · subst hm
        rw [h1 e, Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp,
          ← Category.assoc e, S.pair_spec e g, map_smul, Linear.smul_comp, sub_add_cancel]
      · rw [h2 m' e hm, zero_comp, zero_comp, sub_zero, zero_add]
        by_cases hm' : m' = m + d
        · subst hm'
          obtain ⟨r, hr⟩ := S.scalar _ (e ≫ g)
          rw [← Category.assoc, hr, map_smul, Linear.smul_comp, Category.id_comp]
        · have : e ≫ g = 0 := S.other _ _ _ (Ne.symm hm') (fun h => hm (by omega))
          rw [← Category.assoc, this, map_zero, zero_comp]
    rw [key, Functor.map_add, Preadditive.comp_add,
      Functor.map_comp (shiftFunctor C (1 : ℤ)) (S.c.app M),
      ← Category.assoc (S.δ.app M) ((S.c.app M)⟦(1 : ℤ)⟧'), S.δ_c, zero_comp, add_zero]

lemma exists_split_single {N : D.FullSubcategory} {m l : ℤ} (a : S.E m ⟶ S.E l)
    (e : S.E l ⟶ N.obj) :
    ∃ (v : S.E m ⟶ N.obj) (e' : S.E (m + d) ⟶ N.obj), a ≫ S.φ e = S.φ v + S.ε m ≫ S.φ e' := by
  by_cases h : l = m
  · subst h
    obtain ⟨r, rfl⟩ := S.scalar _ a
    exact ⟨r • e, 0, by simp⟩
  by_cases h' : l = m + d
  · subst h'
    obtain ⟨r, rfl⟩ := S.top _ a
    exact ⟨0, r • e, by simp⟩
  · exact ⟨0, 0, by simp [S.other _ _ a h h']⟩

-- Maps into `P N` split into a scalar and a radical part.
lemma exists_split {N : D.FullSubcategory} {m : ℤ} (q : S.E m ⟶ S.P.obj N) :
    ∃ (v : S.E m ⟶ N.obj) (e : S.E (m + d) ⟶ N.obj), q = S.φ v + S.ε m ≫ S.φ e := by
  classical
  obtain ⟨A, _, n, e, p, h1, -, -, -⟩ := S.decomp N
  have h1' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h1
  choose v e' h using fun a => S.exists_split_single (q ≫ p a) (e a)
  refine ⟨∑ a, v a, ∑ a, e' a, ?_⟩
  rw [map_sum, map_sum, Preadditive.comp_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_congr rfl fun a _ => h a]
  simp_rw [Category.assoc]
  rw [← Preadditive.comp_sum, h1', Category.comp_id]

lemma exists_lift {N : D.FullSubcategory} {m : ℤ} (z : (S.E m)⟦(1 : ℤ)⟧ ⟶ S.T.obj N) :
    ∃ e : S.E (m + d) ⟶ N.obj, z = S.κ m ≫ S.T.map (ObjectProperty.homMk e : S.EE (m + d) ⟶ N) := by
  obtain ⟨q, hq⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (z ≫ S.δ.app N)
  obtain ⟨v, e, h⟩ := S.exists_split q
  have hc : q ≫ S.c.app N = 0 := by
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, hq, Category.assoc, S.δ_c, comp_zero, Functor.map_zero]
  have hv : v = - (S.ε m ≫ e) := by
    rw [h, Preadditive.add_comp, Category.assoc, S.φ_c, S.φ_c] at hc
    exact eq_neg_of_add_eq_zero_left hc
  refine ⟨-e, S.ext_δ (fun f => S.E1_η f) ?_⟩
  rw [Category.assoc, S.φ_κ, ← hq, h, hv]
  congr 1
  simp only [map_neg, Preadditive.comp_neg]
  abel

-- `T` as an additive map on morphisms.
def Thom (M N : D.FullSubcategory) : (M ⟶ N) →+ (S.T.obj M ⟶ S.T.obj N) :=
  AddMonoidHom.mk' (fun f => S.T.map f) S.T_add

lemma exists_T_single {M N : D.FullSubcategory} {n : ℤ} (g : M.obj ⟶ S.E n)
    (e0 : S.E n ⟶ N.obj) :
    ∃ t : (S.P.obj M)⟦(1 : ℤ)⟧ ⟶ S.T.obj N,
      S.T.map (ObjectProperty.homMk (g ≫ e0) : M ⟶ N) = S.δ.app M ≫ t ∧
      ∀ m (e : S.E m ⟶ M.obj), (S.φ e)⟦(1 : ℤ)⟧' ≫ t ≫ S.δ.app N =
        (S.φ (e ≫ g ≫ e0) - (e ≫ g) ≫ S.φ e0)⟦(1 : ℤ)⟧' := by
  obtain ⟨m0, rfl⟩ : ∃ m0, n = m0 + d := ⟨n - d, by ring⟩
  obtain ⟨g', h1, h2⟩ := S.exists_sharp g
  refine ⟨g'⟦(1 : ℤ)⟧' ≫ S.κ m0 ≫ S.T.map (ObjectProperty.homMk e0 : S.EE (m0 + d) ⟶ N), ?_, ?_⟩
  · have := S.T_map_sharp g g' h1 h2
    have h3 : (ObjectProperty.homMk (g ≫ e0) : M ⟶ N) =
        (ObjectProperty.homMk g : M ⟶ S.EE (m0 + d)) ≫ ObjectProperty.homMk e0 := rfl
    rw [h3, S.T.map_comp, this]
    simp only [Category.assoc]
  · intro m e
    simp only [Category.assoc]
    rw [S.φ_κ, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [show e ≫ g ≫ e0 = (e ≫ g) ≫ e0 from (Category.assoc _ _ _).symm,
      show e ≫ g ≫ S.φ e0 = (e ≫ g) ≫ S.φ e0 from (Category.assoc _ _ _).symm]
    by_cases hm : m = m0
    · subst hm
      rw [← Category.assoc, h1 e, Linear.smul_comp, Category.id_comp,
        S.pair_spec e g, Linear.smul_comp, map_smul, Linear.smul_comp, smul_sub]
    · rw [← Category.assoc, h2 m e hm, zero_comp]
      by_cases hm' : m = m0 + d
      · subst hm'
        obtain ⟨r, hr⟩ := S.scalar _ (e ≫ g)
        rw [hr, Linear.smul_comp, map_smul, Linear.smul_comp, Category.id_comp,
          Category.id_comp, sub_self]
      · have : e ≫ g = 0 := S.other _ _ _ (Ne.symm hm') (fun h => hm (by omega))
        rw [this, zero_comp, map_zero, zero_comp, sub_self]

lemma exists_T {M N : D.FullSubcategory} (x : M.obj ⟶ S.P.obj N) :
    ∃ t : (S.P.obj M)⟦(1 : ℤ)⟧ ⟶ S.T.obj N,
      S.T.map (ObjectProperty.homMk (x ≫ S.c.app N) : M ⟶ N) = S.δ.app M ≫ t ∧
      ∀ m (e : S.E m ⟶ M.obj), (S.φ e)⟦(1 : ℤ)⟧' ≫ t ≫ S.δ.app N =
        (S.φ (e ≫ x ≫ S.c.app N) - e ≫ x)⟦(1 : ℤ)⟧' := by
  classical
  obtain ⟨A, _, n, e, p, h1, -, -, -⟩ := S.decomp N
  have h1' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h1
  choose t h2 h3 using fun a => S.exists_T_single (N := N) (x ≫ p a) (e a)
  have h4 : x ≫ S.c.app N = ∑ a, (x ≫ p a) ≫ e a := by
    calc x ≫ S.c.app N = x ≫ (∑ a, p a ≫ S.φ (e a)) ≫ S.c.app N := by rw [h1', Category.id_comp]
      _ = _ := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc, S.φ_c]
  refine ⟨∑ a, t a, ?_, fun m e' => ?_⟩
  · have h5 : (ObjectProperty.homMk (x ≫ S.c.app N) : M ⟶ N) =
        ∑ a, (ObjectProperty.homMk ((x ≫ p a) ≫ e a) : M ⟶ N) := by
      apply ObjectProperty.hom_ext
      change x ≫ S.c.app N = _
      rw [h4]
      exact (map_sum (D.ι.mapAddHom (X := M) (Y := N)) _ _).symm
    rw [h5, Preadditive.comp_sum]
    refine (map_sum (S.Thom M N) _ _).trans (Finset.sum_congr rfl fun a _ => h2 a)
  · rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_congr rfl fun a _ => h3 a m e',
      ← Functor.map_sum, Finset.sum_sub_distrib, ← map_sum]
    congr 3
    · rw [h4, Preadditive.comp_sum]
    · calc _ = ∑ a, (e' ≫ x) ≫ p a ≫ S.φ (e a) := by simp only [Category.assoc]
        _ = _ := by rw [← Preadditive.comp_sum, h1', Category.comp_id]

lemma T_faithful {M N : D.FullSubcategory} (f : M ⟶ N) (hf : S.T.map f = 0) : f = 0 := by
  classical
  have h0 : f.hom ≫ S.η.app N = 0 := by
    have := S.η.naturality f
    rw [hf, comp_zero] at this
    exact this
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ (S.dist N) f.hom h0
  change M.obj ⟶ S.P.obj N at x
  change f.hom = x ≫ S.c.app N at hx
  obtain ⟨A, _, n, e, p, h1, h2, -, -⟩ := S.decomp N
  have h1' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h1
  have h2' : ∀ a m (e' : S.E m ⟶ N.obj), m ≠ n a → S.φ e' ≫ p a = 0 := by
    intro a m e' h
    have := h2 a m e' h
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using this
  obtain ⟨t, ht, ht'⟩ := S.exists_T x
  have hfx : (ObjectProperty.homMk (x ≫ S.c.app N) : M ⟶ N) = f :=
    ObjectProperty.hom_ext _ hx.symm
  rw [hfx, hf] at ht
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (S.dist M)) t ht.symm
  obtain ⟨w', hw'⟩ : ∃ w' : (M.obj)⟦(1 : ℤ)⟧ ⟶ S.T.obj N, t = (S.c.app M)⟦(1 : ℤ)⟧' ≫ w' :=
    ⟨-w, hw.trans ((Preadditive.neg_comp _ _).trans (Preadditive.comp_neg _ _).symm)⟩
  obtain ⟨y, hy⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (w' ≫ S.δ.app N)
  change M.obj ⟶ S.P.obj N at y
  have hyc : y ≫ S.c.app N = 0 := by
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, hy, Category.assoc, S.δ_c, comp_zero, Functor.map_zero]
  have hs : ∀ m (e' : S.E m ⟶ M.obj), e' ≫ (x + y) = S.φ (e' ≫ f.hom) := by
    intro m e'
    have h3 := ht' m e'
    rw [hw', Category.assoc, ← hy, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, S.φ_c]
      at h3
    have h4 := (shiftFunctor C (1 : ℤ)).map_injective h3
    rw [Preadditive.comp_add, h4, ← hx]
    abel
  have hs0 : x + y = 0 := by
    rw [← Category.comp_id (x + y), ← h1', Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : (x + y) ≫ p a = 0 := by
      have h6 : ∃ m0, n a = m0 + d := ⟨n a - d, by ring⟩
      obtain ⟨m0, h6⟩ := h6
      rw [← cancel_mono (eqToHom (congrArg S.E h6)), zero_comp]
      refine S.left_nondeg M m0 _ fun e' => ?_
      rw [Category.assoc, ← Category.assoc e', hs, ← Category.assoc, h2' a m0 _ (by
        rw [h6]; intro h; exact S.d_ne (by omega)), zero_comp]
    rw [← Category.assoc, this, zero_comp]
  apply ObjectProperty.hom_ext
  change f.hom = 0
  rw [hx, eq_neg_of_add_eq_zero_left hs0, Preadditive.neg_comp, hyc, neg_zero]

lemma T_full {M N : D.FullSubcategory} (g : S.T.obj M ⟶ S.T.obj N) :
    ∃ f : M ⟶ N, S.T.map f = g := by
  classical
  have h1 : (S.η.app M ≫ g) ≫ S.δ.app N = 0 := by
    obtain ⟨A, _, n, e, p, h1, -, -, -⟩ := S.decomp N
    have h1' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h1
    have h3 : ∀ a, ((S.η.app M ≫ g) ≫ S.δ.app N) ≫ (p a)⟦(1 : ℤ)⟧' = 0 := by
      intro a
      obtain ⟨i⟩ := S.shiftE (n a)
      obtain ⟨m0, h6⟩ : ∃ m0, n a + 1 = m0 + d := ⟨n a + 1 - d, by ring⟩
      rw [← cancel_mono (i.hom ≫ eqToHom (congrArg S.E h6)), zero_comp]
      refine S.left_nondeg M m0 _ fun e' => ?_
      have := S.E_η e'
      simp only [Category.assoc]
      rw [← Category.assoc, this, zero_comp]
    have h4 : (∑ a, (p a)⟦(1 : ℤ)⟧' ≫ (S.φ (e a))⟦(1 : ℤ)⟧') = 𝟙 ((S.P.obj N)⟦(1 : ℤ)⟧) := by
      rw [← (shiftFunctor C (1 : ℤ)).map_id, ← h1', Functor.map_sum]
      simp only [Functor.map_comp]
    rw [← Category.comp_id ((S.η.app M ≫ g) ≫ S.δ.app N)]
    change _ ≫ 𝟙 ((S.P.obj N)⟦(1 : ℤ)⟧) = 0
    rw [← h4, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Category.assoc, h3 a, zero_comp]
  obtain ⟨f0, hf0⟩ := Triangle.coyoneda_exact₃ _ (S.dist N) (S.η.app M ≫ g) h1
  change M.obj ⟶ N.obj at f0
  change S.η.app M ≫ g = f0 ≫ S.η.app N at hf0
  have h2 : S.η.app M ≫ (g - S.T.map (ObjectProperty.homMk f0 : M ⟶ N)) = 0 := by
    have := S.η.naturality (ObjectProperty.homMk f0 : M ⟶ N)
    rw [Preadditive.comp_sub, ← this, hf0]
    exact sub_self _
  obtain ⟨t, ht⟩ := Triangle.yoneda_exact₃ _ (S.dist M) _ h2
  change (S.P.obj M)⟦(1 : ℤ)⟧ ⟶ S.T.obj N at t
  change _ = S.δ.app M ≫ t at ht
  obtain ⟨A, _, n, e, p, h3, h4, -, -⟩ := S.decomp M
  have h3' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h3
  have h4' : ∀ a m (e' : S.E m ⟶ M.obj), m ≠ n a → S.φ e' ≫ p a = 0 := by
    intro a m e' h
    have := h4 a m e' h
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using this
  choose e' he' using fun a => S.exists_lift ((S.φ (e a))⟦(1 : ℤ)⟧' ≫ t)
  choose x hx using fun a => S.exists_dual M (n a)
    (((S.pair (S.EE (n a)) (n a)).flip (S.ε (n a))) ∘ₗ (Linear.rightComp k _ (p a)) ∘ₗ S.φ)
  have hx' : ∀ a (b : S.E (n a) ⟶ M.obj), S.φ b ≫ p a = S.pair M (n a) b (x a) • 𝟙 _ := by
    intro a b
    obtain ⟨r, hr⟩ := S.scalar _ (S.φ b ≫ p a)
    have h5 := hx a b
    rw [S.pair_spec] at h5
    have h6 := S.tr_unique _ h5
    rw [h6, hr]
    congr 1
    have h7 : S.pair (S.EE (n a)) (n a) (S.φ b ≫ p a) (S.ε (n a)) = r := by
      apply S.tr_eq
      rw [hr, Linear.smul_comp, Category.id_comp]
    exact h7.symm
  refine ⟨ObjectProperty.homMk f0 + ∑ a, (ObjectProperty.homMk (x a ≫ e' a) : M ⟶ N), ?_⟩
  rw [S.T_add]
  have h8 : S.T.map (∑ a, (ObjectProperty.homMk (x a ≫ e' a) : M ⟶ N)) = S.δ.app M ≫ t := by
    refine (map_sum (S.Thom M N) _ _).trans ?_
    have h9 : ∀ a, S.Thom M N (ObjectProperty.homMk (x a ≫ e' a) : M ⟶ N) =
        S.δ.app M ≫ (p a)⟦(1 : ℤ)⟧' ≫ (S.φ (e a))⟦(1 : ℤ)⟧' ≫ t := by
      intro a
      have h10 : (ObjectProperty.homMk (x a ≫ e' a) : M ⟶ N) =
        (ObjectProperty.homMk (x a) : M ⟶ S.EE (n a + d)) ≫ ObjectProperty.homMk (e' a) := rfl
      change S.T.map _ = _
      rw [h10, S.T.map_comp, S.T_map_sharp (x a) (p a) (hx' a) (fun m' b hm => h4' a m' b hm),
        he' a]
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun a _ => h9 a, ← Preadditive.comp_sum]
    congr 1
    calc _ = ∑ a, ((p a ≫ S.φ (e a))⟦(1 : ℤ)⟧') ≫ t := by
          simp only [Functor.map_comp, Category.assoc]
      _ = _ := by
          rw [← Preadditive.sum_comp, ← Functor.map_sum, h3', (shiftFunctor C (1 : ℤ)).map_id,
            Category.id_comp]
  rw [h8, ← ht]
  abel

-- `T (E (m + d))` is the shift of `E m`.
noncomputable def κIso (m : ℤ) : (S.E m)⟦(1 : ℤ)⟧ ≅ S.T.obj (S.EE (m + d)) where
  hom := S.κ m
  inv := S.δ.app (S.EE (m + d)) ≫
    (S.exists_sharp (M := S.EE (m + d)) (𝟙 (S.E (m + d)))).choose⟦(1 : ℤ)⟧'
  hom_inv_id := by
    have h := (S.exists_sharp (M := S.EE (m + d)) (𝟙 (S.E (m + d)))).choose_spec
    generalize (S.exists_sharp (M := S.EE (m + d)) (𝟙 (S.E (m + d)))).choose = g' at h ⊢
    rw [← Category.assoc, S.κ_δ, ← Functor.map_comp, Preadditive.sub_comp, Category.assoc,
      h.1 (S.ε m), h.2 (m + d) (𝟙 _) (fun h' => S.d_ne (by omega)), comp_zero, sub_zero]
    have : S.pair (S.EE (m + d)) m (S.ε m) (𝟙 (S.E (m + d))) = 1 := by
      apply S.tr_eq
      rw [one_smul]
      exact Category.comp_id _
    rw [this, one_smul, (shiftFunctor C (1 : ℤ)).map_id]
  inv_hom_id := by
    have h := (S.exists_sharp (M := S.EE (m + d)) (𝟙 (S.E (m + d)))).choose_spec
    generalize (S.exists_sharp (M := S.EE (m + d)) (𝟙 (S.E (m + d)))).choose = g' at h ⊢
    have := S.T_map_sharp (M := S.EE (m + d)) (𝟙 (S.E (m + d))) g' h.1 h.2
    rw [Category.assoc, ← this]
    exact S.T.map_id _

lemma T_essSurj [HasFiniteBiproducts D.FullSubcategory] (N : D.FullSubcategory) :
    ∃ M : D.FullSubcategory, Nonempty (S.T.obj M ≅ N.obj) := by
  classical
  obtain ⟨A, _, n, e, p, h1, h2, h5, h6⟩ := S.decomp N
  have h1' : ∑ a, p a ≫ S.φ (e a) = 𝟙 _ := h1
  have h2' : ∀ a m (e' : S.E m ⟶ N.obj), m ≠ n a → S.φ e' ≫ p a = 0 := by
    intro a m e' h
    have := h2 a m e' h
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using this
  have h5' : ∀ a, S.φ (e a) ≫ p a = 𝟙 _ := fun a => by
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using h5 a
  have h6' : ∀ a b, a ≠ b → S.φ (e a) ≫ p b = 0 := fun a b h => by
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using h6 a b h
  choose x hx using fun a => S.exists_dual N (n a)
    (((S.pair (S.EE (n a)) (n a)).flip (S.ε (n a))) ∘ₗ (Linear.rightComp k _ (p a)) ∘ₗ S.φ)
  have hx' : ∀ a (b : S.E (n a) ⟶ N.obj), S.φ b ≫ p a = S.pair N (n a) b (x a) • 𝟙 _ := by
    intro a b
    obtain ⟨r, hr⟩ := S.scalar _ (S.φ b ≫ p a)
    have h5 := hx a b
    rw [S.pair_spec] at h5
    have h6 := S.tr_unique _ h5
    rw [h6, hr]
    congr 1
    have h7 : S.pair (S.EE (n a)) (n a) (S.φ b ≫ p a) (S.ε (n a)) = r := by
      apply S.tr_eq
      rw [hr, Linear.smul_comp, Category.id_comp]
    exact h7.symm
  let F : A → D.FullSubcategory := fun a => S.EE (n a + d)
  let Q : D.FullSubcategory := ⨁ F
  let X : N ⟶ Q := biproduct.lift fun a => (ObjectProperty.homMk (x a) : N ⟶ F a)
  obtain ⟨M, i, h, hT⟩ := S.exact X
  refine ⟨M, ?_⟩
  have hp : ∀ a b, (S.φ (e a))⟦(1 : ℤ)⟧' ≫ (p b)⟦(1 : ℤ)⟧' = if h : a = b then
      eqToHom (by rw [h]) else 0 := by
    intro a b
    rw [← Functor.map_comp]
    split_ifs with h
    · subst h
      rw [h5' a, (shiftFunctor C (1 : ℤ)).map_id]
      rfl
    · rw [h6' a b h, Functor.map_zero]
  have hπ : ∀ a b, S.T.map (biproduct.ι F a) ≫ S.T.map (biproduct.π F b) = if h : a = b then
      eqToHom (by rw [h]) else 0 := by
    intro a b
    rw [← S.T.map_comp, biproduct.ι_π]
    split_ifs with h
    · subst h
      exact S.T.map_id _
    · exact (S.Thom _ _).map_zero
  let Θ : (S.P.obj N)⟦(1 : ℤ)⟧ ≅ S.T.obj Q :=
    { hom := ∑ a, (p a)⟦(1 : ℤ)⟧' ≫ (S.κIso (n a)).hom ≫ S.T.map (biproduct.ι F a)
      inv := ∑ a, S.T.map (biproduct.π F a) ≫ (S.κIso (n a)).inv ≫ (S.φ (e a))⟦(1 : ℤ)⟧'
      hom_inv_id := by
        rw [Preadditive.sum_comp]
        have : ∀ a, ((p a)⟦(1 : ℤ)⟧' ≫ (S.κIso (n a)).hom ≫ S.T.map (biproduct.ι F a)) ≫
            (∑ a, S.T.map (biproduct.π F a) ≫ (S.κIso (n a)).inv ≫ (S.φ (e a))⟦(1 : ℤ)⟧') =
            (p a)⟦(1 : ℤ)⟧' ≫ (S.φ (e a))⟦(1 : ℤ)⟧' := by
          intro a
          rw [Preadditive.comp_sum, Finset.sum_eq_single a]
          · simp only [Category.assoc]
            rw [← Category.assoc (S.T.map (biproduct.ι F a)), hπ, dite_eq_left rfl, eqToHom_refl,
              Category.id_comp, Iso.hom_inv_id_assoc]
          · intro b _ hb
            simp only [Category.assoc]
            rw [← Category.assoc (S.T.map (biproduct.ι F a)), hπ, dite_eq_right (Ne.symm hb),
              zero_comp, comp_zero, comp_zero]
          · simp
        rw [Finset.sum_congr rfl fun a _ => this a, ← (shiftFunctor C (1 : ℤ)).map_id, ← h1',
          Functor.map_sum]
        simp only [Functor.map_comp]
      inv_hom_id := by
        rw [Preadditive.sum_comp]
        have : ∀ a, (S.T.map (biproduct.π F a) ≫ (S.κIso (n a)).inv ≫ (S.φ (e a))⟦(1 : ℤ)⟧') ≫
            (∑ a, (p a)⟦(1 : ℤ)⟧' ≫ (S.κIso (n a)).hom ≫ S.T.map (biproduct.ι F a)) =
            S.Thom _ _ (biproduct.π F a ≫ biproduct.ι F a) := by
          intro a
          rw [Preadditive.comp_sum, Finset.sum_eq_single a]
          · simp only [Category.assoc]
            rw [← Category.assoc ((S.φ (e a))⟦(1 : ℤ)⟧'), hp, dite_eq_left rfl, eqToHom_refl,
              Category.id_comp, Iso.inv_hom_id_assoc]
            exact (S.T.map_comp _ _).symm
          · intro b _ hb
            simp only [Category.assoc]
            rw [← Category.assoc ((S.φ (e a))⟦(1 : ℤ)⟧'), hp, dite_eq_right (Ne.symm hb),
              zero_comp, comp_zero, comp_zero]
          · simp
        rw [Finset.sum_congr rfl fun a _ => this a, ← map_sum, biproduct.total]
        exact S.T.map_id _ }
  have hΘ : S.δ.app N ≫ Θ.hom = S.T.map X := by
    have hX : X = ∑ a, (ObjectProperty.homMk (x a) : N ⟶ F a) ≫ biproduct.ι F a := by
      apply biproduct.hom_ext
      intro b
      rw [Preadditive.sum_comp, Finset.sum_eq_single b]
      · simp [X]
      · intro a _ hab
        rw [Category.assoc, biproduct.ι_π_ne _ hab, comp_zero]
      · simp
    have hX' : S.T.map X = ∑ a, S.T.map (ObjectProperty.homMk (x a) : N ⟶ F a) ≫
        S.T.map (biproduct.ι F a) := by
      rw [hX]
      refine (map_sum (S.Thom _ _) _ _).trans (Finset.sum_congr rfl fun a _ => S.T.map_comp _ _)
    rw [hX', Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show S.T.map (ObjectProperty.homMk (x a) : N ⟶ F a) = _ from
      S.T_map_sharp (x a) (p a) (hx' a) (fun m' b hm => h2' a m' b hm)]
    simp only [Category.assoc]
    rfl
  let e1 := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ (rot_of_distTriang _ (S.dist N)))
    (rot_of_distTriang _ hT) (Iso.refl _) Θ (by
      change S.δ.app N ≫ Θ.hom = 𝟙 _ ≫ S.T.map X
      rw [Category.id_comp, hΘ])
  exact ⟨((shiftFunctor C (1 : ℤ)).preimageIso (Triangle.π₃.mapIso e1)).symm⟩

/-- **Twist data give an equivalence.** Let `S` be twist data (`TwistData`) for a class `D` of
objects of a pretriangulated category that is linear over a field, and assume that the full
subcategory `D` has finite biproducts. If the functor `S.T` sends every object of `D` to an object
of `D`, then the functor from `D` to `D` that it induces is an equivalence of categories. -/
theorem isEquivalence_lift [HasFiniteBiproducts D.FullSubcategory]
    (h : ∀ M : D.FullSubcategory, D (S.T.obj M)) :
    (D.lift S.T h).IsEquivalence where
  faithful := ⟨fun {M N} f g hfg => by
    have h1 : S.T.map f = S.T.map g := congrArg (fun a => a.hom) hfg
    rw [← sub_eq_zero]
    refine S.T_faithful _ ?_
    exact ((S.Thom M N).map_sub f g).trans (sub_eq_zero.mpr h1)⟩
  full := ⟨fun {M N} g => by
    obtain ⟨f, hf⟩ := S.T_full g.hom
    exact ⟨f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun N => by
    obtain ⟨M, ⟨e⟩⟩ := S.T_essSurj N
    exact ⟨M, ⟨D.fullyFaithfulι.preimageIso e⟩⟩⟩

end TwistData

end MathlibExt.CategoryTheory.Triangulated.SphericalTwist
