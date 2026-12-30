/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CofibrantBalancedTensor
public import MathlibExt.AlgebraicTopology.ModuleMooreComplex
public import MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
public import MathlibExt.AlgebraicTopology.SimplicialObject.IntervalHomotopy
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.RingTheory.Flat.Basic

/-!
# Normalized tensor products of simplicial modules

Let `A` be a simplicial commutative `k`-algebra. An `SMod A` is a simplicial `k`-module with a
compatible action of `A` in each degree: a presheaf of modules over `A`, given by its underlying
functor to `k`-modules because the normalized complex is a functor of that. Here `nzF` is the
normalized cochain complex, in nonpositive degrees. A shuffle algebra functor `N` makes `nzF` of a
simplicial module a DG module over the normalized algebra of `A` (`nmod`): the action is the product
of the normalized algebra of the square-zero extension of `A` by the module. In the same way an
`A`-bilinear pairing `P × M ⟶ T` gives a balanced map of normalized complexes (`npair`).

The main result is `kap_quasiIso`. If a cofibrant DG module `C` has normalized cochains of a
termwise flat simplicial module `P` as value, then `C ⊗ N(M) ⟶ N(P ⊗ M)` is a quasi-isomorphism for
every simplicial module `M`. It holds for the free module on a constant simplicial set, by a direct
computation, hence for the free module on the simplicial set `cov M`, which contracts to its
components. That module maps onto `M`. Both sides vanish in positive degrees, and the long exact
homology sequences of the kernel reduce the claim in each degree to the claim in the next one up.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Limits AlgebraicTopology
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.Algebra.Homology.CofibrantBalancedTensor
open scoped Simplicial TensorProduct

namespace MathlibExt.AlgebraicGeometry.NormalizedModuleTensor

section Action

section SquareZero

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- The trivial square-zero extension of a commutative ring by a module: Mathlib's `TrivSqZeroExt`
for the right action given by the left one. -/
private def Sq : Type u := R × M

variable {R M}

/-- The trivial right action of a commutative ring. -/
private abbrev opModule (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] : Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id R).fromOpposite fun _ _ => Commute.all _ _)

private theorem isCentralScalar (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    letI := opModule R M; IsCentralScalar R M :=
  letI := opModule R M; ⟨fun _ _ => rfl⟩

private instance instCommRingSq : CommRing (Sq R M) :=
  letI := opModule R M
  haveI := isCentralScalar R M
  inferInstanceAs (CommRing (TrivSqZeroExt R M))

private instance instAlgebraSq {k : Type u} [CommRing k] [Algebra k R] [Module k M]
    [IsScalarTower k R M] : Algebra k (Sq R M) :=
  letI := opModule R M
  haveI := isCentralScalar R M
  haveI : IsScalarTower k Rᵐᵒᵖ M := ⟨fun x y z => smul_assoc x y.unop z⟩
  (TrivSqZeroExt.algebra' k R M : Algebra k (TrivSqZeroExt R M))

private theorem Sq.mul_def (x y : Sq R M) : x * y = (x.1 * y.1, x.1 • y.2 + y.1 • x.2) := rfl

private theorem Sq.add_def (x y : Sq R M) : x + y = (x.1 + y.1, x.2 + y.2) := rfl

private theorem Sq.one_def : (1 : Sq R M) = (1, 0) := rfl

private theorem Sq.zero_def : (0 : Sq R M) = (0, 0) := rfl

variable {k : Type u} [CommRing k] [Algebra k R] [Module k M] [IsScalarTower k R M]

private theorem Sq.algebraMap_def (c : k) : algebraMap k (Sq R M) c = (algebraMap k R c, 0) := rfl

private theorem Sq.smul_def (c : k) (x : Sq R M) : c • x = (c • x.1, c • x.2) := rfl

variable {R' M' : Type u} [CommRing R'] [AddCommGroup M'] [Module R' M'] [Algebra k R']
  [Module k M'] [IsScalarTower k R' M']

/-- The map of square-zero extensions induced by a semilinear map. -/
private def sqMap (φ : R →ₐ[k] R') (f : M →ₗ[k] M') (h : ∀ r m, f (r • m) = φ r • f m) :
    Sq R M →ₐ[k] Sq R' M' where
  toFun x := (φ x.1, f x.2)
  map_one' := by
    rw [Sq.one_def, Sq.one_def]
    exact Prod.ext (map_one φ) (map_zero f)
  map_mul' x y := by
    rw [Sq.mul_def, Sq.mul_def]
    refine Prod.ext (map_mul φ _ _) ?_
    change f (x.1 • y.2 + y.1 • x.2) = φ x.1 • f y.2 + φ y.1 • f x.2
    rw [map_add, h, h]
  map_zero' := by
    rw [Sq.zero_def, Sq.zero_def]
    exact Prod.ext (map_zero φ) (map_zero f)
  map_add' x y := by
    rw [Sq.add_def, Sq.add_def]
    exact Prod.ext (map_add φ _ _) (map_add f _ _)
  commutes' c := by
    rw [Sq.algebraMap_def, Sq.algebraMap_def]
    exact Prod.ext (φ.commutes c) (map_zero f)

variable (k R M)

/-- The inclusion of the ring. -/
private def sqInl : R →ₐ[k] Sq R M where
  toFun r := (r, 0)
  map_one' := rfl
  map_mul' x y := by
    rw [Sq.mul_def]
    exact Prod.ext rfl (by simp)
  map_zero' := rfl
  map_add' x y := by
    rw [Sq.add_def]
    exact Prod.ext rfl (by simp)
  commutes' c := rfl

/-- The projection to the ring. -/
private def sqFst : Sq R M →ₐ[k] R where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The inclusion of the module. -/
private def sqInr : M →ₗ[k] Sq R M where
  toFun m := (0, m)
  map_add' x y := by
    rw [Sq.add_def]
    exact Prod.ext (by simp) rfl
  map_smul' c x := by
    rw [Sq.smul_def]
    exact Prod.ext (by simp) rfl

/-- The projection to the module. -/
private def sqSnd : Sq R M →ₗ[k] M where
  toFun x := x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SquareZero

variable {k : Type u} [CommRing k]

-- A simplicial module over a simplicial commutative algebra.
structure SMod (A : SAlg k) where
  X : SimplicialObject (ModuleCat.{u} k)
  [module : ∀ n, Module (A.obj n) (X.obj n)]
  [tower : ∀ n, IsScalarTower k (A.obj n) (X.obj n)]
  map_smul : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (a : A.obj m) (x : X.obj m),
    X.map f (a • x) = A.map f a • X.map f x

attribute [instance] SMod.module SMod.tower

-- Semilinear maps of simplicial modules.
structure SHom {A B : SAlg k} (φ : A ⟶ B) (E : SMod A) (F : SMod B) where
  map : E.X ⟶ F.X
  map_smul : ∀ n (a : A.obj n) (x : E.X.obj n), map.app n (a • x) = φ.app n a • map.app n x

variable {A B : SAlg k}

/-- The square-zero extension of a simplicial algebra by a simplicial module. -/
private def sq (E : SMod A) : SAlg k where
  obj n := CommAlgCat.of k (Sq (A.obj n) (E.X.obj n))
  map f := CommAlgCat.ofHom (sqMap (A.map f).hom (E.X.map f).hom (E.map_smul f))
  map_id n := by
    ext x
    refine Prod.ext ?_ ?_
    · exact congrArg (fun f => f.hom x.1) (A.map_id n)
    · exact congrArg (fun f => f.hom x.2) (E.X.map_id n)
  map_comp f g := by
    ext x
    refine Prod.ext ?_ ?_
    · exact congrArg (fun f => f.hom x.1) (A.map_comp f g)
    · exact congrArg (fun f => f.hom x.2) (E.X.map_comp f g)

/-- The inclusion of the algebra. -/
private def sqI (E : SMod A) : A ⟶ sq E where
  app n := CommAlgCat.ofHom (sqInl (A.obj n) (E.X.obj n) k)
  naturality m n f := by
    ext a
    exact Prod.ext rfl (map_zero (E.X.map f).hom).symm

/-- The projection to the algebra. -/
private def sqQ (E : SMod A) : sq E ⟶ A where
  app n := CommAlgCat.ofHom (sqFst (A.obj n) (E.X.obj n) k)
  naturality _ _ _ := rfl

/-- The inclusion of the module. -/
private def sqInc (E : SMod A) : E.X ⟶ sq E ⋙ toModules k where
  app n := ModuleCat.ofHom (sqInr (A.obj n) (E.X.obj n) k)
  naturality m n f := by
    ext a
    exact Prod.ext (map_zero (A.map f).hom).symm rfl

/-- The projection to the module. -/
private def sqPr (E : SMod A) : sq E ⋙ toModules k ⟶ E.X where
  app n := ModuleCat.ofHom (sqSnd (A.obj n) (E.X.obj n) k)
  naturality _ _ _ := rfl

/-- The map of square-zero extensions induced by a semilinear map. -/
private def sqF {φ : A ⟶ B} {E : SMod A} {F : SMod B} (e : SHom φ E F) : sq E ⟶ sq F where
  app n := CommAlgCat.ofHom (sqMap (φ.app n).hom (e.map.app n).hom (e.map_smul n))
  naturality m n f := by
    ext x
    refine Prod.ext ?_ ?_
    · exact congrArg (fun f => f.hom x.1) (φ.naturality f)
    · exact congrArg (fun f => f.hom x.2) (e.map.naturality f)

variable (k) in
-- The normalized cochain functor.
def nzF : SimplicialObject (ModuleCat.{u} k) ⥤ Cochains k :=
  normalizedMooreComplex (ModuleCat.{u} k) ⋙
    (ComplexShape.embeddingUpIntLE 0).extendFunctor (ModuleCat.{u} k)

section Coordinates

variable (X Y : SimplicialObject (ModuleCat.{u} k))

-- The terms of the normalized cochain complex.
def nzIso {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) :
    ((nzF k).obj X).X n ≅ ((normalizedMooreComplex (ModuleCat.{u} k)).obj X).X p :=
  HomologicalComplex.extendXIso _ (ComplexShape.embeddingUpIntLE 0) (by simpa using h)

-- The inclusion of the normalized cochains.
def cf {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) : ((nzF k).obj X).X n →ₗ[k] X.obj (op ⦋p⦌) :=
  ((nzIso X p h).hom ≫ (inclusionOfMooreComplexMap X).f p).hom

/-- The retraction onto the normalized cochains. -/
private def rt {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) : X.obj (op ⦋p⦌) →ₗ[k] ((nzF k).obj X).X n :=
  ((DoldKan.PInftyToNormalizedMooreComplex X).f p ≫ (nzIso X p h).inv).hom

private theorem rt_cf {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) (z : ((nzF k).obj X).X n) :
    rt X p h (cf X p h z) = z := by
  have h₁ := HomologicalComplex.congr_hom (DoldKan.splitMonoInclusionOfMooreComplexMap X).id p
  have h₂ : ((nzIso X p h).hom ≫ (inclusionOfMooreComplexMap X).f p) ≫
      (DoldKan.PInftyToNormalizedMooreComplex X).f p ≫ (nzIso X p h).inv = 𝟙 _ := by
    have h₃ : (inclusionOfMooreComplexMap X).f p ≫
        (DoldKan.PInftyToNormalizedMooreComplex X).f p = 𝟙 _ := h₁
    rw [Category.assoc, reassoc_of% h₃, Iso.hom_inv_id]
  exact ConcreteCategory.congr_hom h₂ z

theorem cf_injective {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) : Function.Injective (cf X p h) :=
  Function.LeftInverse.injective (rt_cf X p h)

variable {X Y}

theorem cf_map (f : X ⟶ Y) {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) (z : ((nzF k).obj X).X n) :
    cf Y p h (((nzF k).map f).f n z) = f.app _ (cf X p h z) := by
  have h₁ : ((nzF k).map f).f n = (nzIso X p h).hom ≫
      ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f p ≫ (nzIso Y p h).inv :=
    HomologicalComplex.extendMap_f _ (ComplexShape.embeddingUpIntLE 0) (by simpa using h)
  have h₂ : ((nzF k).map f).f n ≫ (nzIso Y p h).hom ≫ (inclusionOfMooreComplexMap Y).f p =
      ((nzIso X p h).hom ≫ (inclusionOfMooreComplexMap X).f p) ≫ f.app _ := by
    have h₃ := HomologicalComplex.congr_hom
      ((inclusionOfMooreComplex (ModuleCat.{u} k)).naturality f) p
    rw [h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg ((nzIso X p h).hom ≫ ·) h₃
  exact ConcreteCategory.congr_hom h₂ z

private theorem rt_map (f : X ⟶ Y) {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) (x : X.obj (op ⦋p⦌)) :
    ((nzF k).map f).f n (rt X p h x) = rt Y p h (f.app _ x) := by
  have h₁ : ((nzF k).map f).f n = (nzIso X p h).hom ≫
      ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f p ≫ (nzIso Y p h).inv :=
    HomologicalComplex.extendMap_f _ (ComplexShape.embeddingUpIntLE 0) (by simpa using h)
  have h₂ : ((DoldKan.PInftyToNormalizedMooreComplex X).f p ≫ (nzIso X p h).inv) ≫
      ((nzF k).map f).f n = f.app _ ≫
        (DoldKan.PInftyToNormalizedMooreComplex Y).f p ≫ (nzIso Y p h).inv := by
    have h₃ := HomologicalComplex.congr_hom
      (DoldKan.PInftyToNormalizedMooreComplex_naturality f) p
    rw [h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (· ≫ (nzIso Y p h).inv) h₃.symm
  exact ConcreteCategory.congr_hom h₂ x

theorem isZero_nzF (X : SimplicialObject (ModuleCat.{u} k)) {n : ℤ} (hn : 0 < n) :
    IsZero (((nzF k).obj X).X n) :=
  HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntLE 0) n
    ((ComplexShape.notMem_range_embeddingUpIntLE_iff 0 n).mpr hn)

theorem nz_ext {n : ℤ} {x y : ((nzF k).obj X).X n}
    (h : ∀ (p : ℕ) (hp : -(p : ℤ) = n), cf X p hp x = cf X p hp y) : x = y := by
  by_cases hn : 0 < n
  · have := ModuleCat.subsingleton_of_isZero (isZero_nzF X hn)
    exact Subsingleton.elim _ _
  · exact cf_injective X n.natAbs (by omega) (h _ _)

private theorem nzF_shortExact {X₁ X₂ X₃ : SimplicialObject (ModuleCat.{u} k)} (f : X₁ ⟶ X₂)
    (g : X₂ ⟶ X₃) (hf : ∀ n, Function.Injective (f.app n)) (hg : ∀ n, Function.Surjective (g.app n))
    (hfg : ∀ n x, g.app n x = 0 ↔ ∃ y, f.app n y = x) (w : (nzF k).map f ≫ (nzF k).map g = 0) :
    (ShortComplex.mk ((nzF k).map f) ((nzF k).map g) w).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  by_cases hn : 0 < n
  · have h₁ := isZero_nzF X₁ hn
    have h₂ := isZero_nzF X₂ hn
    have h₃ := isZero_nzF X₃ hn
    exact { exact := ShortComplex.exact_of_isZero_X₂ _ h₂
            mono_f := ⟨fun _ _ _ => h₁.eq_of_tgt _ _⟩
            epi_g := ⟨fun _ _ _ => h₃.eq_of_src _ _⟩ }
  obtain ⟨p, hp⟩ : ∃ p : ℕ, -(p : ℤ) = n := ⟨n.natAbs, by omega⟩
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun z hz => ?_
    change ((nzF k).obj X₂).X n at z
    change ((nzF k).map g).f n z = 0 at hz
    have h₁ : g.app _ (cf X₂ p hp z) = 0 := by rw [← cf_map, hz, map_zero]
    obtain ⟨y, hy⟩ := (hfg _ _).1 h₁
    refine ⟨rt X₁ p hp y, ?_⟩
    change ((nzF k).map f).f n (rt X₁ p hp y) = z
    rw [rt_map, hy, rt_cf]
  · refine (ModuleCat.mono_iff_injective _).2 fun x y hxy => ?_
    change ((nzF k).obj X₁).X n at x y
    change ((nzF k).map f).f n x = ((nzF k).map f).f n y at hxy
    apply cf_injective X₁ p hp
    apply hf
    rw [← cf_map, ← cf_map, hxy]
  · refine (ModuleCat.epi_iff_surjective _).2 fun z => ?_
    change ((nzF k).obj X₃).X n at z
    obtain ⟨x, hx⟩ := hg _ (cf X₃ p hp z)
    refine ⟨rt X₂ p hp x, ?_⟩
    change ((nzF k).map g).f n (rt X₂ p hp x) = z
    rw [rt_map, hx, rt_cf]

end Coordinates

variable (N : ShuffleAlgebraFunctor k)

-- The normalized DG algebra of a simplicial algebra.
abbrev dga (A : SAlg k) : DGAlgebra k := N.functor.obj A

-- The comparison with the normalized complex.
def dgaIso (A : SAlg k) : (dga N A).X ≅ (nzF k).obj (A ⋙ toModules k) := (N.model A).complexIso

/-- The map of normalized DG algebras. -/
private abbrev dgaMap (φ : A ⟶ B) : (dga N A).X ⟶ (dga N B).X := (N.functor.map φ).hom

@[reassoc]
private theorem dgaMap_iso (φ : A ⟶ B) : dgaMap N φ ≫ (dgaIso N B).hom =
    (dgaIso N A).hom ≫ (nzF k).map (Functor.whiskerRight φ (toModules k)) := N.map_eq φ

/-- The inclusion of the normalized module. -/
private def inc (E : SMod A) : (nzF k).obj E.X ⟶ (dga N (sq E)).X :=
  (nzF k).map (sqInc E) ≫ (dgaIso N (sq E)).inv

/-- The projection to the normalized module. -/
private def pr (E : SMod A) : (dga N (sq E)).X ⟶ (nzF k).obj E.X :=
  (dgaIso N (sq E)).hom ≫ (nzF k).map (sqPr E)

private theorem inc_pr (E : SMod A) : inc N E ≫ pr N E = 𝟙 _ := by
  rw [inc, pr, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  exact CategoryTheory.Functor.map_id _ _

private theorem nzF_map_zero {X Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y)
    (hf : ∀ n x, f.app n x = 0) : (nzF k).map f = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  ext z
  refine nz_ext fun p hp => ?_
  rw [cf_map, hf]
  exact (map_zero (cf Y p hp)).symm

private theorem inc_q (E : SMod A) : inc N E ≫ dgaMap N (sqQ E) = 0 := by
  rw [← cancel_mono (dgaIso N A).hom, Category.assoc, dgaMap_iso, inc, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp, zero_comp]
  exact nzF_map_zero _ fun n x => rfl

private theorem pr_inc_apply (E : SMod A) {n : ℤ} (z : (dga N (sq E)).X.X n)
    (hz : (dgaMap N (sqQ E)).f n z = 0) : (inc N E).f n ((pr N E).f n z) = z := by
  have hi : Function.Injective ((dgaIso N (sq E)).hom.f n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hi
  have h₁ : (inc N E ≫ (dgaIso N (sq E)).hom).f n ((pr N E).f n z) =
      ((nzF k).map (sqInc E)).f n ((pr N E).f n z) := by
    rw [inc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine h₁.trans ?_
  let w := (dgaIso N (sq E)).hom.f n z
  change ((nzF k).map (sqInc E)).f n (((nzF k).map (sqPr E)).f n w) = w
  have hw : ((nzF k).map (Functor.whiskerRight (sqQ E) (toModules k))).f n w = 0 := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (dgaMap_iso N (sqQ E)) n) z
    refine h.symm.trans ?_
    change (dgaIso N A).hom.f n ((dgaMap N (sqQ E)).f n z) = 0
    rw [hz, map_zero]
  refine nz_ext fun p hp => ?_
  rw [cf_map, cf_map]
  have h₂ := congrArg (cf (A ⋙ toModules k) p hp) hw
  rw [cf_map, map_zero] at h₂
  exact Prod.ext h₂.symm rfl

private theorem pr_inc_of_comp {W : Cochains k} (E : SMod A) (z : W ⟶ (dga N (sq E)).X)
    (hz : z ≫ dgaMap N (sqQ E) = 0) : z ≫ pr N E ≫ inc N E = z := by
  apply HomologicalComplex.hom_ext
  intro n
  ext w
  exact pr_inc_apply N E (z.f n w)
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hz n) w)

-- The action map of the normalized algebra on the normalized module.
@[no_expose]
def nact (E : SMod A) : (dga N A).X ⊗ (nzF k).obj E.X ⟶ (nzF k).obj E.X :=
  (dgaMap N (sqI E) ⊗ₘ inc N E) ≫ MonObj.mul (X := (dga N (sq E)).X) ≫ pr N E

private theorem dgaMap_mul (φ : A ⟶ B) : MonObj.mul (X := (dga N A).X) ≫ dgaMap N φ =
    (dgaMap N φ ⊗ₘ dgaMap N φ) ≫ MonObj.mul (X := (dga N B).X) :=
  IsMonHom.mul_hom (N.functor.map φ).hom

private theorem dgaMap_one (φ : A ⟶ B) : MonObj.one (X := (dga N A).X) ≫ dgaMap N φ =
    MonObj.one (X := (dga N B).X) :=
  IsMonHom.one_hom (N.functor.map φ).hom

omit N in
private theorem tensor_zero_right {X Y X' Y' : Cochains k} (f : X ⟶ X') :
    (f ⊗ₘ (0 : Y ⟶ Y')) = 0 := by
  apply hom_ext_tmul
  intro a b n h x y
  rw [tensorHom_tmul]
  change tmul h _ (0 : Y'.X b) = 0
  rw [tmul, TensorProduct.tmul_zero, map_zero]

private theorem nact_inc (E : SMod A) : nact N E ≫ inc N E =
    (dgaMap N (sqI E) ⊗ₘ inc N E) ≫ MonObj.mul (X := (dga N (sq E)).X) := by
  have h : ((dgaMap N (sqI E) ⊗ₘ inc N E) ≫ MonObj.mul (X := (dga N (sq E)).X)) ≫
      dgaMap N (sqQ E) = 0 := by
    rw [Category.assoc, dgaMap_mul, tensorHom_comp_tensorHom_assoc, inc_q, tensor_zero_right,
      zero_comp]
  have h₁ := pr_inc_of_comp N E _ h
  rw [nact]
  simpa only [Category.assoc] using h₁

-- The normalized module over the normalized algebra.
def nmod (E : SMod A) : DGMod (dga N A) where
  X := (nzF k).obj E.X
  act := nact N E
  one_act := by
    rw [nact, whiskerRight_comp_tensorHom_assoc, dgaMap_one, tensorHom_def', Category.assoc,
      MonObj.one_mul_assoc, leftUnitor_naturality_assoc, inc_pr, Category.comp_id]
  mul_act := by
    have h₁ : ((dga N A).X ◁ nact N E) ≫ nact N E =
        (dgaMap N (sqI E) ⊗ₘ (dgaMap N (sqI E) ⊗ₘ inc N E)) ≫
          (_ ◁ MonObj.mul (X := (dga N (sq E)).X)) ≫ MonObj.mul (X := (dga N (sq E)).X) ≫
            pr N E := by
      conv_lhs => rw [nact]
      rw [whiskerLeft_comp_tensorHom_assoc]
      have h₂ := nact_inc N E
      rw [nact] at h₂
      rw [h₂, tensorHom_comp_whiskerLeft_assoc]
    rw [h₁, nact, whiskerRight_comp_tensorHom_assoc, dgaMap_mul,
      ← associator_naturality_assoc, ← MonObj.mul_assoc_assoc, tensorHom_comp_whiskerRight_assoc]

/-- The action on normalized modules is natural for semilinear maps. -/
private theorem nact_naturality {φ : A ⟶ B} {E : SMod A} {F : SMod B} (e : SHom φ E F) :
    (dgaMap N φ ⊗ₘ (nzF k).map e.map) ≫ nact N F = nact N E ≫ (nzF k).map e.map := by
  have h₁ : (nzF k).map e.map ≫ inc N F = inc N E ≫ dgaMap N (sqF e) := by
    rw [← cancel_mono (dgaIso N (sq F)).hom, inc, inc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, dgaMap_iso, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext n x
    exact Prod.ext (map_zero (φ.app n).hom).symm rfl
  have h₂ : pr N E ≫ (nzF k).map e.map = dgaMap N (sqF e) ≫ pr N F := by
    rw [pr, pr, reassoc_of% (dgaMap_iso N (sqF e)), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  have h₃ : dgaMap N φ ≫ dgaMap N (sqI F) = dgaMap N (sqI E) ≫ dgaMap N (sqF e) := by
    have h : φ ≫ sqI F = sqI E ≫ sqF e := by
      ext n x
      exact Prod.ext rfl (map_zero (e.map.app n).hom).symm
    have h' := congrArg (fun f => (N.functor.map f).hom) h
    simpa using h'
  rw [nact, nact, tensorHom_comp_tensorHom_assoc, h₁, h₃, Category.assoc, Category.assoc, h₂,
    ← tensorHom_comp_tensorHom_assoc, reassoc_of% (dgaMap_mul N (sqF e))]

-- The coordinates of a homogeneous element of the normalized algebra.
def acf {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) (r : (dga N A).X.X n) : A.obj (op ⦋p⦌) :=
  cf (A ⋙ toModules k) p h ((dgaIso N A).hom.f n r)

private theorem acf_map (φ : A ⟶ B) {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) (r : (dga N A).X.X n) :
    acf N p h ((dgaMap N φ).f n r) = φ.app _ (acf N p h r) := by
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (dgaMap_iso N φ) n) r
  have h₂ := congrArg (cf (B ⋙ toModules k) p h) h₁
  exact h₂.trans (cf_map (Functor.whiskerRight φ (toModules k)) p h _)

private theorem acf_inc (E : SMod A) {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n)
    (z : ((nzF k).obj E.X).X n) :
    acf N p h ((inc N E).f n z) = ((0, cf E.X p h z) : Sq _ _) := by
  have h₁ : (inc N E ≫ (dgaIso N (sq E)).hom) = (nzF k).map (sqInc E) := by
    rw [inc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h₁ n) z
  exact (congrArg (cf (sq E ⋙ toModules k) p h) h₂).trans (cf_map (sqInc E) p h z)

private theorem cf_pr (E : SMod A) {n : ℤ} (p : ℕ) (h : -(p : ℤ) = n) (z : (dga N (sq E)).X.X n) :
    cf E.X p h ((pr N E).f n z) = (acf N p h z : Sq _ _).2 :=
  cf_map (sqPr E) p h ((dgaIso N (sq E)).hom.f n z)

private theorem acf_mul {p q : ℕ} (x : (dga N A).X.X (-(p : ℤ))) (y : (dga N A).X.X (-(q : ℤ))) :
    acf N (p + q) rfl (mul (n := -((p + q : ℕ) : ℤ)) (by omega) x y) =
      rawShuffle A p q (acf N p rfl x) (acf N q rfl y) :=
  (N.model A).product p q x y

-- The action in coordinates.
theorem cf_nact (E : SMod A) {p q : ℕ} (r : (dga N A).X.X (-(p : ℤ)))
    (z : ((nzF k).obj E.X).X (-(q : ℤ))) :
    cf E.X (p + q) rfl ((nact N E).f (-((p + q : ℕ) : ℤ)) (tmul (by omega) r z)) =
      ∑ s : Shuffle p q, (-1 : k) ^ inversions s •
        (A.map (leftProjection s).op (acf N p rfl r) •
          E.X.map (rightProjection s).op (cf E.X q rfl z)) := by
  have h₁ : (nact N E).f (-((p + q : ℕ) : ℤ)) (tmul (by omega) r z) =
      (pr N E).f _ (mul (n := -((p + q : ℕ) : ℤ)) (by omega) ((dgaMap N (sqI E)).f _ r)
        ((inc N E).f _ z)) := by
    change (pr N E).f _ ((MonObj.mul (X := (dga N (sq E)).X)).f _
      ((dgaMap N (sqI E) ⊗ₘ inc N E).f _ _)) = _
    rw [tensorHom_tmul]
    rfl
  rw [h₁, cf_pr, acf_mul, acf_map, acf_inc]
  have h₂ : ∀ x : (sq E).obj (op ⦋p + q⦌), (x : Sq _ _).2 = sqSnd (A.obj (op ⦋p + q⦌)) _ k x :=
    fun _ => rfl
  rw [h₂, rawShuffle, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  refine congrArg ((-1 : k) ^ inversions s • ·) ?_
  have h₃ : ∀ x y : Sq (A.obj (op ⦋p + q⦌)) (E.X.obj (op ⦋p + q⦌)),
      sqSnd (A.obj (op ⦋p + q⦌)) _ k (x * y) = x.1 • y.2 + y.1 • x.2 := fun x y => by
    rw [Sq.mul_def]
    rfl
  refine (h₃ _ _).trans ?_
  change _ + _ • E.X.map (leftProjection s).op 0 = _
  rw [map_zero, smul_zero, add_zero]
  rfl

end Action

section Pairings

variable {k : Type u} [CommRing k] {A : SAlg k}

-- A pairing of simplicial modules, bilinear over the simplicial algebra.
structure Pairing (P M T : SMod A) where
  map : ∀ n, P.X.obj n →ₗ[A.obj n] M.X.obj n →ₗ[A.obj n] T.X.obj n
  naturality : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (p : P.X.obj m) (x : M.X.obj m),
    T.X.map f (map m p x) = map n (P.X.map f p) (M.X.map f x)

section Extension

variable {R P M T : Type u} [CommRing R] [AddCommGroup P] [AddCommGroup M] [AddCommGroup T]
  [Module R P] [Module R M] [Module R T]

/-- The action of a square-zero extension defined by a bilinear map. -/
private abbrev pairModule (β : P →ₗ[R] M →ₗ[R] T) : Module (Sq R P) (M × T) where
  smul a x := (a.1 • x.1, a.1 • x.2 + β a.2 x.1)
  one_smul x := by
    change ((1 : R) • x.1, (1 : R) • x.2 + β 0 x.1) = x
    simp
  mul_smul a b x := by
    change ((a * b).1 • x.1, (a * b).1 • x.2 + β (a * b).2 x.1) =
      (a.1 • b.1 • x.1, a.1 • (b.1 • x.2 + β b.2 x.1) + β a.2 (b.1 • x.1))
    rw [Sq.mul_def]
    refine Prod.ext (mul_smul _ _ _) ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, mul_smul, smul_add]
    abel
  smul_zero a := by
    change (a.1 • (0 : M), a.1 • (0 : T) + β a.2 0) = 0
    simp
  smul_add a x y := by
    change (a.1 • (x.1 + y.1), a.1 • (x.2 + y.2) + β a.2 (x.1 + y.1)) =
      (a.1 • x.1 + a.1 • y.1, (a.1 • x.2 + β a.2 x.1) + (a.1 • y.2 + β a.2 y.1))
    refine Prod.ext (smul_add _ _ _) ?_
    simp only [map_add, smul_add]
    abel
  add_smul a b x := by
    change ((a + b).1 • x.1, (a + b).1 • x.2 + β (a + b).2 x.1) =
      (a.1 • x.1 + b.1 • x.1, (a.1 • x.2 + β a.2 x.1) + (b.1 • x.2 + β b.2 x.1))
    rw [Sq.add_def]
    refine Prod.ext (add_smul _ _ _) ?_
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  zero_smul x := by
    change ((0 : R) • x.1, (0 : R) • x.2 + β 0 x.1) = 0
    simp

private theorem pair_smul_def (β : P →ₗ[R] M →ₗ[R] T) (a : Sq R P) (x : M × T) :
    letI := pairModule β
    a • x = (a.1 • x.1, a.1 • x.2 + β a.2 x.1) := rfl

private theorem pair_isScalarTower {k : Type u} [CommRing k] [Algebra k R] [Module k P] [Module k M]
    [Module k T] [IsScalarTower k R P] [IsScalarTower k R M] [IsScalarTower k R T]
    (β : P →ₗ[R] M →ₗ[R] T) :
    letI := pairModule β
    IsScalarTower k (Sq R P) (M × T) :=
  letI := pairModule β
  ⟨fun c a x => by
    rw [pair_smul_def, pair_smul_def, Sq.smul_def]
    have h : β (c • a.2) x.1 = c • β a.2 x.1 := by
      rw [← IsScalarTower.algebraMap_smul R c a.2, map_smul, LinearMap.smul_apply,
        IsScalarTower.algebraMap_smul]
    refine Prod.ext (smul_assoc _ _ _) ?_
    change (c • a.1) • x.2 + β (c • a.2) x.1 = c • (a.1 • x.2 + β a.2 x.1)
    rw [h, smul_add, smul_assoc]⟩

end Extension

variable {P M T : SMod A} (β : Pairing P M T)

/-- The product module attached to a pairing, over the square-zero extension. -/
private def pairMod : SMod (sq P) where
  X :=
    { obj n := ModuleCat.of k (M.X.obj n × T.X.obj n)
      map f := ModuleCat.ofHom (LinearMap.prodMap (M.X.map f).hom (T.X.map f).hom)
      map_id n := by
        rw [M.X.map_id, T.X.map_id]
        rfl
      map_comp f g := by
        rw [M.X.map_comp, T.X.map_comp]
        rfl }
  module n := pairModule (β.map n)
  tower n := pair_isScalarTower (β.map n)
  map_smul f a x := by
    refine Prod.ext (M.map_smul f a.1 x.1) ?_
    change T.X.map f (a.1 • x.2 + β.map _ a.2 x.1) = A.map f a.1 • T.X.map f x.2 +
      β.map _ (P.X.map f a.2) (M.X.map f x.1)
    rw [map_add, T.map_smul, β.naturality]

/-- The inclusion of the first factor. -/
private def pairInl : SHom (sqI P) M (pairMod β) where
  map :=
    { app n := ModuleCat.ofHom (LinearMap.inl k (M.X.obj n) (T.X.obj n))
      naturality m n f := by
        ext x
        exact Prod.ext rfl (map_zero (T.X.map f).hom).symm }
  map_smul n a x := by
    refine Prod.ext rfl ?_
    change (0 : T.X.obj n) = a • 0 + β.map n 0 x
    simp

/-- The projection to the second factor. -/
private def pairSnd : (pairMod β).X ⟶ T.X where
  app n := ModuleCat.ofHom (LinearMap.snd k (M.X.obj n) (T.X.obj n))
  naturality _ _ _ := rfl

variable (N : ShuffleAlgebraFunctor k)

-- The pairing on normalized complexes.
@[no_expose]
def npair : (nzF k).obj P.X ⊗ (nzF k).obj M.X ⟶ (nzF k).obj T.X :=
  (inc N P ⊗ₘ (nzF k).map (pairInl β).map) ≫ nact N (pairMod β) ≫ (nzF k).map (pairSnd β)

-- The pairing on normalized complexes in coordinates.
theorem cf_npair {p q : ℕ} (x : ((nzF k).obj P.X).X (-(p : ℤ)))
    (z : ((nzF k).obj M.X).X (-(q : ℤ))) :
    cf T.X (p + q) rfl ((npair β N).f (-((p + q : ℕ) : ℤ)) (tmul (by omega) x z)) =
      ∑ s : Shuffle p q, (-1 : k) ^ inversions s •
        β.map _ (P.X.map (leftProjection s).op (cf P.X p rfl x))
          (M.X.map (rightProjection s).op (cf M.X q rfl z)) := by
  have h₁ : (npair β N).f (-((p + q : ℕ) : ℤ)) (tmul (by omega) x z) =
      ((nzF k).map (pairSnd β)).f _ ((nact N (pairMod β)).f _ (tmul (by omega) ((inc N P).f _ x)
        (((nzF k).map (pairInl β).map).f _ z))) := by
    change ((nzF k).map (pairSnd β)).f _ ((nact N (pairMod β)).f _
      ((inc N P ⊗ₘ (nzF k).map (pairInl β).map).f _ _)) = _
    rw [tensorHom_tmul]
  rw [h₁, cf_map, cf_nact, acf_inc, cf_map]
  have h₂ : ∀ y : (pairMod β).X.obj (op ⦋p + q⦌), (pairSnd β).app _ y =
      LinearMap.snd k (M.X.obj (op ⦋p + q⦌)) (T.X.obj (op ⦋p + q⦌)) y := fun _ => rfl
  rw [h₂, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  refine congrArg ((-1 : k) ^ inversions s • ·) ?_
  change (A.map (leftProjection s).op 0 • T.X.map (rightProjection s).op 0 +
    β.map _ _ _ : T.X.obj _) = _
  rw [map_zero, map_zero, smul_zero, zero_add]
  rfl

private theorem dga_comm (A : SAlg k) :
    (β_ (dga N A).X (dga N A).X).hom ≫ MonObj.mul (X := (dga N A).X) =
      MonObj.mul (X := (dga N A).X) := (N.model A).commutative

private theorem dgaMap_id (A : SAlg k) : dgaMap N (𝟙 A) = 𝟙 (dga N A).X := by
  change (N.functor.map (𝟙 A)).hom = _
  rw [N.functor.map_id]
  rfl

/-- The pairing on normalized complexes is balanced. -/
private theorem npair_balanced : relL (nmod N P) (nmod N M) ≫ npair β N =
    relR (nmod N P) (nmod N M) ≫ npair β N := by
  let i := dgaMap N (sqI P)
  let j := inc N P
  let u := (nzF k).map (pairInl β).map
  let a := nact N (pairMod β)
  let v := (nzF k).map (pairSnd β)
  let m := MonObj.mul (X := (dga N (sq P)).X)
  have h₁ : (β_ ((nzF k).obj P.X) (dga N A).X).hom ≫ nact N P ≫ j = (j ⊗ₘ i) ≫ m := by
    rw [nact_inc, ← BraidedCategory.braiding_naturality_assoc, dga_comm]
  have h₂ : (i ⊗ₘ u) ≫ a = nact N M ≫ u := nact_naturality N (pairInl β)
  have h₃ : (m ▷ _) ≫ a = (α_ _ _ _).hom ≫ (_ ◁ a) ≫ a := (nmod N (pairMod β)).mul_act
  change (((β_ ((nzF k).obj P.X) (dga N A).X).hom ≫ nact N P) ⊗ₘ 𝟙 _) ≫ (j ⊗ₘ u) ≫ a ≫ v =
    ((α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ nact N M)) ≫ (j ⊗ₘ u) ≫ a ≫ v
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc, h₁, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, ← h₂, ← tensorHom_comp_whiskerLeft_assoc,
    ← associator_naturality_assoc, ← reassoc_of% h₃, tensorHom_comp_whiskerRight_assoc]

/-- Naturality of the pairing on normalized complexes. -/
private theorem npair_naturality {M' T' : SMod A} (β' : Pairing P M' T') (e : SHom (𝟙 A) M M')
    (t : SHom (𝟙 A) T T') (h : ∀ n p x, t.map.app n (β.map n p x) = β'.map n p (e.map.app n x)) :
    npair β N ≫ (nzF k).map t.map = (_ ◁ (nzF k).map e.map) ≫ npair β' N := by
  let f : SHom (𝟙 (sq P)) (pairMod β) (pairMod β') :=
    { map :=
        { app n := ModuleCat.ofHom (LinearMap.prodMap (e.map.app n).hom (t.map.app n).hom)
          naturality m n f := by
            ext x
            refine Prod.ext ?_ ?_
            · exact ConcreteCategory.congr_hom (e.map.naturality f) x.1
            · exact ConcreteCategory.congr_hom (t.map.naturality f) x.2 }
      map_smul n a x := by
        refine Prod.ext (e.map_smul n a.1 x.1) ?_
        change t.map.app n (a.1 • x.2 + β.map n a.2 x.1) = a.1 • t.map.app n x.2 +
          β'.map n a.2 (e.map.app n x.1)
        rw [map_add, h]
        exact congrArg (· + _) (t.map_smul n a.1 x.2) }
  have h₁ := nact_naturality N f
  have h₂ : dgaMap N (𝟙 (sq P)) = 𝟙 _ := dgaMap_id N _
  rw [h₂] at h₁
  have h₃ : (nzF k).map (pairSnd β) ≫ (nzF k).map t.map =
      (nzF k).map f.map ≫ (nzF k).map (pairSnd β') := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have h₄ : (nzF k).map (pairInl β).map ≫ (nzF k).map f.map =
      (nzF k).map e.map ≫ (nzF k).map (pairInl β').map := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext n x
    exact Prod.ext rfl (map_zero (t.map.app n).hom)
  rw [npair, npair, Category.assoc, Category.assoc, h₃, ← reassoc_of% h₁,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, h₄, whiskerLeft_comp_tensorHom_assoc]

end Pairings

section Constructions

variable {k : Type u} [CommRing k] {A : SAlg k}

section Linear

variable {E F G : SMod A}

-- Linear maps of simplicial modules.
abbrev LHom (E F : SMod A) := SHom (𝟙 A) E F

-- The components of a linear map.
def LHom.lin (e : LHom E F) (n : SimplexCategoryᵒᵖ) : E.X.obj n →ₗ[A.obj n] F.X.obj n where
  toFun := e.map.app n
  map_add' := map_add _
  map_smul' := e.map_smul n

-- Build a linear map from its components.
def LHom.mk' (f : ∀ n, E.X.obj n →ₗ[A.obj n] F.X.obj n)
    (hf : ∀ {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (x : E.X.obj m),
      f n (E.X.map g x) = F.X.map g (f m x)) : LHom E F where
  map :=
    { app n := ModuleCat.ofHom ((f n).restrictScalars k)
      naturality m n g := by
        ext x
        exact hf g x }
  map_smul n a x := (f n).map_smul a x

/-- The underlying simplicial module of the kernel of a linear map. -/
private def kerX (e : LHom E F) : SimplicialObject (ModuleCat.{u} k) where
  obj n := ModuleCat.of k (LinearMap.ker (e.lin n))
  map {m n} f := ModuleCat.ofHom
    { toFun := fun x => ⟨E.X.map f x.1, by
        have h := ConcreteCategory.congr_hom (e.map.naturality f) x.1
        refine h.trans ?_
        change F.X.map f (e.lin m x.1) = 0
        rw [LinearMap.mem_ker.1 x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (E.X.map f).hom x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (E.X.map f).hom c x.1) }
  map_id n := by
    ext x
    exact ConcreteCategory.congr_hom (E.X.map_id n) x.1
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom (E.X.map_comp f g) x.1

/-- The kernel of a linear map. -/
private def kerS (e : LHom E F) : SMod A where
  X := kerX e
  module n := inferInstanceAs (Module (A.obj n) (LinearMap.ker (e.lin n)))
  tower n := inferInstanceAs (IsScalarTower k (A.obj n) (LinearMap.ker (e.lin n)))
  map_smul {_ n} f a x :=
    Subtype.val_injective (p := fun y => y ∈ LinearMap.ker (e.lin n)) (E.map_smul f a x.1)

/-- The inclusion of the kernel. -/
private def kerι (e : LHom E F) : LHom (kerS e) E :=
  LHom.mk' (fun n => (LinearMap.ker (e.lin n)).subtype) (fun _ _ => rfl)

end Linear

section Tensor

variable (P M M' : SMod A)

-- The structure maps of the tensor product.
def tmapAdd {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    P.X.obj m ⊗[A.obj m] M.X.obj m →+ P.X.obj n ⊗[A.obj n] M.X.obj n :=
  TensorProduct.liftAddHom
    { toFun := fun p =>
        { toFun := fun x => P.X.map f p ⊗ₜ[A.obj n] M.X.map f x
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by
        ext x
        change P.X.map f 0 ⊗ₜ[A.obj n] M.X.map f x = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun p q => by
        ext x
        change P.X.map f (p + q) ⊗ₜ[A.obj n] M.X.map f x = _ + _
        rw [map_add, TensorProduct.add_tmul]
        rfl }
    (fun a p x => by
      change P.X.map f (a • p) ⊗ₜ[A.obj n] M.X.map f x =
        P.X.map f p ⊗ₜ[A.obj n] M.X.map f (a • x)
      rw [P.map_smul, M.map_smul, TensorProduct.smul_tmul])

theorem tmapAdd_tmul {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (p : P.X.obj m) (x : M.X.obj m) :
    tmapAdd P M f (p ⊗ₜ x) = P.X.map f p ⊗ₜ M.X.map f x := rfl

theorem tmapAdd_act {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (a : A.obj m)
    (x : P.X.obj m ⊗[A.obj m] M.X.obj m) :
    tmapAdd P M f (a • x) = A.map f a • tmapAdd P M f x := by
  induction x using TensorProduct.inductionOn with
  | tmul p x =>
    rw [TensorProduct.smul_tmul', tmapAdd_tmul, tmapAdd_tmul, P.map_smul, TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

theorem tmapAdd_smul {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (c : k)
    (x : P.X.obj m ⊗[A.obj m] M.X.obj m) : tmapAdd P M f (c • x) = c • tmapAdd P M f x := by
  rw [← algebraMap_smul (A.obj m) c x, tmapAdd_act, ← algebraMap_smul (A.obj n) c]
  exact congrArg (· • tmapAdd P M f x) ((A.map f).hom.commutes c)

-- The underlying simplicial module of the tensor product.
def tensorX : SimplicialObject (ModuleCat.{u} k) where
  obj n := ModuleCat.of k (P.X.obj n ⊗[A.obj n] M.X.obj n)
  map {m n} f := ModuleCat.ofHom
    { toFun := tmapAdd P M f
      map_add' := map_add _
      map_smul' := tmapAdd_smul P M f }
  map_id n := by
    ext x
    change tmapAdd P M (𝟙 n) x = x
    induction x using TensorProduct.inductionOn with
    | tmul p x =>
      rw [tmapAdd_tmul, P.X.map_id, M.X.map_id]
      rfl
    | add x y hx hy => rw [map_add, hx, hy]
  map_comp f g := by
    ext x
    change tmapAdd P M (f ≫ g) x = tmapAdd P M g (tmapAdd P M f x)
    induction x using TensorProduct.inductionOn with
    | tmul p x =>
      rw [tmapAdd_tmul, tmapAdd_tmul, tmapAdd_tmul, P.X.map_comp, M.X.map_comp]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

-- The tensor product of simplicial modules.
def tensorS : SMod A where
  X := tensorX P M
  module n := inferInstanceAs (Module (A.obj n) (P.X.obj n ⊗[A.obj n] M.X.obj n))
  tower n := inferInstanceAs (IsScalarTower k (A.obj n) (P.X.obj n ⊗[A.obj n] M.X.obj n))
  map_smul f a x := tmapAdd_act P M f a x

-- The universal pairing.
def tensorP : Pairing P M (tensorS P M) where
  map n := TensorProduct.mk (A.obj n) (P.X.obj n) (M.X.obj n)
  naturality _ _ _ := rfl

variable {M M'}

/-- Functoriality of the tensor product. -/
private def tensorMap (e : LHom M M') : LHom (tensorS P M) (tensorS P M') :=
  LHom.mk' (fun n => LinearMap.lTensor (P.X.obj n) (e.lin n)) (fun {m n} g x => by
    change LinearMap.lTensor (P.X.obj n) (e.lin n) (tmapAdd P M g x) =
      tmapAdd P M' g (LinearMap.lTensor (P.X.obj m) (e.lin m) x)
    induction x using TensorProduct.inductionOn with
    | tmul p x =>
      rw [tmapAdd_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tmapAdd_tmul]
      exact congrArg (P.X.map g p ⊗ₜ[A.obj n] ·)
        (ConcreteCategory.congr_hom (e.map.naturality g) x)
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy])

/-- A simplicial algebra as a module over itself. -/
private def regS (A : SAlg k) : SMod A where
  X := A ⋙ toModules k
  module n := inferInstanceAs (Module (A.obj n) (A.obj n))
  tower n := inferInstanceAs (IsScalarTower k (A.obj n) (A.obj n))
  map_smul f a x := map_mul (A.map f).hom a x

end Tensor

section Free

variable (A)

/-- The structure maps of free simplicial modules. -/
private def freeMap {W W' : Type u} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R]
    [Algebra k R'] (φ : R →ₐ[k] R') (g : W → W') : (W →₀ R) →ₗ[k] (W' →₀ R') :=
  (Finsupp.lmapDomain R' k g).comp (Finsupp.mapRange.linearMap φ.toLinearMap)

private theorem freeMap_single {W W' : Type u} {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (φ : R →ₐ[k] R') (g : W → W') (w : W) (a : R) :
    freeMap φ g (Finsupp.single w a) = Finsupp.single (g w) (φ a) := by
  simp [freeMap]

private theorem freeMap_smul {W W' : Type u} {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (φ : R →ₐ[k] R') (g : W → W') (a : R) (x : W →₀ R) :
    freeMap φ g (a • x) = φ a • freeMap φ g x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | single w b =>
    rw [Finsupp.smul_single, freeMap_single, freeMap_single, Finsupp.smul_single, smul_eq_mul,
      map_mul, smul_eq_mul]

variable (W W' : SSet.{u})

/-- The underlying simplicial module of the free module on a simplicial set. -/
private def freeX : SimplicialObject (ModuleCat.{u} k) where
  obj n := ModuleCat.of k (W.obj n →₀ A.obj n)
  map {m n} f := ModuleCat.ofHom (freeMap (A.map f).hom (W.map f))
  map_id n := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun w a => ?_
    refine (freeMap_single _ _ w a).trans ?_
    rw [A.map_id, W.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun w a => ?_
    refine (freeMap_single _ _ w a).trans ?_
    refine Eq.trans ?_ (congrArg (freeMap (A.map g).hom (W.map g))
      (freeMap_single (A.map f).hom (W.map f) w a)).symm
    refine Eq.trans ?_ (freeMap_single _ _ _ _).symm
    rw [A.map_comp, W.map_comp]
    rfl

/-- The free simplicial module on a simplicial set. -/
private def freeS : SMod A where
  X := freeX A W
  module n := inferInstanceAs (Module (A.obj n) (W.obj n →₀ A.obj n))
  tower n := inferInstanceAs (IsScalarTower k (A.obj n) (W.obj n →₀ A.obj n))
  map_smul f a x := freeMap_smul (A.map f).hom (W.map f) a x

variable {A} {W W'}

/-- The linear map out of a free simplicial module. -/
private def freeLift (M : SMod A) (v : ∀ n, W.obj n → M.X.obj n)
    (hv : ∀ {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (w : W.obj m),
      v n (W.map g w) = M.X.map g (v m w)) : LHom (freeS A W) M :=
  LHom.mk' (fun n => Finsupp.linearCombination (A.obj n) (v n)) (fun {m n} g x => by
    change Finsupp.linearCombination (A.obj n) (v n) (freeMap (A.map g).hom (W.map g) x) =
      M.X.map g (Finsupp.linearCombination (A.obj m) (v m) x)
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single w b =>
      rw [freeMap_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        M.map_smul]
      exact congrArg (A.map g b • ·) (hv g w))

/-- Functoriality of free simplicial modules. -/
private def freeMapS (α : W ⟶ W') : LHom (freeS A W) (freeS A W') :=
  LHom.mk' (fun n => Finsupp.lmapDomain (A.obj n) (A.obj n) (α.app n)) (fun {m n} g x => by
    change Finsupp.lmapDomain (A.obj n) (A.obj n) (α.app n) (freeMap (A.map g).hom (W.map g) x) =
      freeMap (A.map g).hom (W'.map g) (Finsupp.lmapDomain (A.obj m) (A.obj m) (α.app m) x)
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single w b =>
      rw [freeMap_single, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, freeMap_single]
      exact congrArg (Finsupp.single · (A.map g b))
        (ConcreteCategory.congr_hom (α.naturality g) w))

end Free

section Homotopy

/-- Linear homotopies of simplicial modules. -/
private structure LHtpy {M M' : SMod A} (e e' : LHom M M') where
  map (n : SimplexCategory) (τ : n ⟶ ⦋1⦌) : M.X.obj (op n) →ₗ[A.obj (op n)] M'.X.obj (op n)
  naturality {m n : SimplexCategory} (θ : m ⟶ n) (τ : n ⟶ ⦋1⦌) (x : M.X.obj (op n)) :
    map m (θ ≫ τ) (M.X.map θ.op x) = M'.X.map θ.op (map n τ x)
  map_zero (n : SimplexCategory) : map n (SimplexCategory.const n ⦋1⦌ 0) = e.lin (op n)
  map_one (n : SimplexCategory) : map n (SimplexCategory.const n ⦋1⦌ 1) = e'.lin (op n)

variable {M M' : SMod A} {e e' : LHom M M'}

/-- The interval homotopy underlying a linear homotopy. -/
private def LHtpy.toInterval (H : LHtpy e e') : SimplicialObject.IntervalHomotopy e.map e'.map where
  map n τ := ModuleCat.ofHom ((H.map n τ).restrictScalars k)
  naturality θ τ := by
    ext x
    exact H.naturality θ τ x
  map_zero n := by
    rw [H.map_zero]
    rfl
  map_one n := by
    rw [H.map_one]
    rfl

/-- Tensor products preserve linear homotopies. -/
private def LHtpy.tensor (P : SMod A) (H : LHtpy e e') :
    LHtpy (tensorMap P e) (tensorMap P e') where
  map n τ := LinearMap.lTensor (P.X.obj (op n)) (H.map n τ)
  naturality {m n} θ τ x := by
    change LinearMap.lTensor (P.X.obj (op m)) (H.map m (θ ≫ τ)) (tmapAdd P M θ.op x) =
      tmapAdd P M' θ.op (LinearMap.lTensor (P.X.obj (op n)) (H.map n τ) x)
    induction x using TensorProduct.inductionOn with
    | tmul p x =>
      rw [tmapAdd_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tmapAdd_tmul, H.naturality]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  map_zero n := by
    rw [H.map_zero]
    rfl
  map_one n := by
    rw [H.map_one]
    rfl

/-- Free modules preserve homotopies. -/
private def freeHtpy {W W' : SSet.{u}} {α β : W ⟶ W'} (H : SimplicialObject.IntervalHomotopy α β) :
    LHtpy (freeMapS (A := A) α) (freeMapS β) where
  map n τ := Finsupp.lmapDomain (A.obj (op n)) (A.obj (op n)) (H.map n τ)
  naturality {m n} θ τ x := by
    change Finsupp.lmapDomain (A.obj (op m)) (A.obj (op m)) (H.map m (θ ≫ τ))
        (freeMap (A.map θ.op).hom (W.map θ.op) x) =
      freeMap (A.map θ.op).hom (W'.map θ.op)
        (Finsupp.lmapDomain (A.obj (op n)) (A.obj (op n)) (H.map n τ) x)
    induction x using Finsupp.induction_linear with
    | zero => rw [_root_.map_zero, _root_.map_zero, _root_.map_zero, _root_.map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single w b =>
      rw [freeMap_single, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, freeMap_single]
      exact congrArg (Finsupp.single · (A.map θ.op b))
        (ConcreteCategory.congr_hom (H.naturality θ τ) w)
  map_zero n := by
    rw [H.map_zero]
    rfl
  map_one n := by
    rw [H.map_one]
    rfl

end Homotopy

end Constructions

section Swap

section Ring

variable {k R P T : Type u} [CommRing k] [CommRing R] [AddCommGroup P] [AddCommGroup T]
  [Module R P] [Module R T] [Algebra k R] [Module k P] [Module k T] [IsScalarTower k R P]
  [IsScalarTower k R T]

/-- Exchange of the two factors of a pairing, on the attached algebra. -/
private def swapAlg (β : P →ₗ[R] P →ₗ[R] T) (t : T →ₗ[R] T) (h : ∀ p q, t (β p q) = β q p) :
    letI := pairModule β
    haveI := pair_isScalarTower (k := k) β
    Sq (Sq R P) (P × T) →ₐ[k] Sq (Sq R P) (P × T) :=
  letI := pairModule β
  haveI := pair_isScalarTower (k := k) β
  { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, t x.2.2))
    map_one' := by
      rw [Sq.one_def, Sq.one_def]
      exact Prod.ext rfl (Prod.ext rfl (map_zero t))
    map_mul' := fun x y => by
      rw [Sq.mul_def, Sq.mul_def, Sq.mul_def, Sq.mul_def]
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
      · rfl
      · change t (x.1.1 • y.2.2 + β x.1.2 y.2.1 + (y.1.1 • x.2.2 + β y.1.2 x.2.1)) =
          x.1.1 • t y.2.2 + β x.2.1 y.1.2 + (y.1.1 • t x.2.2 + β y.2.1 x.1.2)
        rw [map_add, map_add, map_add, map_smul, map_smul, h, h]
        abel
    map_zero' := by
      rw [Sq.zero_def, Sq.zero_def]
      exact Prod.ext rfl (Prod.ext rfl (map_zero t))
    map_add' := fun x y => by
      rw [Sq.add_def, Sq.add_def, Sq.add_def, Sq.add_def]
      exact Prod.ext rfl (Prod.ext rfl (map_add t _ _))
    commutes' := fun c => by
      rw [Sq.algebraMap_def, Sq.algebraMap_def]
      exact Prod.ext rfl (Prod.ext rfl (map_zero t)) }

end Ring

variable {k : Type u} [CommRing k] {A : SAlg k} {P T : SMod A} (β : Pairing P P T)
  (t : LHom T T) (ht : ∀ n p q, t.lin n (β.map n p q) = β.map n q p)

/-- Exchange of the two factors of a pairing, on the attached simplicial algebra. -/
private def swapS : sq (pairMod β) ⟶ sq (pairMod β) where
  app n := CommAlgCat.ofHom (swapAlg (k := k) (β.map n) (t.lin n) (ht n))
  naturality m n f := by
    ext x
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact ConcreteCategory.congr_hom (t.map.naturality f) x.2.2

variable (N : ShuffleAlgebraFunctor k)

/-- The first inclusion. -/
private def swapJ₁ : (nzF k).obj P.X ⟶ (dga N (sq (pairMod β))).X :=
  inc N P ≫ dgaMap N (sqI (pairMod β))

/-- The second inclusion. -/
private def swapJ₂ : (nzF k).obj P.X ⟶ (dga N (sq (pairMod β))).X :=
  (nzF k).map (pairInl β).map ≫ inc N (pairMod β)

private theorem npair_eq : npair β N = (swapJ₁ β N ⊗ₘ swapJ₂ β N) ≫
    MonObj.mul (X := (dga N (sq (pairMod β))).X) ≫ pr N (pairMod β) ≫ (nzF k).map (pairSnd β) := by
  rw [npair, nact, swapJ₁, swapJ₂, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.assoc]

/-- The exchange map exchanges the two inclusions. -/
private theorem swapJ_swapS : swapJ₁ β N ≫ dgaMap N (swapS β t ht) = swapJ₂ β N ∧
    swapJ₂ β N ≫ dgaMap N (swapS β t ht) = swapJ₁ β N := by
  constructor <;>
  · rw [← cancel_mono (dgaIso N _).hom, swapJ₁, swapJ₂, inc, inc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, dgaMap_iso, dgaMap_iso_assoc,
      Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext n x
    exact Prod.ext rfl (Prod.ext rfl (map_zero (t.lin n)))

private theorem swapS_pr : dgaMap N (swapS β t ht) ≫ pr N (pairMod β) ≫ (nzF k).map (pairSnd β) =
    (pr N (pairMod β) ≫ (nzF k).map (pairSnd β)) ≫ (nzF k).map t.map := by
  rw [pr]
  simp only [Category.assoc, dgaMap_iso_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  rfl

include ht in
/-- The pairing on normalized complexes is symmetric up to the exchange map. -/
private theorem npair_swap : npair β N ≫ (nzF k).map t.map =
    (β_ ((nzF k).obj P.X) ((nzF k).obj P.X)).hom ≫ npair β N := by
  rw [npair_eq, Category.assoc, Category.assoc, ← swapS_pr β t ht N,
    ← Category.assoc (MonObj.mul), dgaMap_mul, Category.assoc, tensorHom_comp_tensorHom_assoc,
    (swapJ_swapS β t ht N).1, (swapJ_swapS β t ht N).2, ← BraidedCategory.braiding_naturality_assoc]
  rw [← Category.assoc (β_ _ _).hom, dga_comm]

-- The exchange map of a tensor square.
def swapT (P : SMod A) : LHom (tensorS P P) (tensorS P P) :=
  LHom.mk' (fun n => (TensorProduct.comm (A.obj n) (P.X.obj n) (P.X.obj n)).toLinearMap)
    (fun {m n} g x => by
      change TensorProduct.comm (A.obj n) (P.X.obj n) (P.X.obj n) (tmapAdd P P g x) =
        tmapAdd P P g (TensorProduct.comm (A.obj m) (P.X.obj m) (P.X.obj m) x)
      induction x using TensorProduct.inductionOn with
      | tmul p q => rfl
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy])

theorem npair_swapT (P : SMod A) : npair (tensorP P P) N ≫ (nzF k).map (swapT P).map =
    (β_ ((nzF k).obj P.X) ((nzF k).obj P.X)).hom ≫ npair (tensorP P P) N :=
  npair_swap _ (swapT P) (fun _ _ _ => rfl) N

end Swap

section Comparison

variable {k : Type u} [CommRing k] {A : SAlg k} (N : ShuffleAlgebraFunctor k)

/-- Linear maps act on normalized modules. -/
private def lnHom {M M' : SMod A} (e : LHom M M') : DGMod.Hom (nmod N M) (nmod N M') where
  map := (nzF k).map e.map
  comm := by
    have h := nact_naturality N e
    rw [dgaMap_id, id_tensorHom] at h
    exact h

variable {P : SMod A} {Y : DGMod (dga N A)} (cv : DGMod.Hom Y (nmod N P)) (M : SMod A)

private theorem relL_whiskerRight {D : DGAlgebra k} {Y Y' : DGMod D} (c : DGMod.Hom Y Y')
    (X : DGMod D) :
    relL Y X ≫ (c.map ▷ X.X) = ((c.map ▷ D.X) ▷ X.X) ≫ relL Y' X := by
  rw [relL, relL, tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, c.comm]

private theorem relR_whiskerRight {D : DGAlgebra k} {Y Y' : DGMod D} (c : DGMod.Hom Y Y')
    (X : DGMod D) :
    relR Y X ≫ (c.map ▷ X.X) = ((c.map ▷ D.X) ▷ X.X) ≫ relR Y' X := by
  simp only [relR, id_tensorHom, Category.assoc, whisker_exchange]
  simp

-- The comparison with the normalized tensor product.
@[no_expose]
def kap : tens Y (nmod N M) ⟶ (nzF k).obj (tensorS P M).X :=
  tensDesc ((cv.map ▷ _) ≫ npair (tensorP P M) N) (by
    rw [← Category.assoc, relL_whiskerRight, Category.assoc, npair_balanced, ← Category.assoc,
      ← relR_whiskerRight, Category.assoc])

theorem tensπ_kap : tensπ Y (nmod N M) ≫ kap N cv M = (cv.map ▷ _) ≫ npair (tensorP P M) N :=
  tensπ_desc _ _

variable {M} {M' : SMod A}

private theorem kap_naturality (e : LHom M M') :
    tensMap Y (lnHom N e) ≫ kap N cv M' = kap N cv M ≫ (nzF k).map (tensorMap P e).map := by
  apply tens_hom_ext
  rw [tensπ_map_assoc, tensπ_kap, ← Category.assoc (tensπ _ _) (kap _ _ _), tensπ_kap]
  have h := npair_naturality (tensorP P M) N (tensorP P M') e (tensorMap P e) (fun _ _ _ => rfl)
  rw [Category.assoc, h]
  exact whisker_exchange_assoc cv.map ((nzF k).map e.map) (npair (tensorP P M') N)

section Exact

/-- The kernel sequence on normalized complexes. -/
private theorem ker_comp (e : LHom M M') : (lnHom N (kerι e)).map ≫ (lnHom N e).map = 0 := by
  change (nzF k).map (kerι e).map ≫ (nzF k).map e.map = 0
  rw [← Functor.map_comp]
  exact nzF_map_zero _ fun n x => x.2

private theorem ker_shortExact (e : LHom M M') (he : ∀ n, Function.Surjective (e.lin n)) :
    (ShortComplex.mk (lnHom N (kerι e)).map (lnHom N e).map (ker_comp N e)).ShortExact :=
  nzF_shortExact (kerι e).map e.map (fun _ => Subtype.val_injective) he
    (fun _ x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩) _

private theorem ker_tensor_comp (e : LHom M M') :
    (nzF k).map (tensorMap P (kerι e)).map ≫ (nzF k).map (tensorMap P e).map = 0 := by
  rw [← Functor.map_comp]
  refine nzF_map_zero _ fun n x => ?_
  change LinearMap.lTensor (P.X.obj n) (e.lin n)
    (LinearMap.lTensor (P.X.obj n) (LinearMap.ker (e.lin n)).subtype x) = 0
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have h : (e.lin n).comp (LinearMap.ker (e.lin n)).subtype = 0 := LinearMap.ext fun x => x.2
  rw [h, LinearMap.lTensor_zero, LinearMap.zero_apply]

private theorem ker_tensor_shortExact (hP : ∀ n, Module.Flat (A.obj n) (P.X.obj n)) (e : LHom M M')
    (he : ∀ n, Function.Surjective (e.lin n)) :
    (ShortComplex.mk _ _ (ker_tensor_comp (P := P) e)).ShortExact :=
  nzF_shortExact _ _
    (fun n => by
      have := hP n
      exact Module.Flat.lTensor_preserves_injective_linearMap
        (LinearMap.ker (e.lin n)).subtype Subtype.val_injective)
    (fun n => LinearMap.lTensor_surjective _ (he n))
    (fun n x => (lTensor_exact (P.X.obj n) (LinearMap.exact_subtype_ker_map (e.lin n)) (he n)) x) _

end Exact

section Induction

variable (C : RightModule k (algebraCategory (dga N A))) (hC : IsCofibrantModule C)
  (c : DGMod.Hom (ofRight C) (nmod N P)) (hP : ∀ n, Module.Flat (A.obj n) (P.X.obj n))

/-- The map of short exact sequences used for dimension shifting. -/
private def kapSES (e : LHom M M') :
    ShortComplex.mk (tensMap (ofRight C) (lnHom N (kerι e))) (tensMap (ofRight C) (lnHom N e))
        (tensMap_comp_eq_zero _ _ _ (ker_comp N e)) ⟶
      ShortComplex.mk _ _ (ker_tensor_comp (P := P) e) where
  τ₁ := kap N c (kerS e)
  τ₂ := kap N c M
  τ₃ := kap N c M'
  comm₁₂ := (kap_naturality N c (kerι e)).symm
  comm₂₃ := (kap_naturality N c e).symm

private theorem isZero_tens (X : DGMod (dga N A)) (hX : ∀ n : ℤ, 0 < n → IsZero (X.X.X n))
    (Y : DGMod (dga N A)) (hY : ∀ n : ℤ, 0 < n → IsZero (Y.X.X n)) (n : ℤ) (hn : 0 < n) :
    IsZero ((tens Y X).X n) := by
  have h₁ : (tensπ Y X).f n = 0 := by
    apply hom_ext_degree
    intro a b hab y x
    have h₂ : tmul hab y x = 0 := by
      by_cases ha : 0 < a
      · have := ModuleCat.subsingleton_of_isZero (hY a ha)
        rw [Subsingleton.elim y 0, tmul, TensorProduct.zero_tmul, map_zero]
      · have := ModuleCat.subsingleton_of_isZero (hX b (by omega))
        rw [Subsingleton.elim x 0, tmul, TensorProduct.tmul_zero, map_zero]
    rw [h₂, map_zero, map_zero]
  exact IsZero.of_epi_eq_zero ((tensπ Y X).f n) h₁

include hC hP in
/-- Dimension shifting: the comparison is a quasi-isomorphism for all modules as soon as every
module is a quotient of a module for which it is one. -/
private theorem kap_quasiIso_of_covers
    (hcov : ∀ M : SMod A, ∃ (F : SMod A) (e : LHom F M), (∀ n, Function.Surjective (e.lin n)) ∧
      QuasiIso (kap N c F)) (hC₀ : ∀ n : ℤ, 0 < n → IsZero ((val C).X n)) (M : SMod A) :
    QuasiIso (kap N c M) := by
  have key : ∀ (m : ℕ) (n : ℤ), 1 - (m : ℤ) ≤ n → ∀ M : SMod A,
      IsIso (HomologicalComplex.homologyMap (kap N c M) n) := by
    intro m
    induction m with
    | zero =>
      intro n hn M
      have hn' : 0 < n := by omega
      have h₁ : IsZero ((tens (ofRight C) (nmod N M)).homology n) := by
        apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        exact ShortComplex.exact_of_isZero_X₂ _
          (isZero_tens N _ (fun n hn => isZero_nzF M.X hn) _ hC₀ n hn')
      have h₂ : IsZero (((nzF k).obj (tensorS P M).X).homology n) := by
        apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        exact ShortComplex.exact_of_isZero_X₂ _ (isZero_nzF _ hn')
      exact ⟨h₂.to_ _, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
    | succ m ih =>
      intro n hn M
      have hepi : ∀ M : SMod A, Epi (HomologicalComplex.homologyMap (kap N c M) n) := by
        intro M
        obtain ⟨F, e, he, hF⟩ := hcov M
        have := HomologicalComplex.HomologySequence.epi_homologyMap_τ₃ (kapSES N C c e)
          (tens_shortExact (dga_comm N A) C hC _ _ _ (ker_shortExact N e he))
          (ker_tensor_shortExact hP e he) n
          (by change Epi (HomologicalComplex.homologyMap (kap N c F) n); infer_instance)
          (fun j hj => by
            have := ih j (by change n + 1 = j at hj; omega) (kerS e)
            change Epi (HomologicalComplex.homologyMap (kap N c (kerS e)) j)
            infer_instance)
          (fun j hj => by
            change Mono (HomologicalComplex.homologyMap (kap N c F) j)
            infer_instance)
        exact this
      have hmono : Mono (HomologicalComplex.homologyMap (kap N c M) n) := by
        obtain ⟨F, e, he, hF⟩ := hcov M
        have := HomologicalComplex.HomologySequence.mono_homologyMap_τ₃ (kapSES N C c e)
          (tens_shortExact (dga_comm N A) C hC _ _ _ (ker_shortExact N e he))
          (ker_tensor_shortExact hP e he) n
          (hepi (kerS e))
          (by change Mono (HomologicalComplex.homologyMap (kap N c F) n); infer_instance)
          (fun j hj => by
            have := ih j (by change n + 1 = j at hj; omega) (kerS e)
            change Mono (HomologicalComplex.homologyMap (kap N c (kerS e)) j)
            infer_instance)
        exact this
      have := hepi M
      exact isIso_of_mono_of_epi _
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact key (1 - n).natAbs n (by omega) M

end Induction

end Comparison

section FreeModules

section Covers

/-- The simplicial set covering a simplicial module. -/
private def cov {k : Type u} [CommRing k] {A : SAlg k} (M : SMod A) : SSet.{u} where
  obj m := Σ n : SimplexCategory, M.X.obj (op n) × (m.unop ⟶ n)
  map f := ↾fun x => ⟨x.1, x.2.1, f.unop ≫ x.2.2⟩

/-- The components of the simplicial set covering a simplicial module. -/
private def covI {k : Type u} [CommRing k] {A : SAlg k} (M : SMod A) : Type u :=
  Σ n : SimplexCategory, M.X.obj (op n)

/-- A constant simplicial set. -/
private def cst (I : Type u) : SSet.{u} := (Functor.const _).obj I

variable {k : Type u} [CommRing k] {A : SAlg k} (M : SMod A)

/-- The contraction onto the components. -/
private def covP : cov M ⟶ cst (covI M) where
  app m := ↾fun x => ⟨x.1, x.2.1⟩

/-- The section given by the last vertices. -/
private def covS : cst (covI M) ⟶ cov M where
  app m := ↾fun x => ⟨x.1, x.2, SimplexCategory.const m.unop x.1 (Fin.last _)⟩

private theorem covS_covP : covS M ≫ covP M = 𝟙 _ := rfl

/-- The contracting homotopy. -/
private def covH : SimplicialObject.IntervalHomotopy (𝟙 (cov M)) (covP M ≫ covS M) where
  map n τ := ↾fun x => ⟨x.1, x.2.1, SimplexCategory.toLast x.2.2 τ⟩
  naturality θ τ := rfl
  map_zero n := by
    ext x
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    exact SimplexCategory.toLast_zero _
  map_one n := by
    ext x
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    refine (SimplexCategory.toLast_one _).trans ?_
    rfl

/-- The covering map. -/
private def covE : LHom (freeS A (cov M)) M :=
  freeLift M (fun n x => M.X.map x.2.2.op x.2.1) (fun g x => by
    have h := ConcreteCategory.congr_hom (M.X.map_comp x.2.2.op g) x.2.1
    exact h)

private theorem covE_surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective ((covE M).lin n) := by
  intro x
  refine ⟨(Finsupp.single (⟨n.unop, x, 𝟙 _⟩ : (cov M).obj n) (1 : A.obj n)), ?_⟩
  change Finsupp.linearCombination (A.obj n) _ (Finsupp.single _ _) = x
  rw [Finsupp.linearCombination_single, one_smul]
  exact ConcreteCategory.congr_hom (M.X.map_id n) x

end Covers

variable {k : Type u} [CommRing k] {A : SAlg k}

private theorem quasiIso_nzF_of_section {X Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y)
    (g : Y ⟶ X) (h : g ≫ f = 𝟙 Y) (H : SimplicialObject.IntervalHomotopy (𝟙 X) (f ≫ g)) :
    QuasiIso ((nzF k).map f) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).2
    (SimplicialObject.IntervalHomotopy.quasiIso_normalizedMooreComplex_map f g h H)

/-- A linear map with a section, whose other composite is linearly homotopic to the identity, is a
quasi-isomorphism on normalized complexes. -/
private theorem quasiIso_nzF_of_LHtpy {M M' : SMod A} (f : LHom M M') (g : LHom M' M)
    (h : ∀ n x, f.lin n (g.lin n x) = x) {e₀ e₁ : LHom M M} (h₀ : ∀ n x, e₀.lin n x = x)
    (h₁ : ∀ n x, e₁.lin n x = g.lin n (f.lin n x)) (H : LHtpy e₀ e₁) :
    QuasiIso ((nzF k).map f.map) := by
  have h₀' : e₀.map = 𝟙 _ := by
    ext n x
    exact h₀ n x
  have h₁' : e₁.map = f.map ≫ g.map := by
    ext n x
    exact h₁ n x
  have H' := H.toInterval
  rw [h₀', h₁'] at H'
  refine quasiIso_nzF_of_section f.map g.map ?_ H'
  ext n x
  exact h n x

section Reduction

private theorem freeMapS_lin_comp {W W' W'' : SSet.{u}} (α : W ⟶ W') (β : W' ⟶ W'')
    (n : SimplexCategoryᵒᵖ) (x : (freeS A W).X.obj n) :
    (freeMapS (A := A) β).lin n ((freeMapS α).lin n x) = (freeMapS (α ≫ β)).lin n x := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ _
  rw [← Finsupp.mapDomain_comp]
  rfl

private theorem freeMapS_lin_id (W : SSet.{u}) (n : SimplexCategoryᵒᵖ) (x : (freeS A W).X.obj n) :
    (freeMapS (A := A) (𝟙 W)).lin n x = x :=
  Finsupp.mapDomain_id

variable (N : ShuffleAlgebraFunctor k) {P : SMod A}
  (C : RightModule k (algebraCategory (dga N A))) (hC : IsCofibrantModule C)
  (c : DGMod.Hom (ofRight C) (nmod N P))

include hC in
/-- The comparison for the covering module follows from the comparison for a constant one. -/
private theorem kap_cov (M : SMod A) (h : QuasiIso (kap N c (freeS A (cst (covI M))))) :
    QuasiIso (kap N c (freeS A (cov M))) := by
  let e : LHom (freeS A (cov M)) (freeS A (cst (covI M))) := freeMapS (covP M)
  let g : LHom (freeS A (cst (covI M))) (freeS A (cov M)) := freeMapS (covS M)
  have hge : ∀ n x, e.lin n (g.lin n x) = x := by
    intro n x
    rw [freeMapS_lin_comp, covS_covP, freeMapS_lin_id]
  have he : ∀ n, Function.Surjective (e.lin n) := fun n x => ⟨g.lin n x, hge n x⟩
  let H : LHtpy (freeMapS (A := A) (𝟙 (cov M))) (freeMapS (covP M ≫ covS M)) := freeHtpy (covH M)
  have h₁ : QuasiIso ((nzF k).map e.map) :=
    quasiIso_nzF_of_LHtpy e g hge (fun n x => freeMapS_lin_id _ n x)
      (fun n x => (freeMapS_lin_comp _ _ n x).symm) H
  have h₂ : QuasiIso ((nzF k).map (tensorMap P e).map) := by
    refine quasiIso_nzF_of_LHtpy (tensorMap P e) (tensorMap P g) (fun n x => ?_)
      (fun n x => ?_) (fun n x => ?_) (H.tensor P)
    · change LinearMap.lTensor _ (e.lin n) (LinearMap.lTensor _ (g.lin n) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : (e.lin n).comp (g.lin n) = LinearMap.id := LinearMap.ext (hge n)
      rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
    · change LinearMap.lTensor _ ((freeMapS (A := A) (𝟙 (cov M))).lin n) x = x
      have : (freeMapS (A := A) (𝟙 (cov M))).lin n = LinearMap.id :=
        LinearMap.ext (freeMapS_lin_id _ n)
      rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
    · change LinearMap.lTensor _ ((freeMapS (A := A) (covP M ≫ covS M)).lin n) x =
        LinearMap.lTensor _ (g.lin n) (LinearMap.lTensor _ (e.lin n) x)
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : (freeMapS (A := A) (covP M ≫ covS M)).lin n = (g.lin n).comp (e.lin n) :=
        LinearMap.ext fun x => (freeMapS_lin_comp _ _ n x).symm
      rw [this]
  have h₃ : QuasiIso (tensMap (ofRight C) (lnHom N e)) :=
    tensMap_quasiIso (dga_comm N A) C hC _ _ _ (ker_shortExact N e he)
      ((ker_shortExact N e he).acyclic_X₁ h₁)
  have h₄ := kap_naturality N c e
  have h₅ : QuasiIso (kap N c (freeS A (cov M)) ≫ (nzF k).map (tensorMap P e).map) := by
    rw [← h₄]
    infer_instance
  exact quasiIso_of_comp_right _ ((nzF k).map (tensorMap P e).map)

end Reduction

section Unit

variable (N : ShuffleAlgebraFunctor k)

/-- The unit of the normalized algebra, as a normalized cochain. -/
private def oneZ (A : SAlg k) : ((nzF k).obj (regS A).X).X (-((0 : ℕ) : ℤ)) :=
  (dgaIso N A).hom.f 0 (unitElt (dga N A))

private theorem cf_oneZ (A : SAlg k) : cf (regS A).X 0 rfl (oneZ N A) = (1 : A.obj (op ⦋0⦌)) := by
  refine ((N.model A).unit oneElt).trans ?_
  have h : unitScalar (k := k) oneElt = 1 := by
    change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).inv ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{u} k))).hom) (1 : k) = 1
    rw [Iso.inv_hom_id]
    rfl
  rw [h, map_one]

private theorem sum_shuffle_zero {V : Type*} [AddCommMonoid V] (p : ℕ) (F : Shuffle p 0 → V) :
    ∑ s, F s = F ⟨Finset.univ, by simp⟩ := by
  refine Fintype.sum_eq_single _ fun s hs => absurd (Subtype.ext ?_) hs
  exact (Finset.card_eq_iff_eq_univ s.1).1 (by rw [s.2]; simp)

private theorem inversions_univ (p : ℕ) :
    inversions (⟨Finset.univ, by simp⟩ : Shuffle p 0) = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => ?_)
  exact h.1 (Finset.mem_univ _)

private theorem leftProjection_univ (p : ℕ) :
    leftProjection (⟨Finset.univ, by simp⟩ : Shuffle p 0) = 𝟙 ⦋p⦌ := by
  ext i : 3
  refine Fin.ext ?_
  change (Finset.univ.filter fun j : Fin p => j.val < i.val).card = i.val
  rw [Fin.card_filter_val_lt]
  have h : i.val < p + 1 := i.2
  omega

/-- Acting on the unit. -/
private theorem nact_oneZ {n : ℤ} (r : (dga N A).X.X n) :
    (nact N (regS A)).f n (tmul (add_zero n) r (oneZ N A)) = (dgaIso N A).hom.f n r := by
  refine nz_ext fun p hp => ?_
  subst hp
  refine (cf_nact N (regS A) (q := 0) r (oneZ N A)).trans ?_
  rw [sum_shuffle_zero, inversions_univ, pow_zero, one_smul, leftProjection_univ, cf_oneZ]
  change A.map (𝟙 _) (acf N p rfl r) * (A.map _).hom 1 = acf N p rfl r
  rw [map_one, mul_one, A.map_id]
  rfl

/-- Pairing with the unit. -/
private theorem cf_npair_oneZ {P T : SMod A} (β : Pairing P (regS A) T) {n : ℤ} (p : ℕ)
    (h : -(p : ℤ) = n) (x : ((nzF k).obj P.X).X n) :
    cf T.X p h ((npair β N).f n (tmul (add_zero n) x (oneZ N A))) =
      β.map _ (cf P.X p h x) (1 : A.obj (op ⦋p⦌)) := by
  subst h
  refine (cf_npair β N (q := 0) x (oneZ N A)).trans ?_
  rw [sum_shuffle_zero, inversions_univ, pow_zero, one_smul, leftProjection_univ, cf_oneZ]
  change β.map _ (P.X.map (𝟙 _) (cf P.X p rfl x)) ((A.map _).hom 1) = _
  rw [map_one, P.X.map_id]
  rfl

end Unit

section Regular

/-- Values of a map out of a tensor product lie in a submodule as soon as they do on generators. -/
private theorem mem_of_tmul {X Y : Cochains k} {V : ModuleCat.{u} k} {n : ℤ}
    (φ : (Y ⊗ X).X n ⟶ V) (S : Submodule k V)
    (h : ∀ (a b : ℤ) (hab : a + b = n) (y : Y.X a) (x : X.X b), φ (tmul hab y x) ∈ S)
    (w : (Y ⊗ X).X n) : φ w ∈ S := by
  have h₁ : φ ≫ ModuleCat.ofHom S.mkQ = 0 := by
    apply hom_ext_degree
    intro a b hab y x
    exact (Submodule.Quotient.mk_eq_zero S).2 (h a b hab y x)
  exact (Submodule.Quotient.mk_eq_zero S).1 (ConcreteCategory.congr_hom h₁ w)

variable (N : ShuffleAlgebraFunctor k)

private theorem tensπ_surjective {D : DGAlgebra k} (Y X : DGMod D) (n : ℤ) :
    Function.Surjective ((tensπ Y X).f n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- Elements of the balanced tensor product, from one factor. -/
private def lam (Y : DGMod (dga N A)) (n : ℤ) : Y.X.X n →ₗ[k] (tens Y (nmod N (regS A))).X n :=
  ((tensπ Y (nmod N (regS A))).f n).hom.comp
    ((HomologicalComplex.ιTensorObj Y.X ((nzF k).obj (regS A).X) n 0 n (add_zero n)).hom.comp
      ((TensorProduct.mk k _ _).flip (oneZ N A)))

private theorem lam_apply (Y : DGMod (dga N A)) (n : ℤ) (y : Y.X.X n) :
    lam N Y n y = (tensπ Y (nmod N (regS A))).f n (tmul (add_zero n) y (oneZ N A)) := rfl

private theorem lam_surjective (Y : DGMod (dga N A)) (n : ℤ) : Function.Surjective (lam N Y n) := by
  intro t
  obtain ⟨w, rfl⟩ := tensπ_surjective Y (nmod N (regS A)) n t
  refine mem_of_tmul ((tensπ Y (nmod N (regS A))).f n) (LinearMap.range (lam N Y n)) ?_ w
  intro a b hab y x
  let r : (dga N A).X.X b := (dgaIso N A).inv.f b x
  have hr : x = (nmod N (regS A)).smul (add_zero b) r (oneZ N A) := by
    refine Eq.trans ?_ (nact_oneZ N r).symm
    change x = ((dgaIso N A).inv ≫ (dgaIso N A).hom).f b x
    rw [Iso.inv_hom_id]
    rfl
  have h := (balanced_iff (tensπ Y (nmod N (regS A)))).1 (tensπ_balance Y (nmod N (regS A)))
    a b 0 n b n hab (add_zero n) (add_zero b) hab y r (oneZ N A)
  rw [← hr] at h
  refine ⟨(a * b).negOnePow • Y.smul (by omega) r y, ?_⟩
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, lam_apply, h, smul_smul, Int.units_mul_self,
    one_smul]

variable {P : SMod A} {Y : DGMod (dga N A)} (c : DGMod.Hom Y (nmod N P))

/-- The unit isomorphism of the tensor product. -/
private def rhoS (P : SMod A) : P.X ⟶ (tensorS P (regS A)).X where
  app n := ModuleCat.ofHom
    { toFun := fun p => p ⊗ₜ[A.obj n] (1 : A.obj n)
      map_add' := fun p q => TensorProduct.add_tmul _ _ _
      map_smul' := fun r p => (TensorProduct.smul_tmul' _ _ _).symm }
  naturality m n f := by
    ext p
    change (P.X.map f p) ⊗ₜ[A.obj n] (1 : A.obj n) =
      (P.X.map f p) ⊗ₜ[A.obj n] ((A.map f).hom (1 : A.obj m))
    rw [map_one]

private theorem rhoS_bijective (P : SMod A) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((rhoS P).app n) :=
  (TensorProduct.rid (A.obj n) (P.X.obj n)).symm.bijective

private theorem kap_lam {n : ℤ} (y : Y.X.X n) :
    (kap N c (regS A)).f n (lam N Y n y) = ((nzF k).map (rhoS P)).f n (c.map.f n y) := by
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (tensπ_kap N c (regS A)) n)
    (tmul (add_zero n) y (oneZ N A))
  refine h₁.trans ?_
  change (npair (tensorP P (regS A)) N).f n ((c.map ▷ _).f n _) = _
  rw [whiskerRight_tmul]
  refine nz_ext fun p hp => ?_
  refine (cf_npair_oneZ N (tensorP P (regS A)) p hp _).trans ?_
  rw [cf_map]
  rfl

/-- The comparison for the unit module. -/
private theorem kap_regS_bijective (hc : IsIso c.map) (n : ℤ) :
    Function.Bijective ((kap N c (regS A)).f n) := by
  have h₁ : Function.Bijective (c.map.f n) := ConcreteCategory.bijective_of_isIso _
  have h₂ : Function.Bijective (((nzF k).map (rhoS P)).f n) := by
    have : ∀ m, IsIso ((rhoS P).app m) := fun m =>
      (ConcreteCategory.isIso_iff_bijective _).2 (rhoS_bijective P m)
    have : IsIso (rhoS P) := NatIso.isIso_of_isIso_app _
    exact ConcreteCategory.bijective_of_isIso _
  have h₃ : (kap N c (regS A)).f n ∘ lam N Y n = ((nzF k).map (rhoS P)).f n ∘ c.map.f n :=
    funext fun y => kap_lam N c y
  have h₄ : Function.Bijective ((kap N c (regS A)).f n ∘ lam N Y n) := h₃ ▸ h₂.comp h₁
  refine ⟨?_, h₄.2.of_comp⟩
  intro s t hst
  obtain ⟨x, rfl⟩ := lam_surjective N Y n s
  obtain ⟨y, rfl⟩ := lam_surjective N Y n t
  rw [h₄.1 hst]

end Regular

section Constant

variable (A) (I : Type u)

/-- The inclusion of a summand of a constant free module. -/
private def sumI (i : I) : LHom (regS A) (freeS A (cst I)) :=
  LHom.mk' (fun n => (Finsupp.lsingle i : A.obj n →ₗ[A.obj n] I →₀ A.obj n)) (fun g x =>
    (freeMap_single (A.map g).hom ((cst I).map g) i x).symm)

variable {I} in
private theorem freeMap_apply {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R]
    [Algebra k R'] (φ : R →ₐ[k] R') (x : I →₀ R) (i : I) :
    freeMap φ (id : I → I) x i = φ (x i) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, hx, hy]
  | single w b =>
    rw [freeMap_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · exact (map_zero φ).symm

/-- The projection to a summand of a constant free module. -/
private def sumP (i : I) : LHom (freeS A (cst I)) (regS A) :=
  LHom.mk' (fun n => (Finsupp.lapply i : (I →₀ A.obj n) →ₗ[A.obj n] A.obj n)) (fun {_ _} g x =>
    freeMap_apply (A.map g).hom x i)

variable {A I}

private theorem sum_sumI_sumP (n : SimplexCategoryᵒᵖ) (x : (freeS A (cst I)).X.obj n) :
    ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∑ i ∈ s, (sumI A I i).lin n ((sumP A I i).lin n x) = x := by
  let x' : I →₀ A.obj n := x
  refine ⟨x'.support, fun s hs => ?_⟩
  change ∑ i ∈ s, Finsupp.single i (x' i) = x'
  exact (Finsupp.sum_of_support_subset x' hs _ (fun _ _ => Finsupp.single_zero _)).symm.trans
    x'.sum_single

/-- The submodule of elements with finite decompositions. -/
private def decomp {V : Type*} [AddCommGroup V] [Module k V] (q : I → V →ₗ[k] V) :
    Submodule k V where
  carrier := {x | ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∑ i ∈ s, q i x = x}
  zero_mem' := ⟨∅, fun s _ => by simp⟩
  add_mem' := by
    classical
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun u hu => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs u (Finset.union_subset_left hu), ht u (Finset.union_subset_right hu)]
  smul_mem' := by
    rintro r x ⟨s, hs⟩
    refine ⟨s, fun u hu => ?_⟩
    simp only [map_smul, ← Finset.smul_sum]
    rw [hs u hu]

variable (N : ShuffleAlgebraFunctor k) {P : SMod A} {Y : DGMod (dga N A)}
  (c : DGMod.Hom Y (nmod N P))

private theorem nz_decomp {n : ℤ} (x : ((nzF k).obj (freeS A (cst I)).X).X n) :
    ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∑ i ∈ s, ((nzF k).map (sumI A I i).map).f n
      (((nzF k).map (sumP A I i).map).f n x) = x := by
  by_cases hn : 0 < n
  · have := ModuleCat.subsingleton_of_isZero (isZero_nzF (freeS A (cst I)).X hn)
    exact ⟨∅, fun s _ => Subsingleton.elim _ _⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, -(p : ℤ) = n := ⟨n.natAbs, by omega⟩
  obtain ⟨s₀, hs⟩ := sum_sumI_sumP (op ⦋p⦌) (cf (freeS A (cst I)).X p hp x)
  refine ⟨s₀, fun s hs' => cf_injective _ p hp ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hs s hs')
  rw [cf_map, cf_map]
  rfl

private theorem tens_decomp {n : ℤ} (t : (tens Y (nmod N (freeS A (cst I)))).X n) :
    ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∑ i ∈ s, (tensMap Y (lnHom N (sumI A I i))).f n
      ((tensMap Y (lnHom N (sumP A I i))).f n t) = t := by
  obtain ⟨w, rfl⟩ := tensπ_surjective Y (nmod N (freeS A (cst I))) n t
  let q : I → (tens Y (nmod N (freeS A (cst I)))).X n →ₗ[k]
      (tens Y (nmod N (freeS A (cst I)))).X n := fun i =>
    ((tensMap Y (lnHom N (sumP A I i))).f n ≫ (tensMap Y (lnHom N (sumI A I i))).f n).hom
  refine mem_of_tmul ((tensπ Y (nmod N (freeS A (cst I)))).f n) (decomp q) ?_ w
  intro a b hab y x
  obtain ⟨s₀, hs⟩ := nz_decomp x
  refine ⟨s₀, fun s hs' => ?_⟩
  have h₁ : ∀ {M M' : SMod A} (e : LHom M M') (x : ((nzF k).obj M.X).X b),
      (tensMap Y (lnHom N e)).f n ((tensπ Y (nmod N M)).f n (tmul hab y x)) =
        (tensπ Y (nmod N M')).f n (tmul hab y (((nzF k).map e.map).f b x)) := by
    intro M M' e x
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (tensπ_map Y (lnHom N e)) n) (tmul hab y x)
    refine h.trans ?_
    change (tensπ Y (nmod N M')).f n ((Y.X ◁ (lnHom N e).map).f n _) = _
    rw [whiskerLeft_tmul]
    rfl
  have h₂ : ∀ i, q i ((tensπ Y (nmod N (freeS A (cst I)))).f n (tmul hab y x)) =
      (tensπ Y (nmod N (freeS A (cst I)))).f n (tmul hab y (((nzF k).map (sumI A I i).map).f b
        (((nzF k).map (sumP A I i).map).f b x))) := fun i =>
    (congrArg ((tensMap Y (lnHom N (sumI A I i))).f n) (h₁ (sumP A I i) x)).trans (h₁ _ _)
  rw [Finset.sum_congr rfl fun i _ => h₂ i, ← map_sum]
  refine congrArg ((tensπ Y (nmod N (freeS A (cst I)))).f n) ?_
  have h₃ : ∀ z, tmul hab y z = (HomologicalComplex.ιTensorObj Y.X
    ((nzF k).obj (freeS A (cst I)).X) a b n hab).hom (TensorProduct.mk k _ _ y z) := fun _ => rfl
  conv_rhs => rw [← hs s hs', h₃, map_sum, map_sum]
  rfl

private theorem tensor_decomp {n : ℤ} (w : ((nzF k).obj (tensorS P (freeS A (cst I))).X).X n) :
    ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∑ i ∈ s, ((nzF k).map (tensorMap P (sumI A I i)).map).f n
      (((nzF k).map (tensorMap P (sumP A I i)).map).f n w) = w := by
  by_cases hn : 0 < n
  · have := ModuleCat.subsingleton_of_isZero (isZero_nzF (tensorS P (freeS A (cst I))).X hn)
    exact ⟨∅, fun s _ => Subsingleton.elim _ _⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, -(p : ℤ) = n := ⟨n.natAbs, by omega⟩
  have key : ∀ v : P.X.obj (op ⦋p⦌) ⊗[A.obj (op ⦋p⦌)] (freeS A (cst I)).X.obj (op ⦋p⦌),
      ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s →
        ∑ i ∈ s, LinearMap.lTensor (P.X.obj (op ⦋p⦌)) ((sumI A I i).lin (op ⦋p⦌))
          (LinearMap.lTensor (P.X.obj (op ⦋p⦌)) ((sumP A I i).lin (op ⦋p⦌)) v) = v := by
    classical
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨s₀, hs⟩ := sum_sumI_sumP (op ⦋p⦌) x
      refine ⟨s₀, fun s hs' => ?_⟩
      simp only [LinearMap.lTensor_tmul]
      rw [← TensorProduct.tmul_sum, hs s hs']
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun u hu => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs u (Finset.union_subset_left hu), ht u (Finset.union_subset_right hu)]
  obtain ⟨s₀, hs⟩ := key (cf (tensorS P (freeS A (cst I))).X p hp w)
  refine ⟨s₀, fun s hs' => cf_injective _ p hp ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hs s hs')
  rw [cf_map, cf_map]
  rfl

private theorem kap_apply {M M' : SMod A} (e : LHom M M') {n : ℤ} (t : (tens Y (nmod N M)).X n) :
    (kap N c M').f n ((tensMap Y (lnHom N e)).f n t) =
      ((nzF k).map (tensorMap P e).map).f n ((kap N c M).f n t) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kap_naturality N c e) n) t

/-- The comparison for constant free modules. -/
private theorem kap_cst_bijective (hc : IsIso c.map) (n : ℤ) :
    Function.Bijective ((kap N c (freeS A (cst I))).f n) := by
  have hr := kap_regS_bijective N c hc n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨s, hs⟩ := tens_decomp N (Y := Y) t
    rw [← hs s subset_rfl]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : (tensMap Y (lnHom N (sumP A I i))).f n t = 0 := by
      apply hr.1
      rw [kap_apply, ht, map_zero, map_zero]
    rw [h, map_zero]
  · intro w
    obtain ⟨s, hs⟩ := tensor_decomp (P := P) w
    choose t ht using fun i => hr.2 (((nzF k).map (tensorMap P (sumP A I i)).map).f n w)
    refine ⟨∑ i ∈ s, (tensMap Y (lnHom N (sumI A I i))).f n (t i), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hs s subset_rfl)
    rw [kap_apply, ht]

end Constant

section Main

variable (N : ShuffleAlgebraFunctor k) {P : SMod A}
  (C : RightModule k (algebraCategory (dga N A))) (hC : IsCofibrantModule C)
  (c : DGMod.Hom (ofRight C) (nmod N P)) (hc : IsIso c.map)
  (hP : ∀ n, Module.Flat (A.obj n) (P.X.obj n))

include hC hc hP in
-- For a cofibrant model `C` of the normalized complex of a termwise flat simplicial module `P`,
-- the balanced tensor product with a normalized module computes the normalized tensor product.
theorem kap_quasiIso (M : SMod A) : QuasiIso (kap N c M) := by
  refine kap_quasiIso_of_covers N C hC c hP (fun M => ?_) (fun n hn => ?_) M
  · refine ⟨freeS A (cov M), covE M, covE_surjective M, kap_cov N C hC c M ?_⟩
    have : ∀ n, IsIso ((kap N c (freeS A (cst (covI M)))).f n) := fun n =>
      (ConcreteCategory.isIso_iff_bijective _).2 (kap_cst_bijective N c hc n)
    have : IsIso (kap N c (freeS A (cst (covI M)))) := HomologicalComplex.Hom.isIso_of_components _
    infer_instance
  · exact (isZero_nzF P.X hn).of_iso (asIso (c.map.f n))

end Main

end FreeModules

end MathlibExt.AlgebraicGeometry.NormalizedModuleTensor
