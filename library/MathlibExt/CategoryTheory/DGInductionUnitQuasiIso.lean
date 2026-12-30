/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleAcyclicHom
public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
public import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# The unit of induction along a quasi-fully faithful DG functor

Let `f : C ⟶ D` be a DG functor over an arbitrary commutative ground ring. If `f` is a
quasi-isomorphism on the Hom complexes out of an object `z` of `C`, then for every cofibrant right
DG module `M` over `C` the unit from `M` to the restriction of its extension along `f` is a
quasi-isomorphism at `z`. The extension is any `ExtensionModel`, normalized by its enriched
adjunction with the restriction; no flatness of the Hom complexes is assumed.

The statement is derived here for these models. For extension and restriction along a DG functor
see B. Keller, *Deriving DG categories*, §6 (not read; unverified).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.CategoryTheory.DGInductionUnitQuasiIso

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open CochainComplex CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k]

/-- The right DG module `y ↦ Hom_k(C(z, y), W)`. -/
def coinduced {C : DGCat k} (z : C) (W : Cochains k) : RightModule k C :=
  ⟨(EnrichedFunctor.op (V := Cochains k) (cochainCorepresentable z)).comp (Cochains k)
    (dgRepresentable k W)⟩

/-- An element of a value of `coinduced z W`, as a cochain. -/
abbrev Dual {C : DGCat k} (z : C) (W : Cochains k) (y : C) (i : ℤ) :=
  Cochain (dgHomComplex k z y) W i

theorem corepresentable_dgMap {C : DGCat k} (z : C) {y y' : C} {p : ℤ} (f : DGHom k p y' y) :
    (cochainCorepresentable z).dgMap p f = dgPostcomp k (op z) p f :=
  EnrichedFunctor.dgMap_ofDGMap (C := C) (D := Cochains k) (fun y => dgHomComplex k z y)
    (fun {a b} n => dgPostcomp k (op z) (X := a) (X' := b) n)
    (fun _n f => dgPostcomp_dgDifferential k (op z) f)
    (fun y => dgPostcomp_dgId k (op z) y)
    (fun a b h => dgPostcomp_dgComp k (op z) a b h) p f

theorem coinduced_dgMap {C : DGCat k} (z : C) (W : Cochains k) {y y' : C} {p : ℤ}
    (f : DGHom k p y' y) :
    (coinduced z W).toEnrichedFunctor.dgMap p (X := op y) (Y := op y') f =
      dgPrecomp (C := Cochains k) k W p (dgPostcomp k (op z) p f) := by
  refine (EnrichedFunctor.comp_dgMap (EnrichedFunctor.op (V := Cochains k)
    (cochainCorepresentable z)) (dgRepresentable k W) (X := op y) (Y := op y') f).trans ?_
  rw [EnrichedFunctor.op_dgMap, corepresentable_dgMap]
  exact dgRepresentable_dgMap (C := Cochains k) k W _

theorem coinduced_dgMap_v {C : DGCat k} (z : C) (W : Cochains k) {y y' : C} {p : ℤ}
    (f : DGHom k p y' y) (i j : ℤ) (h : i + p = j) (ξ : Dual z W y i) (s t : ℤ) (hs : s + j = t)
    (g : DGHom k s z y') :
    (((coinduced z W).toEnrichedFunctor.dgMap p (X := op y) (Y := op y') f :
      Cochain (dgHomComplex k (dgHomComplex k z y) W) (dgHomComplex k (dgHomComplex k z y') W)
        p).v i j h ξ : Dual z W y' j).v s t hs g =
      (p * (i + s)).negOnePow • ξ.v (s + p) t (by omega) (dgComp k g f rfl) := by
  have e₁ : (((coinduced z W).toEnrichedFunctor.dgMap p (X := op y) (Y := op y') f :
      Cochain (dgHomComplex k (dgHomComplex k z y) W) (dgHomComplex k (dgHomComplex k z y') W)
        p).v i j h ξ : Dual z W y' j) =
      dgComp (C := Cochains k) k (dgPostcomp k (op z) p f) ξ (by omega) := by
    rw [coinduced_dgMap]
    exact dgPrecomp_v (C := Cochains k) k W _ i j h ξ
  rw [e₁]
  refine (congrArg (fun q => ModuleCat.Hom.hom q g)
    (dgComp_v k _ ξ _ s (s + p) t rfl (by omega))).trans ?_
  change (p * i).negOnePow • ξ.v (s + p) t (by omega) ((dgPostcomp k (op z) p f :
    Cochain _ _ p).v s (s + p) rfl g) = _
  erw [dgPostcomp_v k z f s (s + p) rfl g]
  rw [map_zsmul_unit, smul_smul, ← Int.negOnePow_add]
  congr 2
  ring

section Action

variable {C : DGCat k} (V : RightModule k C)

/-- The action of a right DG module on elements, bilinear in the arrow and the element. -/
def act {y z : C} {s i j : ℤ} (h : i + s = j) :
    DGHom k s z y →ₗ[k] (V.toEnrichedFunctor.obj (op y)).X i →ₗ[k]
      (V.toEnrichedFunctor.obj (op z)).X j where
  toFun g := ((V.toEnrichedFunctor.dgMap s (X := op y) (Y := op z) g : Cochain _ _ s).v i j h).hom
  map_add' g g' := by rw [map_add]; rfl
  map_smul' r g := by rw [map_smul]; rfl

theorem act_apply {y z : C} {s i j : ℤ} (h : i + s = j) (g : DGHom k s z y)
    (v : (V.toEnrichedFunctor.obj (op y)).X i) : act V h g v =
      (V.toEnrichedFunctor.dgMap s (X := op y) (Y := op z) g : Cochain _ _ s).v i j h v := rfl

theorem act_dgComp {x y z : C} {p s q i j l : ℤ} (f : DGHom k p y x) (g : DGHom k s z y)
    (e : s + p = q) (h : i + p = j) (h' : j + s = l) (v : (V.toEnrichedFunctor.obj (op x)).X i) :
    act V (show i + q = l by omega) (dgComp k g f e) v = act V h' g (act V h f v) :=
  dgMap_dgComp_v_apply x V.toEnrichedFunctor g f e v j l h (by omega)

theorem act_dgId {y : C} {i : ℤ} (v : (V.toEnrichedFunctor.obj (op y)).X i) :
    act V (add_zero i) (dgId k y) v = v := by
  rw [act_apply, ← dgId_op, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
  rfl

theorem d_act {y z : C} {s i j : ℤ} (h : i + s = j) (g : DGHom k s z y)
    (v : (V.toEnrichedFunctor.obj (op y)).X i) :
    (V.toEnrichedFunctor.obj (op z)).d j (j + 1) (act V h g v) =
      act V (show i + (s + 1) = j + 1 by omega) (dgDifferential k s g) v +
        s.negOnePow • act V (show i + 1 + s = j + 1 by omega) g
          ((V.toEnrichedFunctor.obj (op y)).d i (i + 1) v) := by
  have e : act V (show i + (s + 1) = j + 1 by omega) (dgDifferential k s g) v =
      (V.toEnrichedFunctor.obj (op z)).d j (j + 1) (act V h g v) +
        (s + 1).negOnePow • act V (show i + 1 + s = j + 1 by omega) g
          ((V.toEnrichedFunctor.obj (op y)).d i (i + 1) v) := by
    have e₀ := V.toEnrichedFunctor.dgMap_dgDifferential (X := op y) (Y := op z) g
    rw [dgDifferential_op] at e₀
    rw [act_apply, e₀, dgDifferential_linearHomComplex,
      δ_v s (s + 1) rfl _ i (j + 1) (by omega) j (i + 1) (by omega) rfl]
    rfl
  rw [e, Int.negOnePow_succ, Units.neg_smul, add_assoc, neg_add_cancel, add_zero]

end Action

/-- The cochain `g ↦ (-1)^{|g| i} λ(V(g) v)` on `C(z, y)` for `v ∈ V(y)^i`. -/
def pairing {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C) {n : ℤ}
    (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) (y : C) {i j : ℤ} (h : i + n = j) :
    (V.toEnrichedFunctor.obj (op y)).X i →ₗ[k] Dual z W y j where
  toFun v := Cochain.mk fun s t hs => ModuleCat.ofHom
    ((s * i).negOnePow • ((l : Cochain _ _ n).v (i + s) t (by omega)).hom ∘ₗ
      (act V (rfl : i + s = i + s)).flip v)
  map_add' v w := by
    refine Cochain.ext _ _ fun s t hs => ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    change (s * i).negOnePow • (l : Cochain _ _ n).v (i + s) t _ (act V _ g (v + w)) =
      (s * i).negOnePow • (l : Cochain _ _ n).v (i + s) t _ (act V _ g v) +
      (s * i).negOnePow • (l : Cochain _ _ n).v (i + s) t _ (act V _ g w)
    rw [map_add, map_add, smul_add]
  map_smul' r v := by
    refine Cochain.ext _ _ fun s t hs => ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    change (s * i).negOnePow • (l : Cochain _ _ n).v (i + s) t _ (act V _ g (r • v)) =
      r • (s * i).negOnePow • (l : Cochain _ _ n).v (i + s) t _ (act V _ g v)
    rw [map_smul, map_smul, smul_comm]

theorem pairing_v {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C) {n : ℤ}
    (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) (y : C) {i j : ℤ} (h : i + n = j)
    (v : (V.toEnrichedFunctor.obj (op y)).X i) (s t m : ℤ) (hs : s + j = t) (hm : i + s = m)
    (g : DGHom k s z y) : (pairing z W V l y h v).v s t hs g =
      (s * i).negOnePow • (l : Cochain _ _ n).v m t (by omega) (act V hm g v) := by
  subst hm; rfl

theorem dual_ext {C : DGCat k} {z : C} {W : Cochains k} {y : C} {i : ℤ} {a b : Dual z W y i}
    (h : ∀ (s t : ℤ) (hs : s + i = t) (g : DGHom k s z y), a.v s t hs g = b.v s t hs g) : a = b :=
  Cochain.ext _ _ fun s t hs => ModuleCat.hom_ext (LinearMap.ext fun g => h s t hs g)

theorem dual_smul_v {C : DGCat k} {z : C} {W : Cochains k} {y : C} {i : ℤ} (e : ℤˣ)
    (a : Dual z W y i) (s t : ℤ) (hs : s + i = t) (g : DGHom k s z y) :
    (e • a).v s t hs g = e • a.v s t hs g := by
  rw [Cochain.units_smul_v]; rfl

/-- The homogeneous map `V ⟶ coinduced z W` of a homogeneous cochain `V(z) ⟶ W`. -/
def coinducedHom {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C) {n : ℤ}
    (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) : DGHom k n V (coinduced z W) :=
  homMk (fun y => (Cochain.mk fun i j h => ModuleCat.ofHom (pairing z W V l y.unop h) :
      Cochain (V.toEnrichedFunctor.obj y) (dgHomComplex k (dgHomComplex k z y.unop) W) n)) (by
    rw [isNatural_iff_v]
    intro x y p f i j i' j' h h' h₁ h₂
    refine ModuleCat.hom_ext (LinearMap.ext fun v => dual_ext fun s t hs g => ?_)
    refine (pairing_v z W V l y.unop h' (act V h f v) s t (i + p + s) hs (by omega) g).trans ?_
    refine Eq.trans ?_ (dual_smul_v _ _ s t hs g).symm
    refine Eq.trans ?_ (congrArg ((p * n).negOnePow • ·) (coinduced_dgMap_v z W (y := x.unop)
      (y' := y.unop) f i' j' h₂ (pairing z W V l x.unop h₁ v) s t hs g)).symm
    rw [pairing_v z W V l x.unop h₁ v (s + p) t (i + p + s) (by omega) (by omega),
      act_dgComp V f g rfl h (by omega), smul_smul, smul_smul, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    subst h h₁
    refine ⟨-(p * n) - p * i, by ring⟩)

theorem coinducedHom_v {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C) {n : ℤ}
    (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) (y : Cᵒᵖ) (i j : ℤ) (h : i + n = j) :
    (DGFunctor.dgApp k n y (coinducedHom z W V l) : Cochain (V.toEnrichedFunctor.obj y)
      (dgHomComplex k (dgHomComplex k z y.unop) W) n).v i j h =
        ModuleCat.ofHom (pairing z W V l y.unop h) := by
  rw [coinducedHom, dgApp_homMk]
  rfl

theorem dgDifferential_coinducedHom {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C)
    {n : ℤ} (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) :
    dgDifferential k n (coinducedHom z W V l) =
      coinducedHom z W V (dgDifferential k n l) := by
  refine hom_ext_v fun y i j hij => ?_
  rw [dgDifferential_v _ y i j (i + n) (i + 1) hij rfl rfl, coinducedHom_v, coinducedHom_v,
    coinducedHom_v]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => dual_ext fun s t hs g => ?_)
  change (δ (i + n) j (pairing z W V l y.unop rfl v) + (n + 1).negOnePow • pairing z W V l y.unop
      (by omega : i + 1 + n = j) ((V.toEnrichedFunctor.obj y).d i (i + 1) v)).v s t hs g = _
  subst hij
  obtain rfl : t = i + s + n + 1 := by omega
  rw [Cochain.add_v,
    δ_v (i + n) (i + (n + 1)) (by omega) _ s (i + s + n + 1) hs (i + s + n) (s + 1) (by omega) rfl]
  change W.d (i + s + n) (i + s + n + 1)
        ((pairing z W V l y.unop rfl v).v s (i + s + n) (by omega) g) +
      (i + (n + 1)).negOnePow • (pairing z W V l y.unop rfl v).v (s + 1) (i + s + n + 1)
        (by omega) (dgDifferential k s g) +
      ((n + 1).negOnePow • pairing z W V l y.unop (by omega : i + 1 + n = i + (n + 1))
        ((V.toEnrichedFunctor.obj y).d i (i + 1) v)).v s (i + s + n + 1) hs g =
    (pairing z W V (dgDifferential k n l) y.unop rfl v).v s (i + s + n + 1) hs g
  rw [dual_smul_v, pairing_v z W V l y.unop rfl v s _ (i + s) _ rfl g,
    pairing_v z W V l y.unop rfl v (s + 1) _ (i + s + 1) _ (by omega) _,
    pairing_v z W V l y.unop _ _ s _ (i + s + 1) _ (by omega) g,
    pairing_v z W V _ y.unop rfl v s _ (i + s) _ rfl g, dgDifferential_linearHomComplex,
    δ_v n (n + 1) rfl _ (i + s) _ (by omega) (i + s + n) (i + s + 1) (by omega) rfl]
  change _ = (s * i).negOnePow • (W.d (i + s + n) (i + s + n + 1)
    ((l : Cochain _ _ n).v (i + s) (i + s + n) rfl (act V rfl g v)) +
      (n + 1).negOnePow • (l : Cochain _ _ n).v (i + s + 1) (i + s + n + 1) (by omega)
        ((V.toEnrichedFunctor.obj (op z)).d (i + s) (i + s + 1) (act V rfl g v)))
  rw [d_act V rfl g v]
  simp only [map_add, map_zsmul_unit, smul_add, smul_smul, ← Int.negOnePow_add]
  refine (add_assoc _ _ _).trans ?_
  congr 2
  · congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨i, by ring⟩
  · congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨0, by ring⟩

theorem coinducedHom_zero {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C) {n : ℤ} :
    coinducedHom z W V (0 : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) = 0 := by
  refine hom_ext_v fun y i j h => ModuleCat.hom_ext (LinearMap.ext fun v => dual_ext
    fun s t hs g => ?_)
  rw [coinducedHom_v, zero_app_v]
  refine (pairing_v z W V 0 y.unop h v s t (i + s) hs rfl g).trans ?_
  exact smul_zero _

/-- Evaluation at the identity, a closed cochain `Hom(C(z, z), W) ⟶ W` of degree zero. -/
def evalId {C : DGCat k} (z : C) (W : Cochains k) :
    DGHom k 0 (dgHomComplex k (dgHomComplex k z z) W) W :=
  (Cochain.mk fun i j h => ModuleCat.ofHom
    { toFun ξ := (ξ : Dual z W z i).v 0 j (by omega) (dgId k z)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } : Cochain (dgHomComplex k (dgHomComplex k z z) W) W 0)

theorem evalId_v {C : DGCat k} (z : C) (W : Cochains k) (i j : ℤ) (h : i + 0 = j)
    (ξ : Dual z W z i) : (evalId z W : Cochain _ _ 0).v i j h ξ =
      ξ.v 0 j (by omega) (dgId k z) := rfl

theorem dgDifferential_evalId {C : DGCat k} (z : C) (W : Cochains k) :
    dgDifferential k 0 (evalId z W) = 0 := by
  rw [dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
  obtain rfl : j = i + 1 := by omega
  rw [δ_v 0 (0 + 1) rfl _ i (i + 1) hij i (i + 1) (by omega) rfl]
  change W.d i (i + 1) ((ξ : Dual z W z i).v 0 i (zero_add i) (dgId k z)) +
    (0 + 1 : ℤ).negOnePow • (δ i (i + 1) (ξ : Dual z W z i)).v 0 (i + 1) (zero_add _)
      (dgId k z) = 0
  have e := δ_v_apply_of_d_eq_zero (ξ : Dual z W z i) (m := i + 1) (zero_add i) (zero_add _)
    (dgDifferential_dgId k z)
  refine (congrArg (W.d i (i + 1) ((ξ : Dual z W z i).v 0 i (zero_add i) (dgId k z)) +
    (0 + 1 : ℤ).negOnePow • ·) e).trans ?_
  rw [zero_add, Int.negOnePow_one, Units.neg_smul, one_smul]
  exact add_neg_cancel _

/-- Evaluation of `coinducedHom` at the identity gives back the cochain. -/
theorem coinducedHom_evalId {C : DGCat k} (z : C) (W : Cochains k) (V : RightModule k C) {n : ℤ}
    (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) :
    dgComp k (DGFunctor.dgApp k n (op z) (coinducedHom z W V l)) (evalId z W) (add_zero n) = l := by
  refine Cochain.ext _ _ fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [dgComp_v k _ _ (add_zero n) i j j hij (add_zero j), coinducedHom_v, mul_zero,
    Int.negOnePow_zero, one_smul]
  change (pairing z W V l z hij v).v 0 j (zero_add j) (dgId k z) = (l : Cochain _ _ n).v i j hij v
  rw [pairing_v z W V l z hij v 0 j i (zero_add j) (add_zero i), act_dgId, zero_mul,
    Int.negOnePow_zero, one_smul]

section Restriction

variable {C D : DGCat k} (f : C ⟶ D) (z : C) (W : Cochains k)

theorem restrictModule_dgMap (V : RightModule k D) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) :
    (restrictModule f V).toEnrichedFunctor.dgMap p a =
      V.toEnrichedFunctor.dgMap p (X := op (f.obj x.unop)) (Y := op (f.obj y.unop))
        (f.dgMap p a) := by
  refine (EnrichedFunctor.comp_dgMap (EnrichedFunctor.op (V := Cochains k) f)
    V.toEnrichedFunctor a).trans ?_
  rw [EnrichedFunctor.op_dgMap]
  rfl

theorem precomp_apply {F G : Cochains k} (φ : F ⟶ G) (W : Cochains k) (i : ℤ)
    (ξ : Cochain G W i) (s t : ℤ) (hs : s + i = t) (g : F.X s) :
    ((linearHomComplexPrecomp k φ W).f i ξ : Cochain F W i).v s t hs g =
      ξ.v s t hs (φ.f s g) := by
  have e : ((linearHomComplexPrecomp k φ W).f i ξ : Cochain F W i) =
    (Cochain.ofHom φ).comp ξ (zero_add i) := linearHomComplexPrecomp_f_apply φ W i ξ
  rw [e, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  rfl

/-- Precomposition with the Hom maps of a DG functor `f`, as a map from the restriction of
`coinduced (f z) W` to `coinduced z W`. -/
def coinducedRestrictHom : DGHom k 0 (restrictModule f (coinduced (f.obj z) W)) (coinduced z W) :=
  homMk (fun y => (Cochain.ofHom (linearHomComplexPrecomp k (f.map z y.unop) W) :
    DGHom k 0 (dgHomComplex k (dgHomComplex k (f.obj z) (f.obj y.unop)) W)
      (dgHomComplex k (dgHomComplex k z y.unop) W))) (by
    rw [isNatural_iff_v]
    intro x y p a i j i' j' h h' h₁ h₂
    obtain rfl : i' = i := by omega
    obtain rfl : j' = j := by omega
    refine ModuleCat.hom_ext (LinearMap.ext fun ξ => dual_ext fun s t hs g => ?_)
    rw [Cochain.ofHom_v, Cochain.ofHom_v, restrictModule_dgMap, mul_zero, Int.negOnePow_zero,
      one_smul]
    refine (precomp_apply (f.map z y.unop) W j' _ s t hs g).trans ?_
    refine Eq.trans ?_ (coinduced_dgMap_v z W (y := x.unop) (y' := y.unop) a i' j' h
      ((linearHomComplexPrecomp k (f.map z x.unop) W).f i' ξ) s t hs g).symm
    rw [precomp_apply, ← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]
    refine (coinduced_dgMap_v (f.obj z) W (f.dgMap p (X := y.unop) (Y := x.unop) a) i' j' h ξ
      s t hs (f.dgMap s g)).trans ?_
    rw [f.dgMap_dgComp])

theorem coinducedRestrictHom_v (y : Cᵒᵖ) (i : ℤ) (ξ : Dual (f.obj z) W (f.obj y.unop) i)
    (s t : ℤ) (hs : s + i = t) (g : DGHom k s z y.unop) :
    ((DGFunctor.dgApp k 0 y (coinducedRestrictHom f z W) :
      Cochain (dgHomComplex k (dgHomComplex k (f.obj z) (f.obj y.unop)) W)
        (dgHomComplex k (dgHomComplex k z y.unop) W) 0).v i i (add_zero i) ξ :
          Dual z W y.unop i).v s t hs g = ξ.v s t hs (f.dgMap s g) := by
  rw [coinducedRestrictHom, dgApp_homMk, Cochain.ofHom_v]
  exact (precomp_apply (f.map z y.unop) W i ξ s t hs g).trans (by rw [EnrichedFunctor.dgMap_apply])

theorem dgDifferential_coinducedRestrictHom :
    dgDifferential k 0 (coinducedRestrictHom f z W) = 0 := by
  refine DGFunctor.dgHom_ext k fun y => ?_
  rw [DGFunctor.dgApp_dgDifferential, coinducedRestrictHom, dgApp_homMk, map_zero,
    dgDifferential_linearHomComplex]
  exact δ_ofHom _

/-- The restriction map of `coinducedRestrictHom`, as a morphism. -/
def coinducedRestrict : restrictModule f (coinduced (f.obj z) W) ⟶ coinduced z W :=
  ofCycle _ (dgDifferential_coinducedRestrictHom f z W)

theorem moduleComponent_coinducedRestrict (y : Cᵒᵖ) :
    moduleComponent (coinducedRestrict f z W) y =
      linearHomComplexPrecomp k (f.map z y.unop) W := by
  ext1 i
  rw [moduleComponent_f_eq, coinducedRestrict, moduleCycle_ofCycle, coinducedRestrictHom,
    dgApp_homMk]
  exact Cochain.ofHom_v _ _

/-- Restriction of a homogeneous map along `f`, componentwise. -/
def restrictHom {V V' : RightModule k D} {n : ℤ} (a : DGHom k n V V') :
    DGHom k n (restrictModule f V) (restrictModule f V') :=
  (enriched_dg_module_restriction k C D f).functor.dgMap n a

theorem dgApp_restrictHom {V V' : RightModule k D} {n : ℤ} (a : DGHom k n V V') (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (restrictHom f a) = DGFunctor.dgApp k n (op (f.obj x.unop)) a :=
  eq_of_heq ((enriched_dg_module_restriction k C D f).component_eq V V' n a x)

/-- The naturality of `coinducedHom` along a closed map `u : M ⟶ f^* L`. -/
theorem comp_coinducedRestrictHom {M : RightModule k C} {L : RightModule k D}
    (u : DGHom k 0 M (restrictModule f L)) {n : ℤ}
    (l : DGHom k n (L.toEnrichedFunctor.obj (op (f.obj z))) W) :
    dgComp k (dgComp k u (restrictHom f (coinducedHom (f.obj z) W L l)) (zero_add n))
        (coinducedRestrictHom f z W) (add_zero n) =
      coinducedHom z W M (dgComp k (DGFunctor.dgApp k 0 (op z) u) l (zero_add n)) := by
  refine hom_ext_v fun y i j hij => ModuleCat.hom_ext (LinearMap.ext fun v => dual_ext
    fun s t hs g => ?_)
  rw [dgComp_app_v _ _ _ y i j j hij (add_zero j), dgComp_app_v _ _ _ y i i j (add_zero i) hij,
    dgApp_restrictHom, coinducedHom_v, coinducedHom_v]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  refine (coinducedRestrictHom_v f z W y j (pairing (f.obj z) W L l (f.obj y.unop) hij
    ((DGFunctor.dgApp k 0 y u : Cochain _ _ 0).v i i (add_zero i) v)) s t hs g).trans ?_
  rw [pairing_v _ _ _ _ _ _ _ s t (i + s) hs rfl]
  refine Eq.trans ?_ (pairing_v z W M _ y.unop hij v s t (i + s) hs rfl g).symm
  rw [dgComp_v k _ _ (zero_add n) (i + s) (i + s) t (add_zero _) (by omega)]
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  congr 1
  change _ = (l : Cochain _ _ n).v (i + s) t _ ((DGFunctor.dgApp k 0 (op z) u :
    Cochain _ _ 0).v (i + s) (i + s) (add_zero _) (act M rfl g v))
  congr 1
  have e := natural_v u y (op z) s g i (i + s) i (i + s) rfl (add_zero _) (add_zero _) rfl
  rw [mul_zero, Int.negOnePow_zero, one_smul, restrictModule_dgMap] at e
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) v).symm

end Restriction

section Unit

variable {C D : DGCat k} (f : C ⟶ D) {M : RightModule k C} {L : RightModule k D}
  (u : M ⟶ restrictModule f L)

theorem restrictHom_d {V V' : RightModule k D} {n : ℤ} (a : DGHom k n V V') :
    restrictHom f (dgDifferential k n a) = dgDifferential k n (restrictHom f a) :=
  (enriched_dg_module_restriction k C D f).functor.dgMap_dgDifferential a

/-- Composition of the restriction of a homogeneous map with `u`. -/
def adj {N : RightModule k D} {n : ℤ} (a : DGHom k n L N) : DGHom k n M (restrictModule f N) :=
  dgComp k (moduleCycle u) (restrictHom f a) (zero_add n)

theorem d_moduleCycle (n : ℤ) (hn : 0 + 1 = n) :
    ((dgHomComplex k M (restrictModule f L)).d 0 n).hom (moduleCycle u) = 0 := by
  subst hn; exact dgDifferential_moduleCycle u

theorem adj_d {N : RightModule k D} {n n' : ℤ} (h : n + 1 = n') (a : DGHom k n L N) :
    adj f u (((dgHomComplex k L N).d n n').hom a) =
      ((dgHomComplex k M (restrictModule f N)).d n n').hom (adj f u a) := by
  subst h
  rw [adj, adj, dgHomComplex_d_dgComp k rfl rfl rfl, d_moduleCycle f u _ rfl, zero_dgComp,
    zero_add, Int.negOnePow_zero, one_smul, restrictHom_d]

theorem adj_zero {N : RightModule k D} {n : ℤ} : adj f u (0 : DGHom k n L N) = 0 := by
  rw [adj, restrictHom, map_zero, dgComp_zero]

variable (z : C) (W : Cochains k)

/-- The cochain `V(z) ⟶ W` of a homogeneous map `V ⟶ coinduced z W`. -/
def ev {V : RightModule k C} {n : ℤ} : DGHom k n V (coinduced z W) →ₗ[k]
    DGHom k n (V.toEnrichedFunctor.obj (op z)) W where
  toFun a := dgComp k (DGFunctor.dgApp k n (op z) a) (evalId z W) (add_zero n)
  map_add' a b := by rw [map_add]; exact add_dgComp k _ _ _ _
  map_smul' r a := by rw [map_smul]; exact smul_dgComp k _ _ _ _

theorem ev_apply {V : RightModule k C} {n : ℤ} (a : DGHom k n V (coinduced z W)) :
    ev z W a = dgComp k (DGFunctor.dgApp k n (op z) a) (evalId z W) (add_zero n) := rfl

theorem ev_d {V : RightModule k C} {n n' : ℤ} (h : n + 1 = n') (a : DGHom k n V (coinduced z W)) :
    ev z W (((dgHomComplex k V (coinduced z W)).d n n').hom a) =
      ((dgHomComplex k (V.toEnrichedFunctor.obj (op z)) W).d n n').hom (ev z W a) := by
  subst h
  refine Eq.trans ?_ (dgDifferential_dgComp k (DGFunctor.dgApp k n (op z) a) (evalId z W)
    (add_zero n)).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl
    (congrArg (fun q => n.negOnePow • dgComp k (DGFunctor.dgApp k n (op z) a) q rfl)
      (dgDifferential_evalId z W)).symm)
  rw [ev_apply, DGFunctor.dgApp_dgDifferential]
  refine (add_zero _).symm.trans (congrArg₂ (· + ·) rfl ?_)
  exact ((congrArg (n.negOnePow • ·) (dgComp_zero k _ _)).trans (smul_zero _)).symm

theorem coinducedRestrictHom_evalId :
    dgComp k (DGFunctor.dgApp k 0 (op z) (coinducedRestrictHom f z W)) (evalId z W)
      (add_zero 0) = evalId (f.obj z) W := by
  refine Cochain.ext _ _ fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
  obtain rfl : j = i := by omega
  rw [dgComp_v k _ _ (add_zero 0) j j j (add_zero j) hij, mul_zero, Int.negOnePow_zero, one_smul]
  refine (coinducedRestrictHom_v f z W (op z) j ξ 0 j (zero_add j) (dgId k z)).trans ?_
  rw [f.dgMap_dgId]
  rfl

theorem ev_adj {n : ℤ} (a : DGHom k n L (coinduced (f.obj z) W)) :
    dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) (ev (f.obj z) W a) (zero_add n) =
      ev z W (dgComp k (adj f u a) (coinducedRestrictHom f z W) (add_zero n)) := by
  rw [ev_apply, ev_apply, DGFunctor.dgApp_dgComp]
  refine Eq.trans ?_ (dgComp_assoc k _ _ _ (add_zero n) (add_zero 0) (by omega)).symm
  refine Eq.trans ?_ (congrArg₂ (fun p q => dgComp k p q (add_zero n)) rfl
    (coinducedRestrictHom_evalId f z W).symm)
  rw [adj, DGFunctor.dgApp_dgComp, dgApp_restrictHom]
  exact (dgComp_assoc k _ _ _ (zero_add n) (add_zero n) (by omega)).symm

variable [W.IsKInjective] (hM : IsCofibrantModule M)
  (hu : ∀ (N : RightModule k D) (n : ℤ), Function.Bijective (adj (N := N) (n := n) f u))
  (hz : ∀ y : C, QuasiIso (f.map z y))

include hM hu hz

omit hM hu in
theorem acyclic_cone : Acyclic (coneModule (coinducedRestrict f z W)) := by
  refine acyclic_coneModule _ fun y => ?_
  rw [moduleComponent_coinducedRestrict]
  have := hz y.unop
  exact quasiIso_linearHomComplexPrecomp _ W

theorem exists_extension (l : DGHom k 0 (M.toEnrichedFunctor.obj (op z)) W)
    (hl : ((dgHomComplex k _ W).d 0 1).hom l = 0) :
    ∃ m : DGHom k 0 (L.toEnrichedFunctor.obj (op (f.obj z))) W,
      ((dgHomComplex k _ W).d 0 1).hom m = 0 ∧
      ∃ w : DGHom k (-1) (M.toEnrichedFunctor.obj (op z)) W,
        dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) m (add_zero 0) =
          l + ((dgHomComplex k _ W).d (-1) 0).hom w := by
  let T := coinducedRestrict f z W
  have hT : moduleCycle T = coinducedRestrictHom f z W := moduleCycle_ofCycle _ _
  let g := coinducedHom z W M l
  have hg : ((dgHomComplex k _ _).d 0 1).hom g = 0 :=
    (dgDifferential_coinducedHom z W M l).trans
      ((congrArg (coinducedHom z W M) hl).trans (coinducedHom_zero z W M))
  let c : DGHom k 0 M (coneModule T) := dgComp k g (moduleCycle (coneInclusion T)) (add_zero 0)
  have hi : ((dgHomComplex k _ _).d 0 1).hom (moduleCycle (coneInclusion T)) = 0 :=
    dgDifferential_moduleCycle _
  have hc : ((dgHomComplex k _ _).d 0 1).hom c = 0 := by
    rw [dgHomComplex_d_dgComp k (zero_add 1) (zero_add 1) (zero_add 1), hg, hi, zero_dgComp,
      dgComp_zero, smul_zero, add_zero]
  obtain ⟨b, hb⟩ := (acyclic_iff_exists_d_eq _).1
    (acyclic_dgHomComplex hM (acyclic_cone f z W hz)) _ _ _ (neg_add_cancel 1) (zero_add 1) c hc
  let x : DGHom k 0 M (restrictModule f (coinduced (f.obj z) W)) :=
    dgComp k b (coneProjection T) (neg_add_cancel 1)
  let y : DGHom k (-1) M (coinduced z W) := dgComp k b (coneSnd T) (add_zero (-1))
  have hx : ((dgHomComplex k _ _).d 0 1).hom x = 0 := by
    have hp : ((dgHomComplex k _ _).d 1 2).hom (coneProjection T) = 0 :=
      dgDifferential_coneProjection T
    rw [dgHomComplex_d_dgComp k (neg_add_cancel 1) (one_add_one_eq_two) (zero_add 1), hb, hp,
      dgComp_zero, smul_zero, add_zero, dgComp_assoc k _ _ _ (add_zero 0) (zero_add 1) (by omega),
      coneInclusion_comp_coneProjection, dgComp_zero]
  have hy : ((dgHomComplex k _ _).d (-1) 0).hom y =
      g + dgComp k x (moduleCycle T) (add_zero 0) := by
    have hs : ((dgHomComplex k _ _).d 0 1).hom (coneSnd T) =
      -dgComp k (coneProjection T) (moduleCycle T) (add_zero 1) := dgDifferential_coneSnd T
    rw [dgHomComplex_d_dgComp k (neg_add_cancel 1) (zero_add 1) (neg_add_cancel 1), hb, hs,
      dgComp_neg, dgComp_assoc k _ _ _ (add_zero 0) (add_zero 0) (by omega),
      coneInclusion_comp_coneSnd, dgComp_dgId, Int.negOnePow_neg, Int.negOnePow_one,
      Units.neg_smul, one_smul, neg_neg,
      dgComp_assoc k _ _ _ (neg_add_cancel 1) (add_zero 1) (by omega)]
  obtain ⟨a, ha⟩ := (hu _ 0).2 (-x)
  have ha' : ((dgHomComplex k _ _).d 0 1).hom a = 0 := by
    apply (hu _ _).1
    rw [adj_d f u (zero_add 1), ha, adj_zero, map_neg, hx, neg_zero]
  refine ⟨ev (f.obj z) W a, by rw [← ev_d _ _ (zero_add 1), ha', map_zero], -ev z W y, ?_⟩
  rw [ev_adj, ha, neg_dgComp, ← hT, eq_sub_of_add_eq' hy.symm, map_neg, map_sub,
    ev_d z W (neg_add_cancel 1), ev_apply z W g, coinducedHom_evalId, map_neg]
  abel

theorem exists_primitive (m : DGHom k 0 (L.toEnrichedFunctor.obj (op (f.obj z))) W)
    (hm : ((dgHomComplex k _ W).d 0 1).hom m = 0)
    (w : DGHom k (-1) (M.toEnrichedFunctor.obj (op z)) W)
    (hw : dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) m (add_zero 0) =
      ((dgHomComplex k _ W).d (-1) 0).hom w) :
    ∃ w' : DGHom k (-1) (L.toEnrichedFunctor.obj (op (f.obj z))) W,
      ((dgHomComplex k _ W).d (-1) 0).hom w' = m := by
  let T := coinducedRestrict f z W
  have hT : moduleCycle T = coinducedRestrictHom f z W := moduleCycle_ofCycle _ _
  let μ := coinducedHom (f.obj z) W L m
  have hμ : ((dgHomComplex k _ _).d 0 1).hom μ = 0 :=
    (dgDifferential_coinducedHom _ W L m).trans
      ((congrArg (coinducedHom _ W L) hm).trans (coinducedHom_zero _ W L))
  let g := adj f u μ
  have hg : ((dgHomComplex k _ _).d 0 1).hom g = 0 := by
    rw [← adj_d f u (zero_add 1), hμ, adj_zero]
  let q := coinducedHom z W M w
  have hq : ((dgHomComplex k _ _).d (-1) 0).hom q = dgComp k g (moduleCycle T) (add_zero 0) := by
    refine (dgDifferential_coinducedHom z W M w).trans
      ((congrArg (coinducedHom z W M) hw.symm).trans ?_)
    rw [hT]
    exact (comp_coinducedRestrictHom f z W (moduleCycle u) m).symm
  have hi : ((dgHomComplex k _ _).d 0 1).hom (moduleCycle (coneInclusion T)) = 0 :=
    dgDifferential_moduleCycle _
  have hl : ((dgHomComplex k _ _).d (-1) 0).hom (coneInl T) =
    dgComp k (moduleCycle T) (moduleCycle (coneInclusion T)) (add_zero 0) :=
      dgDifferential_coneInl T
  let c : DGHom k (-1) M (coneModule T) := dgComp k g (coneInl T) (zero_add (-1)) -
    dgComp k q (moduleCycle (coneInclusion T)) (add_zero (-1))
  have hcd : c = dgComp k g (coneInl T) (zero_add (-1)) +
    -dgComp k q (moduleCycle (coneInclusion T)) (add_zero (-1)) := sub_eq_add_neg _ _
  have hc : ((dgHomComplex k _ _).d (-1) 0).hom c = 0 := by
    rw [map_sub, dgHomComplex_d_dgComp k (zero_add 1) (neg_add_cancel 1) (neg_add_cancel 1),
      dgHomComplex_d_dgComp k (neg_add_cancel 1) (zero_add 1) (neg_add_cancel 1), hg, hi, hq, hl,
      zero_dgComp, zero_add, Int.negOnePow_zero, one_smul, dgComp_zero, smul_zero, add_zero,
      dgComp_assoc k _ _ _ (add_zero 0) (add_zero 0) (by omega), sub_self]
  obtain ⟨b, hb⟩ := (acyclic_iff_exists_d_eq _).1
    (acyclic_dgHomComplex hM (acyclic_cone f z W hz)) (-2) (-1) 0 (by norm_num)
    (neg_add_cancel 1) c hc
  let t : DGHom k (-1) M (restrictModule f (coinduced (f.obj z) W)) :=
    dgComp k b (coneProjection T) (by norm_num)
  have ht : ((dgHomComplex k _ _).d (-1) 0).hom t = -g := by
    have hp : ((dgHomComplex k _ _).d 1 2).hom (coneProjection T) = 0 :=
      dgDifferential_coneProjection T
    rw [dgHomComplex_d_dgComp k (show (-2 : ℤ) + 1 = -1 by norm_num) one_add_one_eq_two
      (neg_add_cancel 1), hb, hp, dgComp_zero, smul_zero, add_zero, hcd, add_dgComp,
      neg_dgComp, dgComp_assoc k _ _ _ (zero_add (-1)) (neg_add_cancel 1) (by omega),
      dgComp_assoc k _ _ _ (add_zero (-1)) (zero_add 1) (by omega),
      coneInl_comp_coneProjection, coneInclusion_comp_coneProjection, dgComp_zero, neg_zero,
      add_zero, dgComp_neg, dgComp_dgId]
  obtain ⟨a, ha⟩ := (hu _ (-1)).2 (-t)
  have ha' : ((dgHomComplex k _ _).d (-1) 0).hom a = μ := by
    apply (hu _ _).1
    rw [adj_d f u (neg_add_cancel 1), ha, map_neg, ht, neg_neg]
  refine ⟨ev (f.obj z) W a, ?_⟩
  rw [← ev_d _ _ (neg_add_cancel 1), ha', ev_apply, coinducedHom_evalId]

omit hM hu hz [W.IsKInjective] in
theorem single_eq_zero (I : ModuleCat.{u} k) {j i : ℤ} (h : i ≠ j)
    (v : ((HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) j).obj I).X i) :
    v = 0 := by
  have := ModuleCat.subsingleton_of_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j I i h)
  exact Subsingleton.elim _ _

omit [W.IsKInjective] in
/-- **The unit of a corepresented restriction is a quasi-isomorphism.** -/
theorem quasiIso_moduleComponent_of_bijective : QuasiIso (moduleComponent u (op z)) := by
  rw [quasiIso_iff_exists]
  intro i j l hi hj
  let A := M.toEnrichedFunctor.obj (op z)
  let B := L.toEnrichedFunctor.obj (op (f.obj z))
  let φ : A ⟶ B := moduleComponent u (op z)
  have hφ (n : ℤ) : φ.f n = (DGFunctor.dgApp k 0 (op z) (moduleCycle u) : Cochain A B 0).v n n
    (add_zero n) := moduleComponent_f_eq u (op z) n
  let W (I : ModuleCat.{u} k) : Cochains k :=
    (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) j).obj I
  have hW (I : ModuleCat.{u} k) [Injective I] : (W I).IsKInjective := by
    have (n : ℤ) : Injective ((W I).X n) := by
      by_cases h : n = j
      · subst h
        exact Injective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n I).symm
          inferInstance
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j I n h).injective
    exact isKInjective_of_injective (W I) j
  have closed {K : Cochains k} (I : ModuleCat.{u} k) (t : K.X j ⟶ (W I).X j)
      (ht : K.d i j ≫ t = 0) :
      ((dgHomComplex k K (W I)).d 0 1).hom (Cochain.single t 0 : Cochain K (W I) 0) = 0 := by
    refine (linearHomComplex_d_hom_apply k K (W I) 0 1 _).trans ?_
    have h₀ : t ≫ (W I).d j l = 0 := by
      ext v
      exact single_eq_zero I (by omega) _
    rw [Cochain.δ_single t 0 1 (zero_add 1) i l hi hj, ht, h₀, Cochain.single_zero,
      Cochain.single_zero, smul_zero, add_zero]
  have vanish {K : Cochains k} (I : ModuleCat.{u} k) (w : Cochain K (W I) (-1)) (v : K.X j)
      (hv : K.d j l v = 0) : (((dgHomComplex k K (W I)).d (-1) 0).hom w : Cochain K (W I) 0).v j j
        (add_zero j) v = 0 := by
    have e : (((dgHomComplex k K (W I)).d (-1) 0).hom w : Cochain K (W I) 0) = δ (-1) 0 w :=
      linearHomComplex_d_hom_apply k K (W I) (-1) 0 w
    rw [e, δ_v (-1) 0 (neg_add_cancel 1) w j j (add_zero j) i l (by omega) hj]
    change (W I).d i j (w.v j i (by omega) v) + (0 : ℤ).negOnePow •
      w.v l j (by omega) (K.d j l v) = 0
    rw [hv, single_eq_zero I (by omega) (w.v j i (by omega) v), map_zero, map_zero, smul_zero,
      add_zero]
  have exists_fn (K : Cochains k) (S : Submodule k (K.X j)) : ∃ (I : ModuleCat.{u} k)
      (_ : Injective I) (t : K.X j ⟶ (W I).X j), ∀ v, t v = 0 ↔ v ∈ S := by
    let Q : ModuleCat.{u} k := ModuleCat.of k (K.X j ⧸ S)
    let r : Q ⟶ (W (Injective.under Q)).X j := Injective.ι Q ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (Injective.under Q)).inv
    refine ⟨Injective.under Q, inferInstance, ModuleCat.ofHom S.mkQ ≫ r, fun v => ?_⟩
    change r (S.mkQ v) = 0 ↔ _
    exact ((injective_iff_map_eq_zero' r.hom).1 ((ModuleCat.mono_iff_injective r).1 inferInstance)
      _).trans (Submodule.Quotient.mk_eq_zero S)
  have closed_v {K : Cochains k} (I : ModuleCat.{u} k) (m : Cochain K (W I) 0)
      (hm : ((dgHomComplex k K (W I)).d 0 1).hom m = 0) (v : K.X i) :
      m.v j j (add_zero j) (K.d i j v) = 0 := by
    have e : δ 0 1 m = 0 := (linearHomComplex_d_hom_apply k K (W I) 0 1 m).symm.trans hm
    have e' := congrArg (fun q => ModuleCat.Hom.hom q v) (Cochain.congr_v e i j hi)
    rw [δ_zero_cochain_v] at e'
    change (W I).d i j (m.v i i (add_zero i) v) - m.v j j (add_zero j) (K.d i j v) = 0 at e'
    rwa [single_eq_zero I (by omega) (m.v i i (add_zero i) v), map_zero, zero_sub,
      neg_eq_zero] at e'
  have comp_v (I : ModuleCat.{u} k) (m : Cochain B (W I) 0) (n : ℤ) (v : A.X n) :
      (dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) (m : DGHom k 0 B (W I))
        (add_zero 0) : Cochain A (W I) 0).v n n (add_zero n) v =
          m.v n n (add_zero n) (φ.f n v) := by
    rw [dgComp_v k _ _ (add_zero 0) n n n (add_zero n) (add_zero n), hφ, mul_zero,
      Int.negOnePow_zero, one_smul]
    rfl
  constructor
  · intro a ha b hb
    obtain ⟨I, _, t, ht⟩ := exists_fn A (LinearMap.range (A.d i j).hom)
    have := hW I
    have ht₀ : A.d i j ≫ t = 0 := by
      ext v
      exact (ht _).2 ⟨v, rfl⟩
    obtain ⟨m, hm, w, hw⟩ := exists_extension f u z (W I) hM hu hz _ (closed I t ht₀)
    have e := congrArg (fun c : Cochain A (W I) 0 => c.v j j (add_zero j) a) hw
    have e₁ := (comp_v I m j a).symm.trans e
    have e₂ : m.v j j (add_zero j) (φ.f j a) = t a := by
      refine e₁.trans ((congrArg₂ (· + ·) rfl (vanish I w a ha)).trans ((add_zero _).trans ?_))
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cochain.single_v t 0 (add_zero j))) a
    exact (ht a).1 (e₂.symm.trans ((congrArg (m.v j j (add_zero j)) hb.symm).trans
      (closed_v I m hm b)))
  · intro b hb
    obtain ⟨I, _, t, ht⟩ := exists_fn B (LinearMap.range (B.d i j).hom ⊔
      (LinearMap.ker (A.d j l).hom).map (φ.f j).hom)
    have := hW I
    have ht₀ : B.d i j ≫ t = 0 := by
      ext v
      exact (ht _).2 (Submodule.mem_sup_left ⟨v, rfl⟩)
    have : Injective ((W I).X j) :=
      Injective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j I).symm
        inferInstance
    obtain ⟨w, hw⟩ : ∃ w : A.X l ⟶ (W I).X j, A.d j l ≫ w = φ.f j ≫ t := by
      let S := ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker (A.d j l).hom).subtype) (A.d j l)
        (by ext v; exact v.2)
      have hS : S.Exact := (ShortComplex.moduleCat_exact_iff S).2 fun v hv => ⟨⟨v, hv⟩, rfl⟩
      have h₀ : S.f ≫ φ.f j ≫ t = 0 := by
        ext v
        exact (ht _).2 (Submodule.mem_sup_right ⟨v, v.2, rfl⟩)
      exact ⟨hS.descToInjective _ h₀, hS.comp_descToInjective _ h₀⟩
    obtain ⟨w', hw'⟩ := exists_primitive f u z (W I) hM hu hz _ (closed I t ht₀)
      (Cochain.single w (-1) : Cochain A (W I) (-1)) (by
        refine Cochain.ext₀ _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
        by_cases hn : n = j
        · subst hn
          refine (comp_v I _ n v).trans ?_
          have e : (((dgHomComplex k A (W I)).d (-1) 0).hom (Cochain.single w (-1) :
              Cochain A (W I) (-1)) : Cochain A (W I) 0) = δ (-1) 0 (Cochain.single w (-1)) :=
            linearHomComplex_d_hom_apply k A (W I) (-1) 0 _
          rw [e, δ_v (-1) 0 (neg_add_cancel 1) _ n n (add_zero n) i l (by omega) hj,
            Cochain.single_v, Cochain.single_v, hw, Int.negOnePow_zero, one_smul,
            Cochain.single_v_eq_zero _ _ _ _ _ (by omega), Limits.zero_comp, zero_add]
          rfl
        · exact (single_eq_zero I hn _).trans (single_eq_zero I hn _).symm)
    have e := vanish I w' b hb
    rw [hw', Cochain.single_v] at e
    obtain ⟨_, ⟨b', rfl⟩, _, ⟨a, ha, rfl⟩, h⟩ := Submodule.mem_sup.1 ((ht b).1 e)
    refine ⟨a, -b', ha, ?_⟩
    rw [map_neg, ← h]
    exact (add_neg_cancel_comm _ _).symm

end Unit

/-- **The unit of induction along a quasi-fully faithful DG functor is a quasi-isomorphism.** Let
`E` be an extension model along a DG functor `f : C ⟶ D`, normalized against the restriction model
`R`, and let `z` be an object of `C` for which `C(z, y) ⟶ D(f z, f y)` is a quasi-isomorphism for
every object `y` of `C`. Then for every cofibrant right DG module `M` over `C` the component at `z`
of the unit from `M` to the restriction of `E M` is a quasi-isomorphism. -/
public theorem quasiIso_moduleComponent_unit {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}
    (E : ExtensionModel f R) (M : DGDerivedModules k C) (z : C)
    (hz : ∀ y : C, QuasiIso (f.map z y)) :
    QuasiIso (moduleComponent (ofCycle (E.unit M) (E.unit_closed M)) (op z)) := by
  obtain ⟨⟨obj, map, map_id, map_comp⟩, hobj, hR⟩ := R
  obtain rfl : obj = restrictModule f := funext hobj
  refine quasiIso_moduleComponent_of_bijective f (ofCycle (E.unit M) (E.unit_closed M)) z
    M.property (fun N n => ?_) hz
  have e : adj (N := N) (n := n) f (ofCycle (E.unit M) (E.unit_closed M)) =
      fun a => (E.homIso M N).hom.f n a := by
    funext a
    refine Eq.trans ?_ (E.hom_formula M N n a).symm
    rw [adj, moduleCycle_ofCycle]
    congr 1
    refine DGFunctor.dgHom_ext k fun x => ?_
    rw [dgApp_restrictHom]
    exact (eq_of_heq (hR _ _ n a x)).symm
  rw [e]
  exact ConcreteCategory.bijective_of_isIso ((E.homIso M N).hom.f n)

end MathlibExt.CategoryTheory.DGInductionUnitQuasiIso
