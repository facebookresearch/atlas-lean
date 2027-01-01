/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels
import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
import MathlibExt.CategoryTheory.DGScalarExtensionUnit
import MathlibExt.CategoryTheory.DGModuleAcyclicHom
import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
import Mathlib.Algebra.Module.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-!
# Extension of scalars for cofibrant DG modules

Over a commutative ring, extension along a DG functor is enriched left adjoint to
restriction, with cofibrant values on cofibrant inputs.

References: Keller, Deriving DG categories, §6; Toën,
arXiv:math/0408337v7, §3; Toën--Vaquié, arXiv:math/0503269v5, §2.2.
-/

noncomputable section

open CategoryTheory Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)

universe u

namespace DGScalarExtension

variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D}

private abbrev res (f : C ⟶ D) := enriched_dg_module_restriction k C D f

private theorem unique_res (R : RestrictionModel f) : R = res f := by
  suffices R.functor = (res f).functor by
    cases R
    cases h : res f
    rw [h] at this
    congr
  rcases R with ⟨⟨obj, map, hi, hc⟩, he, ha⟩
  change ∀ M, obj M = restrictModule f M at he
  have h := funext he
  subst obj
  refine EnrichedFunctor.ext (Cochains k) (fun _ => rfl) ?_
  intro M N
  change map M N ≫ 𝟙 _ = (res f).functor.map M N
  rw [Category.comp_id]
  ext1 n
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  apply DGFunctor.dgHom_ext k (F := restrictModule f M) (G := restrictModule f N) (n := n)
  intro x
  have h := (ha M N n a x).trans (((res f).component_eq M N n a x).symm)
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply] at h
  exact eq_of_heq h

private abbrev d (M : RightModule k C) (x : Cᵒᵖ) (i : ℤ) :=
  ((M.toEnrichedFunctor.obj x).d i (i + 1)).hom

section Tests

variable (f : C ⟶ D) (M : RightModule k C) (N : RightModule k D)

-- For each raw target N the test module is [Hom(M, f* N), N(-)].
-- Its evaluation at a degree-n transformation has the Koszul sign (-1)^(i*n).
private abbrev H := dgHomComplex k M (restrictModule f N)

private def test : RightModule k D :=
  ⟨N.toEnrichedFunctor.comp (Cochains k) (cochainCorepresentable (H f M N))⟩

variable {f M N} {i j l n p : ℤ} {y z : Dᵒᵖ}

private def ev (a : DGHom k n M (restrictModule f N)) (y : Dᵒᵖ) (e : i + n = j) :
    Fiber (test f M N) y i →ₗ[k] Fiber N y j :=
  (i * n).negOnePow • cochainEval k (K := H f M N) (L := N.toEnrichedFunctor.obj y)
    (n := n) a i j (by omega)

private theorem ev_apply (a : DGHom k n M (restrictModule f N)) (e : i + n = j)
    (t : Fiber (test f M N) y i) : ev a y e t =
      (i * n).negOnePow • ((t : Cochain (H f M N) (N.toEnrichedFunctor.obj y) i).v n j
        (by omega)).hom a :=
  congrArg ((i * n).negOnePow • ·) (cochainEval_apply k (K := H f M N)
    (L := N.toEnrichedFunctor.obj y) (n := n) a i j (by omega) t)

private theorem ev_ext {s t : Fiber (test f M N) y i}
    (h : ∀ n j (a : DGHom k n M (restrictModule f N)) (e : i + n = j),
      ev a y e s = ev a y e t) : s = t := by
  refine Cochain.ext _ _ fun n j e => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  have ha := h n j a (by omega)
  rw [ev_apply, ev_apply] at ha
  exact MulAction.injective (i * n).negOnePow ha

private theorem ev_act (a : DGHom k n M (restrictModule f N)) (b : DGHom k p y z)
    (h : i + p = j) (e : j + n = l) (t : Fiber (test f M N) y i) :
    ev a z e (act (test f M N) b h t) = (p * n).negOnePow •
      act N b (show i + n + p = l by omega) (ev a y rfl t) := by
  have key : act (test f M N) b h t =
      (i * p).negOnePow • dgComp k (X := H f M N) (Y := N.toEnrichedFunctor.obj y)
        t (N.toEnrichedFunctor.dgMap p b) h := by
    unfold act test cochainCorepresentable
    dsimp only
    generalize_proofs
    erw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.dgMap_ofDGMap] <;>
      first | assumption | exact dgPostcomp_v k (H f M N) _ i j h t
  rw [ev_apply, ev_apply, key]
  erw [Cochain.units_smul_v, dgComp_v k _ _ _ n (i + n) l (by omega) (by omega),
    smul_smul (i * p).negOnePow (i * p).negOnePow, Int.units_mul_self, one_smul, map_zsmul_unit]
  subst j
  rw [add_mul, Int.negOnePow_add, mul_comm (i * n).negOnePow, mul_smul]
  rfl

private theorem ev_d (a : DGHom k n M (restrictModule f N)) (h : i + n = j)
    (t : Fiber (test f M N) y i) :
    ev a y (show i + 1 + n = j + 1 by omega) (d (test f M N) y i t) =
      n.negOnePow • (d N y j (ev a y h t) -
        ev (dgDifferential k n a) y (show i + (n + 1) = j + 1 by omega) t) := by
  change ev a y _ (dgDifferential k (X := H f M N) (Y := N.toEnrichedFunctor.obj y) i t) = _
  erw [ev_apply, ev_apply, ev_apply, map_zsmul_unit]
  erw [dgDifferential_linearHomComplex, δ_v _ _ rfl _ n (j + 1) _ j (n + 1) (by omega) rfl,
    ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    Int.negOnePow_succ, add_mul, mul_add, one_mul, mul_one, Int.negOnePow_add,
    Int.negOnePow_add, mul_comm (i * n).negOnePow n.negOnePow, mul_smul, mul_smul,
    Units.neg_smul, smul_add (i * n).negOnePow, smul_neg]
  exact congrArg (n.negOnePow • ·) (sub_eq_add_neg _ _).symm

private abbrev image (f : C ⟶ D) (x : Cᵒᵖ) : Dᵒᵖ := op (f.obj x.unop)

private def seed (f : C ⟶ D) (M : RightModule k C) (x : Cᵒᵖ) (i : ℤ)
    (v : Fiber M x i) (N : RightModule k D) : Fiber (test f M N) (image f x) i :=
  Cochain.mk fun n j h => ModuleCat.ofHom <| (i * n).negOnePow •
    ((cochainEval k (K := M.toEnrichedFunctor.obj x)
      (L := (restrictModule f N).toEnrichedFunctor.obj x) v n j (by omega)).comp
      (DGFunctor.dgApp (F := M) (G := restrictModule f N) k n x))

private theorem ev_seed (a : DGHom k n M (restrictModule f N)) (x : Cᵒᵖ) (h : i + n = j)
    (v : Fiber M x i) : ev a (image f x) h (seed f M x i v N) = mapAt a x h v := by
  rw [ev_apply]
  unfold seed
  erw [Cochain.mk_v, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.comp_apply,
    cochainEval_apply, smul_smul, Int.units_mul_self, one_smul]

private theorem d_seed (f : C ⟶ D) (M : RightModule k C) (x : Cᵒᵖ) (v : Fiber M x i)
    (N : RightModule k D) : d (test f M N) (image f x) i (seed f M x i v N) =
    seed f M x (i + 1) (d M x i v) N := by
  apply ev_ext
  intro n j a h
  obtain rfl : j = i + n + 1 := by omega
  erw [ev_d a rfl, ev_seed, ev_seed, ev_seed,
    mapAt_dgDifferential a x _ rfl (show i + 1 + n = i + n + 1 by omega), Int.negOnePow_succ,
    Units.neg_smul, ← sub_eq_add_neg, sub_sub_cancel, smul_smul, Int.units_mul_self, one_smul]

end Tests

section Generated

variable (f : C ⟶ D) (M : RightModule k C)

private abbrev Family (y : Dᵒᵖ) (j : ℤ) := ∀ N : RightModule k D, Fiber (test f M N) y j

-- A pure term is a vector of M(x) acted on by an arrow from f(x) to y in Dᵒᵖ.
-- Only their span, not the ambient product indexed by all N, lives in universe u.
private structure Generator (y : Dᵒᵖ) (j : ℤ) where
  x : Cᵒᵖ
  i : ℤ
  p : ℤ
  h : i + p = j
  v : Fiber M x i
  a : DGHom k p (image f x) y

private def pureTerm {y : Dᵒᵖ} {j : ℤ} (g : Generator f M y j) : Family f M y j :=
  fun N => act (test f M N) g.a g.h (seed f M g.x g.i g.v N)

private def span (y : Dᵒᵖ) (j : ℤ) : Submodule k (Family f M y j) :=
  Submodule.span k (Set.range (pureTerm f M (y := y) (j := j)))

private instance instSmallSpan (y : Dᵒᵖ) (j : ℤ) : Small.{u} (span f M y j) :=
  Submodule.small_span _

private abbrev Term (y : Dᵒᵖ) (j : ℤ) := Shrink.{u} (span f M y j)

private def coord (y : Dᵒᵖ) (j : ℤ) : Term f M y j →ₗ[k] Family f M y j :=
  (span f M y j).subtype.comp (Shrink.linearEquiv k (span f M y j)).toLinearMap

private theorem coord_ext {y : Dᵒᵖ} {j : ℤ} {s t : Term f M y j}
    (h : ∀ N, coord f M y j s N = coord f M y j t N) : s = t :=
  (Shrink.linearEquiv k (span f M y j)).injective (Subtype.ext (funext h))

variable {y z : Dᵒᵖ} {i j p : ℤ}

private theorem pure_mem (g : Generator f M y j) : pureTerm f M g ∈ span f M y j :=
  Submodule.subset_span (Set.mem_range_self g)

private def descend {V : Type*} [AddCommGroup V] [Module k V]
    (T : V →ₗ[k] Family f M y j) (h : ∀ v, T v ∈ span f M y j) : V →ₗ[k] Term f M y j :=
  (Shrink.linearEquiv k (span f M y j)).symm.toLinearMap.comp (T.codRestrict _ h)

private theorem coord_descend {V : Type*} [AddCommGroup V] [Module k V]
    (T : V →ₗ[k] Family f M y j) (h : ∀ v, T v ∈ span f M y j) (v : V) :
    coord f M y j (descend f M T h v) = T v :=
  congrArg Subtype.val ((Shrink.linearEquiv k (span f M y j)).apply_symm_apply ⟨T v, h v⟩)

private theorem preserves (T : Family f M y i →ₗ[k] Family f M z j)
    (h : ∀ g : Generator f M y i, T (pureTerm f M g) ∈ span f M z j) (v : Term f M y i) :
    (T.comp (coord f M y i)) v ∈ span f M z j := by
  have le : span f M y i ≤ (span f M z j).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact h g
  exact le ((Shrink.linearEquiv k (span f M y i)) v).property

private def action (b : DGHom k p y z) (h : i + p = j) : Term f M y i →ₗ[k] Term f M z j := by
  let T : Family f M y i →ₗ[k] Family f M z j :=
    LinearMap.pi fun N => (act (test f M N) b h).comp (LinearMap.proj N)
  refine descend f M (T.comp (coord f M y i)) (preserves f M T ?_)
  intro g
  let w : Generator f M z j :=
    ⟨g.x, g.i, g.p + p, by have := g.h; omega, g.v, dgComp k g.a b rfl⟩
  have he : pureTerm f M w = (g.p * p).negOnePow • T (pureTerm f M g) :=
    funext fun N => StablePart.act_comp g.a b rfl g.h h (seed f M g.x g.i g.v N)
  rw [← (span f M z j).smul_mem_iff' (g.p * p).negOnePow, ← he]
  exact pure_mem f M w

private theorem coord_action (b : DGHom k p y z) (h : i + p = j) (v : Term f M y i)
    (N : RightModule k D) : coord f M z j (action f M b h v) N =
    act (test f M N) b h (coord f M y i v N) := by
  unfold action
  rw [coord_descend]
  rfl

private def diff (y : Dᵒᵖ) (i : ℤ) : Term f M y i →ₗ[k] Term f M y (i + 1) := by
  let T : Family f M y i →ₗ[k] Family f M y (i + 1) :=
    LinearMap.pi fun N => (d (test f M N) y i).comp (LinearMap.proj N)
  refine descend f M (T.comp (coord f M y i)) (preserves f M T ?_)
  intro g
  have := g.h
  let r : Generator f M y (i + 1) :=
    ⟨g.x, g.i, g.p + 1, by omega, g.v, dgDifferential k g.p g.a⟩
  let s : Generator f M y (i + 1) :=
    ⟨g.x, g.i + 1, g.p, by omega, d M g.x g.i g.v, g.a⟩
  have he : pureTerm f M r = T (pureTerm f M g) + (g.p + 1).negOnePow • pureTerm f M s := by
    funext N
    refine (StablePart.act_d g.a g.h (seed f M g.x g.i g.v N)).trans ?_
    erw [d_seed]
    rfl
  rw [eq_sub_of_add_eq he.symm]
  exact (span f M y _).sub_mem (pure_mem f M r)
    ((span f M y _).smul_of_tower_mem _ (pure_mem f M s))

private theorem coord_diff (v : Term f M y i) (N : RightModule k D) :
    coord f M y (i + 1) (diff f M y i v) N = d (test f M N) y i (coord f M y i v N) := by
  unfold diff
  rw [coord_descend]
  rfl

private def complex (y : Dᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i => ModuleCat.of k (Term f M y i))
    (fun i => ModuleCat.ofHom (diff f M y i)) (by
      intro i
      refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
      change diff f M y (i + 1) (diff f M y i t) = 0
      apply coord_ext
      intro N
      rw [coord_diff, coord_diff, map_zero]
      unfold d
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
      rfl)

private theorem complex_d (y : Dᵒᵖ) (i : ℤ) : (complex f M y).d i (i + 1) =
    ModuleCat.ofHom (diff f M y i) :=
  CochainComplex.of_d (fun i => ModuleCat.of k (Term f M y i))
    (fun i => ModuleCat.ofHom (diff f M y i)) i

private def actionMap (p : ℤ) : DGHom k p y z →ₗ[k]
    DGHom k p (complex f M y) (complex f M z) where
  toFun b := Cochain.mk fun i j h => ModuleCat.ofHom (action f M b h)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change action f M (a + b) h t = action f M a h t + action f M b h t
    apply coord_ext
    intro N
    erw [map_add, Pi.add_apply, coord_action, coord_action, coord_action]
    exact act_add a b h _
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change action f M (c • a) h t = c • action f M a h t
    apply coord_ext
    intro N
    erw [map_smul, Pi.smul_apply, coord_action, coord_action]
    exact act_smul c a h _

private theorem action_d (a : DGHom k p y z) (h : i + p = j) (t : Term f M y i) :
    action f M (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) t =
      diff f M z j (action f M a h t) + (p + 1).negOnePow •
        action f M a (show i + 1 + p = j + 1 by omega) (diff f M y i t) := by
  apply coord_ext
  intro N
  rw [map_add, map_zsmul_unit, Pi.add_apply, Pi.smul_apply, coord_action, coord_diff,
    coord_action, coord_action, coord_diff]
  exact StablePart.act_d a h _

private theorem action_comp {w : Dᵒᵖ} {q r l : ℤ} (a : DGHom k p y z) (b : DGHom k q z w)
    (e : p + q = r) (h : i + p = j) (g : j + q = l) (t : Term f M y i) :
    action f M (dgComp k a b e) (show i + r = l by omega) t =
      (p * q).negOnePow • action f M b g (action f M a h t) := by
  apply coord_ext
  intro N
  rw [map_zsmul_unit, Pi.smul_apply, coord_action, coord_action, coord_action]
  exact StablePart.act_comp a b e h g _

private def induced : RightModule k D := by
  refine ⟨EnrichedFunctor.ofDGMap (complex f M) (fun {_ _} => actionMap f M) ?_ ?_ ?_⟩
  · intro y z p a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j h => ?_
    obtain rfl : j = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) h (i + p) (i + 1) (by omega) rfl, complex_d, complex_d]
    exact ModuleCat.hom_ext (LinearMap.ext (action_d f M a (i := i) rfl))
  · intro y
    rw [dgId_linearHomComplex]
    refine Cochain.ext₀ _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change action f M (dgId k y) (add_zero i) t = t
    exact coord_ext f M fun N => (coord_action f M _ _ t N).trans (act_id _)
  · intro x y z p q r a b e
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    exact ModuleCat.hom_ext (LinearMap.ext (action_comp f M a b e (i := i) rfl (l := j) (by omega)))

private theorem induced_act (a : DGHom k p y z) (h : i + p = j) (v : Term f M y i) :
    act (induced f M) a h v = action f M a h v := by
  unfold act induced
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

end Generated

section Unit

variable (f : C ⟶ D) (M : RightModule k C) {i j p : ℤ} {x x' : Cᵒᵖ}

private def seedMap (x : Cᵒᵖ) (i : ℤ) : Fiber M x i →ₗ[k] Family f M (image f x) i where
  toFun v := seed f M x i v
  map_add' v w := by
    funext N
    apply ev_ext
    intro n j a e
    rw [Pi.add_apply, map_add, ev_seed, ev_seed, ev_seed, map_add]
    rfl
  map_smul' c v := by
    funext N
    apply ev_ext
    intro n j a e
    rw [RingHom.id_apply, Pi.smul_apply, map_smul, ev_seed, ev_seed, map_smul]
    rfl

private def insert (x : Cᵒᵖ) (i : ℤ) : Fiber M x i →ₗ[k] Term f M (image f x) i := by
  refine descend f M (seedMap f M x i) fun v => ?_
  let g : Generator f M (image f x) i := ⟨x, i, 0, add_zero i, v, dgId k (image f x)⟩
  have e : pureTerm f M g = seedMap f M x i v :=
    funext fun N => act_id (seed f M x i v N)
  exact e ▸ pure_mem f M g

private theorem coord_insert (x : Cᵒᵖ) (v : Fiber M x i) :
    coord f M (image f x) i (insert f M x i v) = seed f M x i v := by
  unfold insert
  rw [coord_descend]
  rfl

open MathlibExt.CategoryTheory.DGScalarExtensionUnit (act_restrictModule) in
private theorem insert_act (b : DGHom k p x x') (h : i + p = j) (v : Fiber M x i) :
    insert f M x' j (act M b h v) =
      act (restrictModule f (induced f M)) b h (insert f M x i v) := by
  erw [act_restrictModule f, induced_act]
  apply coord_ext
  intro N
  erw [coord_insert, coord_action, coord_insert]
  apply ev_ext
  intro n l a e
  erw [ev_seed, ev_act, ev_seed, mapAt_act a b h e rfl (show i + n + p = l by omega),
    act_restrictModule f]
  rfl

private def unitAt (x : Cᵒᵖ) (i j : ℤ) (h : i + 0 = j) :
    Fiber M x i →ₗ[k] Fiber (restrictModule f (induced f M)) x j := by
  obtain rfl : i = j := by omega
  exact insert f M x i

private theorem unitAt_act {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) {i j i' j' : ℤ}
    (h : i + p = i') (e : i' + 0 = j') (e' : i + 0 = j) (g : j + p = j') (v : Fiber M x i) :
    unitAt f M y i' j' e (act M a h v) = (p * 0).negOnePow •
      act (restrictModule f (induced f M)) a g (unitAt f M x i j e' v) := by
  obtain rfl : i' = j' := by omega
  obtain rfl : i = j := by omega
  rw [mul_zero, Int.negOnePow_zero, one_smul]
  exact insert_act f M a h v

private def unit : DGHom k 0 M (restrictModule f (induced f M)) :=
  ofMapAt (unitAt f M) (by exact unitAt_act f M)

private theorem app_unit (x : Cᵒᵖ) (v : Fiber M x i) :
    mapAt (unit f M) x (add_zero i) v = insert f M x i v :=
  mapAt_ofMapAt (unitAt f M) (unitAt_act f M) x (add_zero i) v

private theorem closed : dgDifferential k 0 (unit f M) = 0 := by
  refine ext_mapAt fun x i j e v => ?_
  obtain rfl : j = i + 1 := by omega
  rw [mapAt_dgDifferential _ x e (add_zero i) (add_zero (i + 1)), app_unit, app_unit, mapAt_zero]
  have hd : d (restrictModule f (induced f M)) x i (insert f M x i v) =
      insert f M x (i + 1) (d M x i v) := by
    change ((complex f M (image f x)).d i (i + 1)).hom _ = _
    erw [complex_d, ModuleCat.hom_ofHom]
    apply coord_ext
    intro N
    erw [coord_diff, coord_insert, coord_insert, d_seed]
  erw [hd, Int.negOnePow_succ, Int.negOnePow_zero, Units.neg_smul, one_smul, add_neg_cancel]

end Unit

section Adjunction

variable {M : RightModule k C} {N : RightModule k D} {i j n : ℤ}

private def extendAt (a : DGHom k n M (restrictModule f N)) (y : Dᵒᵖ) (i j : ℤ)
    (h : i + n = j) : Fiber (induced f M) y i →ₗ[k] Fiber N y j :=
  (ev a y h).comp ((LinearMap.proj N).comp (coord f M y i))

private theorem extendAt_act (a : DGHom k n M (restrictModule f N)) {y z : Dᵒᵖ} {p : ℤ}
    (b : DGHom k p y z) {i m j l : ℤ} (h : i + p = j) (e : j + n = l) (g : i + n = m)
    (g' : m + p = l) (v : Fiber (induced f M) y i) :
    extendAt a z j l e (act (induced f M) b h v) =
      (p * n).negOnePow • act N b g' (extendAt a y i m g v) := by
  subst m
  change ev a z e (coord f M z j (act (induced f M) b h v) N) = _
  erw [induced_act, coord_action, ev_act]
  rfl

private def extend (a : DGHom k n M (restrictModule f N)) : DGHom k n (induced f M) N :=
  ofMapAt (extendAt a) (by exact extendAt_act a)

private theorem app_extend (a : DGHom k n M (restrictModule f N)) (x : Cᵒᵖ) (h : i + n = j)
    (v : Fiber M x i) : mapAt (extend a) (image f x) h (insert f M x i v) = mapAt a x h v := by
  refine (mapAt_ofMapAt (extendAt a) (extendAt_act a) _ h _).trans ?_
  change ev a (image f x) h (coord f M (image f x) i (insert f M x i v) N) = _
  rw [coord_insert, ev_seed]

private theorem app_transpose (b : DGHom k n (induced f M) N) (x : Cᵒᵖ) (h : i + n = j)
    (v : Fiber M x i) : mapAt (dgComp k (unit f M) ((res f).functor.dgMap n b) (zero_add n)) x h v =
      mapAt b (image f x) h (insert f M x i v) := by
  refine (mapAt_dgComp _ _ _ x h (add_zero i) h v).trans ?_
  rw [zero_mul, Int.negOnePow_zero, one_smul, app_unit]
  unfold mapAt
  erw [eq_of_heq ((res f).component_eq _ _ n b x)]
  rfl

private theorem on_generators {y : Dᵒᵖ} (A B : Term f M y i →ₗ[k] Fiber N y j)
    (h : ∀ (g : Generator f M y i),
      A (action f M g.a g.h (insert f M g.x g.i g.v)) =
      B (action f M g.a g.h (insert f M g.x g.i g.v))) (v : Term f M y i) : A v = B v := by
  have le : span f M y i ≤ (LinearMap.ker (A - B)).map (coord f M y i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    refine ⟨action f M g.a g.h (insert f M g.x g.i g.v),
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h g)), ?_⟩
    funext P
    rw [coord_action, coord_insert]
    rfl
  obtain ⟨w, hw, he⟩ := le ((Shrink.linearEquiv k (span f M y i)) v).property
  obtain rfl : w = v := coord_ext f M (congrFun he)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hw)

private theorem unique {b c : DGHom k n (induced f M) N}
    (h : ∀ x i j (e : i + n = j) (v : Fiber M x i),
      mapAt b (image f x) e (insert f M x i v) = mapAt c (image f x) e (insert f M x i v)) :
    b = c := by
  refine ext_mapAt fun y i j e v => ?_
  refine on_generators (f := f) (M := M) (N := N) (mapAt b y e) (mapAt c y e) ?_ v
  intro g
  have hg : g.i + n + g.p = j := by have := g.h; omega
  erw [← induced_act, mapAt_act b g.a g.h e rfl hg, mapAt_act c g.a g.h e rfl hg, h]

end Adjunction

-- The universal property in each degree, before imposing cofibrancy on the source.
private structure Universal (R : RestrictionModel f) (M : RightModule k C) where
  obj : RightModule k D
  unit : DGHom k 0 M (R.functor.obj obj)
  closed : dgDifferential k 0 unit = 0
  bij : ∀ (N : RightModule k D) (n : ℤ), Function.Bijective
    (fun a : DGHom k n obj N => dgComp k unit (R.functor.dgMap n a) (zero_add n))

private def universal (f : C ⟶ D) (M : RightModule k C) : Universal (res f) M where
  obj := induced f M
  unit := unit f M
  closed := closed f M
  bij N n := by
    constructor
    · intro b c e
      apply unique
      intro x i j h v
      rw [← app_transpose, ← app_transpose]
      exact congrArg (fun a : DGHom k n M (restrictModule f N) => mapAt a x h v) e
    · intro a
      refine ⟨extend (f := f) a, ext_mapAt fun x i j h v => ?_⟩
      exact (app_transpose _ x h v).trans (app_extend a x h v)

namespace Universal

variable {R : RestrictionModel f} {M : RightModule k C} (U : Universal R M)

private def adj (N : RightModule k D) (n : ℤ) :
    DGHom k n U.obj N ≃ₗ[k] DGHom k n M (R.functor.obj N) :=
  LinearEquiv.ofBijective
    { toFun a := dgComp k U.unit (R.functor.dgMap n a) (zero_add n)
      map_add' a b := by rw [map_add, dgComp_add]
      map_smul' c a := by rw [map_smul, dgComp_smul]; rfl } (U.bij N n)

private theorem adj_apply {N : RightModule k D} {n : ℤ} (a : DGHom k n U.obj N) :
    U.adj N n a = dgComp k U.unit (R.functor.dgMap n a) (zero_add n) := rfl

private theorem adj_d {N : RightModule k D} {n : ℤ} (a : DGHom k n U.obj N) :
    U.adj N (n + 1) (dgDifferential k n a) = dgDifferential k n (U.adj N n a) := by
  rw [adj_apply, adj_apply, EnrichedFunctor.dgMap_dgDifferential, dgDifferential_dgComp,
    U.closed, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]

private def iso (N : RightModule k D) :
    dgHomComplex k U.obj N ≅ dgHomComplex k M (R.functor.obj N) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (U.adj N n).toModuleIso) fun i j h => by
    obtain rfl : i + 1 = j := h
    exact ModuleCat.hom_ext (LinearMap.ext fun a => (U.adj_d a).symm)

private theorem target {N P : RightModule k D} {p q r : ℤ} (a : DGHom k p U.obj N)
    (b : DGHom k q N P) (h : p + q = r) :
    U.adj P r (dgComp k a b h) = dgComp k (U.adj N p a) (R.functor.dgMap q b) h := by
  rw [adj_apply, adj_apply, EnrichedFunctor.dgMap_dgComp,
    dgComp_assoc k _ _ _ (zero_add p) h (by omega)]

private theorem restrict_fibration {X Y : RightModule k D} (p : X ⟶ Y)
    (hp : IsModuleTrivialFibration p) (q : restrictModule f X ⟶ restrictModule f Y)
    (hq : moduleCycle q = (res f).functor.dgMap 0 (moduleCycle p)) :
    IsModuleTrivialFibration q := by
  intro x
  have e : moduleComponent q x = moduleComponent p (op (f.obj x.unop)) := by
    ext1 n
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine (mapAt_moduleCycle q x n v).symm.trans
      (Eq.trans ?_ (mapAt_moduleCycle p (op (f.obj x.unop)) n v))
    rw [hq]
    unfold mapAt
    erw [eq_of_heq ((res f).component_eq X Y 0 (moduleCycle p) x)]
    rfl
  rw [e]
  exact hp _

open MathlibExt.CategoryTheory.DGModuleAcyclicHom (moduleCycle_comp) in
private theorem cofibrant (U : Universal (res f) M) (hM : IsCofibrantModule M) :
    IsCofibrantModule U.obj := by
  intro X Y p hp a
  obtain ⟨q, hq⟩ := exists_moduleCycle_eq ((res f).functor.dgMap 0 (moduleCycle p))
    ((res f).functor.dgDifferential_dgMap_eq_zero (dgDifferential_moduleCycle p))
  obtain ⟨b, hb⟩ := exists_moduleCycle_eq (U.adj Y 0 (moduleCycle a))
    (by rw [← adj_d, dgDifferential_moduleCycle, map_zero])
  obtain ⟨c, hc⟩ := hM _ _ q (restrict_fibration p hp q hq) b
  obtain ⟨z, hz⟩ := (U.adj X 0).surjective (moduleCycle c)
  obtain ⟨g, hg⟩ := exists_moduleCycle_eq z (by
    apply (U.adj X _).injective
    rw [adj_d, hz, dgDifferential_moduleCycle, map_zero])
  refine ⟨g, (DGFunctor.homEquivDGCycles k _ _).injective (Subtype.ext ?_)⟩
  change moduleCycle (g ≫ p) = moduleCycle a
  apply (U.adj Y 0).injective
  rw [moduleCycle_comp, target, hg, hz, ← hq, ← moduleCycle_comp, hc, hb]

variable {N : RightModule k C} (V : Universal R N)

private def map (n : ℤ) : DGHom k n M N →ₗ[k] DGHom k n U.obj V.obj :=
  (U.adj V.obj n).symm.toLinearMap.comp
    ({ toFun a := dgComp k a V.unit (add_zero n)
       map_add' a b := by rw [add_dgComp]
       map_smul' c a := by rw [smul_dgComp]; rfl } :
       DGHom k n M N →ₗ[k] DGHom k n M (R.functor.obj V.obj))

private theorem adj_map {n : ℤ} (a : DGHom k n M N) :
    U.adj V.obj n (U.map V n a) = dgComp k a V.unit (add_zero n) :=
  (U.adj V.obj n).apply_symm_apply _

private theorem source {P : RightModule k D} {p q r : ℤ} (a : DGHom k p M N)
    (b : DGHom k q V.obj P) (h : p + q = r) :
    U.adj P r (dgComp k (U.map V p a) b h) = dgComp k a (V.adj P q b) h := by
  rw [target, adj_map, adj_apply, dgComp_assoc k _ _ _ (add_zero p) (zero_add q) (by omega)]

private theorem map_d {n : ℤ} (a : DGHom k n M N) :
    U.map V (n + 1) (dgDifferential k n a) = dgDifferential k n (U.map V n a) := by
  apply (U.adj V.obj _).injective
  rw [adj_map, adj_d, adj_map, dgDifferential_dgComp, V.closed, dgComp_zero, smul_zero, add_zero]

private theorem map_id : U.map U 0 (dgId k M) = dgId k U.obj := by
  apply (U.adj U.obj 0).injective
  rw [adj_map, adj_apply, EnrichedFunctor.dgMap_dgId, dgId_dgComp, dgComp_dgId]

private theorem map_comp {P : RightModule k C} (W : Universal R P) {p q r : ℤ}
    (a : DGHom k p M N) (b : DGHom k q N P) (h : p + q = r) :
    U.map W r (dgComp k a b h) = dgComp k (U.map V p a) (V.map W q b) h := by
  apply (U.adj W.obj r).injective
  rw [adj_map, source, adj_map, dgComp_assoc k _ _ _ h (add_zero q) (by omega)]

end Universal

private def extension (f : C ⟶ D) : ExtensionModel f (res f) := by
  let U (M : DGDerivedModules k C) := universal f M.obj
  let L (M : DGDerivedModules k C) : DGDerivedModules k D :=
    ⟨(U M).obj, (U M).cofibrant M.property⟩
  let F := EnrichedFunctor.ofDGMap L (fun {M N} => (U M).map (U N))
    (fun {M N} _ a => (U M).map_d (U N) a) (fun M => by
      rw [DGFullSubcategory.dgId_eq, DGFullSubcategory.dgId_eq]
      exact (U M).map_id)
    (fun {M N P} _ _ _ a b h => by
      rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgComp_eq]
      exact (U M).map_comp (U N) (U P) a b h)
  refine ⟨F, fun M => (U M).unit, fun M => (U M).closed, fun M => (U M).iso,
    fun _ _ _ _ => rfl, fun M _ _ _ _ _ a b h => (U M).target a b h, ?_⟩
  intro M N P p q r a b h
  dsimp only [F]
  rw [EnrichedFunctor.dgMap_ofDGMap]
  exact (U M).source (U N) a b h

end DGScalarExtension

/-- Construct scalar extension on cofibrant objects with the displayed enriched adjunction. -/
public def cofibrant_dg_module_scalar_extension (k : Type u) [CommRing k]
    (C D : DGCat k) (f : C ⟶ D) (R : RestrictionModel f) : ExtensionModel f R := by
  rw [DGScalarExtension.unique_res R]
  exact DGScalarExtension.extension f
