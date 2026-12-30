/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
import MathlibExt.Algebra.Homology.QuasiIsoElements

/-!
# Homogeneous maps out of a cofibrant DG module

Postcomposition with a componentwise quasi-isomorphism `g : N ⟶ P` of right DG modules is a
quasi-isomorphism on the Hom complexes out of a cofibrant right DG module `M`. We state this for
representing elements: if a closed homogeneous map `v : M → N` becomes the differential of `h`
after composing with `g`, then `v` is the differential of some `ν` and `ν ≫ g - h` is a
differential.
-/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleCofibrantHom

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N P : RightModule k C}

/-- The action is compatible with composition up to the Koszul sign. -/
private theorem act_dgComp {x y z : Cᵒᵖ} {p q n i j l : ℤ} (a : DGHom k p x y) (b : DGHom k q y z)
    (e : p + q = n) (h : i + p = j) (h' : j + q = l) (m : Fiber M x i) :
    act M (dgComp k a b e) (show i + n = l by omega) m =
      (p * q).negOnePow • act M b h' (act M a h m) := by
  unfold act
  rw [EnrichedFunctor.dgMap_dgComp, dgComp_v k _ _ e i j l h h']
  rfl

/-- The Leibniz rule for the action of a homogeneous element. -/
private theorem act_dgDifferential {x y : Cᵒᵖ} {p i i' j j' : ℤ} (a : DGHom k p x y) (h : i + p = j)
    (hi : i + 1 = i') (hj : j + 1 = j') (m : Fiber M x i) :
    act M (dgDifferential k p a) (show i + (p + 1) = j' by omega) m =
      (M.toEnrichedFunctor.obj y).d j j' (act M a h m) +
      (p + 1).negOnePow • act M a (show i' + p = j' by omega)
        ((M.toEnrichedFunctor.obj x).d i i' m) := by
  subst hi hj
  unfold act
  rw [EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
    δ_v _ _ rfl _ i (j + 1) _ j (i + 1) (by omega) rfl]
  rfl

/-- A graded piece of the DG module `liftModule` below: triples with entries in `M`, `N` and `P`. -/
private abbrev LiftTerm (M N P : RightModule k C) (l : ℤ) (x : Cᵒᵖ) (i : ℤ) :=
  Fiber M x i × Fiber N x (i + l + 1) × Fiber P x (i + l)

variable (g : DGHom k 0 N P) {l : ℤ} (v : DGHom k (l + 1 + 1) M N) (h : DGHom k (l + 1) M P)

private theorem d_mapAt_of_closed₀ (hg : dgDifferential k 0 g = 0) (x : Cᵒᵖ) {i i' j j' : ℤ}
    (e : i + 0 = j) (e' : i' + 0 = j') (_ : i + 1 = i') (m : Fiber N x i) :
    (P.toEnrichedFunctor.obj x).d j j' (mapAt g x e m) =
      mapAt g x e' ((N.toEnrichedFunctor.obj x).d i i' m) := by
  have eg := mapAt_dgDifferential g x (j' := j') (by omega) e e' m
  rwa [hg, mapAt_zero, Int.negOnePow_succ, Int.negOnePow_zero, Units.neg_smul, one_smul, eq_comm,
    add_neg_eq_zero] at eg

private theorem d_mapAt_of_closed (hv : dgDifferential k (l + 1 + 1) v = 0) (x : Cᵒᵖ)
    {i i' j j' : ℤ} (e : i + (l + 1 + 1) = j) (e' : i' + (l + 1 + 1) = j') (_ : i + 1 = i')
    (m : Fiber M x i) :
    (N.toEnrichedFunctor.obj x).d j j' (mapAt v x e m) =
      l.negOnePow • mapAt v x e' ((M.toEnrichedFunctor.obj x).d i i' m) := by
  have ev := mapAt_dgDifferential v x (j' := j') (by omega) e e' m
  rwa [hv, mapAt_zero, Int.negOnePow_succ, Int.negOnePow_succ, Int.negOnePow_succ, neg_neg,
    Units.neg_smul, eq_comm, add_neg_eq_zero] at ev

private theorem d_mapAt_of_primitive (hh : dgDifferential k (l + 1) h = dgComp k v g (add_zero _))
    (x : Cᵒᵖ) {i i' j j' r : ℤ} (e : i + (l + 1) = j) (e' : i' + (l + 1) = j')
    (f : i + (l + 1 + 1) = r) (f' : r + 0 = j') (m : Fiber M x i) :
    (P.toEnrichedFunctor.obj x).d j j' (mapAt h x e m) = mapAt g x f' (mapAt v x f m) -
        l.negOnePow • mapAt h x e' ((M.toEnrichedFunctor.obj x).d i i' m) := by
  have eh := mapAt_dgDifferential h x (j' := j') (by omega) e e' m
  rw [hh, mapAt_dgComp v g (add_zero _) x (by omega) f f', mul_zero,
    Int.negOnePow_zero, one_smul, Int.negOnePow_succ, Int.negOnePow_succ, neg_neg] at eh
  exact eq_sub_of_add_eq eh.symm

/-- The differential of `liftModule`, twisted by `g`, `v` and `h`. -/
private def liftD (x : Cᵒᵖ) (i : ℤ) : LiftTerm M N P l x i →ₗ[k] LiftTerm M N P l x (i + 1) where
  toFun t := ((M.toEnrichedFunctor.obj x).d i (i + 1) t.1,
    l.negOnePow • (mapAt v x (show i + (l + 1 + 1) = i + 1 + l + 1 by omega) t.1 -
      (N.toEnrichedFunctor.obj x).d (i + l + 1) (i + 1 + l + 1) t.2.1),
    l.negOnePow • ((P.toEnrichedFunctor.obj x).d (i + l) (i + 1 + l) t.2.2 -
      mapAt g x (show i + l + 1 + 0 = i + 1 + l by omega) t.2.1 +
      mapAt h x (show i + (l + 1) = i + 1 + l by omega) t.1))
  map_add' s t := by
    refine Prod.ext (map_add _ _ _) (Prod.ext ?_ ?_)
    · change _ • (_ - _) = _ • (_ - _) + _ • (_ - _)
      simp only [Prod.fst_add, Prod.snd_add, map_add, ← smul_add]
      congr 1; abel
    · change _ • (_ - _ + _) = _ • (_ - _ + _) + _ • (_ - _ + _)
      simp only [Prod.fst_add, Prod.snd_add, map_add, ← smul_add]
      congr 1; abel
  map_smul' r t := by
    refine Prod.ext (map_smul _ _ _) (Prod.ext ?_ ?_)
    · change _ • (_ - _) = r • _ • (_ - _)
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_sub, smul_comm r]
    · change _ • (_ - _ + _) = r • _ • (_ - _ + _)
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_sub, ← smul_add, smul_comm r]

private theorem liftD_liftD (hg : dgDifferential k 0 g = 0)
    (hv : dgDifferential k (l + 1 + 1) v = 0)
    (hh : dgDifferential k (l + 1) h = dgComp k v g (add_zero _)) (x : Cᵒᵖ) (i : ℤ)
    (t : LiftTerm M N P l x i) : liftD g v h x (i + 1) (liftD g v h x i t) = 0 := by
  obtain ⟨m, y, z⟩ := t
  have ddM : (M.toEnrichedFunctor.obj x).d (i + 1) (i + 1 + 1)
      ((M.toEnrichedFunctor.obj x).d i (i + 1) m) = 0 := by
    rw [← ConcreteCategory.comp_apply, d_comp_d]; rfl
  have ddN : (N.toEnrichedFunctor.obj x).d (i + 1 + l + 1) (i + 1 + 1 + l + 1)
      ((N.toEnrichedFunctor.obj x).d (i + l + 1) (i + 1 + l + 1) y) = 0 := by
    rw [← ConcreteCategory.comp_apply, d_comp_d]; rfl
  have ddP : (P.toEnrichedFunctor.obj x).d (i + 1 + l) (i + 1 + 1 + l)
      ((P.toEnrichedFunctor.obj x).d (i + l) (i + 1 + l) z) = 0 := by
    rw [← ConcreteCategory.comp_apply, d_comp_d]; rfl
  have ev := d_mapAt_of_closed v hv x (show i + (l + 1 + 1) = i + 1 + l + 1 by omega)
    (show i + 1 + (l + 1 + 1) = i + 1 + 1 + l + 1 by omega) rfl m
  have eh := d_mapAt_of_primitive g v h hh x (show i + (l + 1) = i + 1 + l by omega)
    (show i + 1 + (l + 1) = i + 1 + 1 + l by omega) (show i + (l + 1 + 1) = i + 1 + l + 1 by omega)
    (by omega) m
  have eg := d_mapAt_of_closed₀ g hg x (show i + l + 1 + 0 = i + 1 + l by omega)
    (show i + 1 + l + 1 + 0 = i + 1 + 1 + l by omega) (by omega) y
  refine Prod.ext ddM (Prod.ext ?_ ?_)
  · change _ • (mapAt v x _ ((M.toEnrichedFunctor.obj x).d i (i + 1) m) -
      (N.toEnrichedFunctor.obj x).d _ _ (_ • (mapAt v x _ m -
        (N.toEnrichedFunctor.obj x).d _ _ y))) = 0
    rw [map_zsmul_unit, map_sub, ddN, ev, sub_zero, smul_smul, Int.units_mul_self, one_smul,
      sub_self, smul_zero]
  · change _ • ((P.toEnrichedFunctor.obj x).d _ _ (_ • ((P.toEnrichedFunctor.obj x).d _ _ z -
      mapAt g x _ y + mapAt h x _ m)) - mapAt g x _ (_ • (mapAt v x _ m -
        (N.toEnrichedFunctor.obj x).d _ _ y)) +
        mapAt h x _ ((M.toEnrichedFunctor.obj x).d i (i + 1) m)) = 0
    rw [map_zsmul_unit, map_zsmul_unit, map_add, map_sub, map_sub, ddP, eg, eh]
    rcases Int.units_eq_one_or l.negOnePow with he | he <;>
      simp only [he, Units.neg_smul, one_smul] <;> abel

/-- The action of a homogeneous element on `liftModule`. -/
private def liftAct {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (e : i + p = j) :
    LiftTerm M N P l x i →ₗ[k] LiftTerm M N P l y j where
  toFun t := (act M a e t.1,
    (p * (l + 1)).negOnePow • act N a (show i + l + 1 + p = j + l + 1 by omega) t.2.1,
    (p * l).negOnePow • act P a (show i + l + p = j + l by omega) t.2.2)
  map_add' s t := by
    refine Prod.ext (map_add _ _ _) (Prod.ext ?_ ?_) <;>
    · change _ • _ = _ • _ + _ • _
      simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add]
  map_smul' r t := by
    refine Prod.ext (map_smul _ _ _) (Prod.ext ?_ ?_) <;>
    · change _ • _ = r • _ • _
      simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_comm r]

private theorem liftD_snd (x : Cᵒᵖ) (i : ℤ) (t : LiftTerm M N P l x i) : (liftD g v h x i t).2.1 =
    l.negOnePow • (mapAt v x (show i + (l + 1 + 1) = i + 1 + l + 1 by omega) t.1 -
      (N.toEnrichedFunctor.obj x).d (i + l + 1) (i + 1 + l + 1) t.2.1) := rfl

private theorem liftD_thd (x : Cᵒᵖ) (i : ℤ) (t : LiftTerm M N P l x i) : (liftD g v h x i t).2.2 =
    l.negOnePow • ((P.toEnrichedFunctor.obj x).d (i + l) (i + 1 + l) t.2.2 -
      mapAt g x (show i + l + 1 + 0 = i + 1 + l by omega) t.2.1 +
      mapAt h x (show i + (l + 1) = i + 1 + l by omega) t.1) := rfl

private theorem liftAct_snd {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (e : i + p = j)
    (t : LiftTerm M N P l x i) : (liftAct a e t).2.1 = (p * (l + 1)).negOnePow •
      act N a (show i + l + 1 + p = j + l + 1 by omega) t.2.1 := rfl

private theorem liftAct_thd {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (e : i + p = j)
    (t : LiftTerm M N P l x i) : (liftAct a e t).2.2 = (p * l).negOnePow •
      act P a (show i + l + p = j + l by omega) t.2.2 := rfl

private theorem liftAct_d {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (e : i + p = j)
    (t : LiftTerm M N P l x i) :
    liftAct (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) t =
      liftD g v h y j (liftAct a e t) +
        (p + 1).negOnePow • liftAct a (show i + 1 + p = j + 1 by omega) (liftD g v h x i t) := by
  obtain ⟨m, n, q⟩ := t
  have hN := act_dgDifferential (M := N) a (show i + l + 1 + p = j + l + 1 by omega)
    (i' := i + 1 + l + 1) (j' := j + 1 + l + 1) (by omega) (by omega) n
  have hP := act_dgDifferential (M := P) a (show i + l + p = j + l by omega)
    (i' := i + 1 + l) (j' := j + 1 + l) (by omega) (by omega) q
  have ev := mapAt_act v a e (show j + (l + 1 + 1) = j + 1 + l + 1 by omega)
    (show i + (l + 1 + 1) = i + 1 + l + 1 by omega) (by omega) m
  have eh := mapAt_act h a e (show j + (l + 1) = j + 1 + l by omega)
    (show i + (l + 1) = i + 1 + l by omega) (by omega) m
  have eg := mapAt_act g a (show i + l + 1 + p = j + l + 1 by omega)
    (show j + l + 1 + 0 = j + 1 + l by omega) (show i + l + 1 + 0 = i + 1 + l by omega)
    (by omega) n
  rw [mul_zero, Int.negOnePow_zero, one_smul] at eg
  have s₁ : ((p + 1) * (l + 1)).negOnePow =
      p.negOnePow * (p * l).negOnePow * -l.negOnePow := by
    rw [show (p + 1) * (l + 1) = p + p * l + (l + 1) by ring, Int.negOnePow_add,
      Int.negOnePow_add, Int.negOnePow_succ]
  have s₂ : (p * (l + 1)).negOnePow = p.negOnePow * (p * l).negOnePow := by
    rw [show p * (l + 1) = p + p * l by ring, Int.negOnePow_add]
  have s₃ : ((p + 1) * l).negOnePow = (p * l).negOnePow * l.negOnePow := by
    rw [show (p + 1) * l = p * l + l by ring, Int.negOnePow_add]
  have s₄ : (p * (l + 1 + 1)).negOnePow = (p * l).negOnePow := by
    rw [show p * (l + 1 + 1) = p * l + p + p by ring, Int.negOnePow_add, Int.negOnePow_add,
      mul_assoc, Int.units_mul_self, mul_one]
  refine Prod.ext (act_dgDifferential a e rfl rfl m) (Prod.ext ?_ ?_)
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, liftAct_snd, liftD_snd]
    change _ • act N (dgDifferential k p a) _ n = _ • (mapAt v y _ (act M a e m) - _) + _
    rw [hN, ev, map_zsmul_unit, map_zsmul_unit, map_sub, s₁, s₂, s₄, Int.negOnePow_succ]
    rcases Int.units_eq_one_or l.negOnePow with hl | hl <;>
    rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
    rcases Int.units_eq_one_or (p * l).negOnePow with hpl | hpl <;>
      simp only [hl, hp, hpl, mul_neg, mul_one, neg_neg, Units.neg_smul, one_smul] <;> abel
  · simp only [Prod.snd_add, Prod.smul_snd, liftAct_snd, liftAct_thd, liftD_thd]
    change _ • act P (dgDifferential k p a) _ q = _ • (_ - _ + mapAt h y _ (act M a e m)) + _
    rw [hP, eh, map_zsmul_unit, map_zsmul_unit, map_zsmul_unit, eg, map_add, map_sub, s₂, s₃,
      Int.negOnePow_succ]
    rcases Int.units_eq_one_or l.negOnePow with hl | hl <;>
    rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
    rcases Int.units_eq_one_or (p * l).negOnePow with hpl | hpl <;>
      simp only [hl, hp, hpl, mul_neg, mul_one, neg_neg, Units.neg_smul, one_smul] <;> abel

private theorem liftAct_comp {x y z : Cᵒᵖ} {p q n i j r : ℤ} (a : DGHom k p x y) (b : DGHom k q y z)
    (e : p + q = n) (f : i + p = j) (f' : j + q = r) (t : LiftTerm M N P l x i) :
    liftAct (dgComp k a b e) (show i + n = r by omega) t =
      (p * q).negOnePow • liftAct b f' (liftAct a f t) := by
  obtain ⟨m, y, w⟩ := t
  subst e
  refine Prod.ext (act_dgComp a b rfl f f' m) (Prod.ext ?_ ?_)
  · simp only [Prod.smul_snd, Prod.smul_fst, liftAct_snd]
    rw [act_dgComp a b rfl (show i + l + 1 + p = j + l + 1 by omega) (by omega),
      map_zsmul_unit, add_mul, Int.negOnePow_add]
    simp only [smul_smul]
    congr 1
    ac_rfl
  · simp only [Prod.smul_snd, liftAct_thd]
    rw [act_dgComp a b rfl (show i + l + p = j + l by omega) (by omega), map_zsmul_unit,
      add_mul, Int.negOnePow_add]
    simp only [smul_smul]
    congr 1
    ac_rfl

private theorem liftAct_id {x : Cᵒᵖ} {i : ℤ} (t : LiftTerm M N P l x i) :
    liftAct (dgId k x) (add_zero i) t = t := by
  refine Prod.ext (act_id _) (Prod.ext ?_ ?_)
  · change _ • act N (dgId k x) _ t.2.1 = _
    rw [act_id, zero_mul, Int.negOnePow_zero, one_smul]
  · change _ • act P (dgId k x) _ t.2.2 = _
    rw [act_id, zero_mul, Int.negOnePow_zero, one_smul]

variable (hg : dgDifferential k 0 g = 0) (hv : dgDifferential k (l + 1 + 1) v = 0)
  (hh : dgDifferential k (l + 1) h = dgComp k v g (add_zero _))

/-- The complex of `liftModule` at an object. -/
private def liftComplex (x : Cᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i => ModuleCat.of k (LiftTerm M N P l x i))
    (fun i => ModuleCat.ofHom (liftD g v h x i))
    (fun i => ModuleCat.hom_ext (LinearMap.ext (liftD_liftD g v h hg hv hh x i)))

private theorem liftComplex_d (x : Cᵒᵖ) (i : ℤ) : (liftComplex g v h hg hv hh x).d i (i + 1) =
    ModuleCat.ofHom (liftD g v h x i) :=
  CochainComplex.of_d (fun i => ModuleCat.of k (LiftTerm M N P l x i))
    (fun i => ModuleCat.ofHom (liftD g v h x i)) i

private theorem liftAct_add {x y : Cᵒᵖ} {p i j : ℤ} (a b : DGHom k p x y) (e : i + p = j)
    (t : LiftTerm M N P l x i) : liftAct (a + b) e t = liftAct a e t + liftAct b e t := by
  refine Prod.ext (act_add _ _ _ _) (Prod.ext ?_ ?_)
  · simp only [Prod.snd_add, Prod.fst_add, liftAct_snd, act_add, smul_add]
  · simp only [Prod.snd_add, liftAct_thd, act_add, smul_add]

private theorem liftAct_smul {x y : Cᵒᵖ} {p i j : ℤ} (c : k) (a : DGHom k p x y) (e : i + p = j)
    (t : LiftTerm M N P l x i) : liftAct (c • a) e t = c • liftAct a e t := by
  refine Prod.ext (act_smul _ _ _ _) (Prod.ext ?_ ?_)
  · simp only [Prod.smul_snd, Prod.smul_fst, liftAct_snd, act_smul, smul_comm c]
  · simp only [Prod.smul_snd, liftAct_thd, act_smul, smul_comm c]

/-- The action of homogeneous elements on `liftModule` as a linear map. -/
private def liftAction (x y : Cᵒᵖ) (p : ℤ) : DGHom k p x y →ₗ[k]
    DGHom k p (liftComplex g v h hg hv hh x) (liftComplex g v h hg hv hh y) where
  toFun a := Cochain.mk fun _ _ e => ModuleCat.ofHom (liftAct a e)
  map_add' a b := Cochain.ext _ _ fun _ _ e =>
    ModuleCat.hom_ext (LinearMap.ext (liftAct_add a b e))
  map_smul' c a := Cochain.ext _ _ fun _ _ e =>
    ModuleCat.hom_ext (LinearMap.ext (liftAct_smul c a e))

/-- The right DG module of triples `(m, y, z)` with entries in `M`, `N` and `P`. Its sections over
`M` are the pairs of a homogeneous map `ν : M → N` with differential `v` and a primitive of
`ν ≫ g - h`. -/
private def liftModule : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (liftComplex g v h hg hv hh)
    (fun {x y} => liftAction g v h hg hv hh x y) ?_ ?_ ?_⟩
  · intro x y p a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j e => ?_
    obtain rfl : j = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) e (i + p) (i + 1) (by omega) rfl, liftComplex_d,
      liftComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext (liftAct_d g v h a (i := i) rfl))
  · intro x
    rw [dgId_linearHomComplex]
    apply Cochain.ext₀
    intro i
    exact ModuleCat.hom_ext (LinearMap.ext fun t => liftAct_id t)
  · intro x y z p q n a b e
    refine Cochain.ext _ _ fun i j f => ?_
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    exact ModuleCat.hom_ext (LinearMap.ext (liftAct_comp a b e (i := i) rfl (by omega)))

private theorem liftModule_act {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (e : i + p = j)
    (t : LiftTerm M N P l x i) :
    act (liftModule g v h hg hv hh) a e t = liftAct a e t := by
  unfold act liftModule
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

private theorem liftModule_d (x : Cᵒᵖ) (i : ℤ) (t : LiftTerm M N P l x i) :
    ((liftModule g v h hg hv hh).toEnrichedFunctor.obj x).d i (i + 1) t = liftD g v h x i t :=
  ConcreteCategory.congr_hom (liftComplex_d g v h hg hv hh x i) t

/-- The first projection of `liftModule` at an object. -/
private def liftProjAt (x : Cᵒᵖ) : liftComplex g v h hg hv hh x ⟶ M.toEnrichedFunctor.obj x :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.fst k _ _)) (by
    intro i
    rw [liftComplex_d]
    rfl)

/-- The first projection of `liftModule`. -/
private def liftProj : liftModule g v h hg hv hh ⟶ M := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (liftProjAt g v h hg hv hh x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i j e => ?_
    rw [dgComp_v k _ _ _ i j j e (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) e]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    exact congrArg Prod.fst (liftModule_act g v h hg hv hh a e t)

private theorem liftProj_component (x : Cᵒᵖ) :
    moduleComponent (liftProj g v h hg hv hh) x = liftProjAt g v h hg hv hh x := by
  ext1 i
  change ((liftProj g v h hg hv hh).dgApp x : Cochain _ _ 0).v i i _ = _
  unfold liftProj
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

private theorem exists_lift_at (g : N ⟶ P) (x : Cᵒᵖ) [QuasiIso (moduleComponent g x)]
    {a a' b b' c : ℤ} (ha : a + 0 = a') (hb : b + 0 = b') (hab : a + 1 = b) (hc : c + 1 = a')
    (y : Fiber N x b) (z : Fiber P x a')
    (hy : (N.toEnrichedFunctor.obj x).d b (b + 1) y = 0)
    (hz : (P.toEnrichedFunctor.obj x).d a' b' z =
      mapAt (moduleCycle g) x hb y) :
    ∃ (y₀ : Fiber N x a) (z₀ : Fiber P x c), (N.toEnrichedFunctor.obj x).d a b y₀ = y ∧
      mapAt (moduleCycle g) x ha y₀ - z =
        (P.toEnrichedFunctor.obj x).d c a' z₀ := by
  obtain rfl : a' = a := by omega
  obtain rfl : b' = b := by omega
  rw [mapAt_moduleCycle] at hz
  simp only [mapAt_moduleCycle]
  set φ := moduleComponent g x
  obtain ⟨y₁, hy₁⟩ := ((moduleCat_quasiIsoAt_iff φ a' b' (b' + 1) (by simp; omega) (by simp)).mp
    inferInstance).1 y hy z hz
  obtain ⟨y₂, w, hy₂, hw⟩ := ((moduleCat_quasiIsoAt_iff φ c a' b' (by simp; omega)
    (by simp; omega)).mp inferInstance).2 (φ.f a' y₁ - z) (by
      rw [map_sub, hz, ← hy₁, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        φ.comm, sub_self])
  refine ⟨y₁ - y₂, w, by rw [map_sub, hy₁, hy₂, sub_zero], ?_⟩
  rw [map_sub, sub_right_comm, ← hw]
  abel

private theorem liftProjAt_quasiIso (g : N ⟶ P)
    (hh : dgDifferential k (l + 1) h = dgComp k v (moduleCycle g) (add_zero _)) (x : Cᵒᵖ)
    [QuasiIso (moduleComponent g x)] :
    QuasiIso (liftProjAt (moduleCycle g) v h (dgDifferential_moduleCycle g) hv hh x) := by
  rw [quasiIso_iff]
  intro n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i + 1 := ⟨n - 1, by omega⟩
  rw [moduleCat_quasiIsoAt_iff _ i (i + 1) (i + 1 + 1) (by simp) (by simp)]
  constructor
  · intro t ht (w : Fiber M x i) hw
    change LiftTerm M N P l x (i + 1) at t
    change (M.toEnrichedFunctor.obj x).d i (i + 1) w = t.1 at hw
    rw [liftComplex_d] at ht
    change liftD (moduleCycle g) v h x (i + 1) t = 0 at ht
    have e₁ : l.negOnePow • (liftD (moduleCycle g) v h x (i + 1) t).2.1 = 0 := by
      rw [ht]; exact smul_zero _
    have e₂ : l.negOnePow • (liftD (moduleCycle g) v h x (i + 1) t).2.2 = 0 := by
      rw [ht]; exact smul_zero _
    rw [liftD_snd, smul_smul, Int.units_mul_self, one_smul, sub_eq_zero] at e₁
    rw [liftD_thd, smul_smul, Int.units_mul_self, one_smul, sub_add_eq_add_sub, sub_eq_zero] at e₂
    have ev := d_mapAt_of_closed v hv x (show i + (l + 1 + 1) = i + 1 + l + 1 by omega)
      (show i + 1 + (l + 1 + 1) = i + 1 + 1 + l + 1 by omega) rfl w
    have eh := d_mapAt_of_primitive (moduleCycle g) v h hh x
      (show i + (l + 1) = i + 1 + l by omega) (show i + 1 + (l + 1) = i + 1 + 1 + l by omega)
      (show i + (l + 1 + 1) = i + 1 + l + 1 by omega) (by omega) w
    rw [hw] at ev eh
    obtain ⟨y, z, hy, hz⟩ := exists_lift_at g x (a := i + l + 1) (a' := i + 1 + l)
      (b := i + 1 + l + 1) (b' := i + 1 + 1 + l) (c := i + l) (by omega) (by omega) (by omega)
      (by omega) (mapAt v x (by omega) w - l.negOnePow • t.2.1)
      (mapAt h x (by omega) w - l.negOnePow • t.2.2) (by
        have hN : i + 1 + l + 1 + 1 = i + 1 + 1 + l + 1 := by omega
        rw [hN, map_sub, map_zsmul_unit, ev, e₁, sub_self]) (by
        rw [map_sub, map_zsmul_unit, eh, map_sub, map_zsmul_unit, ← e₂, smul_add]
        abel)
    refine ⟨((w, y, z) : LiftTerm M N P l x i), ?_⟩
    rw [liftComplex_d]
    refine Prod.ext hw (Prod.ext ?_ ?_)
    · refine (liftD_snd _ _ _ _ _ _).trans ?_
      dsimp only
      rw [hy, sub_sub_cancel, smul_smul, Int.units_mul_self, one_smul]
    · refine (liftD_thd _ _ _ _ _ _).trans ?_
      dsimp only
      rw [← hz, sub_sub_cancel_left, neg_sub, sub_add_cancel, smul_smul, Int.units_mul_self,
        one_smul]
  · intro (m : Fiber M x (i + 1)) hm
    have ev := d_mapAt_of_closed v hv x (show i + 1 + (l + 1 + 1) = i + 1 + 1 + l + 1 by omega)
      (show i + 1 + 1 + (l + 1 + 1) = i + 1 + 1 + l + 1 + 1 by omega) rfl m
    have eh := d_mapAt_of_primitive (moduleCycle g) v h hh x
      (show i + 1 + (l + 1) = i + 1 + 1 + l by omega)
      (show i + 1 + 1 + (l + 1) = i + 1 + 1 + 1 + l by omega)
      (show i + 1 + (l + 1 + 1) = i + 1 + 1 + l + 1 by omega) (by omega) m
    rw [hm, map_zero, smul_zero] at ev eh
    obtain ⟨y, z, hy, hz⟩ := exists_lift_at g x (a := i + 1 + l + 1) (a' := i + 1 + 1 + l)
      (b := i + 1 + 1 + l + 1) (b' := i + 1 + 1 + 1 + l) (c := i + 1 + l) (by omega) (by omega)
      (by omega) (by omega) (mapAt v x (by omega) m) (mapAt h x (by omega) m) ev
      (eh.trans (sub_zero _))
    refine ⟨((m, y, z) : LiftTerm M N P l x (i + 1)), 0, ?_, ?_⟩
    · rw [liftComplex_d]
      refine Prod.ext hm (Prod.ext ?_ ?_)
      · refine (liftD_snd _ _ _ _ _ _).trans ?_
        dsimp only
        rw [hy, sub_self, smul_zero]; rfl
      · refine (liftD_thd _ _ _ _ _ _).trans ?_
        dsimp only
        rw [← hz, sub_sub_cancel_left, neg_add_cancel, smul_zero]; rfl
    · rw [map_zero, add_zero]; rfl

/-- Reindexing of the graded pieces of a right DG module along an equality of degrees. -/
private def reindex (N : RightModule k C) (x : Cᵒᵖ) {i j : ℤ} (h : i = j) :
    Fiber N x i →ₗ[k] Fiber N x j :=
  (eqToHom (congrArg (N.toEnrichedFunctor.obj x).X h)).hom

private theorem reindex_rfl (N : RightModule k C) (x : Cᵒᵖ) {i : ℤ} (m : Fiber N x i) :
    reindex N x rfl m = m := rfl

private theorem reindex_act {x y : Cᵒᵖ} {p i i' j j' : ℤ} (a : DGHom k p x y) (h : i + p = j)
    (hi : i = i') (hj : j = j') (m : Fiber N x i) :
    reindex N y hj (act N a h m) = act N a (by omega) (reindex N x hi m) := by
  subst hi hj; rfl

/-- **Homogeneous maps out of a cofibrant DG module lift along quasi-isomorphisms.** Let `M` be a
cofibrant right DG module and `g : N ⟶ P` a componentwise quasi-isomorphism. If `v : M → N` is a
closed homogeneous map and `h : M → P` has differential `v ≫ g`, then `v` is the differential of
some `ν`, and `ν ≫ g - h` is the differential of some `ρ`. -/
public theorem exists_dgDifferential_eq (hM : IsCofibrantModule M) (g : N ⟶ P)
    (hg : ∀ x, QuasiIso (moduleComponent g x)) (hv : dgDifferential k (l + 1 + 1) v = 0)
    (hh : dgDifferential k (l + 1) h = dgComp k v (moduleCycle g) (add_zero _)) :
    ∃ (ν : DGHom k (l + 1) M N) (ρ : DGHom k l M P), dgDifferential k (l + 1) ν = v ∧
      dgDifferential k l ρ = dgComp k ν (moduleCycle g) (add_zero _) - h := by
  let T := liftModule (moduleCycle g) v h (dgDifferential_moduleCycle g) hv hh
  let π : T ⟶ M := liftProj (moduleCycle g) v h (dgDifferential_moduleCycle g) hv hh
  obtain ⟨s, hs⟩ := hM T M π (fun x => by
    rw [liftProj_component]
    exact ⟨liftProjAt_quasiIso v h hv g hh x, fun i m => ⟨(m, 0, 0), rfl⟩⟩) (𝟙 M)
  let σ (x : Cᵒᵖ) (i : ℤ) : Fiber M x i →ₗ[k] LiftTerm M N P l x i :=
    ((moduleComponent s x).f i).hom
  have hσ₁ (x : Cᵒᵖ) (i : ℤ) (m : Fiber M x i) : (σ x i m).1 = m := by
    have e := congrArg (fun r => moduleComponent r x) hs
    rw [moduleComponent_comp, liftProj_component, show moduleComponent (𝟙 M) x = 𝟙 _ from
      (moduleEvaluationFunctor x).map_id M] at e
    exact congrArg (fun r : M.toEnrichedFunctor.obj x ⟶ M.toEnrichedFunctor.obj x => r.f i m) e
  have hσd (x : Cᵒᵖ) (i : ℤ) (m : Fiber M x i) :
      σ x (i + 1) ((M.toEnrichedFunctor.obj x).d i (i + 1) m) =
        liftD (moduleCycle g) v h x i (σ x i m) := by
    refine Eq.trans ?_ (liftModule_d (moduleCycle g) v h (dgDifferential_moduleCycle g) hv hh x i _)
    exact (ConcreteCategory.congr_hom ((moduleComponent s x).comm i (i + 1)) m).symm
  have hσa {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (e : i + p = j) (m : Fiber M x i) :
      σ y j (act M a e m) = liftAct a e (σ x i m) :=
    (moduleComponent_act s a e m).trans
      (liftModule_act (moduleCycle g) v h (dgDifferential_moduleCycle g) hv hh a e _)
  let ν : DGHom k (l + 1) M N := ofMapAt
    (fun x i j e => reindex N x (show i + l + 1 = j by omega) ∘ₗ LinearMap.fst k _ _ ∘ₗ
      LinearMap.snd k _ _ ∘ₗ σ x i) (by
    intro x y p a i j i' j' e₁ e₂ e₃ e₄ m
    change reindex N y _ (σ y i' (act M a e₁ m)).2.1 = _ • act N a e₄ (reindex N x _ (σ x i m).2.1)
    rw [hσa, liftAct_snd, map_zsmul_unit, reindex_act])
  let ρ : DGHom k l M P := ofMapAt
    (fun x i j e => reindex P x e ∘ₗ LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _ ∘ₗ σ x i) (by
    intro x y p a i j i' j' e₁ e₂ e₃ e₄ m
    change reindex P y _ (σ y i' (act M a e₁ m)).2.2 = _ • act P a e₄ (reindex P x _ (σ x i m).2.2)
    rw [hσa, liftAct_thd, map_zsmul_unit, reindex_act])
  have hν (x : Cᵒᵖ) {i j : ℤ} (e : i + (l + 1) = j) (m : Fiber M x i) :
      mapAt ν x e m = reindex N x (by omega) (σ x i m).2.1 := by
    rw [mapAt_ofMapAt]; rfl
  have hρ (x : Cᵒᵖ) {i j : ℤ} (e : i + l = j) (m : Fiber M x i) :
      mapAt ρ x e m = reindex P x e (σ x i m).2.2 := by
    rw [mapAt_ofMapAt]; rfl
  refine ⟨ν, ρ, ext_mapAt fun x i j e m => ?_, ext_mapAt fun x i j e m => ?_⟩
  · obtain rfl : j = i + 1 + l + 1 := by omega
    rw [mapAt_dgDifferential ν x e (j := i + l + 1) (i' := i + 1) (by omega) (by omega), hν, hν,
      hσd, liftD_snd, hσ₁, reindex_rfl, reindex_rfl, Int.negOnePow_succ, Int.negOnePow_succ,
      neg_neg, smul_smul, Int.units_mul_self, one_smul]
    abel
  · obtain rfl : j = i + 1 + l := by omega
    rw [mapAt_dgDifferential ρ x e (j := i + l) (i' := i + 1) (by omega) (by omega), hρ, hρ,
      hσd, liftD_thd, hσ₁, reindex_rfl, reindex_rfl, mapAt_sub, mapAt_dgComp ν (moduleCycle g)
      (add_zero _) x (j := i + l + 1) (by omega) (by omega) (by omega), hν, reindex_rfl, mul_zero,
      Int.negOnePow_zero, one_smul, Int.negOnePow_succ, smul_smul, neg_mul, Int.units_mul_self,
      Units.neg_smul, one_smul]
    abel

end MathlibExt.CategoryTheory.DGModuleCofibrantHom
