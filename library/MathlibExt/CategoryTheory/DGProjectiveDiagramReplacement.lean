/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleDiagramModels
import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
import MathlibExt.CategoryTheory.DGPerfectExtension.GeneratorLifts
import Mathlib.Algebra.Module.Shrink

/-!
# A projective resolution of a diagram of right DG modules

A generator consists of a target vector and a proposed boundary expression one degree higher.
Its differential is prescribed when that expression is closed and augments to the differential
of the target vector. Close these generators under linear operations, the differential, the DG
action and the diagram arrows. Identify finite expressions that agree in every test. The space
of represented values stays small because it is an image of the expressions.

For the lifting property, test a pair of diagrams: the replacement itself and the source of the
trivial fibration. A generator lifts with its prescribed boundary by correcting a preimage with
a primitive in the kernel. Projection to the second diagram gives a lift natural in every arrow.

For resolutions of individual DG modules by modules with property (P), see
[B. Keller, *Deriving DG categories* (§3.1, Theorem (b), p. 69)][keller1994deriving].
-/

noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleDiagramModels
open CochainComplex.HomComplex

universe u

namespace DiagramCells

variable {k : Type u} [Field k] {C : DGCat k} {J : Type u} [Category.{u} J]

private abbrev Diagram (k : Type u) [Field k] (C : DGCat k) (J : Type u) [Category.{u} J] :=
  J ⥤ RightModule k C

private abbrev Val (A : Diagram k C J) (j : J) (x : Cᵒᵖ) (n : ℤ) := Fiber (A.obj j) x n

private abbrev d {M : RightModule k C} {x : Cᵒᵖ} {n : ℤ} :=
  ((M.toEnrichedFunctor.obj x).d n (n + 1)).hom

private abbrev atHom {M N : RightModule k C} (f : M ⟶ N) (x : Cᵒᵖ) (n : ℤ) :=
  ((moduleComponent f x).f n).hom

private inductive Term (D : Diagram k C J) : J → Cᵒᵖ → ℤ → Type u where
  | zero {j x n} : Term D j x n
  | add {j x n} : Term D j x n → Term D j x n → Term D j x n
  | scale {j x n} : k → Term D j x n → Term D j x n
  | diff {j x n} : Term D j x n → Term D j x (n + 1)
  | action {j x y n p m} : DGHom k p x y → n + p = m → Term D j x n → Term D j y m
  | edge {i j x n} : (i ⟶ j) → Term D i x n → Term D j x n
  | cell {j x n} : Val D j x n → Term D j x (n + 1) → Term D j x n

variable (D : Diagram k C J)

private abbrev Filler (A : Diagram k C J) := ∀ {j x n}, Val D j x n → Term D j x (n + 1) →
  Val A j x (n + 1) → Val A j x n

private def eval {A : Diagram k C J} (fill : Filler D A) : ∀ {j x n}, Term D j x n → Val A j x n
  | _, _, _, .zero => 0
  | _, _, _, .add t s => eval fill t + eval fill s
  | _, _, _, .scale c t => c • eval fill t
  | j, _, _, .diff t => d (M := A.obj j) (eval fill t)
  | j, _, _, .action a h t => act (A.obj j) a h (eval fill t)
  | _, x, n, .edge a t => atHom (A.map a) x n (eval fill t)
  | _, _, _, .cell v t => fill v t (eval fill t)

private abbrev aug {j x n} (t : Term D j x n) : Val D j x n :=
  eval D (A := D) (fun v _ _ => v) t

-- Each test interprets a new generator with its prescribed boundary when the boundary
-- expression is closed in both coordinates and lies over the differential of its label.
private structure Test where
  obj : Bool → Diagram k C J
  fill : ∀ b, Filler D (obj b)
  boundary : ∀ {j x n} (v : Val D j x n) (t : Term D j x (n + 1)),
    aug D t = d (M := D.obj j) v →
    (∀ b, d (M := (obj b).obj j) (eval D (fill b) t) = 0) →
    ∀ b, d (M := (obj b).obj j) (fill b v t (eval D (fill b) t)) = eval D (fill b) t

private abbrev Family (j : J) (x : Cᵒᵖ) (n : ℤ) := ∀ (P : Test D) (b : Bool), Val (P.obj b) j x n

private def values {j x n} (t : Term D j x n) : Family D j x n :=
  fun P b => eval D (P.fill b) t

private def represented (j : J) (x : Cᵒᵖ) (n : ℤ) : Submodule k (Family D j x n) where
  carrier := Set.range (values D)
  zero_mem' := ⟨.zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.add s t, rfl⟩
  smul_mem' := by
    rintro c _ ⟨t, rfl⟩
    exact ⟨.scale c t, rfl⟩

private instance smallRepresented (j : J) (x : Cᵒᵖ) (n : ℤ) : Small.{u} (represented D j x n) :=
  small_of_injective_of_exists (values D) Subtype.val_injective Subtype.property

private abbrev Piece (j : J) (x : Cᵒᵖ) (n : ℤ) := Shrink.{u} (represented D j x n)

private abbrev unpack {j x n} := Shrink.linearEquiv k (represented D j x n)

private def point {j x n} (P : Test D) (b : Bool) : Piece D j x n →ₗ[k] Val (P.obj b) j x n :=
  (LinearMap.proj b).comp <| (LinearMap.proj P).comp <|
    (represented D j x n).subtype.comp (unpack D).toLinearMap

private theorem point_ext {j x n} {s t : Piece D j x n}
    (h : ∀ P b, point D P b s = point D P b t) : s = t :=
  (unpack D).injective (Subtype.ext (funext fun P => funext (h P)))

private def termVal {j x n} (t : Term D j x n) : Piece D j x n :=
  (unpack D).symm ⟨values D t, t, rfl⟩

private theorem point_term {j x n} (P : Test D) (b : Bool) (t : Term D j x n) :
    point D P b (termVal D t) = eval D (P.fill b) t := by
  change ((unpack D) ((unpack D).symm _) : represented D j x n).val P b = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem term_onto {j x n} (s : Piece D j x n) : ∃ t, termVal D t = s := by
  obtain ⟨t, ht⟩ := ((unpack D) s).property
  exact ⟨t, (unpack D).injective ((LinearEquiv.apply_symm_apply ..).trans (Subtype.ext ht))⟩

-- Restrict a coordinatewise linear operation to the small space of represented families.
private def onPieces {j x n j' x' n'}
    (f : ∀ (P : Test D) (b : Bool), Val (P.obj b) j x n →ₗ[k] Val (P.obj b) j' x' n')
    (op : Term D j x n → Term D j' x' n')
    (hop : ∀ t P b, eval D (P.fill b) (op t) = f P b (eval D (P.fill b) t)) :
    Piece D j x n →ₗ[k] Piece D j' x' n' := by
  let m : Piece D j x n →ₗ[k] Family D j' x' n' :=
    LinearMap.pi fun P => LinearMap.pi fun b => (f P b).comp (point D P b)
  refine (unpack D).symm.toLinearMap.comp (m.codRestrict _ ?_)
  intro s
  obtain ⟨t, rfl⟩ := term_onto D s
  exact ⟨op t, funext fun P => funext fun b => (hop t P b).trans
    (congrArg (f P b) (point_term D P b t).symm)⟩

private theorem point_onPieces {j x n j' x' n'}
    (f : ∀ (P : Test D) (b : Bool), Val (P.obj b) j x n →ₗ[k] Val (P.obj b) j' x' n')
    (op : Term D j x n → Term D j' x' n') (hop) (P : Test D) (b : Bool) (s : Piece D j x n) :
    point D P b (onPieces D f op hop s) = f P b (point D P b s) := by
  change ((unpack D) ((unpack D).symm _) : represented D j' x' n').val P b = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def differential (j : J) (x : Cᵒᵖ) (n : ℤ) : Piece D j x n →ₗ[k] Piece D j x (n + 1) :=
  onPieces D (fun P b => d (M := (P.obj b).obj j)) Term.diff (fun _ _ _ => rfl)

private theorem point_diff {j x n} (P : Test D) (b : Bool) (s : Piece D j x n) :
    point D P b (differential D j x n s) = d (M := (P.obj b).obj j) (point D P b s) :=
  point_onPieces D _ _ _ P b s

private theorem dd {M : RightModule k C} {x : Cᵒᵖ} {n : ℤ} (s : Fiber M x n) :
    d (M := M) (d (M := M) s) = 0 := by
  change ((M.toEnrichedFunctor.obj x).d n (n + 1) ≫
    (M.toEnrichedFunctor.obj x).d (n + 1) (n + 1 + 1)) s = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

private abbrev complex (j : J) (x : Cᵒᵖ) : Cochains k :=
  CochainComplex.of (fun n => ModuleCat.of k (Piece D j x n))
    (fun n => ModuleCat.ofHom (differential D j x n)) (fun n => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun s => point_ext D fun P b => ?_
      change point D P b (differential D j x (n + 1) (differential D j x n s)) = point D P b 0
      rw [point_diff, point_diff, map_zero, dd])

private theorem complex_d (j : J) (x : Cᵒᵖ) (n : ℤ) :
    (complex D j x).d n (n + 1) = ModuleCat.ofHom (differential D j x n) :=
  CochainComplex.of_d (fun i => ModuleCat.of k (Piece D j x i))
    (fun i => ModuleCat.ofHom (differential D j x i)) n

private def action {j : J} {x y : Cᵒᵖ} {n p m : ℤ} (a : DGHom k p x y) (h : n + p = m) :
    Piece D j x n →ₗ[k] Piece D j y m :=
  onPieces D (fun P b => act ((P.obj b).obj j) a h) (Term.action a h) (fun _ _ _ => rfl)

private theorem point_action {j : J} {x y : Cᵒᵖ} {n p m : ℤ} (a : DGHom k p x y)
    (h : n + p = m) (P : Test D) (b : Bool) (s : Piece D j x n) :
    point D P b (action D a h s) = act ((P.obj b).obj j) a h (point D P b s) :=
  point_onPieces D _ _ _ P b s

private def coaction (j : J) {x y : Cᵒᵖ} (p : ℤ) : DGHom k p x y →ₗ[k]
    Cochain (complex D j x) (complex D j y) p where
  toFun a := Cochain.mk fun _ _ h => ModuleCat.ofHom (action D a h)
  map_add' a a' := by
    refine Cochain.ext _ _ fun i m h => ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    change action D (a + a') h s = action D a h s + action D a' h s
    exact point_ext D fun P b => by rw [map_add, point_action, point_action, point_action, act_add]
  map_smul' c a := by
    refine Cochain.ext _ _ fun i m h => ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    change action D (c • a) h s = c • action D a h s
    exact point_ext D fun P b => by rw [map_smul, point_action, point_action, act_smul]

private abbrev moduleAt (j : J) : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (complex D j) (fun {x y} => coaction D j) ?_ ?_ ?_⟩
  · intro x y p a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i m h => ?_
    obtain rfl : m = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) h (i + p) (i + 1) (by omega) rfl, complex_d, complex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun s => point_ext D fun P b => ?_)
    change point D P b (action D (dgDifferential k p a) h s) = point D P b
      (differential D j y _ (action D a rfl s) +
        (p + 1).negOnePow • action D a (by omega) (differential D j x i s))
    rw [map_add, Units.smul_def, map_zsmul, point_diff, point_action, point_action, point_action,
      point_diff]
    exact StablePart.act_d a rfl _
  · intro x
    rw [dgId_linearHomComplex]
    apply Cochain.ext₀
    intro i
    refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    change Piece D j x i at s
    change action D (dgId k x) (add_zero i) s = s
    exact point_ext D fun P b => (point_action ..).trans (act_id _)
  · intro x y z p q n a a' h
    refine Cochain.ext _ _ fun i m hm => ?_
    rw [dgComp_v k _ _ h i (i + p) m rfl (by omega)]
    refine ModuleCat.hom_ext (LinearMap.ext fun s => point_ext D fun P b => ?_)
    change point D P b (action D (dgComp k a a' h) hm s) = point D P b
      ((p * q).negOnePow • action D a' (by omega) (action D a rfl s))
    rw [Units.smul_def, map_zsmul, point_action, point_action, point_action]
    exact StablePart.act_comp a a' h rfl (by omega) _

private theorem module_action {j : J} {x y : Cᵒᵖ} {n p m : ℤ} (a : DGHom k p x y)
    (h : n + p = m) (s : Piece D j x n) : act (moduleAt D j) a h s = action D a h s := by
  unfold act moduleAt
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

private theorem at_comp {L M N : RightModule k C} (f : L ⟶ M) (g : M ⟶ N) (x : Cᵒᵖ)
    (n : ℤ) (s : Fiber L x n) : atHom (f ≫ g) x n s = atHom g x n (atHom f x n s) := by
  unfold atHom
  rw [moduleComponent_comp]
  rfl

private theorem at_id {M : RightModule k C} (x : Cᵒᵖ) (n : ℤ) (s : Fiber M x n) :
    atHom (𝟙 M) x n s = s := by
  have e := (moduleEvaluationFunctor (k := k) x).map_id M
  exact congrArg (fun f : M.toEnrichedFunctor.obj x ⟶ M.toEnrichedFunctor.obj x => f.f n s) e

private theorem at_diff {M N : RightModule k C} (f : M ⟶ N) (x : Cᵒᵖ) (n : ℤ) (s : Fiber M x n) :
    atHom f x (n + 1) (d (M := M) s) = d (M := N) (atHom f x n s) :=
  congrArg (fun z : Fiber M x n ⟶ Fiber N x (n + 1) => z s) ((moduleComponent f x).comm ..).symm

private theorem hom_ext {M N : RightModule k C} {f g : M ⟶ N}
    (h : ∀ x n (s : Fiber M x n), atHom f x n s = atHom g x n s) : f = g := by
  apply DGNatTrans.ext_dgApp
  intro x
  apply Cochain.ext₀
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext (h x n))

private structure Maps (M N : RightModule k C) where
  f : ∀ x n, Fiber M x n →ₗ[k] Fiber N x n
  diff : ∀ x n s, f x (n + 1) (d (M := M) s) = d (M := N) (f x n s)
  action : ∀ {x y : Cᵒᵖ} {p i m : ℤ} (a : DGHom k p x y) (h : i + p = m) (s : Fiber M x i),
    f y m (act M a h s) = act N a h (f x i s)

private def Maps.chain {M N : RightModule k C} (L : Maps M N) (x : Cᵒᵖ) :
    M.toEnrichedFunctor.obj x ⟶ N.toEnrichedFunctor.obj x where
  f n := ModuleCat.ofHom (L.f x n)
  comm' n m := by
    rintro (rfl : n + 1 = m)
    exact ModuleCat.hom_ext (LinearMap.ext fun s => (L.diff x n s).symm)

private def Maps.hom {M N : RightModule k C} (L : Maps M N) : M ⟶ N := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (L.chain x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i m h => ?_
    rw [dgComp_v k _ _ _ i m m h (add_zero m), dgComp_v k _ _ _ i i m (add_zero i) h,
      Cochain.ofHom_v, Cochain.ofHom_v, mul_zero, zero_mul, Int.negOnePow_zero]
    simp only [one_smul]
    exact ModuleCat.hom_ext (LinearMap.ext (L.action a h))

private theorem Maps.at_hom {M N : RightModule k C} (L : Maps M N) (x : Cᵒᵖ) (n : ℤ)
    (s : Fiber M x n) : atHom L.hom x n s = L.f x n s := by
  change ((L.hom.dgApp x : Cochain _ _ 0).v n n _) s = _
  unfold Maps.hom
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp, Cochain.ofHom_v] <;> first | assumption | rfl

private def edge {i j : J} (e : i ⟶ j) (x : Cᵒᵖ) (n : ℤ) : Piece D i x n →ₗ[k] Piece D j x n :=
  onPieces D (fun P b => atHom ((P.obj b).map e) x n) (Term.edge e) (fun _ _ _ => rfl)

private theorem point_edge {i j : J} (e : i ⟶ j) {x : Cᵒᵖ} {n : ℤ} (P : Test D) (b : Bool)
    (s : Piece D i x n) : point D P b (edge D e x n s) = atHom ((P.obj b).map e) x n
      (point D P b s) := point_onPieces D _ _ _ P b s

private theorem module_diff {i : J} {x : Cᵒᵖ} {n : ℤ} (s : Piece D i x n) :
    d (M := moduleAt D i) s = differential D i x n s :=
  congrArg (fun f : (complex D i x).X n ⟶ (complex D i x).X (n + 1) => f s) (complex_d ..)

private def edgeMaps {i j : J} (e : i ⟶ j) : Maps (moduleAt D i) (moduleAt D j) where
  f := edge D e
  diff x n s := by
    change Piece D i x n at s
    erw [module_diff, module_diff]
    change edge D e x (n + 1) (differential D i x n s) = differential D j x n (edge D e x n s)
    exact point_ext D fun P b => by rw [point_edge, point_diff, point_diff, point_edge, at_diff]
  action {x y p n m} a h s := by
    change Piece D i x n at s
    erw [module_action, module_action]
    change edge D e y m (action D a h s) = action D a h (edge D e x n s)
    exact point_ext D fun P b => by
      rw [point_edge, point_action, point_action, point_edge]
      exact moduleComponent_act ..

private def diagram : Diagram k C J where
  obj := moduleAt D
  map e := (edgeMaps D e).hom
  map_id i := hom_ext fun x n s => by
    change Piece D i x n at s
    erw [Maps.at_hom, at_id]
    change edge D (𝟙 i) x n s = s
    exact point_ext D fun P b => by rw [point_edge, (P.obj b).map_id, at_id]
  map_comp {i j l} e e' := hom_ext fun x n s => by
    change Piece D i x n at s
    erw [at_comp, Maps.at_hom, Maps.at_hom, Maps.at_hom]
    apply point_ext D
    intro P b
    change point D P b (edge D (e ≫ e') x n s) = point D P b (edge D e' x n (edge D e x n s))
    rw [point_edge, point_edge, point_edge, Functor.map_comp, at_comp]

private theorem diagram_edge {i j : J} (e : i ⟶ j) (x : Cᵒᵖ) (n : ℤ) (s : Piece D i x n) :
    atHom ((diagram D).map e) x n s = edge D e x n s := Maps.at_hom ..

private def projectMaps (P : Test D) (b : Bool) (j : J) : Maps ((diagram D).obj j) ((P.obj b).obj j)
    where
  f _ _ := point D P b
  diff x n s := by
    change Piece D j x n at s
    exact (congrArg (point D P b) (module_diff D s)).trans (point_diff D P b s)
  action a h s := (congrArg (point D P b) (module_action D a h s)).trans (point_action D a h P b s)

private def project (P : Test D) (b : Bool) : diagram D ⟶ P.obj b where
  app j := (projectMaps D P b j).hom
  naturality i j e := hom_ext fun x n s => by
    rw [at_comp, at_comp, Maps.at_hom, Maps.at_hom]
    exact (congrArg (point D P b) (diagram_edge D e x n s)).trans (point_edge D e P b s)

private theorem project_term (P : Test D) (b : Bool) {j x n} (t : Term D j x n) :
    atHom ((project D P b).app j) x n (termVal D t) = eval D (P.fill b) t :=
  (Maps.at_hom ..).trans (point_term D P b t)

private def targetTest : Test D where
  obj _ := D
  fill _ := fun v _ _ => v
  boundary _ _ hv _ _ := hv.symm

private def augmentation : diagram D ⟶ D := project D (targetTest D) false

private theorem aug_term {j x n} (t : Term D j x n) :
    atHom ((augmentation D).app j) x n (termVal D t) = aug D t :=
  project_term D (targetTest D) false t

private theorem cell_boundary {j x n} (v : Val D j x n) (t : Term D j x (n + 1))
    (hv : aug D t = d (M := D.obj j) v) (ht : differential D j x _ (termVal D t) = 0) :
    differential D j x n (termVal D (.cell v t)) = termVal D t := by
  apply point_ext D
  intro P b
  rw [point_diff, point_term, point_term]
  apply P.boundary v t hv
  intro l
  have he := congrArg (point D P l) ht
  rwa [point_diff, point_term, map_zero] at he

private theorem lift_boundary {j x n} (v : Val D j x n) (s : Val (diagram D) j x (n + 1))
    (hv : atHom ((augmentation D).app j) x _ s = d (M := D.obj j) v)
    (hs : d (M := (diagram D).obj j) s = 0) :
    ∃ w : Val (diagram D) j x n, atHom ((augmentation D).app j) x n w = v ∧
      d (M := (diagram D).obj j) w = s := by
  obtain ⟨t, rfl⟩ := term_onto D s
  refine ⟨termVal D (.cell v t), aug_term D (.cell v t), (module_diff D _).trans ?_⟩
  exact cell_boundary D v t ((aug_term D t).symm.trans hv) ((module_diff D _).symm.trans hs)

private theorem trivial (j : J) : IsModuleTrivialFibration ((augmentation D).app j) := by
  intro x
  constructor
  · rw [quasiIso_iff]
    intro n
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i + 1 := ⟨n - 1, by omega⟩
    rw [quasiIsoAt_iff' _ i _ (i + 1 + 1) (by simp) (by simp)]
    apply quasiIso_of_lifts
    · intro s hs v hv
      obtain ⟨w, hw⟩ := lift_boundary D (j := j) (x := x) v s hv.symm hs
      exact ⟨w, hw.2⟩
    · intro v hv
      obtain ⟨w, hw, hd⟩ := lift_boundary D (j := j) (x := x) v 0
        ((map_zero _).trans hv.symm) (map_zero _)
      exact ⟨w, hd, hw⟩
  · intro n v
    exact ⟨termVal D (.cell v .zero), aug_term D (.cell v .zero)⟩

private def ownFill : Filler D (diagram D) := fun v t _ => termVal D (.cell v t)

private theorem own_eval {j x n} (t : Term D j x n) : eval D (ownFill D) t = termVal D t := by
  induction t with
  | zero =>
    apply point_ext D
    intro P b
    change point D P b 0 = _
    rw [map_zero, point_term, eval]
  | add s t hs ht =>
    rw [eval, hs, ht]
    apply point_ext D
    intro P b
    change point D P b (termVal D s + termVal D t) = _
    rw [map_add, point_term, point_term, point_term, eval]
  | scale c t ht =>
    rw [eval, ht]
    apply point_ext D
    intro P b
    change point D P b (c • termVal D t) = _
    rw [map_smul, point_term, point_term, eval]
  | diff t ht =>
    rw [eval, ht]
    refine (module_diff D _).trans (point_ext D fun P b => ?_)
    rw [point_diff, point_term, point_term, eval]
  | action a h t ht =>
    rw [eval, ht]
    refine (module_action D a h _).trans (point_ext D fun P b => ?_)
    rw [point_action, point_term, point_term, eval]
  | edge e t ht =>
    rw [eval, ht]
    refine (diagram_edge D e _ _ _).trans (point_ext D fun P b => ?_)
    rw [point_edge, point_term, point_term, eval]
  | cell => rfl

private theorem natural_at {A B : Diagram k C J} (f : A ⟶ B) {i j : J} (e : i ⟶ j)
    (x : Cᵒᵖ) (n : ℤ) (s : Val A i x n) :
    atHom (f.app j) x n (atHom (A.map e) x n s) = atHom (B.map e) x n (atHom (f.app i) x n s) :=
  (at_comp ..).symm.trans ((congrArg (fun g => atHom g x n s) (f.naturality e)).trans (at_comp ..))

-- Evaluations into different diagrams intertwine along a natural transformation as soon as
-- the choices on new disk generators intertwine.
private theorem eval_map {A B : Diagram k C J} (f : A ⟶ B) (a : Filler D A) (b : Filler D B)
    (hc : ∀ {j x n} (v : Val D j x n) (t : Term D j x (n + 1)),
      atHom (f.app j) x n (a v t (eval D a t)) = b v t (eval D b t))
    {j x n} (t : Term D j x n) : atHom (f.app j) x n (eval D a t) = eval D b t := by
  induction t with
  | zero => exact map_zero _
  | add s t hs ht => rw [eval, eval, map_add, hs, ht]
  | scale c t ht => rw [eval, eval, map_smul, ht]
  | diff t ht => rw [eval, eval, at_diff, ht]
  | action g h t ht =>
    exact (moduleComponent_act _ g h _).trans (congrArg _ ht)
  | edge e t ht => exact (natural_at f e _ _ _).trans (congrArg _ ht)
  | cell v t _ => exact hc v t

-- Correct a degreewise preimage by a primitive in the kernel, if a boundary is prescribed.
private theorem choose_disk {A B : Cochains k} (p : A ⟶ B) (hq : QuasiIso p)
    (hs : ∀ n, Function.Surjective (p.f n)) {n : ℤ} (v : B.X n) (z : A.X (n + 1)) :
    ∃ w : A.X n, p.f n w = v ∧
      (A.d (n + 1) (n + 1 + 1) z = 0 → p.f (n + 1) z = B.d n (n + 1) v → A.d n (n + 1) w = z) := by
  obtain ⟨w, hw⟩ := hs n v
  by_cases h : A.d (n + 1) (n + 1 + 1) z = 0 ∧ p.f (n + 1) z = B.d n (n + 1) v
  · let r := z - A.d n (n + 1) w
    have hr : p.f (n + 1) r = 0 := by
      have e := congrArg (fun g : A.X n ⟶ B.X (n + 1) => g w) (p.comm n (n + 1)).symm
      change p.f (n + 1) (A.d n (n + 1) w) = B.d n (n + 1) (p.f n w) at e
      rw [map_sub, e, hw, h.2, sub_self]
    have dr : A.d (n + 1) (n + 1 + 1) r = 0 := by
      change A.d (n + 1) (n + 1 + 1) (z - A.d n (n + 1) w) = 0
      rw [map_sub, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d, h.1]
      exact sub_zero _
    obtain ⟨q, hq₀, hqd⟩ := MathlibExt.DGPerfectExtension.kernel_primitive p hq hs n _ rfl r hr dr
    exact ⟨q + w, by rw [map_add, hq₀, zero_add, hw], fun _ _ => by
      rw [map_add, hqd, sub_add_cancel]⟩
  · exact ⟨w, hw, fun hz hv => (h ⟨hz, hv⟩).elim⟩

variable {U V : Diagram k C J} (p : U ⟶ V) (hp : ∀ j, IsModuleTrivialFibration (p.app j))
variable (f : diagram D ⟶ V)

private def imageFill : Filler D V := fun {j x n} v t _ =>
  atHom (f.app j) x n (termVal D (.cell v t))

private def liftFill : Filler D U := fun {j x n} v t z =>
  (choose_disk (moduleComponent (p.app j) x) (hp j x).1 (hp j x).2
    (atHom (f.app j) x n (termVal D (.cell v t))) z).choose

private theorem lift_eval {j x n} (t : Term D j x n) :
    atHom (p.app j) x n (eval D (liftFill D p hp f) t) = atHom (f.app j) x n (termVal D t) := by
  refine (eval_map D p (liftFill D p hp f) (imageFill D f) ?_ t).trans ?_
  · intro j x n v t
    exact (choose_disk _ (hp j x).1 (hp j x).2 _ _).choose_spec.1
  · refine (eval_map D f (ownFill D) (imageFill D f) (fun _ _ => rfl) t).symm.trans ?_
    exact congrArg _ (own_eval D t)

private def liftTest : Test D where
  obj := fun b => bif b then U else diagram D
  fill
    | false => ownFill D
    | true => liftFill D p hp f
  boundary := by
    intro j x n v t hv hz
    have hz₀ := hz false
    change d (M := (diagram D).obj j) (eval D (ownFill D) t) = 0 at hz₀
    rw [own_eval] at hz₀
    have hcell : d (M := (diagram D).obj j) (termVal D (.cell v t)) = termVal D t :=
      (module_diff D _).trans (cell_boundary D v t hv ((module_diff D _).symm.trans hz₀))
    intro b
    cases b with
    | false => exact hcell.trans (own_eval D t).symm
    | true =>
      apply (choose_disk _ (hp j x).1 (hp j x).2 _ _).choose_spec.2 (hz true)
      exact (lift_eval D p hp f t).trans <|
        (congrArg (atHom (f.app j) x (n + 1)) hcell.symm).trans (at_diff ..)

private theorem cofibrant : IsProjectivelyCofibrant (diagram D) := by
  intro U V p hp f
  let P := liftTest D p hp f
  refine ⟨project D P true, NatTrans.ext (funext fun j => hom_ext fun x n s => ?_)⟩
  obtain ⟨t, rfl⟩ := term_onto D s
  exact (at_comp ..).trans <| (congrArg (atHom (p.app j) x n) (project_term D P true t)).trans
    (lift_eval D p hp f t)

end DiagramCells

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- The whole-diagram replacement is projective in the actual small diagram category. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_module_diagram_projective_replacement (k : Type u) [Field k]
    (C : DGCat k) (J : Type u) [Category.{u} J] (D : J ⥤ RightModule k C) :
  ProjectiveDiagramReplacement D where
  diagram := DiagramCells.diagram D
  augmentation := DiagramCells.augmentation D
  trivial := DiagramCells.trivial D
  cofibrant := DiagramCells.cofibrant D

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
