/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.Readout
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Native module inverse limits and the original additive families

For a ring-linear tower, the original coherent additive families are closed
under scalar multiplication. Their native submodule structure supplies a
module cone. The original algebraic lift becomes linear, and its existing
uniqueness law earns the module limit universal property. Forgetting scalars
commutes with the native chosen-limit comparison and every evaluation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR u

namespace AdditiveInverseTower.ModuleCategorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {R : Type uR} [Ring R]
  {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (step : ∀ n, A (n + 1) →ₗ[R] A n)

/-- The underlying original additive transition maps. -/
def additiveStep (n : ℕ) : A (n + 1) →+ A n :=
  (step n).toAddMonoidHom

/-- Scalar closure supplements the existing coherent subgroup. -/
def coherentSubmodule : Submodule R (∀ n, A n) :=
  { (AdditiveInverseTower.coherentSubgroup (additiveStep step)).toAddSubmonoid with
    smul_mem' := by
      intro r x hx n
      have h : step n (x (n + 1)) = x n := hx n
      change step n (r • x (n + 1)) = r • x n
      exact (map_smul (step n) r (x (n + 1))).trans (congrArg (fun a : A n => r • a) h) }

/-- The original coherent families inherit their native pointwise module structure. -/
instance coherentModuleStructure : Module R (Coherent (additiveStep step)) :=
  inferInstanceAs (Module R (coherentSubmodule step))

/-- The original evaluation map is linear for the earned module structure. -/
def evaluationLinear (n : ℕ) : Coherent (additiveStep step) →ₗ[R] A n :=
  { (AdditiveInverseTower.evaluation (additiveStep step) n).toAddHom with
    map_smul' := by
      intro r x
      change (r • x.1) n = r • x.1 n
      rfl }

/-- Forgetting scalars retains the original evaluation exactly. -/
@[simp] theorem evaluationLinear_toAddMonoidHom (n : ℕ) :
    (evaluationLinear step n).toAddMonoidHom =
      AdditiveInverseTower.evaluation (additiveStep step) n := rfl

/-- The original family condition is also the linear successor equation. -/
theorem evaluationLinear_compatible (n : ℕ) :
    (step n).comp (evaluationLinear step (n + 1)) = evaluationLinear step n := by
  apply LinearMap.ext
  intro x
  exact AdditiveInverseTower.evaluation_step (additiveStep step) n x

/-- The native opposite-sequence functor of the original linear tower. -/
def diagram : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
  Functor.ofOpSequence (X := fun n => ModuleCat.of R (A n))
    (fun n => ModuleCat.ofHom (step n))

/-- The diagram retains the original module in every degree. -/
@[simp] theorem diagram_obj (n : ℕ) :
    (diagram step).obj (op n) = ModuleCat.of R (A n) := rfl

/-- The native successor arrow is the original linear transition. -/
@[simp] theorem diagram_map_succ (n : ℕ) :
    (diagram step).map (homOfLE (Nat.le_add_right n 1)).op = ModuleCat.ofHom (step n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

variable {X : Type u} [AddCommGroup X] [Module R X]

/-- Linear compatibility retains the exact underlying additive equation. -/
theorem family_additive_compatible (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    (additiveStep step n).comp (f (n + 1)).toAddMonoidHom = (f n).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  exact congrArg (fun g : X →ₗ[R] A n => g x) (hf n)

/-- The existing additive lift is linear on the original coherent families. -/
def coherentLift (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) :
    X →ₗ[R] Coherent (additiveStep step) :=
  { (AdditiveInverseTower.lift (additiveStep step)
        (fun n => (f n).toAddMonoidHom) (family_additive_compatible step f hf)).toAddHom with
    map_smul' := by
      intro r x
      apply Subtype.ext
      funext n
      change f n (r • x) = r • f n x
      exact map_smul (f n) r x }

/-- The linear lift retains the original additive construction. -/
@[simp] theorem coherentLift_toAddMonoidHom (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) :
    (coherentLift step f hf).toAddMonoidHom =
      AdditiveInverseTower.lift (additiveStep step)
        (fun n => (f n).toAddMonoidHom) (family_additive_compatible step f hf) := rfl

/-- The linear lift is computed by each original evaluation. -/
theorem evaluationLinear_coherentLift (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    (evaluationLinear step n).comp (coherentLift step f hf) = f n := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun g : X →+ A n => g x)
    (AdditiveInverseTower.evaluation_lift (additiveStep step)
      (fun n => (f n).toAddMonoidHom) (family_additive_compatible step f hf) n)

/-- A compatible family of original linear maps gives a native module cone. -/
def familyCone (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) : Cone (diagram step) where
  pt := ModuleCat.of R X
  π := NatTrans.ofOpSequence
    (F := (Functor.const ℕᵒᵖ).obj (ModuleCat.of R X))
    (G := diagram step)
    (fun n => ModuleCat.ofHom (f n)) (by
      intro n
      simp only [Functor.const_obj_map, diagram_map_succ]
      apply ModuleCat.hom_ext
      change f n = (step n).comp (f (n + 1))
      exact (hf n).symm)

/-- The cone retains the original linear component. -/
@[simp] theorem familyCone_π (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    (familyCone step f hf).π.app (op n) = ModuleCat.ofHom (f n) := rfl

/-- The original coherent family module with its original evaluations. -/
def coherentCone : Cone (diagram step) :=
  familyCone step (evaluationLinear step) (evaluationLinear_compatible step)

/-- Its leg is the original evaluation made linear. -/
@[simp] theorem coherentCone_π (n : ℕ) :
    (coherentCone step).π.app (op n) = ModuleCat.ofHom (evaluationLinear step n) := rfl

/-- Linear components of an arbitrary native module cone. -/
def coneFamily (s : Cone (diagram step)) (n : ℕ) : s.pt →ₗ[R] A n :=
  (s.π.app (op n)).hom

/-- Native cone naturality is the original linear successor condition. -/
theorem coneFamily_compatible (s : Cone (diagram step)) (n : ℕ) :
    (step n).comp (coneFamily step s (n + 1)) = coneFamily step s n := by
  apply LinearMap.ext
  intro x
  have hw := congrArg (fun g : s.pt ⟶ (diagram step).obj (op n) => g.hom' x)
    (s.w (homOfLE (Nat.le_add_right n 1)).op)
  have hs := congrArg
    (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) =>
      g.hom' (s.π.app (op (n + 1)) x))
    (diagram_map_succ step n)
  change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op
    (s.π.app (op (n + 1)) x) = s.π.app (op n) x at hw
  change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op
    (s.π.app (op (n + 1)) x) = step n (s.π.app (op (n + 1)) x) at hs
  change step n (s.π.app (op (n + 1)) x) = s.π.app (op n) x
  exact hs.symm.trans hw

/-- The earned linear lift and the original additive uniqueness give the module limit. -/
def coherentConeIsLimit : IsLimit (coherentCone step) where
  lift s := ModuleCat.ofHom
    (coherentLift step (coneFamily step s) (coneFamily_compatible step s))
  fac s j := by
    apply ModuleCat.hom_ext
    exact evaluationLinear_coherentLift step
      (coneFamily step s) (coneFamily_compatible step s) j.unop
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := AdditiveInverseTower.lift_unique (additiveStep step)
      (fun n => (coneFamily step s n).toAddMonoidHom)
      (family_additive_compatible step (coneFamily step s) (coneFamily_compatible step s))
      m.hom'.toAddMonoidHom (fun n =>
        congrArg (fun g : s.pt ⟶ (diagram step).obj (op n) => g.hom'.toAddMonoidHom)
          (hm (op n)))
    exact congrArg (fun g : s.pt.carrier →+ Coherent (additiveStep step) => g x) h

/-- The original coherent module packaged for Mathlib's limit comparison. -/
def coherentLimitCone : LimitCone (diagram step) :=
  ⟨coherentCone step, coherentConeIsLimit step⟩

/-- The native chosen module limit is canonically the original coherent module. -/
def limitIsoCoherent :
    limit (diagram step) ≅ ModuleCat.of R (Coherent (additiveStep step)) :=
  limit.isoLimitCone (coherentLimitCone step)

/-- The forward module comparison retains every original evaluation. -/
@[reassoc (attr := simp)] theorem limitIsoCoherent_hom_π (n : ℕ) :
    (limitIsoCoherent step).hom ≫ ModuleCat.ofHom (evaluationLinear step n) =
      limit.π (diagram step) (op n) :=
  limit.isoLimitCone_hom_π (coherentLimitCone step) (op n)

/-- The inverse module comparison retains every original evaluation. -/
@[reassoc (attr := simp)] theorem limitIsoCoherent_inv_π (n : ℕ) :
    (limitIsoCoherent step).inv ≫ limit.π (diagram step) (op n) =
      ModuleCat.ofHom (evaluationLinear step n) :=
  limit.isoLimitCone_inv_π (coherentLimitCone step) (op n)

/-- The actual native module projection as a linear map. -/
def limitEvaluation (n : ℕ) :
    (limit (diagram step) : ModuleCat.{u} R).carrier →ₗ[R] A n :=
  (limit.π (diagram step) (op n) :
    (limit (diagram step) : ModuleCat.{u} R) ⟶ ModuleCat.of R (A n)).hom'

/-- The actual native module lift of an original compatible family. -/
def categoricalLift (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) :
    ModuleCat.of R X ⟶ limit (diagram step) :=
  limit.lift (diagram step) (familyCone step f hf)

/-- The native module lift retains every original linear component. -/
@[reassoc (attr := simp)] theorem categoricalLift_π (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    categoricalLift step f hf ≫ limit.π (diagram step) (op n) = ModuleCat.ofHom (f n) :=
  limit.lift_π (familyCone step f hf) (op n)

/-- Native module projections uniquely determine the actual lift. -/
theorem categoricalLift_unique (f : ∀ n, X →ₗ[R] A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (g : ModuleCat.of R X ⟶ limit (diagram step))
    (hg : ∀ n, g ≫ limit.π (diagram step) (op n) = ModuleCat.ofHom (f n)) :
    g = categoricalLift step f hf := by
  apply limit.hom_ext
  intro j
  exact (hg j.unop).trans (categoricalLift_π step f hf j.unop).symm

/-- Forgetting scalars retains the original additive transition. -/
@[simp] theorem forget_step (n : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map (ModuleCat.ofHom (step n)) =
      AddCommGrpCat.ofHom (additiveStep step n) := rfl

/-- Forgetting scalars retains the original additive evaluation. -/
@[simp] theorem forget_evaluation (n : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map (ModuleCat.ofHom (evaluationLinear step n)) =
      AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation (additiveStep step) n) := rfl

/-- Forgetting the native linear diagram gives the original additive diagram. -/
def forgetDiagramIso :
    diagram step ⋙ forget₂ (ModuleCat R) AddCommGrpCat ≅
      Categorical.diagram (additiveStep step) := by
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat R) AddCommGrpCat
  let F := diagram step ⋙ U
  let G := Categorical.diagram (additiveStep step)
  let α : F ⟶ G := NatTrans.ofOpSequence (F := F) (G := G)
    (fun n => 𝟙 (AddCommGrpCat.of (A n))) (by
      intro n
      have hstep := congrArg
        (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) => U.map g)
        (diagram_map_succ step n)
      apply AddCommGrpCat.ext
      intro x
      change F.map (homOfLE (Nat.le_add_right n 1)).op x =
        G.map (homOfLE (Nat.le_add_right n 1)).op x
      exact congrArg (fun g : F.obj (op (n + 1)) ⟶ F.obj (op n) => g.hom' x)
        (hstep.trans ((forget_step step n).trans
          (Categorical.diagram_map_succ (additiveStep step) n).symm)))
  exact NatIso.ofComponents (F := F) (G := G)
    (fun j => Iso.refl (AddCommGrpCat.of (A j.unop))) (fun f => α.naturality f)

/-- Native preservation of limits identifies the forgotten chosen module limit. -/
def forgetLimitIso :
    (forget₂ (ModuleCat R) AddCommGrpCat).obj (limit (diagram step)) ≅
      limit (Categorical.diagram (additiveStep step)) :=
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat R) AddCommGrpCat
  preservesLimitIso U (diagram step) ≪≫ HasLimit.isoOfNatIso (forgetDiagramIso step)

/-- The forgetful limit comparison retains the actual module projection. -/
@[reassoc (attr := simp)] theorem forgetLimitIso_hom_π (n : ℕ) :
    (forgetLimitIso step).hom ≫
        limit.π (Categorical.diagram (additiveStep step)) (op n) =
      (forget₂ (ModuleCat R) AddCommGrpCat).map (limit.π (diagram step) (op n)) := by
  apply AddCommGrpCat.ext
  intro x
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat R) AddCommGrpCat
  let F := diagram step ⋙ U
  let G := Categorical.diagram (additiveStep step)
  let preserved := preservesLimitIso U (diagram step)
  let induced := HasLimit.isoOfNatIso (forgetDiagramIso step)
  have hPreserved := congrArg
    (fun g : U.obj (limit (diagram step)) ⟶ F.obj (op n) => g.hom' x)
    (preservesLimitIso_hom_π U (diagram step) (op n))
  have hInduced := congrArg
    (fun g : limit F ⟶ G.obj (op n) => g.hom' (preserved.hom x))
    (HasLimit.isoOfNatIso_hom_π (forgetDiagramIso step) (op n))
  change limit.π F (op n) (preserved.hom x) = U.map (limit.π (diagram step) (op n)) x
    at hPreserved
  change limit.π G (op n) (induced.hom (preserved.hom x)) =
    limit.π F (op n) (preserved.hom x) at hInduced
  change limit.π G (op n) (induced.hom (preserved.hom x)) =
    U.map (limit.π (diagram step) (op n)) x
  exact hInduced.trans hPreserved

/-- The inverse forgetful comparison retains the actual group projection. -/
@[reassoc (attr := simp)] theorem forgetLimitIso_inv_π (n : ℕ) :
    (forgetLimitIso step).inv ≫
        (forget₂ (ModuleCat R) AddCommGrpCat).map (limit.π (diagram step) (op n)) =
      limit.π (Categorical.diagram (additiveStep step)) (op n) :=
  (forgetLimitIso step).inv_comp_eq.mpr (forgetLimitIso_hom_π step n).symm

/-- The native module and group coherent-family charts commute with forgetting scalars. -/
@[reassoc] theorem forgetLimitIso_comp_coherent :
    (forgetLimitIso step).hom ≫
        (Categorical.limitIsoCoherent (additiveStep step)).hom =
      (forget₂ (ModuleCat R) AddCommGrpCat).map (limitIsoCoherent step).hom := by
  apply (Categorical.coherentConeIsLimit (additiveStep step)).hom_ext
  intro j
  apply AddCommGrpCat.ext
  intro x
  let n := j.unop
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat R) AddCommGrpCat
  have hForget := congrArg
    (fun g : U.obj (limit (diagram step)) ⟶
        (Categorical.diagram (additiveStep step)).obj (op n) => g.hom' x)
    (forgetLimitIso_hom_π step n)
  change Categorical.limitEvaluation (additiveStep step) n ((forgetLimitIso step).hom x) =
    limitEvaluation step n x at hForget
  have hModule := congrArg
    (fun g : (limit (diagram step) : ModuleCat.{u} R) ⟶
        (diagram step).obj (op n) => g.hom' x)
    (limitIsoCoherent_hom_π step n)
  change AdditiveInverseTower.evaluation (additiveStep step) n ((limitIsoCoherent step).hom x) =
    limitEvaluation step n x at hModule
  change AdditiveInverseTower.evaluation (additiveStep step) n
      (Categorical.toCoherent (additiveStep step) ((forgetLimitIso step).hom x)) =
    AdditiveInverseTower.evaluation (additiveStep step) n ((limitIsoCoherent step).hom x)
  exact (Categorical.evaluation_toCoherent (additiveStep step)
    ((forgetLimitIso step).hom x) n).trans (hForget.trans hModule.symm)

end AdditiveInverseTower.ModuleCategorical
