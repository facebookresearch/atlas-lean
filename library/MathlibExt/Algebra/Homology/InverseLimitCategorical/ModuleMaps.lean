/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.ModuleCat

/-!
# Original linear tower maps and native limit comparisons

Compatible linear component maps retain the original additive family map.
The scalar closure makes that map linear. Native limit functoriality agrees
with this original map and commutes with forgetting scalars. All comparison
squares use the actual chosen limits and their canonical projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR u

namespace AdditiveInverseTower.ModuleCategorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {R : Type uR} [Ring R]
  {A A' A'' : ℕ → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  [∀ n, AddCommGroup (A' n)] [∀ n, Module R (A' n)]
  [∀ n, AddCommGroup (A'' n)] [∀ n, Module R (A'' n)]
  (step : ∀ n, A (n + 1) →ₗ[R] A n)
  (step' : ∀ n, A' (n + 1) →ₗ[R] A' n)

/-- Original linear tower compatibility retains its underlying additive square. -/
theorem component_additive_compatible (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    (additiveStep step' n).comp (f (n + 1)).toAddMonoidHom =
      (f n).toAddMonoidHom.comp (additiveStep step n) := by
  apply AddMonoidHom.ext
  intro x
  exact congrArg (fun g : A (n + 1) →ₗ[R] A' n => g x) (hf n)

/-- The existing componentwise coherent map is linear for the earned structures. -/
def coherentMap (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    Coherent (additiveStep step) →ₗ[R] Coherent (additiveStep step') :=
  { (AdditiveInverseTower.map (additiveStep step) (additiveStep step')
        (fun n => (f n).toAddMonoidHom)
        (component_additive_compatible step step' f hf)).toAddHom with
    map_smul' := by
      intro r x
      apply Subtype.ext
      funext n
      change f n (r • x.1 n) = r • f n (x.1 n)
      exact map_smul (f n) r (x.1 n) }

/-- Forgetting the coherent linear map retains the original additive family map. -/
@[simp] theorem coherentMap_toAddMonoidHom (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    (coherentMap step step' f hf).toAddMonoidHom =
      AdditiveInverseTower.map (additiveStep step) (additiveStep step')
        (fun n => (f n).toAddMonoidHom)
        (component_additive_compatible step step' f hf) := rfl

/-- Every original linear evaluation retains the original component map. -/
theorem evaluationLinear_coherentMap (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    (evaluationLinear step' n).comp (coherentMap step step' f hf) =
      (f n).comp (evaluationLinear step n) := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun g : Coherent (additiveStep step) →+ A' n => g x)
    (AdditiveInverseTower.evaluation_map (additiveStep step) (additiveStep step')
      (fun n => (f n).toAddMonoidHom)
      (component_additive_compatible step step' f hf) n)

/-- The native module diagrams retain the original linear tower map. -/
def diagramMap (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    diagram step ⟶ diagram step' :=
  NatTrans.ofOpSequence (F := diagram step) (G := diagram step')
    (fun n => ModuleCat.ofHom (f n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hs := congrArg
        (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) => g.hom x)
        (diagram_map_succ step n)
      have ht := congrArg
        (fun g : (diagram step').obj (op (n + 1)) ⟶ (diagram step').obj (op n) =>
          g.hom (f (n + 1) x))
        (diagram_map_succ step' n)
      have h := congrArg (fun g : A (n + 1) →ₗ[R] A' n => g x) (hf n)
      change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op x = step n x at hs
      change (diagram step').map (homOfLE (Nat.le_add_right n 1)).op (f (n + 1) x) =
        step' n (f (n + 1) x) at ht
      change step' n (f (n + 1) x) = f n (step n x) at h
      change f n ((diagram step).map (homOfLE (Nat.le_add_right n 1)).op x) =
        (diagram step').map (homOfLE (Nat.le_add_right n 1)).op (f (n + 1) x)
      exact (congrArg (f n) hs).trans (h.symm.trans ht.symm))

/-- Its object component is the original linear map. -/
@[simp] theorem diagramMap_app (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    (diagramMap step step' f hf).app (op n) = ModuleCat.ofHom (f n) := rfl

/-- The native limit functor supplies the map of chosen module limits. -/
def categoricalMap (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    limit (diagram step) ⟶ limit (diagram step') :=
  lim.map (diagramMap step step' f hf)

/-- Every native module projection retains the original component square. -/
@[reassoc (attr := simp)] theorem categoricalMap_π (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    categoricalMap step step' f hf ≫ limit.π (diagram step') (op n) =
      limit.π (diagram step) (op n) ≫ ModuleCat.ofHom (f n) := by
  have happ := congrArg
    (fun g : (diagram step).obj (op n) ⟶ (diagram step').obj (op n) =>
      limit.π (diagram step) (op n) ≫ g)
    (diagramMap_app step step' f hf n)
  exact (limit.map_π (diagramMap step step' f hf) (op n)).trans happ

/-- The coherent linear map retains the same categorical evaluation square. -/
@[reassoc] theorem coherentMap_π (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    ModuleCat.ofHom (coherentMap step step' f hf) ≫
        ModuleCat.ofHom (evaluationLinear step' n) =
      ModuleCat.ofHom (evaluationLinear step n) ≫ ModuleCat.ofHom (f n) :=
  congrArg (fun g : Coherent (additiveStep step) →ₗ[R] A' n => ModuleCat.ofHom g)
    (evaluationLinear_coherentMap step step' f hf n)

/-- The native module map is computed by the original coherent linear map. -/
@[reassoc] theorem categoricalMap_comp_limitIsoCoherent (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    categoricalMap step step' f hf ≫ (limitIsoCoherent step').hom =
      (limitIsoCoherent step).hom ≫ ModuleCat.ofHom (coherentMap step step' f hf) := by
  apply (coherentConeIsLimit step').hom_ext
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let n := j.unop
  have hπ := congrArg
    (fun g : (limit (diagram step) : ModuleCat.{u} R) ⟶
        (diagram step').obj (op n) => g.hom x)
    (categoricalMap_π step step' f hf n)
  have hs := congrArg
    (fun g : (limit (diagram step) : ModuleCat.{u} R) ⟶ (diagram step).obj (op n) => g.hom x)
    (limitIsoCoherent_hom_π step n)
  have ht := congrArg
    (fun g : (limit (diagram step') : ModuleCat.{u} R) ⟶ (diagram step').obj (op n) =>
      g.hom (categoricalMap step step' f hf x))
    (limitIsoCoherent_hom_π step' n)
  have hm := congrArg
    (fun g : Coherent (additiveStep step) →ₗ[R] A' n => g ((limitIsoCoherent step).hom x))
    (evaluationLinear_coherentMap step step' f hf n)
  change limitEvaluation step' n (categoricalMap step step' f hf x) =
    f n (limitEvaluation step n x) at hπ
  change evaluationLinear step n ((limitIsoCoherent step).hom x) =
    limitEvaluation step n x at hs
  change evaluationLinear step' n
      ((limitIsoCoherent step').hom (categoricalMap step step' f hf x)) =
    limitEvaluation step' n (categoricalMap step step' f hf x) at ht
  change evaluationLinear step' n (coherentMap step step' f hf ((limitIsoCoherent step).hom x)) =
    f n (evaluationLinear step n ((limitIsoCoherent step).hom x)) at hm
  change evaluationLinear step' n
      ((limitIsoCoherent step').hom (categoricalMap step step' f hf x)) =
    evaluationLinear step' n (coherentMap step step' f hf ((limitIsoCoherent step).hom x))
  exact ht.trans (hπ.trans ((congrArg (f n) hs.symm).trans hm.symm))

/-- The inverse coherent chart retains the same chosen-module-limit map. -/
@[reassoc] theorem limitIsoCoherent_inv_comp_categoricalMap (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    (limitIsoCoherent step).inv ≫ categoricalMap step step' f hf =
      ModuleCat.ofHom (coherentMap step step' f hf) ≫ (limitIsoCoherent step').inv := by
  apply (limitIsoCoherent step').eq_comp_inv.mpr
  calc
    _ = (limitIsoCoherent step).inv ≫
        (categoricalMap step step' f hf ≫ (limitIsoCoherent step').hom) :=
      Category.assoc _ _ _
    _ = _ := (limitIsoCoherent step).inv_comp_eq.mpr
      (categoricalMap_comp_limitIsoCoherent step step' f hf)

/-- Forgetting scalars retains the original additive component map. -/
@[simp] theorem forget_component (f : ∀ n, A n →ₗ[R] A' n) (n : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map (ModuleCat.ofHom (f n)) =
      AddCommGrpCat.ofHom (f n).toAddMonoidHom := rfl

/-- Forgetting the native chosen-limit map gives the original additive limit map. -/
@[reassoc] theorem forget_categoricalMap_square (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    (forgetLimitIso step).hom ≫
        Categorical.categoricalMap (additiveStep step) (additiveStep step')
          (fun n => (f n).toAddMonoidHom)
          (component_additive_compatible step step' f hf) =
      (forget₂ (ModuleCat R) AddCommGrpCat).map (categoricalMap step step' f hf) ≫
        (forgetLimitIso step').hom := by
  apply limit.hom_ext
  intro j
  apply AddCommGrpCat.ext
  intro x
  let n := j.unop
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat R) AddCommGrpCat
  let F := Categorical.diagram (additiveStep step)
  let G := Categorical.diagram (additiveStep step')
  let additiveMap := Categorical.categoricalMap (additiveStep step) (additiveStep step')
    (fun i => (f i).toAddMonoidHom) (component_additive_compatible step step' f hf)
  let moduleMap := categoricalMap step step' f hf
  have hAdditive := congrArg
    (fun g : (limit F : AddCommGrpCat.{u}) ⟶ G.obj (op n) =>
      g.hom' ((forgetLimitIso step).hom x))
    (Categorical.categoricalMap_π (additiveStep step) (additiveStep step')
      (fun i => (f i).toAddMonoidHom) (component_additive_compatible step step' f hf) n)
  have hSource := congrArg
    (fun g : U.obj (limit (diagram step)) ⟶ F.obj (op n) => g.hom' x)
    (forgetLimitIso_hom_π step n)
  have hTarget := congrArg
    (fun g : U.obj (limit (diagram step')) ⟶ G.obj (op n) => g.hom' (moduleMap x))
    (forgetLimitIso_hom_π step' n)
  have hModule := congrArg
    (fun g : (limit (diagram step) : ModuleCat.{u} R) ⟶
        (diagram step').obj (op n) => g.hom x)
    (categoricalMap_π step step' f hf n)
  change Categorical.limitEvaluation (additiveStep step') n
      (additiveMap ((forgetLimitIso step).hom x)) =
    f n (Categorical.limitEvaluation (additiveStep step) n ((forgetLimitIso step).hom x))
      at hAdditive
  change Categorical.limitEvaluation (additiveStep step) n ((forgetLimitIso step).hom x) =
    limitEvaluation step n x at hSource
  change Categorical.limitEvaluation (additiveStep step') n
      ((forgetLimitIso step').hom (moduleMap x)) =
    limitEvaluation step' n (moduleMap x) at hTarget
  change limitEvaluation step' n (moduleMap x) = f n (limitEvaluation step n x) at hModule
  change Categorical.limitEvaluation (additiveStep step') n
      (additiveMap ((forgetLimitIso step).hom x)) =
    Categorical.limitEvaluation (additiveStep step') n ((forgetLimitIso step').hom (moduleMap x))
  exact hAdditive.trans ((congrArg (f n) hSource).trans (hModule.symm.trans hTarget.symm))

/-- Original identity maps give the native identity transformation. -/
@[simp] theorem diagramMap_id :
    diagramMap step step (fun _ => LinearMap.id)
        (fun _ => by apply LinearMap.ext; intro x; rfl) = 𝟙 (diagram step) := by
  apply NatTrans.ext
  funext j
  apply ModuleCat.hom_ext
  rfl

/-- Original identities act as identities on the native chosen module limit. -/
@[simp] theorem categoricalMap_id :
    categoricalMap step step (fun _ => LinearMap.id)
        (fun _ => by apply LinearMap.ext; intro x; rfl) = 𝟙 (limit (diagram step)) := by
  let limitFunctor : (ℕᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R := lim
  exact (congrArg (fun α : diagram step ⟶ diagram step => limitFunctor.map α)
    (diagramMap_id step)).trans (limitFunctor.map_id (diagram step))

variable (step'' : ∀ n, A'' (n + 1) →ₗ[R] A'' n)

/-- Original linear component maps preserve composition compatibility. -/
theorem composition_compatible (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : ∀ n, A' n →ₗ[R] A'' n)
    (hg : ∀ n, (step'' n).comp (g (n + 1)) = (g n).comp (step' n)) (n : ℕ) :
    (step'' n).comp ((g (n + 1)).comp (f (n + 1))) =
      ((g n).comp (f n)).comp (step n) := by
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc]

/-- Original composition gives the actual native composite transformation. -/
theorem diagramMap_comp (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : ∀ n, A' n →ₗ[R] A'' n)
    (hg : ∀ n, (step'' n).comp (g (n + 1)) = (g n).comp (step' n)) :
    diagramMap step step'' (fun n => (g n).comp (f n))
        (composition_compatible step step' step'' f hf g hg) =
      diagramMap step step' f hf ≫ diagramMap step' step'' g hg := by
  apply NatTrans.ext
  funext j
  apply ModuleCat.hom_ext
  rfl

/-- Native module limit functoriality retains original component composition. -/
theorem categoricalMap_comp (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : ∀ n, A' n →ₗ[R] A'' n)
    (hg : ∀ n, (step'' n).comp (g (n + 1)) = (g n).comp (step' n)) :
    categoricalMap step step' f hf ≫ categoricalMap step' step'' g hg =
      categoricalMap step step'' (fun n => (g n).comp (f n))
        (composition_compatible step step' step'' f hf g hg) := by
  change lim.map (diagramMap step step' f hf) ≫ lim.map (diagramMap step' step'' g hg) = _
  rw [categoricalMap, diagramMap_comp]
  exact (Functor.map_comp _ _ _).symm

end AdditiveInverseTower.ModuleCategorical
