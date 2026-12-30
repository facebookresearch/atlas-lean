/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.ModuleMaps

/-!
# Linear readouts on native module inverse limits

Original compatible linear components define a readout of the native chosen
module limit. Every evaluation computes this same map. Forgetting scalars
gives the original additive readout through the canonical forgetful limit
comparison. The underlying additive range therefore retains its original
coherent-lifting and finite-image meaning.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR u

namespace AdditiveInverseTower.ModuleCategorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {R : Type uR} [Ring R]
  {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (step : ∀ n, A (n + 1) →ₗ[R] A n)

/-- Original linear readout components compatible with the original transition maps. -/
structure CompatibleLinearReadout (B : Type u) [AddCommGroup B] [Module R B] where
  component : ∀ n, A n →ₗ[R] B
  compatible : ∀ n, (component n).comp (step n) = component (n + 1)

namespace CompatibleLinearReadout

variable {step} {B : Type u} [AddCommGroup B] [Module R B]

/-- Forgetting scalars retains the original compatible additive readout. -/
def toAdditive (r : CompatibleLinearReadout step B) :
    AdditiveInverseTower.CompatibleReadout (additiveStep step) B where
  component n := (r.component n).toAddMonoidHom
  compatible n := by
    apply AddMonoidHom.ext
    intro x
    exact congrArg (fun f : A (n + 1) →ₗ[R] B => f x) (r.compatible n)

end CompatibleLinearReadout

variable {B : Type u} [AddCommGroup B] [Module R B]

/-- The original coherent-family readout made linear. -/
def coherentReadout (r : CompatibleLinearReadout step B) :
    Coherent (additiveStep step) →ₗ[R] B :=
  (r.component 0).comp (evaluationLinear step 0)

/-- Its underlying additive morphism is exactly the original readout. -/
@[simp] theorem coherentReadout_toAddMonoidHom (r : CompatibleLinearReadout step B) :
    (coherentReadout step r).toAddMonoidHom = r.toAdditive.map := rfl

/-- The actual native chosen-limit readout, using the original degree-zero component. -/
def readoutLinear (r : CompatibleLinearReadout step B) :
    (limit (diagram step) : ModuleCat.{u} R).carrier →ₗ[R] B :=
  (r.component 0).comp (limitEvaluation step 0)

/-- The module comparison retains the original readout. -/
theorem coherentReadout_comp_limitIsoCoherent (r : CompatibleLinearReadout step B) :
    (coherentReadout step r).comp (limitIsoCoherent step).hom.hom =
      readoutLinear step r := by
  apply LinearMap.ext
  intro x
  have h := congrArg
    (fun f : (limit (diagram step) : ModuleCat.{u} R) ⟶ (diagram step).obj (op 0) =>
      f.hom x)
    (limitIsoCoherent_hom_π step 0)
  change evaluationLinear step 0 ((limitIsoCoherent step).hom x) =
    limitEvaluation step 0 x at h
  exact congrArg (r.component 0) h

/-- Every original component computes the same actual chosen-limit readout. -/
theorem readoutLinear_eq_component (r : CompatibleLinearReadout step B) (n : ℕ) :
    readoutLinear step r = (r.component n).comp (limitEvaluation step n) := by
  apply LinearMap.ext
  intro x
  have h (k : ℕ) :
      evaluationLinear step k ((limitIsoCoherent step).hom x) =
        limitEvaluation step k x :=
    congrArg
      (fun f : (limit (diagram step) : ModuleCat.{u} R) ⟶ (diagram step).obj (op k) =>
        f.hom x)
      (limitIsoCoherent_hom_π step k)
  change r.component 0 (limitEvaluation step 0 x) = r.component n (limitEvaluation step n x)
  calc
    _ = r.component 0 (evaluationLinear step 0 ((limitIsoCoherent step).hom x)) :=
      congrArg (r.component 0) (h 0).symm
    _ = r.component n (evaluationLinear step n ((limitIsoCoherent step).hom x)) :=
      (r.toAdditive.map_eq_component ((limitIsoCoherent step).hom x) 0).symm.trans
        (r.toAdditive.map_eq_component ((limitIsoCoherent step).hom x) n)
    _ = _ := congrArg (r.component n) (h n)

/-- The original family readout survives return to the actual chosen module limit. -/
@[simp] theorem readoutLinear_on_original_family (r : CompatibleLinearReadout step B)
    (x : Coherent (additiveStep step)) :
    readoutLinear step r ((limitIsoCoherent step).inv x) = r.toAdditive.map x := by
  have h := congrArg
    (fun f : ModuleCat.of R (Coherent (additiveStep step)) ⟶ (diagram step).obj (op 0) =>
      f.hom x)
    (limitIsoCoherent_inv_π step 0)
  change limitEvaluation step 0 ((limitIsoCoherent step).inv x) =
    evaluationLinear step 0 x at h
  exact congrArg (r.component 0) h

/-- The native linear readout is the original additive readout on its actual model family. -/
@[simp] theorem readoutLinear_as_original_readout (r : CompatibleLinearReadout step B)
    (x : (limit (diagram step) : ModuleCat.{u} R).carrier) :
    readoutLinear step r x = r.toAdditive.map ((limitIsoCoherent step).hom x) := by
  exact (congrArg (fun f : (limit (diagram step) : ModuleCat.{u} R).carrier →ₗ[R] B => f x)
    (coherentReadout_comp_limitIsoCoherent step r)).symm

/-- The underlying additive range retains the original coherent-family readout range. -/
theorem readoutLinear_additive_range (r : CompatibleLinearReadout step B) :
    (readoutLinear step r).toAddMonoidHom.range = r.toAdditive.map.range := by
  ext b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(limitIsoCoherent step).hom x,
      (readoutLinear_as_original_readout step r x).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨(limitIsoCoherent step).inv x,
      (readoutLinear_on_original_family step r x).trans hx⟩

/-- The native underlying range lies in each original finite-component image. -/
theorem readoutLinear_range_le_finiteImageIntersection (r : CompatibleLinearReadout step B) :
    (readoutLinear step r).toAddMonoidHom.range ≤ r.toAdditive.finiteImageIntersection := by
  rw [readoutLinear_additive_range]
  exact r.toAdditive.range_le_finiteImageIntersection

/-- Native range membership retains the original coherent-lifting condition. -/
theorem mem_readoutLinear_range_iff_coherent_lift (r : CompatibleLinearReadout step B) (b : B) :
    b ∈ (readoutLinear step r).toAddMonoidHom.range ↔
      ∃ x : Coherent (additiveStep step), ∀ n,
        r.component n (evaluationLinear step n x) = b := by
  rw [readoutLinear_additive_range]
  exact r.toAdditive.mem_range_iff_coherent_lift b

/-- The actual native readout as a categorical module morphism. -/
def readout (r : CompatibleLinearReadout step B) :
    limit (diagram step) ⟶ ModuleCat.of R B :=
  ModuleCat.ofHom (readoutLinear step r)

/-- Its underlying linear map is the original defined native readout. -/
@[simp] theorem readout_hom (r : CompatibleLinearReadout step B) :
    (readout step r).hom = readoutLinear step r := rfl

/-- Every original linear component computes the categorical readout. -/
theorem readout_eq_component (r : CompatibleLinearReadout step B) (n : ℕ) :
    readout step r = limit.π (diagram step) (op n) ≫ ModuleCat.ofHom (r.component n) := by
  apply ModuleCat.hom_ext
  exact readoutLinear_eq_component step r n

/-- Forgetting scalars gives the original additive readout on the native group limit. -/
@[reassoc] theorem forget_readout_square (r : CompatibleLinearReadout step B) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map (readout step r) =
      (forgetLimitIso step).hom ≫
        Categorical.readout (additiveStep step) r.toAdditive := by
  apply AddCommGrpCat.ext
  intro x
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat R) AddCommGrpCat
  let F := Categorical.diagram (additiveStep step)
  have hπ := congrArg
    (fun f : U.obj (limit (diagram step)) ⟶ F.obj (op 0) => f.hom' x)
    (forgetLimitIso_hom_π step 0)
  change Categorical.limitEvaluation (additiveStep step) 0 ((forgetLimitIso step).hom x) =
    limitEvaluation step 0 x at hπ
  change r.component 0 (limitEvaluation step 0 x) =
    Categorical.readoutHom (additiveStep step) r.toAdditive ((forgetLimitIso step).hom x)
  calc
    _ = r.component 0
        (Categorical.limitEvaluation (additiveStep step) 0 ((forgetLimitIso step).hom x)) :=
      congrArg (r.component 0) hπ.symm
    _ = _ :=
      (congrArg (fun f : (limit F : AddCommGrpCat.{u}).carrier →+ B =>
        f ((forgetLimitIso step).hom x))
        (Categorical.readoutHom_eq_component (additiveStep step) r.toAdditive 0)).symm

/-- An actual compatible linear section earns a native categorical readout section. -/
@[reassoc] theorem categoricalLift_comp_readout (r : CompatibleLinearReadout step B)
    (f : ∀ n, B →ₗ[R] A n) (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (hzero : (r.component 0).comp (f 0) = LinearMap.id) :
    categoricalLift step f hf ≫ readout step r = 𝟙 (ModuleCat.of R B) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hπ := congrArg
    (fun g : ModuleCat.of R B ⟶ (diagram step).obj (op 0) => g.hom x)
    (categoricalLift_π step f hf 0)
  change limitEvaluation step 0 (categoricalLift step f hf x) = f 0 x at hπ
  change r.component 0 (limitEvaluation step 0 (categoricalLift step f hf x)) = x
  exact (congrArg (r.component 0) hπ).trans (congrArg (fun g : B →ₗ[R] B => g x) hzero)

variable {A' : ℕ → Type u} [∀ n, AddCommGroup (A' n)] [∀ n, Module R (A' n)]
  (step' : ∀ n, A' (n + 1) →ₗ[R] A' n)

/-- Original component squares retain the actual native module readout. -/
@[reassoc] theorem categoricalMap_comp_readout
    (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (r : CompatibleLinearReadout step B) (r' : CompatibleLinearReadout step' B)
    (hr : ∀ n, (r'.component n).comp (f n) = r.component n) :
    categoricalMap step step' f hf ≫ readout step' r' = readout step r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hπ := congrArg
    (fun g : (limit (diagram step) : ModuleCat.{u} R) ⟶
        (diagram step').obj (op 0) => g.hom x)
    (categoricalMap_π step step' f hf 0)
  change limitEvaluation step' 0 (categoricalMap step step' f hf x) =
    f 0 (limitEvaluation step 0 x) at hπ
  change r'.component 0 (limitEvaluation step' 0 (categoricalMap step step' f hf x)) =
    r.component 0 (limitEvaluation step 0 x)
  exact (congrArg (r'.component 0) hπ).trans
    (congrArg (fun g : A 0 →ₗ[R] B => g (limitEvaluation step 0 x)) (hr 0))

variable {B' : Type u} [AddCommGroup B'] [Module R B']

/-- Original compatible components retain arbitrary linear target maps. -/
def postcomposeReadout (r : CompatibleLinearReadout step B) (g : B →ₗ[R] B') :
    CompatibleLinearReadout step B' where
  component n := g.comp (r.component n)
  compatible n := by rw [LinearMap.comp_assoc, r.compatible n]

/-- The actual native module readout retains linear postcomposition. -/
theorem readout_postcompose (r : CompatibleLinearReadout step B) (g : B →ₗ[R] B') :
    readout step r ≫ ModuleCat.ofHom g = readout step (postcomposeReadout step r g) := by
  apply ModuleCat.hom_ext
  change g.comp ((r.component 0).comp (limitEvaluation step 0)) =
    (g.comp (r.component 0)).comp (limitEvaluation step 0)
  exact (LinearMap.comp_assoc (limitEvaluation step 0) (r.component 0) g).symm

/-- Simultaneous original component and target maps give the actual native module square. -/
@[reassoc] theorem categoricalMap_readout_target_square
    (f : ∀ n, A n →ₗ[R] A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (r : CompatibleLinearReadout step B) (r' : CompatibleLinearReadout step' B')
    (g : B →ₗ[R] B')
    (hr : ∀ n, (r'.component n).comp (f n) = g.comp (r.component n)) :
    categoricalMap step step' f hf ≫ readout step' r' = readout step r ≫ ModuleCat.ofHom g := by
  rw [readout_postcompose]
  exact categoricalMap_comp_readout step step' f hf (postcomposeReadout step r g) r' hr

end AdditiveInverseTower.ModuleCategorical
