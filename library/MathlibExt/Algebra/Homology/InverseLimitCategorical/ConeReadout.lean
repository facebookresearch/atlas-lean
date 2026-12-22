/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.Readout

/-!
# Compatible readouts on arbitrary native cones

Every native cone on the original tower carries the same compatible readout
at every stage. Its universal map to the chosen limit retains this readout.
Cone morphisms and native maps between limit cones respect the original
component squares. A genuine limit cone has the canonical coherent-family
chart and the original additive readout range; no chosen-limit-isomorphism
premise is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace AdditiveInverseTower.Categorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
  (step : ∀ n, A (n + 1) →+ A n)
  {B : Type u} [AddCommGroup B]

/-- The original degree-zero component reads every native cone. -/
def coneReadout (s : Cone (diagram step)) (r : CompatibleReadout step B) :
    s.pt ⟶ AddCommGrpCat.of B :=
  s.π.app (op 0) ≫ AddCommGrpCat.ofHom (r.component 0)

private theorem readoutHom_limit_lift_apply (s : Cone (diagram step))
    (r : CompatibleReadout step B) (n : ℕ) (x : s.pt.carrier) :
    readoutHom step r (limit.lift (diagram step) s x) = r.component n (s.π.app (op n) x) := by
  have hπ := congrArg (fun g : s.pt ⟶ (diagram step).obj (op n) => g.hom' x)
    (limit.lift_π s (op n))
  change limitEvaluation step n (limit.lift (diagram step) s x) = s.π.app (op n) x at hπ
  calc
    _ = r.component n (limitEvaluation step n (limit.lift (diagram step) s x)) :=
      congrArg
        (fun g : (limit (diagram step) : AddCommGrpCat.{u}).carrier →+ B =>
          g (limit.lift (diagram step) s x))
        (readoutHom_eq_component step r n)
    _ = _ := congrArg (r.component n) hπ

/-- The native universal map from any cone retains its original readout. -/
@[reassoc] theorem limit_lift_comp_readout (s : Cone (diagram step))
    (r : CompatibleReadout step B) :
    limit.lift (diagram step) s ≫ readout step r = coneReadout step s r := by
  apply AddCommGrpCat.ext
  intro x
  change readoutHom step r (limit.lift (diagram step) s x) = r.component 0 (s.π.app (op 0) x)
  exact readoutHom_limit_lift_apply step s r 0 x

/-- Every original finite component computes the same cone readout. -/
theorem coneReadout_eq_component (s : Cone (diagram step))
    (r : CompatibleReadout step B) (n : ℕ) :
    coneReadout step s r = s.π.app (op n) ≫ AddCommGrpCat.ofHom (r.component n) := by
  apply AddCommGrpCat.ext
  intro x
  have h := congrArg (fun g : s.pt ⟶ AddCommGrpCat.of B => g.hom' x)
    (limit_lift_comp_readout step s r)
  change readoutHom step r (limit.lift (diagram step) s x) = coneReadout step s r x at h
  change coneReadout step s r x = r.component n (s.π.app (op n) x)
  exact h.symm.trans (readoutHom_limit_lift_apply step s r n x)

/-- A native cone morphism retains the same compatible readout. -/
@[reassoc] theorem coneMorphism_comp_readout
    {s t : Cone (diagram step)} (f : s ⟶ t) (r : CompatibleReadout step B) :
    f.hom ≫ coneReadout step t r = coneReadout step s r := by
  apply AddCommGrpCat.ext
  intro x
  have hπ := congrArg (fun g : s.pt ⟶ (diagram step).obj (op 0) => g.hom' x) (f.w (op 0))
  change t.π.app (op 0) (f.hom x) = s.π.app (op 0) x at hπ
  change r.component 0 (t.π.app (op 0) (f.hom x)) = r.component 0 (s.π.app (op 0) x)
  exact congrArg (r.component 0) hπ

/-- The original compatible family reads through its actual native family cone. -/
theorem familyCone_readout {X : Type u} [AddCommGroup X]
    (f : ∀ n, X →+ A n) (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (r : CompatibleReadout step B) (n : ℕ) :
    coneReadout step (familyCone step f hf) r =
      AddCommGrpCat.ofHom ((r.component n).comp (f n)) := by
  rw [coneReadout_eq_component step _ r n, familyCone_π]
  rfl

/-- A genuine native limit cone has the original coherent-family chart. -/
def coneIsoCoherent (s : Cone (diagram step)) (hs : IsLimit s) :
    s.pt ≅ AddCommGrpCat.of (Coherent step) :=
  hs.conePointUniqueUpToIso (coherentConeIsLimit step)

/-- The chart retains every original evaluation. -/
@[reassoc (attr := simp)] theorem coneIsoCoherent_hom_π
    (s : Cone (diagram step)) (hs : IsLimit s) (n : ℕ) :
    (coneIsoCoherent step s hs).hom ≫
        AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) = s.π.app (op n) :=
  IsLimit.conePointUniqueUpToIso_hom_comp hs (coherentConeIsLimit step) (op n)

/-- The inverse chart retains the actual native cone projection. -/
@[reassoc (attr := simp)] theorem coneIsoCoherent_inv_π
    (s : Cone (diagram step)) (hs : IsLimit s) (n : ℕ) :
    (coneIsoCoherent step s hs).inv ≫ s.π.app (op n) =
      AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) :=
  IsLimit.conePointUniqueUpToIso_inv_comp hs (coherentConeIsLimit step) (op n)

/-- The chosen-limit and any genuine limit-cone chart agree through the native lift. -/
@[reassoc] theorem limit_lift_comp_limitIsoCoherent
    (s : Cone (diagram step)) (hs : IsLimit s) :
    limit.lift (diagram step) s ≫ (limitIsoCoherent step).hom =
      (coneIsoCoherent step s hs).hom := by
  apply (coherentConeIsLimit step).hom_ext
  intro j
  apply AddCommGrpCat.ext
  intro x
  let n := j.unop
  have hLift := congrArg (fun g : s.pt ⟶ (diagram step).obj (op n) => g.hom' x)
    (limit.lift_π s (op n))
  change limitEvaluation step n (limit.lift (diagram step) s x) = s.π.app (op n) x at hLift
  have hCone := congrArg (fun g : s.pt ⟶ (diagram step).obj (op n) => g.hom' x)
    (coneIsoCoherent_hom_π step s hs n)
  change AdditiveInverseTower.evaluation step n ((coneIsoCoherent step s hs).hom x) =
    s.π.app (op n) x at hCone
  change AdditiveInverseTower.evaluation step n (toCoherent step (limit.lift (diagram step) s x)) =
    AdditiveInverseTower.evaluation step n ((coneIsoCoherent step s hs).hom x)
  exact (evaluation_toCoherent step (limit.lift (diagram step) s x) n).trans
    (hLift.trans hCone.symm)

/-- The original coherent readout agrees with the readout of a genuine native limit cone. -/
@[reassoc] theorem coneIsoCoherent_hom_comp_readout
    (s : Cone (diagram step)) (hs : IsLimit s) (r : CompatibleReadout step B) :
    (coneIsoCoherent step s hs).hom ≫ AddCommGrpCat.ofHom r.map = coneReadout step s r := by
  rw [← limit_lift_comp_limitIsoCoherent, Category.assoc,
    limitIsoCoherent_hom_comp_readout, limit_lift_comp_readout]

/-- Any genuine native limit cone has the original additive readout range. -/
theorem coneReadout_range (s : Cone (diagram step)) (hs : IsLimit s)
    (r : CompatibleReadout step B) : (coneReadout step s r).hom.range = r.map.range := by
  ext b
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(coneIsoCoherent step s hs).hom x, ?_⟩
    have h := congrArg (fun f : s.pt ⟶ AddCommGrpCat.of B => f x)
      (coneIsoCoherent_hom_comp_readout step s hs r)
    exact h.trans hx
  · rintro ⟨x, hx⟩
    refine ⟨(coneIsoCoherent step s hs).inv x, ?_⟩
    have h := congrArg (fun f : s.pt ⟶ AddCommGrpCat.of B =>
        f ((coneIsoCoherent step s hs).inv x))
      (coneIsoCoherent_hom_comp_readout step s hs r)
    have hInv := congrArg
      (fun g : AddCommGrpCat.of (Coherent step) ⟶ AddCommGrpCat.of (Coherent step) => g.hom' x)
      (coneIsoCoherent step s hs).inv_hom_id
    change (coneIsoCoherent step s hs).hom ((coneIsoCoherent step s hs).inv x) = x at hInv
    exact h.symm.trans ((congrArg r.map hInv).trans hx)

variable {A' : ℕ → Type u} [∀ n, AddCommGroup (A' n)]
  (step' : ∀ n, A' (n + 1) →+ A' n)

/-- The native universal map between diagrams retains the original readout square. -/
@[reassoc] theorem isLimit_map_comp_coneReadout
    (s : Cone (diagram step)) (t : Cone (diagram step')) (ht : IsLimit t)
    (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (r : CompatibleReadout step B) (r' : CompatibleReadout step' B)
    (hr : ∀ n, (r'.component n).comp (f n) = r.component n) :
    ht.map s (diagramMap step step' f hf) ≫ coneReadout step' t r' =
      coneReadout step s r := by
  apply AddCommGrpCat.ext
  intro x
  have hπ := congrArg (fun g : s.pt ⟶ (diagram step').obj (op 0) => g.hom' x)
    (IsLimit.map_π s ht (diagramMap step step' f hf) (op 0))
  have happ := congrArg
    (fun g : (diagram step).obj (op 0) ⟶ (diagram step').obj (op 0) =>
      g.hom' (s.π.app (op 0) x))
    (diagramMap_app step step' f hf 0)
  change t.π.app (op 0) (ht.map s (diagramMap step step' f hf) x) =
    (diagramMap step step' f hf).app (op 0) (s.π.app (op 0) x) at hπ
  change (diagramMap step step' f hf).app (op 0) (s.π.app (op 0) x) =
    f 0 (s.π.app (op 0) x) at happ
  change r'.component 0 (t.π.app (op 0) (ht.map s (diagramMap step step' f hf) x)) =
    r.component 0 (s.π.app (op 0) x)
  exact (congrArg (r'.component 0) (hπ.trans happ)).trans
    (congrArg (fun g : A 0 →+ B => g (s.π.app (op 0) x)) (hr 0))

end AdditiveInverseTower.Categorical
