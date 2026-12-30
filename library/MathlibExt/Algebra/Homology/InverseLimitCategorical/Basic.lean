/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitReadout
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Native inverse limits and coherent additive families

An additive inverse tower defines a native functor on the opposite natural
numbers. The existing coherent-family construction gives a cone on that
functor. Its algebraic lifting and uniqueness laws earn the native limit
universal property. The comparison with Mathlib's chosen limit retains every
evaluation, in both directions, without choosing a replacement limit functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace AdditiveInverseTower.Categorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
  (step : ∀ n, A (n + 1) →+ A n)

/-- The native opposite-sequence functor of the original additive tower. -/
def diagram : ℕᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (A n))
    (fun n => AddCommGrpCat.ofHom (step n))

/-- Its object in degree `n` is the original additive group. -/
@[simp] theorem diagram_obj (n : ℕ) :
    (diagram step).obj (op n) = AddCommGrpCat.of (A n) := rfl

/-- The successor arrow is the original transition map. -/
@[simp] theorem diagram_map_succ (n : ℕ) :
    (diagram step).map (homOfLE (Nat.le_add_right n 1)).op =
      AddCommGrpCat.ofHom (step n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

variable {X : Type u} [AddCommGroup X]

/-- A compatible family of additive maps is a native cone. -/
def familyCone (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) : Cone (diagram step) where
  pt := AddCommGrpCat.of X
  π := NatTrans.ofOpSequence
    (F := (Functor.const ℕᵒᵖ).obj (AddCommGrpCat.of X))
    (G := diagram step)
    (fun n => AddCommGrpCat.ofHom (f n)) (by
      intro n
      simp only [Functor.const_obj_map, diagram_map_succ]
      apply AddCommGrpCat.hom_ext
      change f n = (step n).comp (f (n + 1))
      exact (hf n).symm)

/-- The family cone retains each original component morphism. -/
@[simp] theorem familyCone_π (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    (familyCone step f hf).π.app (op n) = AddCommGrpCat.ofHom (f n) := rfl

/-- The original coherent families, with their original evaluations, form a cone. -/
def coherentCone : Cone (diagram step) :=
  familyCone step (AdditiveInverseTower.evaluation step)
    (AdditiveInverseTower.evaluation_comp_step step)

/-- The point of this cone is the original coherent-family group. -/
@[simp] theorem coherentCone_pt :
    (coherentCone step).pt = AddCommGrpCat.of (Coherent step) := rfl

/-- Its native cone leg is the original evaluation map. -/
@[simp] theorem coherentCone_π (n : ℕ) :
    (coherentCone step).π.app (op n) =
      AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) := rfl

/-- Native naturality retains evaluation through every transition, not only successors. -/
@[reassoc] theorem evaluation_transition (m n : ℕ) (h : m ≤ n) :
    AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) ≫
        (diagram step).map (homOfLE h).op =
      AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step m) :=
  (coherentCone step).w (homOfLE h).op

/-- The additive component family carried by an arbitrary native cone. -/
def coneFamily (s : Cone (diagram step)) (n : ℕ) : s.pt →+ A n :=
  (s.π.app (op n)).hom

/-- Successor naturality is precisely the original additive compatibility condition. -/
theorem coneFamily_compatible (s : Cone (diagram step)) (n : ℕ) :
    (step n).comp (coneFamily step s (n + 1)) = coneFamily step s n := by
  apply AddMonoidHom.ext
  intro x
  have hw := congrArg
    (fun g : s.pt ⟶ (diagram step).obj (op n) => g x)
    (s.w (homOfLE (Nat.le_add_right n 1)).op)
  have hs := congrArg
    (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) =>
      g ((s.π.app (op (n + 1))) x)) (diagram_map_succ step n)
  change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op
      ((s.π.app (op (n + 1))) x) = (s.π.app (op n)) x at hw
  change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op
      ((s.π.app (op (n + 1))) x) = (step n) ((s.π.app (op (n + 1))) x) at hs
  change (step n) ((s.π.app (op (n + 1))) x) = (s.π.app (op n)) x
  exact hs.symm.trans hw

/-- The existing algebraic lift and uniqueness give the native universal property. -/
def coherentConeIsLimit : IsLimit (coherentCone step) where
  lift s := AddCommGrpCat.ofHom
    (AdditiveInverseTower.lift step (coneFamily step s) (coneFamily_compatible step s))
  fac s j := by
    apply AddCommGrpCat.hom_ext
    exact AdditiveInverseTower.evaluation_lift step
      (coneFamily step s) (coneFamily_compatible step s) j.unop
  uniq s m hm := by
    apply AddCommGrpCat.hom_ext
    apply AdditiveInverseTower.lift_unique step
      (coneFamily step s) (coneFamily_compatible step s) m.hom
    intro n
    exact congrArg AddCommGrpCat.Hom.hom (hm (op n))

/-- The coherent cone packaged for the native chosen-limit comparison. -/
def coherentLimitCone : LimitCone (diagram step) :=
  ⟨coherentCone step, coherentConeIsLimit step⟩

/-- Mathlib's chosen limit is canonically isomorphic to the original coherent group. -/
def limitIsoCoherent : limit (diagram step) ≅ AddCommGrpCat.of (Coherent step) :=
  limit.isoLimitCone (coherentLimitCone step)

/-- The forward comparison retains the actual native projection in every degree. -/
@[reassoc (attr := simp)] theorem limitIsoCoherent_hom_π (n : ℕ) :
    (limitIsoCoherent step).hom ≫
        AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) =
      limit.π (diagram step) (op n) :=
  limit.isoLimitCone_hom_π (coherentLimitCone step) (op n)

/-- The inverse comparison sends the native projection to the original evaluation. -/
@[reassoc (attr := simp)] theorem limitIsoCoherent_inv_π (n : ℕ) :
    (limitIsoCoherent step).inv ≫ limit.π (diagram step) (op n) =
      AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) :=
  limit.isoLimitCone_inv_π (coherentLimitCone step) (op n)

/-- A projection of the native limit, viewed as an additive map. -/
def limitEvaluation (n : ℕ) :
    ↥(limit (diagram step) : AddCommGrpCat.{u}) →+ A n :=
  (limit.π (diagram step) (op n) :
    (limit (diagram step) : AddCommGrpCat.{u}) ⟶ AddCommGrpCat.of (A n)).hom'

/-- The original evaluations agree with the additive maps of the chosen limit. -/
@[simp] theorem evaluation_comp_limitIsoCoherent_hom (n : ℕ) :
    (AdditiveInverseTower.evaluation step n).comp (limitIsoCoherent step).hom.hom =
      limitEvaluation step n :=
  congrArg AddCommGrpCat.Hom.hom (limitIsoCoherent_hom_π step n)

/-- The chosen-limit projections satisfy the original successor condition. -/
theorem limitEvaluation_compatible (n : ℕ) :
    (step n).comp (limitEvaluation step (n + 1)) = limitEvaluation step n := by
  apply AddMonoidHom.ext
  intro x
  have hw := congrArg
    (fun g : (limit (diagram step) : AddCommGrpCat.{u}) ⟶
        (diagram step).obj (op n) => g x)
    (limit.w (diagram step) (homOfLE (Nat.le_add_right n 1)).op)
  have hs := congrArg
    (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) =>
      g ((limit.π (diagram step) (op (n + 1))) x)) (diagram_map_succ step n)
  change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op
      ((limit.π (diagram step) (op (n + 1))) x) =
    (limit.π (diagram step) (op n)) x at hw
  change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op
      ((limit.π (diagram step) (op (n + 1))) x) =
    (step n) ((limit.π (diagram step) (op (n + 1))) x) at hs
  change (step n) ((limit.π (diagram step) (op (n + 1))) x) =
    (limit.π (diagram step) (op n)) x
  exact hs.symm.trans hw

/-- The native lift of an original compatible additive family. -/
def categoricalLift (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) :
    AddCommGrpCat.of X ⟶ limit (diagram step) :=
  limit.lift (diagram step) (familyCone step f hf)

/-- The native lift retains the original component in every degree. -/
@[reassoc (attr := simp)] theorem categoricalLift_π (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    categoricalLift step f hf ≫ limit.π (diagram step) (op n) =
      AddCommGrpCat.ofHom (f n) :=
  limit.lift_π (familyCone step f hf) (op n)

/-- The native and original algebraic lifts agree through the canonical comparison. -/
@[reassoc] theorem categoricalLift_comp_limitIsoCoherent (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) :
    categoricalLift step f hf ≫ (limitIsoCoherent step).hom =
      AddCommGrpCat.ofHom (AdditiveInverseTower.lift step f hf) := by
  apply (coherentConeIsLimit step).hom_ext
  intro j
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  have hπ := congrArg
    (fun g : AddCommGrpCat.of X ⟶ (diagram step).obj (op j.unop) => g x)
    (categoricalLift_π step f hf j.unop)
  have hi := congrArg
    (fun g : (limit (diagram step) : AddCommGrpCat.{u}) ⟶
        (diagram step).obj (op j.unop) => g ((categoricalLift step f hf) x))
    (limitIsoCoherent_hom_π step j.unop)
  have hl := congrArg (fun g : X →+ A j.unop => g x)
    (AdditiveInverseTower.evaluation_lift step f hf j.unop)
  change limit.π (diagram step) (op j.unop) ((categoricalLift step f hf) x) =
    f j.unop x at hπ
  change AdditiveInverseTower.evaluation step j.unop
      ((limitIsoCoherent step).hom ((categoricalLift step f hf) x)) =
    limit.π (diagram step) (op j.unop) ((categoricalLift step f hf) x) at hi
  change AdditiveInverseTower.evaluation step j.unop
    ((AdditiveInverseTower.lift step f hf) x) = f j.unop x at hl
  change AdditiveInverseTower.evaluation step j.unop
      ((limitIsoCoherent step).hom ((categoricalLift step f hf) x)) =
    AdditiveInverseTower.evaluation step j.unop ((AdditiveInverseTower.lift step f hf) x)
  exact hi.trans (hπ.trans hl.symm)

/-- The actual native projections uniquely determine a lift. -/
theorem categoricalLift_unique (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (g : AddCommGrpCat.of X ⟶ limit (diagram step))
    (hg : ∀ n, g ≫ limit.π (diagram step) (op n) = AddCommGrpCat.ofHom (f n)) :
    g = categoricalLift step f hf := by
  apply limit.hom_ext
  intro j
  exact (hg j.unop).trans (categoricalLift_π step f hf j.unop).symm

/-- A native-limit element read in the original coherent-family model. -/
def toCoherent
    (x : ↥(limit (diagram step) : AddCommGrpCat.{u})) : Coherent step :=
  (limitIsoCoherent step).hom x

/-- An original coherent family regarded as an element of the native chosen limit. -/
def fromCoherent (x : Coherent step) :
    ↥(limit (diagram step) : AddCommGrpCat.{u}) :=
  (limitIsoCoherent step).inv x

/-- Reading a native element and returning it preserves the original element. -/
@[simp] theorem fromCoherent_toCoherent
    (x : ↥(limit (diagram step) : AddCommGrpCat.{u})) :
    fromCoherent step (toCoherent step x) = x := by
  have h := congrArg
    (fun g : (limit (diagram step) : AddCommGrpCat.{u}) ⟶
        (limit (diagram step) : AddCommGrpCat.{u}) => g.hom' x)
    (limitIsoCoherent step).hom_inv_id
  change fromCoherent step (toCoherent step x) = x at h
  exact h

/-- Returning an original family and reading it preserves that family. -/
@[simp] theorem toCoherent_fromCoherent (x : Coherent step) :
    toCoherent step (fromCoherent step x) = x := by
  have h := congrArg
    (fun g : AddCommGrpCat.of (Coherent step) ⟶ AddCommGrpCat.of (Coherent step) =>
      g.hom' x) (limitIsoCoherent step).inv_hom_id
  change toCoherent step (fromCoherent step x) = x at h
  exact h

/-- A native element has its original value at every evaluation. -/
@[simp] theorem evaluation_toCoherent
    (x : ↥(limit (diagram step) : AddCommGrpCat.{u})) (n : ℕ) :
    AdditiveInverseTower.evaluation step n (toCoherent step x) =
      limitEvaluation step n x :=
  congrArg
    (fun f : ↥(limit (diagram step) : AddCommGrpCat.{u}) →+ A n => f x)
    (evaluation_comp_limitIsoCoherent_hom step n)

/-- An original family's values survive passage to the native chosen limit. -/
@[simp] theorem limitEvaluation_fromCoherent (x : Coherent step) (n : ℕ) :
    limitEvaluation step n (fromCoherent step x) =
      AdditiveInverseTower.evaluation step n x := by
  simpa only [toCoherent_fromCoherent] using
    (evaluation_toCoherent step (fromCoherent step x) n).symm

end AdditiveInverseTower.Categorical
