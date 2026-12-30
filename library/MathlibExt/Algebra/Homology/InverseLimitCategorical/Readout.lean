/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.Maps

/-!
# Compatible readouts on native inverse limits

The original compatible readout acts on the native chosen limit through the
earned coherent-family comparison. Every native projection computes this same
map. Its underlying additive range is the original readout range, so finite
images and coherent lifting conditions retain their exact meaning. A native
cocone records the compatible components; no colimit universal property is
asserted for that cocone.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace AdditiveInverseTower.Categorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
  (step : ∀ n, A (n + 1) →+ A n)

section AdditiveReadout

variable {B : Type v} [AddCommGroup B]

/-- The original additive readout on the actual native chosen limit. -/
def readoutHom (r : CompatibleReadout step B) :
    (limit (diagram step) : AddCommGrpCat.{u}).carrier →+ B :=
  r.map.comp (limitIsoCoherent step).hom.hom'

/-- Every original component reads the same native-limit value. -/
theorem readoutHom_eq_component (r : CompatibleReadout step B) (n : ℕ) :
    readoutHom step r = (r.component n).comp (limitEvaluation step n) := by
  apply AddMonoidHom.ext
  intro x
  exact (r.map_eq_component (toCoherent step x) n).trans
    (congrArg (r.component n) (evaluation_toCoherent step x n))

/-- The comparison retains the original readout on each coherent family. -/
@[simp] theorem readoutHom_fromCoherent (r : CompatibleReadout step B)
    (x : Coherent step) :
    readoutHom step r (fromCoherent step x) = r.map x := by
  change r.map (toCoherent step (fromCoherent step x)) = r.map x
  rw [toCoherent_fromCoherent]

/-- A native-limit element is read by its original coherent family. -/
@[simp] theorem readoutHom_toCoherent (r : CompatibleReadout step B)
    (x : (limit (diagram step) : AddCommGrpCat.{u}).carrier) :
    readoutHom step r x = r.map (toCoherent step x) := rfl

/-- Native and original readouts have exactly the same underlying additive range. -/
theorem readoutHom_range (r : CompatibleReadout step B) :
    (readoutHom step r).range = r.map.range := by
  ext b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨toCoherent step x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨fromCoherent step x, (readoutHom_fromCoherent step r x).trans hx⟩

/-- The native range lies in every original finite-component image. -/
theorem readoutHom_range_le_finiteImageIntersection (r : CompatibleReadout step B) :
    (readoutHom step r).range ≤ r.finiteImageIntersection := by
  rw [readoutHom_range]
  exact r.range_le_finiteImageIntersection

/-- Belonging to the native range means possessing an original coherent lift. -/
theorem mem_readoutHom_range_iff_coherent_lift (r : CompatibleReadout step B) (b : B) :
    b ∈ (readoutHom step r).range ↔
      ∃ x : Coherent step, ∀ n,
        r.component n (AdditiveInverseTower.evaluation step n x) = b := by
  rw [readoutHom_range]
  exact r.mem_range_iff_coherent_lift b

/-- Finite-image equality retains the original coherent-lifting criterion. -/
theorem readoutHom_range_eq_finiteImageIntersection_iff
    (r : CompatibleReadout step B) :
    (readoutHom step r).range = r.finiteImageIntersection ↔
      ∀ b, (∀ n, b ∈ (r.component n).range) →
        ∃ x : Coherent step, ∀ n,
          r.component n (AdditiveInverseTower.evaluation step n x) = b := by
  rw [readoutHom_range]
  exact r.range_eq_finiteImageIntersection_iff

/-- Surjectivity of the native readout is precisely surjectivity of the original map. -/
theorem readoutHom_surjective_iff (r : CompatibleReadout step B) :
    Function.Surjective (readoutHom step r) ↔ Function.Surjective r.map := by
  constructor
  · intro h b
    obtain ⟨x, hx⟩ := h b
    exact ⟨toCoherent step x, hx⟩
  · intro h b
    obtain ⟨x, hx⟩ := h b
    exact ⟨fromCoherent step x, (readoutHom_fromCoherent step r x).trans hx⟩

/-- Compatible original sections earn native readout surjectivity. -/
theorem readoutHom_surjective_of_compatible_sections (r : CompatibleReadout step B)
    (f : ∀ n, B →+ A n) (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (hzero : (r.component 0).comp (f 0) = AddMonoidHom.id B) :
    Function.Surjective (readoutHom step r) :=
  (readoutHom_surjective_iff step r).mpr
    (r.map_surjective_of_compatible_sections f hf hzero)

variable {B' : Type w} [AddCommGroup B']

/-- Postcomposition retains the original compatible readout family. -/
def postcomposeReadout (r : CompatibleReadout step B) (g : B →+ B') :
    CompatibleReadout step B' where
  component n := g.comp (r.component n)
  compatible n := by
    rw [AddMonoidHom.comp_assoc, r.compatible n]

/-- Native additive readouts retain postcomposition in the target group. -/
theorem readoutHom_postcompose (r : CompatibleReadout step B) (g : B →+ B') :
    readoutHom step (postcomposeReadout step r g) = g.comp (readoutHom step r) := by
  apply AddMonoidHom.ext
  intro x
  rfl

/-- An original readout value survives arbitrary additive target maps. -/
@[simp] theorem readoutHom_postcompose_apply
    (r : CompatibleReadout step B) (g : B →+ B')
    (x : (limit (diagram step) : AddCommGrpCat.{u}).carrier) :
    readoutHom step (postcomposeReadout step r g) x = g (readoutHom step r x) := rfl

end AdditiveReadout

section CategoricalReadout

variable {B : Type u} [AddCommGroup B]

/-- The compatible additive readout as a native categorical morphism. -/
def readout (r : CompatibleReadout step B) :
    limit (diagram step) ⟶ AddCommGrpCat.of B :=
  AddCommGrpCat.ofHom (readoutHom step r)

/-- The underlying additive morphism is exactly the defined native readout. -/
@[simp] theorem readout_hom (r : CompatibleReadout step B) :
    (readout step r).hom = readoutHom step r := rfl

/-- The native readout is the original readout after the earned model comparison. -/
@[reassoc] theorem limitIsoCoherent_hom_comp_readout (r : CompatibleReadout step B) :
    (limitIsoCoherent step).hom ≫ AddCommGrpCat.ofHom r.map = readout step r := by
  apply AddCommGrpCat.ext
  intro x
  change r.map (toCoherent step x) = readoutHom step r x
  exact (readoutHom_toCoherent step r x).symm

/-- Every native limit projection computes the same original readout. -/
theorem readout_eq_component (r : CompatibleReadout step B) (n : ℕ) :
    readout step r = limit.π (diagram step) (op n) ≫
      AddCommGrpCat.ofHom (r.component n) := by
  apply AddCommGrpCat.hom_ext
  exact readoutHom_eq_component step r n

/-- The compatible components define a native cocone, without a colimit claim. -/
def readoutCocone (r : CompatibleReadout step B) : Cocone (diagram step) where
  pt := AddCommGrpCat.of B
  ι := NatTrans.ofOpSequence
    (F := diagram step) (G := (Functor.const ℕᵒᵖ).obj (AddCommGrpCat.of B))
    (fun n => AddCommGrpCat.ofHom (r.component n)) (by
      intro n
      apply AddCommGrpCat.ext
      intro x
      have hstep := congrArg
        (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) =>
          r.component n (g.hom' x))
        (diagram_map_succ step n)
      change r.component n ((diagram step).map (homOfLE (Nat.le_add_right n 1)).op x) =
        r.component n (step n x) at hstep
      change r.component n ((diagram step).map (homOfLE (Nat.le_add_right n 1)).op x) =
        r.component (n + 1) x
      exact hstep.trans (congrArg (fun g : A (n + 1) →+ B => g x) (r.compatible n)))

/-- Its component is the original finite readout. -/
@[simp] theorem readoutCocone_ι (r : CompatibleReadout step B) (n : ℕ) :
    (readoutCocone step r).ι.app (op n) = AddCommGrpCat.ofHom (r.component n) := rfl

/-- The limit and compatible cocone retain the actual readout at every object. -/
theorem limit_π_comp_readoutCocone (r : CompatibleReadout step B) (n : ℕ) :
    limit.π (diagram step) (op n) ≫ (readoutCocone step r).ι.app (op n) =
      readout step r := by
  exact (congrArg
    (fun g : (diagram step).obj (op n) ⟶ AddCommGrpCat.of B =>
      limit.π (diagram step) (op n) ≫ g)
    (readoutCocone_ι step r n)).trans (readout_eq_component step r n).symm

/-- A compatible original section produces an actual native section of the readout. -/
@[reassoc] theorem categoricalLift_comp_readout (r : CompatibleReadout step B)
    (f : ∀ n, B →+ A n) (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (hzero : (r.component 0).comp (f 0) = AddMonoidHom.id B) :
    categoricalLift step f hf ≫ readout step r = 𝟙 (AddCommGrpCat.of B) := by
  apply AddCommGrpCat.ext
  intro x
  have hπ := congrArg
    (fun g : AddCommGrpCat.of B ⟶ (diagram step).obj (op 0) => g.hom' x)
    (categoricalLift_π step f hf 0)
  change limitEvaluation step 0 (categoricalLift step f hf x) = f 0 x at hπ
  change readoutHom step r (categoricalLift step f hf x) = x
  calc
    _ = r.component 0 (limitEvaluation step 0 (categoricalLift step f hf x)) :=
      congrArg
        (fun g : (limit (diagram step) : AddCommGrpCat.{u}).carrier →+ B =>
          g (categoricalLift step f hf x))
        (readoutHom_eq_component step r 0)
    _ = r.component 0 (f 0 x) := congrArg (r.component 0) hπ
    _ = x := congrArg (fun g : B →+ B => g x) hzero

variable {A' : ℕ → Type u} [∀ n, AddCommGroup (A' n)]
  (step' : ∀ n, A' (n + 1) →+ A' n)

/-- Original tower maps that preserve the components preserve the native readout. -/
@[reassoc] theorem categoricalMap_comp_readout
    (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (r : CompatibleReadout step B) (r' : CompatibleReadout step' B)
    (hr : ∀ n, (r'.component n).comp (f n) = r.component n) :
    categoricalMap step step' f hf ≫ readout step' r' = readout step r := by
  apply AddCommGrpCat.ext
  intro x
  have hπ := congrArg
    (fun g : (limit (diagram step) : AddCommGrpCat.{u}) ⟶
        (diagram step').obj (op 0) => g.hom' x)
    (categoricalMap_π step step' f hf 0)
  change limitEvaluation step' 0 (categoricalMap step step' f hf x) =
    f 0 (limitEvaluation step 0 x) at hπ
  change readoutHom step' r' (categoricalMap step step' f hf x) = readoutHom step r x
  calc
    _ = r'.component 0 (limitEvaluation step' 0 (categoricalMap step step' f hf x)) :=
      congrArg
        (fun g : (limit (diagram step') : AddCommGrpCat.{u}).carrier →+ B =>
          g (categoricalMap step step' f hf x))
        (readoutHom_eq_component step' r' 0)
    _ = r'.component 0 (f 0 (limitEvaluation step 0 x)) := congrArg (r'.component 0) hπ
    _ = r.component 0 (limitEvaluation step 0 x) :=
      congrArg (fun g : A 0 →+ B => g (limitEvaluation step 0 x)) (hr 0)
    _ = _ :=
      (congrArg (fun g : (limit (diagram step) : AddCommGrpCat.{u}).carrier →+ B => g x)
        (readoutHom_eq_component step r 0)).symm

variable {B' : Type u} [AddCommGroup B']

/-- Additive target maps retain the actual native readout morphism. -/
theorem readout_postcompose (r : CompatibleReadout step B) (g : B →+ B') :
    readout step r ≫ AddCommGrpCat.ofHom g =
      readout step (postcomposeReadout step r g) := by
  apply AddCommGrpCat.hom_ext
  change g.comp (readoutHom step r) = readoutHom step (postcomposeReadout step r g)
  exact (readoutHom_postcompose step r g).symm

/-- A simultaneous original tower and target map gives the actual native square. -/
@[reassoc] theorem categoricalMap_readout_target_square
    (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (r : CompatibleReadout step B) (r' : CompatibleReadout step' B')
    (g : B →+ B')
    (hr : ∀ n, (r'.component n).comp (f n) = g.comp (r.component n)) :
    categoricalMap step step' f hf ≫ readout step' r' =
      readout step r ≫ AddCommGrpCat.ofHom g := by
  rw [readout_postcompose]
  exact categoricalMap_comp_readout step step' f hf
    (postcomposeReadout step r g) r' hr

end CategoricalReadout

end AdditiveInverseTower.Categorical
