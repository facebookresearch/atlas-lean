/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Unbiased.OrderedTensor
public import MathlibExt.LinearAlgebra.QuadraticForm.PfisterSuccessor
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Embedding
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct

/-!
# Ordered finite tensor cubes and their actual boundaries

Vertices retain the original subset labels and tensor domains or codomains
in their original positions. Every face tensors the original arrows in
new coordinates and identities in unchanged coordinates. The boundary is
the actual punctured colimit; its legs and arrow to the terminal vertex
retain the original cube maps, including dimension zero.
-/

@[expose] public section
noncomputable section
universe v u

namespace CategoryTheory.MonoidalCategory.FiniteCube

open CategoryTheory Limits MonoidalCategory
open QuadraticForm (pfisterLowerIndex pfisterLowerPart pfisterUpperIndex)
open scoped MonoidalCategory

/-- The actual subset poset of the `n` original letter positions. -/
abbrev Index (n : ℕ) := Finset (Fin n)

/-- The proper faces, including the empty face whenever the dimension is positive. -/
abbrev Punctured (n : ℕ) := {S : Index n // S ≠ Finset.univ}

/-- The inclusion of all proper faces into the full original subset cube. -/
@[implicit_reducible]
def puncturedInclusion (n : ℕ) : Punctured n ⥤ Index n where
  obj S := S.1
  map f := homOfLE (leOfHom f)

/-- The empty dimensional cube has no proper face. -/
instance puncturedZeroIsEmpty : IsEmpty (Punctured 0) where
  false S := S.2 (Finset.ext fun i => i.elim0)

section IndexGeometry

variable {n : ℕ}

/-- The prefix `pfisterLowerPart n S` retains precisely the original nonfinal positions of a subset
cube: prefix membership is membership of the same original nonfinal position. -/
@[simp] theorem mem_prefix (S : Index (n + 1)) (i : Fin n) :
    i ∈ pfisterLowerPart n S ↔ i.castSucc ∈ S := Finset.mem_preimage

/-- The prefix of the full original cube subset is the full preceding subset. -/
@[simp] theorem prefix_univ : pfisterLowerPart n (Finset.univ : Index (n + 1)) = Finset.univ := by
  ext i
  simp only [mem_prefix, Finset.mem_univ]

/-- The lower face `pfisterLowerIndex n S` includes the original preceding subset without selecting
the final coordinate: membership retains each original preceding coordinate. -/
@[simp] theorem mem_lower (S : Index n) (i : Fin n) : i.castSucc ∈ pfisterLowerIndex n S ↔ i ∈ S :=
  Finset.mem_map' Fin.castSuccEmb

/-- The final coordinate is absent from every lower face. -/
@[simp] theorem notMem_last_lower (S : Index n) : Fin.last n ∉ pfisterLowerIndex n S := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i hi

/-- The upper face `pfisterUpperIndex n S` includes the original preceding subset and selects the
final coordinate: membership retains each original preceding coordinate. -/
@[simp] theorem mem_upper (S : Index n) (i : Fin n) :
    i.castSucc ∈ pfisterUpperIndex n S ↔ i ∈ S := by
  change i.castSucc ∈ insert (Fin.last n) (pfisterLowerIndex n S) ↔ i ∈ S
  simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, mem_lower]

/-- The final coordinate is present in every upper face. -/
@[simp] theorem mem_last_upper (S : Index n) : Fin.last n ∈ pfisterUpperIndex n S :=
    Finset.mem_insert_self _ _

/-- Prefixing the lower inclusion recovers the same original subset. -/
@[simp] theorem prefix_lower (S : Index n) : pfisterLowerPart n (pfisterLowerIndex n S) = S := by
  ext i
  simp only [mem_prefix, mem_lower]

/-- Prefixing the upper inclusion recovers the same original subset. -/
@[simp] theorem prefix_upper (S : Index n) : pfisterLowerPart n (pfisterUpperIndex n S) = S := by
  ext i
  simp only [mem_prefix, mem_upper]

/-- An unselected final coordinate reconstructs the original subset as a lower face. -/
theorem eq_lower_prefix (S : Index (n + 1)) (h : Fin.last n ∉ S) :
    S = pfisterLowerIndex n (pfisterLowerPart n S) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp only [h, notMem_last_lower]
  | cast i => simp only [mem_lower, mem_prefix]

/-- A selected final coordinate reconstructs the original subset as an upper face. -/
theorem eq_upper_prefix (S : Index (n + 1)) (h : Fin.last n ∈ S) :
    S = pfisterUpperIndex n (pfisterLowerPart n S) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp only [h, mem_last_upper]
  | cast i => simp only [mem_upper, mem_prefix]

/-- The full upper face is the full original cube subset. -/
@[simp] theorem upper_univ : pfisterUpperIndex n (Finset.univ : Index n) = Finset.univ := by
  simpa only [prefix_univ] using (eq_upper_prefix Finset.univ (Finset.mem_univ (Fin.last n))).symm

/-- Every lower face is proper, regardless of its original preceding subset. -/
theorem lower_ne_univ (S : Index n) : pfisterLowerIndex n S ≠ Finset.univ := by
  intro h
  exact notMem_last_lower S (h.symm ▸ Finset.mem_univ (Fin.last n))

/-- An upper face is proper exactly when its original preceding subset is proper. -/
@[simp] theorem upper_eq_univ_iff (S : Index n) :
    pfisterUpperIndex n S = Finset.univ ↔ S = Finset.univ := by
  constructor
  · intro h
    simpa only [prefix_upper, prefix_univ] using congrArg (pfisterLowerPart n) h
  · intro h
    rw [h, upper_univ]

/-- The prefix of a proper upper face is a proper original preceding subset. -/
theorem prefix_ne_univ (S : Punctured (n + 1)) (h : Fin.last n ∈ S.1) :
    pfisterLowerPart n S.1 ≠ Finset.univ := by
  intro e
  apply S.2
  exact (eq_upper_prefix S.1 h).trans ((congrArg (pfisterUpperIndex n) e).trans upper_univ)

/-- Lower inclusion preserves every original subset inclusion. -/
theorem lower_mono : Monotone (pfisterLowerIndex n) :=
  fun _ _ h => Finset.map_subset_map.mpr h

/-- Upper inclusion preserves every original subset inclusion. -/
theorem upper_mono : Monotone (pfisterUpperIndex n) := by
  intro S T h i hi
  rcases Finset.mem_insert.mp hi with hi | hi
  · exact Finset.mem_insert.mpr (Or.inl hi)
  · exact Finset.mem_insert.mpr (Or.inr (lower_mono h hi))

/-- Prefixing preserves every original subset inclusion. -/
theorem prefix_mono : Monotone (pfisterLowerPart n) := by
  intro S T h i hi
  exact (mem_prefix T i).mpr (h ((mem_prefix S i).mp hi))

/-- The actual functor retaining the original nonfinal positions of every cube face. -/
@[implicit_reducible]
def prefixFunctor (n : ℕ) : Index (n + 1) ⥤ Index n := (prefix_mono (n := n)).functor

/-- The original lower face includes into the corresponding original upper face. -/
theorem lower_subset_upper (S : Index n) : pfisterLowerIndex n S ⊆ pfisterUpperIndex n S :=
    Finset.subset_insert _ _

/-- Every face includes into the upper face with its own original prefix. -/
theorem subset_upper_prefix (S : Index (n + 1)) :
    S ⊆ pfisterUpperIndex n (pfisterLowerPart n S) := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact mem_last_upper _
  | cast i => exact (mem_upper _ i).mpr ((mem_prefix S i).mpr hi)

/-- A face without the final coordinate includes into the full original lower face. -/
theorem subset_lower_univ (S : Index (n + 1)) (h : Fin.last n ∉ S) :
    S ⊆ pfisterLowerIndex n Finset.univ := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact (h hi).elim
  | cast i => exact (mem_lower _ i).mpr (Finset.mem_univ i)

/-- An original lower face includes into the lower prefix of every face containing it. -/
theorem subset_lower_prefix {S T : Index (n + 1)} (h : S ⊆ T) (hS : Fin.last n ∉ S) :
    S ⊆ pfisterLowerIndex n (pfisterLowerPart n T) := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact (hS hi).elim
  | cast i => exact (mem_lower _ i).mpr ((mem_prefix T i).mpr (h hi))

/-- Lower inclusion retains the original number of selected preceding coordinates. -/
@[simp] theorem card_lower (S : Index n) : (pfisterLowerIndex n S).card = S.card :=
    Finset.card_map _

/-- Upper inclusion adds exactly the newly selected original final coordinate. -/
@[simp] theorem card_upper (S : Index n) : (pfisterUpperIndex n S).card = S.card + 1 := by
  change (insert (Fin.last n) (pfisterLowerIndex n S)).card = S.card + 1
  rw [Finset.card_insert_of_notMem (notMem_last_lower S), card_lower]

/-- The original subset count splits into its unchanged prefix and its final coordinate. -/
theorem card_eq_prefix (S : Index (n + 1)) :
    S.card = (pfisterLowerPart n S).card + if Fin.last n ∈ S then 1 else 0 := by
  by_cases h : Fin.last n ∈ S
  · calc
      S.card = (pfisterUpperIndex n (pfisterLowerPart n S)).card :=
        congrArg Finset.card (eq_upper_prefix S h)
      _ = (pfisterLowerPart n S).card + if Fin.last n ∈ S then 1 else 0 := by
        rw [card_upper, ite_eq_left h]
  · calc
      S.card = (pfisterLowerIndex n (pfisterLowerPart n S)).card :=
        congrArg Finset.card (eq_lower_prefix S h)
      _ = (pfisterLowerPart n S).card + if Fin.last n ∈ S then 1 else 0 := by
        rw [card_lower, ite_eq_right h, Nat.add_zero]

/-- Every proper original face has strictly fewer selected coordinates than the full cube. -/
theorem card_lt (S : Punctured n) : S.1.card < n := by
  have h : S.1 ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, S.2⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card h

/-- The sole proper face of the original one dimensional cube. -/
@[implicit_reducible]
def puncturedOneEmpty : Punctured 1 :=
  ⟨∅, fun h => Finset.notMem_empty (0 : Fin 1) (h.symm ▸ Finset.mem_univ (0 : Fin 1))⟩

/-- Every proper face of a one dimensional cube is the original empty face. -/
theorem puncturedOne_eq_empty (S : Punctured 1) : S = puncturedOneEmpty :=
  Subtype.ext (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (card_lt S)))

/-- The original empty face is terminal in the original punctured one dimensional cube. -/
def puncturedOneIsTerminal : IsTerminal puncturedOneEmpty :=
  IsTerminal.ofUniqueHom (fun S => eqToHom (puncturedOne_eq_empty S))
    (fun _ _ => Subsingleton.elim _ _)

end IndexGeometry

variable {C : Type u} [Category.{v} C]

section Family

variable {n : ℕ} (K L : Fin n → C)

/-- At a subset, retain the codomain in exactly the selected coordinates. -/
def vertexFamily (S : Index n) (i : Fin n) : C :=
  if i ∈ S then L i else K i

omit [Category.{v} C] in
/-- The terminal vertex has precisely the original codomain family. -/
@[simp] theorem vertexFamily_univ : vertexFamily K L Finset.univ = L := by
  funext i
  simp only [vertexFamily, Finset.mem_univ, ite_true]

omit [Category.{v} C] in
/-- The initial vertex has precisely the original domain family. -/
@[simp] theorem vertexFamily_empty : vertexFamily K L ∅ = K := by
  funext i
  simp only [vertexFamily, ite_eq_right (Finset.notMem_empty i)]

variable {K L}

/-- The original coordinate arrow for an inclusion of subsets. Newly added
coordinates use `f`; all unchanged coordinates use the original identity. -/
def familyMap (f : ∀ i, K i ⟶ L i) {S T : Index n} (h : S ⊆ T) (i : Fin n) :
    vertexFamily K L S i ⟶ vertexFamily K L T i :=
  if hi : i ∈ S then
    eqToHom (by simp only [vertexFamily, ite_eq_left hi, ite_eq_left (h hi)])
  else if hj : i ∈ T then
    eqToHom (by simp only [vertexFamily, ite_eq_right hi]) ≫ f i ≫
      eqToHom (by simp only [vertexFamily, ite_eq_left hj])
  else
    eqToHom (by simp only [vertexFamily, ite_eq_right hi, ite_eq_right hj])

/-- An already selected coordinate remains the original codomain identity. -/
theorem familyMap_selected (f : ∀ i, K i ⟶ L i) {S T : Index n} (h : S ⊆ T)
    (i : Fin n) (hi : i ∈ S) : HEq (familyMap f h i) (𝟙 (L i)) := by
  simp only [familyMap, dite_eq_left hi]
  have e : vertexFamily K L S i = L i := by simp only [vertexFamily, ite_eq_left hi]
  exact (eqToHom_heq_id_dom _ _ _).trans
    ((eqToHom_heq_id_dom _ _ e).symm.trans (eqToHom_heq_id_cod _ _ e))

/-- A newly selected coordinate is the actual original arrow. -/
theorem familyMap_added (f : ∀ i, K i ⟶ L i) {S T : Index n} (h : S ⊆ T)
    (i : Fin n) (hi : i ∉ S) (hj : i ∈ T) : HEq (familyMap f h i) (f i) := by
  simp only [familyMap, dite_eq_right hi, dite_eq_left hj, comp_eqToHom_heq_iff,
    eqToHom_comp_heq_iff]
  rfl

/-- An unselected coordinate remains the original domain identity. -/
theorem familyMap_unselected (f : ∀ i, K i ⟶ L i) {S T : Index n} (h : S ⊆ T)
    (i : Fin n) (hj : i ∉ T) : HEq (familyMap f h i) (𝟙 (K i)) := by
  have hi : i ∉ S := fun hi => hj (h hi)
  simp only [familyMap, dite_eq_right hi, dite_eq_right hj]
  have e : vertexFamily K L S i = K i := by simp only [vertexFamily, ite_eq_right hi]
  exact (eqToHom_heq_id_dom _ _ _).trans
    ((eqToHom_heq_id_dom _ _ e).symm.trans (eqToHom_heq_id_cod _ _ e))

/-- Coordinatewise maps of the original cube preserve identities. -/
@[simp] theorem familyMap_id (f : ∀ i, K i ⟶ L i) (S : Index n) :
    familyMap f (Finset.Subset.refl S) = fun i => 𝟙 (vertexFamily K L S i) := by
  funext i
  by_cases hi : i ∈ S
  · apply eq_of_heq
    have e : vertexFamily K L S i = L i := by simp only [vertexFamily, ite_eq_left hi]
    exact (familyMap_selected f _ i hi).trans
      ((eqToHom_heq_id_dom _ _ e).symm.trans (eqToHom_heq_id_cod _ _ e)).symm
  · apply eq_of_heq
    have e : vertexFamily K L S i = K i := by simp only [vertexFamily, ite_eq_right hi]
    exact (familyMap_unselected f _ i hi).trans
      ((eqToHom_heq_id_dom _ _ e).symm.trans (eqToHom_heq_id_cod _ _ e)).symm

/-- All face maps compose by composition of their original coordinate maps. -/
theorem familyMap_comp (f : ∀ i, K i ⟶ L i) {S T U : Index n}
    (h : S ⊆ T) (k : T ⊆ U) :
    (fun i => familyMap f h i ≫ familyMap f k i) = familyMap f (h.trans k) := by
  funext i
  by_cases hi : i ∈ S
  · have hj := h hi
    have hk := k hj
    apply eq_of_heq
    have eS : vertexFamily K L S i = L i := by simp only [vertexFamily, ite_eq_left hi]
    have eT : vertexFamily K L T i = L i := by simp only [vertexFamily, ite_eq_left hj]
    have eU : vertexFamily K L U i = L i := by simp only [vertexFamily, ite_eq_left hk]
    exact (heq_comp eS eT eU (familyMap_selected f h i hi) (familyMap_selected f k i hj)).trans
      ((heq_of_eq (Category.id_comp _)).trans (familyMap_selected f (h.trans k) i hi).symm)
  · by_cases hj : i ∈ T
    · have hk := k hj
      apply eq_of_heq
      have eS : vertexFamily K L S i = K i := by simp only [vertexFamily, ite_eq_right hi]
      have eT : vertexFamily K L T i = L i := by simp only [vertexFamily, ite_eq_left hj]
      have eU : vertexFamily K L U i = L i := by simp only [vertexFamily, ite_eq_left hk]
      exact (heq_comp eS eT eU (familyMap_added f h i hi hj) (familyMap_selected f k i hj)).trans
        ((heq_of_eq (Category.comp_id _)).trans (familyMap_added f (h.trans k) i hi hk).symm)
    · by_cases hk : i ∈ U
      · apply eq_of_heq
        have eS : vertexFamily K L S i = K i := by simp only [vertexFamily, ite_eq_right hi]
        have eT : vertexFamily K L T i = K i := by simp only [vertexFamily, ite_eq_right hj]
        have eU : vertexFamily K L U i = L i := by simp only [vertexFamily, ite_eq_left hk]
        exact (heq_comp eS eT eU (familyMap_unselected f h i hj)
          (familyMap_added f k i hj hk)).trans
          ((heq_of_eq (Category.id_comp _)).trans (familyMap_added f (h.trans k) i hi hk).symm)
      · apply eq_of_heq
        have eS : vertexFamily K L S i = K i := by simp only [vertexFamily, ite_eq_right hi]
        have eT : vertexFamily K L T i = K i := by simp only [vertexFamily, ite_eq_right hj]
        have eU : vertexFamily K L U i = K i := by simp only [vertexFamily, ite_eq_right hk]
        exact (heq_comp eS eT eU (familyMap_unselected f h i hj)
          (familyMap_unselected f k i hk)).trans
          ((heq_of_eq (Category.id_comp _)).trans (familyMap_unselected f (h.trans k) i hk).symm)

/-- The original subset cube of finite object families, before tensoring. -/
def familyCube (f : ∀ i, K i ⟶ L i) : Index n ⥤ (Fin n → C) where
  obj := vertexFamily K L
  map h := familyMap f (leOfHom h)
  map_id S := familyMap_id f S
  map_comp h k := (familyMap_comp f (leOfHom h) (leOfHom k)).symm

/-- The original face map in one coordinate is independent of the other
original coordinate objects. -/
theorem familyMap_coordinate (f : ∀ i, K i ⟶ L i) {S T : Index n} (h : S ⊆ T) (i : Fin n) :
    HEq (familyMap f h i) (familyMap (fun _ : Fin n => f i) h i) := by
  by_cases hS : i ∈ S
  · exact (familyMap_selected f h i hS).trans
      (familyMap_selected (fun _ : Fin n => f i) h i hS).symm
  · by_cases hT : i ∈ T
    · exact (familyMap_added f h i hS hT).trans
        (familyMap_added (fun _ : Fin n => f i) h i hS hT).symm
    · exact (familyMap_unselected f h i hT).trans
        (familyMap_unselected (fun _ : Fin n => f i) h i hT).symm

/-- The original arrow cube restricted to one original coordinate. -/
@[implicit_reducible]
def coordinateCube {K L : C} (f : K ⟶ L) (i : Fin n) : Index n ⥤ C :=
  familyCube (fun _ : Fin n => f) ⋙ Pi.eval (fun _ : Fin n => C) i

end Family

section Tensor

variable [MonoidalCategory C] {n : ℕ} {K L : Fin n → C}

/-- Tensor the original finite family cube using the canonical ordered
heterogeneous tensor functor. -/
def tensorCube (f : ∀ i, K i ⟶ L i) : Index n ⥤ C :=
  familyCube f ⋙ OrderedTensor.functor C n

/-- Every tensor vertex is the literal finite tensor of its original coordinates. -/
@[simp] theorem tensorCube_obj (f : ∀ i, K i ⟶ L i) (S : Index n) :
    (tensorCube f).obj S = OrderedTensor.obj (vertexFamily K L S) := rfl

/-- Every tensor face map is the tensor of its actual coordinate face maps. -/
@[simp] theorem tensorCube_map (f : ∀ i, K i ⟶ L i) {S T : Index n} (h : S ⟶ T) :
    (tensorCube f).map h = OrderedTensor.map (familyMap f (leOfHom h)) := rfl

/-- The terminal tensor vertex is the tensor of the original codomains. -/
theorem tensorCube_obj_univ (f : ∀ i, K i ⟶ L i) :
    (tensorCube f).obj Finset.univ = OrderedTensor.obj L := by
  rw [tensorCube_obj, vertexFamily_univ]

/-- The initial tensor vertex is the tensor of the original domains. -/
theorem tensorCube_obj_empty (f : ∀ i, K i ⟶ L i) :
    (tensorCube f).obj ∅ = OrderedTensor.obj K := by
  rw [tensorCube_obj, vertexFamily_empty]

/-- A zero dimensional tensor cube has exactly the original tensor unit. -/
@[simp] theorem tensorCube_obj_zero {K L : Fin 0 → C} (f : ∀ i, K i ⟶ L i)
    (S : Index 0) : (tensorCube f).obj S = 𝟙_ C := rfl

end Tensor

section Boundary

variable {n : ℕ} (F : Index n ⥤ C)

/-- The original cube restricted to all its proper faces. -/
abbrev punctured : Punctured n ⥤ C := puncturedInclusion n ⋙ F

/-- Every proper face maps to the original terminal cube vertex. -/
def topCocone : Cocone (punctured F) where
  pt := F.obj Finset.univ
  ι :=
    { app S := F.map (homOfLE (Finset.subset_univ S.1))
      naturality S T h := by
        dsimp only [punctured, puncturedInclusion, Functor.comp_map, Functor.const_obj_map]
        rw [← F.map_comp]
        simpa only [homOfLE_comp] using
          (Category.comp_id (F.map (homOfLE (Finset.subset_univ S.1)))).symm }

variable [HasColimit (punctured F)]

/-- The actual colimit of the punctured original cube. -/
abbrev boundary : C := colimit (punctured F)

/-- The original leg from one proper face into the punctured cube colimit. -/
def boundaryι (S : Punctured n) : F.obj S.1 ⟶ boundary F := colimit.ι (punctured F) S

/-- The actual attaching arrow from the punctured cube to its terminal vertex. -/
def boundaryToTop : boundary F ⟶ F.obj Finset.univ := colimit.desc (punctured F) (topCocone F)

/-- Every original face leg of the attaching map is its original cube map. -/
@[reassoc (attr := simp)] theorem boundaryι_boundaryToTop (S : Punctured n) :
    boundaryι F S ≫ boundaryToTop F = F.map (homOfLE (Finset.subset_univ S.1)) :=
  colimit.ι_desc (topCocone F) S

/-- The original punctured cube legs are compatible along every proper-face inclusion. -/
@[reassoc (attr := simp)] theorem boundaryι_naturality {S T : Punctured n} (h : S ⟶ T) :
    F.map (homOfLE (leOfHom h)) ≫ boundaryι F T = boundaryι F S :=
  colimit.w (punctured F) h

/-- Morphisms from the boundary are determined by all original proper faces. -/
@[ext] theorem boundary_hom_ext {Z : C} {f g : boundary F ⟶ Z}
    (h : ∀ S, boundaryι F S ≫ f = boundaryι F S ≫ g) : f = g := colimit.hom_ext h

/-- Descend a compatible actual cocone on the original proper faces. -/
def boundaryDesc (c : Cocone (punctured F)) : boundary F ⟶ c.pt := colimit.desc (punctured F) c

/-- Every original proper face evaluates to the supplied original cocone leg. -/
@[reassoc (attr := simp)] theorem boundaryι_desc (c : Cocone (punctured F)) (S : Punctured n) :
    boundaryι F S ≫ boundaryDesc F c = c.ι.app S := colimit.ι_desc c S

/-- The original boundary cocone is a colimit; no boundary carrier is an input. -/
def boundaryIsColimit : IsColimit (colimit.cocone (punctured F)) := colimit.isColimit (punctured F)

variable {F} {G : Index n ⥤ C} [HasColimit (punctured G)]

/-- Map actual punctured cube colimits by the original map of full cubes. -/
def boundaryMap (η : F ⟶ G) : boundary F ⟶ boundary G :=
  colimMap (Functor.whiskerLeft (puncturedInclusion n) η)

/-- Original face legs retain the original component of a map of cubes. -/
@[reassoc (attr := simp)] theorem boundaryι_map (η : F ⟶ G) (S : Punctured n) :
    boundaryι F S ≫ boundaryMap η = η.app S.1 ≫ boundaryι G S :=
  ι_colimMap (Functor.whiskerLeft (puncturedInclusion n) η) S

/-- The boundary-to-top arrows are natural in the full original cube. -/
@[reassoc] theorem boundaryToTop_naturality (η : F ⟶ G) :
    boundaryToTop F ≫ η.app Finset.univ = boundaryMap η ≫ boundaryToTop G := by
  apply boundary_hom_ext F
  intro S
  simp only [boundaryι_boundaryToTop_assoc, boundaryι_map_assoc,
    boundaryι_boundaryToTop]
  exact η.naturality (homOfLE (Finset.subset_univ S.1))

end Boundary

/-- The zero dimensional boundary is initial, for every zero cube whose punctured colimit exists. -/
def boundaryZeroIsInitial (F : Index 0 ⥤ C) [HasColimit (punctured F)] :
    IsInitial (boundary F) :=
  (isColimitEquivIsInitialOfIsEmpty C (colimit.cocone (punctured F)))
    (colimit.isColimit (punctured F))

end CategoryTheory.MonoidalCategory.FiniteCube
