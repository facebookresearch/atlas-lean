/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.RelativeZeroComponents
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-! # Compactly supported degree-zero cohomology by compact complement pairs -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite TopologicalSpace Set Function
namespace AlgebraicTopology.ComponentSupport
universe u
variable (X : TopCat.{u}) (G : AddCommGrpCat.{u})

/-- **The compact complement stages in degree zero.**
For each compact $K\subseteq X$, take the relative singular cohomology group
$H^0(X,X\setminus K;G)$. When $K$ grows, the inclusion of the smaller complement
into the larger induces the transition by pullback. The direct limit over these stages
is the compactly supported zeroth singular cohomology group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, p. 244 (direct-limit definition), used in Exercise 20, p. 259. -/
@[expose] def stages : Compacts X ⥤ AddCommGrpCat.{u} :=
  let D : Compacts X ⥤ TopPair.{u}ᵒᵖ := {
    obj K := op (TopPair.ofSubset (X := X) (K : Set X)ᶜ)
    map {K L} h := (TopPair.ofHom (X := TopPair.ofSubset (X := X) (L : Set X)ᶜ)
      (Y := TopPair.ofSubset (X := X) (K : Set X)ᶜ) (𝟙 X)
      (TopCat.ofHom (ContinuousMap.inclusion (compl_subset_compl.mpr (leOfHom h)))) rfl).op
    map_id _ := rfl
    map_comp _ _ := rfl }
  D ⋙ relativeSingularCohomologyFunctor G 0

/- The nonzero locus must lie in one compact subset of the space, not a finite set of labels. -/
@[expose] def supported : AddSubgroup (ZerothHomotopy X → G) where
  carrier := {v | ∃ K : Compacts X, ∀ x : X, x ∉ K → v (.mk x) = 0}
  zero_mem' := ⟨⊥, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨L, hL⟩; refine ⟨K ⊔ L, fun x hx => ?_⟩
    change f (.mk x) + g (.mk x) = 0
    rw [hK x (fun e => hx (Or.inl e)), hL x (fun e => hx (Or.inr e)), zero_add]
  neg_mem' := by rintro f ⟨K, hK⟩; exact ⟨K, fun x hx => by simp [hK x hx]⟩

lemma mem_supported (v : ZerothHomotopy X → G) :
    v ∈ supported X G ↔ ∃ K : Compacts X, ∀ x : X, x ∉ K → v (.mk x) = 0 := Iff.rfl

private def readStage (K : Compacts X) : (stages X G).obj K →+ supported X G :=
  (((vanishing G (TopPair.ofSubset (X := X) (K : Set X)ᶜ)).subtype).comp
    (relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ)).toAddMonoidHom).codRestrict
    (supported X G) fun a => by
      let v := relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ) a
      refine ⟨K, fun x hx => ?_⟩; exact congrFun v.property ⟨x, hx⟩

private lemma readStage_val (K : Compacts X) (a : (stages X G).obj K) :
    (readStage X G K a).val = (relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ) a).val := rfl

private def values : Cocone (stages X G) where
  pt := AddCommGrpCat.of (supported X G)
  ι := {app := fun K => AddCommGrpCat.ofHom (readStage X G K)
        naturality := fun K L h => by
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro a; apply Subtype.ext; funext q
          obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
          exact relative_map G (TopPair.ofHom
            (X := TopPair.ofSubset (X := X) (L : Set X)ᶜ)
            (Y := TopPair.ofSubset (X := X) (K : Set X)ᶜ) (𝟙 X)
            (TopCat.ofHom (ContinuousMap.inclusion (compl_subset_compl.mpr (leOfHom h)))) rfl) a x }

/-- **Compactly supported zeroth cohomology records component values with one compact bound.**
For any space $X$ and abelian group $G$, evaluation identifies $H^0_c(X;G)$ with the functions
$\pi_0(X)\to G$ whose nonzero values occur only on components wholly contained in a single
compact subset of $X$. Compactness bounds the locus in $X$; it does not require the set
of nonzero component labels to be finite.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, pp. 198–200, and §3.3, pp. 243–244, for the problem posed as an exercise in §3.3,
Exercise 20, p. 259. -/
def coordinates : ↥(colimit (stages X G)) ≃+ supported X G := by
  let F := stages X G
  let desc := colimit.desc F (values X G)
  have read (K : Compacts X) (c : F.obj K) : desc (colimit.ι F K c) = readStage X G K c :=
    ConcreteCategory.congr_hom (colimit.ι_desc (values X G) K) c
  refine AddEquiv.ofBijective desc.hom ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro v hv
    obtain ⟨K, c, rfl⟩ := Concrete.colimit_exists_rep F v
    change desc (colimit.ι F K c) = 0 at hv; rw [read] at hv
    have eqv := congrArg (fun z : supported X G => z.val) hv
    rw [readStage_val] at eqv
    have e : c = 0 := (relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ)).injective (by
      rw [map_zero]; exact Subtype.ext eqv)
    rw [e, map_zero]
  · intro v; obtain ⟨K, hK⟩ := v.property
    let z : vanishing G (TopPair.ofSubset (X := X) (K : Set X)ᶜ) :=
      ⟨v.val, funext fun x => hK x.val x.2⟩
    let c := (relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ)).symm z
    refine ⟨colimit.ι F K c, ?_⟩; change desc _ = _; rw [read]
    apply Subtype.ext; rw [readStage_val]; change ((relative G _) ((relative G _).symm z)).val = _
    rw [AddEquiv.apply_symm_apply]

lemma coordinates_ι (K : Compacts X) (a : (stages X G).obj K) :
    (coordinates X G (colimit.ι (stages X G) K a)).val =
      (relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ) a).val :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (colimit.ι_desc (values X G) K) a)

lemma stage_injective (K : Compacts X) : Function.Injective (colimit.ι (stages X G) K) := by
  intro a b h
  apply (relative G (TopPair.ofSubset (X := X) (K : Set X)ᶜ)).injective
  exact Subtype.ext ((coordinates_ι X G K a).symm.trans
    ((congrArg (fun z => (coordinates X G z).val) h).trans (coordinates_ι X G K b)))

/-- **A path-connected noncompact space has zero compactly supported zeroth cohomology.**
Let $X$ be path-connected and noncompact and let $G$ be any abelian group. Then
$H^0_c(X;G)=0$. A class has one constant value on the single path component. Outside
its compact bound there is a point where the value is zero, so the constant is zero.
No separation or local compactness hypothesis is needed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 20, p. 259. -/
theorem isZero_of_noncompact [PathConnectedSpace X] [NoncompactSpace X] :
    IsZero (colimit (stages X G)) := by
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  suffices h : Subsingleton (supported X G) from (coordinates X G).injective.subsingleton
  apply _root_.subsingleton_of_forall_eq (0 : supported X G)
  intro v; obtain ⟨K, hK⟩ := v.property
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr K.isCompact.ne_univ
  apply Subtype.ext; funext q
  exact Subsingleton.elim q (.mk x) ▸ hK x hx

end AlgebraicTopology.ComponentSupport
