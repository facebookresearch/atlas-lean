/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.GoodPair
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.HomotopyInvariance
public import MathlibExt.Topology.Category.TopPair.Excision

/-!
# The homology of a good pair is the homology of the quotient pair

For a homology theory satisfying exactness, homotopy invariance and excision, and a good
pair `(X, A)`, the quotient map `q : X → X/A` induces isomorphisms
`Hₙ(X, A) ≅ Hₙ(X/A, A/A)`. The quotient is described by any quotient map `q` whose fibres
are `A` and the singletons of points outside `A`, and `A/A` is the point `q(A)`.

## Main results

* `TopPair.ofSubsetHom`: the map of pairs `(X, A) → (Y, B)` given by a continuous map
  sending `A` into `B`.
* `TopPair.HomologyTheoryData.isIso_map_collapse_of_isGoodPair`: the isomorphism above.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Proposition 2.22,
  p. 124. Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory Limits Set Topology
open scoped unitInterval

universe w u v

namespace TopPair

/-- **The map of pairs given by a map sending one subspace into another.** For a continuous
map $f \colon X \to Y$ and subsets $A \subseteq X$, $B \subseteq Y$ with $f(A) \subseteq B$,
the map of pairs $(X, A) \to (Y, B)$ given by $f$ and its restriction $A \to B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, paragraph after Example 2.18, p. 118. -/
noncomputable def ofSubsetHom {X Y : TopCat.{w}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (h : MapsTo f A B) : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom f (TopCat.ofHom ⟨h.restrict f A B, f.hom.continuous.restrict h⟩) (by
    ext
    rfl)

end TopPair

namespace TopPair.HomologyTheoryData

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let $E$ be a homology theory with values in an abelian category, satisfying exactness and
homotopy invariance. Let $A \subseteq V$ be subsets of a space $X$ and let
$F \colon V \times [0, 1] \to V$ be continuous with $F(v, 0) = v$ and $F(v, 1) \in A$ for every
$v \in V$, and $F(a, 1) = a$ for every $a \in A$. Then for every integer $n$ the map
$E_n(X, A) \to E_n(X, V)$ induced by the identity of $X$ is an isomorphism. -/
private theorem isIso_map_retract (E : HomologyTheoryData.{w} C) [E.IsExact]
    [E.IsHomotopyInvariant] (n : ℤ) {X : TopCat.{w}} {A V : Set X} (hAV : A ⊆ V)
    (F : C(V × I, V)) (hF0 : ∀ v, F (v, 0) = v) (hF1 : ∀ v, (F (v, 1) : X) ∈ A)
    (hFA : ∀ v : V, (v : X) ∈ A → F (v, 1) = v) :
    IsIso ((E.Hₚ n).map (TopPair.ofSubsetHom (𝟙 X) (A := A) (B := V) fun _ hx => hAV hx)) := by
  let r : C(V, A) := ⟨fun v => ⟨F (v, 1), hF1 v⟩, by fun_prop⟩
  let e : ContinuousMap.HomotopyEquiv A V :=
    { toFun := ⟨inclusion hAV, continuous_inclusion hAV⟩
      invFun := r
      left_inv := by
        have hr : r.comp ⟨inclusion hAV, continuous_inclusion hAV⟩ = ContinuousMap.id A := by
          ext x
          exact congrArg (Subtype.val : V → X) (hFA (inclusion hAV x) x.2)
        rw [hr]
      right_inv := ContinuousMap.Homotopic.symm ⟨{
        toFun := fun p => F (p.2, p.1)
        continuous_toFun := F.continuous.comp continuous_swap
        map_zero_left := hF0
        map_one_left := fun _ => rfl }⟩ }
  let a := TopPair.ofSubsetHom (𝟙 X) (A := A) (B := V) fun _ hx => hAV hx
  have hsnd (i : ℤ) : IsIso ((E.H i).map (TopPair.Hom.snd a)) :=
    (E.absoluteIsoOfHomotopyEquiv (X := TopCat.of A) (Y := TopCat.of V) e i).isIso_hom
  have hfst (i : ℤ) : IsIso ((E.H i).map (TopPair.Hom.fst a)) :=
    inferInstanceAs (IsIso ((E.H i).map (𝟙 X)))
  exact IsExact.isIso_relativeMap_of_isIso_absoluteMaps E n a

/-- **The homology of a good pair is the homology of the quotient pair.** Let $E$ be a
homology theory, with values in an abelian category, satisfying exactness, homotopy
invariance and excision. Let $(X, A)$ be a good pair and let $q \colon X \to Y$ be a quotient
map with $q(x) = q(y)$ exactly when $x = y$ or both $x$ and $y$ lie in $A$, so that $Y$ is
the quotient space $X/A$ and $q(A)$ is the point $A/A$. Then for every integer $n$ the map
$q_* \colon E_n(X, A) \to E_n(Y, q(A))$ induced by $q$ as a map of pairs is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.22, p. 124, for integral singular homology.
The general form here follows by the same argument. -/
theorem isIso_map_collapse_of_isGoodPair (E : HomologyTheoryData.{w} C) [E.IsExact]
    [E.IsHomotopyInvariant] [E.IsExcisive] (n : ℤ) {X Y : TopCat.{w}} (q : X ⟶ Y)
    (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    IsIso ((E.Hₚ n).map (TopPair.ofSubsetHom q (mapsTo_image q A))) := by
  obtain ⟨_, hAc, V, hV, F, hF0, hF1, hFA⟩ := hA
  have hAV : A ⊆ V := subset_of_mem_nhdsSet hV
  have hAint : A ⊆ interior V := subset_interior_iff_mem_nhdsSet.2 hV
  have hpre : q ⁻¹' (q '' A)ᶜ = Aᶜ := by
    rw [preimage_compl, IsQuotientMap.preimage_image_eq_of_collapse hker (Or.inl subset_rfl)]
  have hqAc : q '' Aᶜ = (q '' A)ᶜ := by rw [← hpre, image_preimage_eq _ hq.surjective]
  have hqVAc : q '' (V ∩ Aᶜ) = q '' V ∩ (q '' A)ᶜ := by rw [← hpre, image_inter_preimage]
  -- The maps of pairs in the proof.
  let a : TopPair.ofSubset A ⟶ TopPair.ofSubset V :=
    TopPair.ofSubsetHom (𝟙 X) (fun x hx => hAV hx)
  let qV : TopPair.ofSubset V ⟶ TopPair.ofSubset (q '' V) :=
    TopPair.ofSubsetHom q (mapsTo_image q V)
  let qA : TopPair.ofSubset A ⟶ TopPair.ofSubset (q '' A) :=
    TopPair.ofSubsetHom q (mapsTo_image q A)
  let b : TopPair.ofSubset (q '' A) ⟶ TopPair.ofSubset (q '' V) :=
    TopPair.ofSubsetHom (𝟙 Y) (fun y hy => image_mono hAV hy)
  let eX : TopPair.excisionSource X V Aᶜ ⟶ TopPair.ofSubset V := TopPair.excisionHom X V Aᶜ
  let eY : TopPair.excisionSource Y (q '' V) (q '' A)ᶜ ⟶ TopPair.ofSubset (q '' V) :=
    TopPair.excisionHom Y (q '' V) (q '' A)ᶜ
  have hmaps₁ : MapsTo q Aᶜ (q '' A)ᶜ := hqAc ▸ mapsTo_image q Aᶜ
  have hmaps₂ : MapsTo q (V ∩ Aᶜ) (q '' V ∩ (q '' A)ᶜ) := hqVAc ▸ mapsTo_image q (V ∩ Aᶜ)
  let φ : TopPair.excisionSource X V Aᶜ ⟶ TopPair.excisionSource Y (q '' V) (q '' A)ᶜ :=
    TopPair.ofHom (TopCat.ofHom ⟨hmaps₁.restrict q _ _, q.hom.continuous.restrict hmaps₁⟩)
      (TopCat.ofHom ⟨hmaps₂.restrict q _ _, q.hom.continuous.restrict hmaps₂⟩) (by
        ext
        rfl)
  have hsq₁ : a ≫ qV = qA ≫ b := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext <;> rfl
  have hsq₂ : eX ≫ qV = φ ≫ eY := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext <;> rfl
  -- The map `(X, A) → (X, V)` induces isomorphisms.
  have hIa : IsIso ((E.Hₚ n).map a) :=
    isIso_map_retract E n hAV F hF0 hF1 fun v hv => hFA v hv 1
  -- The map `(Y, q(A)) → (Y, q(V))` induces isomorphisms.
  have hIb : IsIso ((E.Hₚ n).map b) := by
    obtain ⟨G, hG⟩ := hq.exists_homotopy_descend_of_collapse hker hAc hAV F hFA
    refine isIso_map_retract E n (image_mono hAV) G ?_ ?_ ?_
    · rintro ⟨_, v, hv, rfl⟩
      exact Subtype.ext (by rw [hG ⟨v, hv⟩, hF0])
    · rintro ⟨_, v, hv, rfl⟩
      exact ⟨_, hF1 ⟨v, hv⟩, (hG ⟨v, hv⟩ 1).symm⟩
    · rintro ⟨_, _⟩ ⟨v, hv, rfl⟩
      exact Subtype.ext (by rw [hG ⟨v, hAV hv⟩, hFA _ hv])
  -- Excision in `X` and in `Y`.
  have hIeX : IsIso ((E.Hₚ n).map eX) := by
    refine IsExcisive.isIso_map_excision_compl E n X V A ?_
    rw [hAc.closure_eq]
    exact hAint
  have hIeY : IsIso ((E.Hₚ n).map eY) := by
    refine IsExcisive.isIso_map_excision_compl E n Y (q '' V) (q '' A) ?_
    have hclosed : IsClosed (q '' A) := by
      rw [← hq.isCoinducing.isClosed_preimage,
        IsQuotientMap.preimage_image_eq_of_collapse hker (Or.inl subset_rfl)]
      exact hAc
    rw [hclosed.closure_eq]
    have hopen : IsOpen (q '' interior V) :=
      hq.isOpen_image_of_collapse hker isOpen_interior (Or.inl hAint)
    exact (image_mono hAint).trans
      (hopen.subset_interior_iff.2 (image_mono interior_subset))
  -- The restriction of `q` away from `A` is a homeomorphism of pairs.
  have hIφ : IsIso ((E.Hₚ n).map φ) := by
    have hd₁ : Disjoint (Aᶜ : Set X) A := disjoint_compl_left
    have hd₂ : Disjoint (V ∩ Aᶜ) A := hd₁.mono_left inter_subset_right
    have k₁ : IsIso (TopPair.Hom.fst φ) :=
      (TopCat.isIso_iff_isHomeomorph _).2
        (hq.isHomeomorph_restrict_of_collapse hker hAc hd₁ hqAc)
    have k₂ : IsIso (TopPair.Hom.snd φ) :=
      (TopCat.isIso_iff_isHomeomorph _).2
        (hq.isHomeomorph_restrict_of_collapse hker hAc hd₂ hqVAc)
    exact IsExact.isIso_relativeMap_of_isIso_absoluteMaps E n φ
  -- Conclude by two out of three.
  have hIqV : IsIso ((E.Hₚ n).map qV) := by
    have h : (E.Hₚ n).map eX ≫ (E.Hₚ n).map qV = (E.Hₚ n).map φ ≫ (E.Hₚ n).map eY := by
      rw [← Functor.map_comp, ← Functor.map_comp, hsq₂]
    have : (E.Hₚ n).map qV =
        inv ((E.Hₚ n).map eX) ≫ (E.Hₚ n).map φ ≫ (E.Hₚ n).map eY := by
      rw [← h, IsIso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  have h : (E.Hₚ n).map qA ≫ (E.Hₚ n).map b = (E.Hₚ n).map a ≫ (E.Hₚ n).map qV := by
    rw [← Functor.map_comp, ← Functor.map_comp, hsq₁]
  have : IsIso ((E.Hₚ n).map qA ≫ (E.Hₚ n).map b) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right ((E.Hₚ n).map qA) ((E.Hₚ n).map b)

end TopPair.HomologyTheoryData
