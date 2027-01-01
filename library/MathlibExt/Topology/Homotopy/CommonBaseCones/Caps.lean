/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CommonBaseCones.Collar
public import MathlibExt.Topology.Category.TopPair.CoproductColimits
public import MathlibExt.Topology.Category.TopPair.Excision

/-! # Separation of the nonreference cone caps -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopCat Topology Set Function
namespace CommonBaseCones
variable (X : TopCat.{0}) (d : ℕ)

private lemma caps_iff (p : book X d) : p ∈ caps X d ↔
    ∃ i : Fin d, p.1.1 ∈ coneUpperSet X ∧ page X d (some i) p.1.1 = p := by
  obtain ⟨j, z, rfl⟩ := page_surj X d p
  constructor
  · rintro ⟨i, h⟩; change 1 / 3 < (if j = some i then height X z else 0) at h
    split_ifs at h with e
    · subst j; exact ⟨i, h, rfl⟩
    · norm_num at h
  · rintro ⟨i, hi, he⟩; refine ⟨i, ?_⟩
    have ht := congrArg (fun p : book X d => p.1.2 i) he
    change 1 / 3 < tag d j (height X z) i
    change tag d (some i) (height X z) i = tag d j (height X z) i at ht
    change 1 / 3 < height X z at hi
    rw [← ht]; simpa [tag] using hi

private lemma separated (i j : Fin d) (z : cone X) (hz : z ∈ coneUpperSet X)
    (e : page X d (some i) z = page X d (some j) z) : i = j := by
  rcases ((page_eq_iff X d _ _ _ _).mp e).2 with h | ⟨x, hx⟩
  · exact Option.some.inj h
  · change 1 / 3 < height X z at hz; rw [← hx, height_base] at hz; norm_num at hz

private def sheets (S : Set (cone X)) (Y : Set (book X d))
    (hs : S ⊆ coneUpperSet X) (hY : ∀ p, p ∈ Y ↔
      ∃ i : Fin d, p.1.1 ∈ S ∧ page X d (some i) p.1.1 = p) :
    (Σ _ : Fin d, S) ≃ₜ Y := by
  let j (p : Y) := ((hY _).mp p.property).choose
  have fact (p : Y) : p.val.1.1 ∈ S ∧ page X d (some (j p)) p.val.1.1 = p.val :=
    ((hY _).mp p.property).choose_spec
  let read (p : Y) : S := ⟨p.val.1.1, (fact p).1⟩
  have hc : Continuous read :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let mk (i : Fin d) (z : S) : Y := ⟨page X d (some i) z.val, (hY _).mpr ⟨i, z.property, rfl⟩⟩
  have idx {p : Y} {i : Fin d} (e : page X d (some i) p.val.1.1 = p.val) : j p = i :=
    separated X d _ _ _ (hs (fact p).1) ((fact p).2.trans e.symm)
  refine { toFun := fun a => mk a.1 a.2
           invFun := fun p => ⟨j p, read p⟩
           left_inv := ?_
           right_inv := fun p => Subtype.ext (fact p).2
           continuous_toFun := continuous_sigma_iff.mpr (fun i =>
             ((page X d (some i)).continuous.comp continuous_subtype_val).subtype_mk _)
           continuous_invFun := ?_ }
  · rintro ⟨i, z⟩; change (⟨j (mk i z), z⟩ : Σ _ : Fin d, S) = _
    rw [idx (p := mk i z) (i := i) rfl]
  · let V (i : Fin d) : Set Y := Subtype.val ⁻¹' range (page X d (some i))
    apply (locallyFinite_of_finite V).continuous
    · exact eq_univ_of_forall fun p => mem_iUnion.mpr ⟨j p, p.val.1.1, (fact p).2⟩
    · exact fun i => (closed_page X d (some i)).preimage continuous_subtype_val
    · intro i; apply (show Continuous (fun p : Y => (⟨i, read p⟩ : Σ _ : Fin d, S)) from
        continuous_sigmaMk.comp hc).continuousOn.congr
      intro p hp; obtain ⟨z, hz⟩ := hp; change page X d (some i) z = p.val at hz
      have e : z = p.val.1.1 := congrArg (fun w : book X d => w.1.1) hz
      exact congrArg (fun l => (⟨l, read p⟩ : Σ _ : Fin d, S)) (idx (e ▸ hz))

private def capHomeo := sheets X d (coneUpperSet X) (caps X d) Subset.rfl (caps_iff X d)
private def bandHomeo := sheets X d (coneLowerSet X ∩ coneUpperSet X) (core X d ∩ caps X d)
  inter_subset_right (by
    intro p; constructor
    · rintro ⟨hc, hu⟩; obtain ⟨i, hi, e⟩ := (caps_iff X d p).mp hu
      exact ⟨i, ⟨(some_core_iff X d i _).mp (e.symm ▸ hc), hi⟩, e⟩
    · rintro ⟨i, ⟨hl, hu⟩, e⟩; exact ⟨e ▸ (some_core_iff X d i _).mpr hl,
        (caps_iff X d p).mpr ⟨i, hu, e⟩⟩)

/-- **The excised cap pair separates by nonreference cone.**
Glue $d+1$ cones on $X$ along their common bases. In every nonreference cone keep the upper
cap of height greater than $1/3$, and inside it the band of heights between $1/3$ and $2/3$.
The pair formed by the union of caps and the union of bands is the topological disjoint union
of $d$ copies of the single cap-and-band pair. Both parts separate with the same page label.

Source: Derived here for the finite-cone problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 20, p. 132. -/
def capPairIso :
    TopPair.sigma (fun _ : Fin d => TopPair.excisionSource (cone X) (coneLowerSet X)
      (coneUpperSet X)) ≅ TopPair.excisionSource (TopCat.of (book X d)) (core X d) (caps X d) := by
  let P := TopPair.excisionSource (cone X) (coneLowerSet X) (coneUpperSet X)
  let A := fun _ : Fin d => P.snd
  let B := fun _ : Fin d => P.fst
  let a : (∐ A) ≅ TopCat.of ↥(core X d ∩ caps X d) := TopCat.sigmaIsoSigma A ≪≫
    isoOfHomeo (X := TopCat.of (Σ i, A i)) (Y := TopCat.of ↥(core X d ∩ caps X d)) (bandHomeo X d)
  let b : (∐ B) ≅ TopCat.of ↥(caps X d) := TopCat.sigmaIsoSigma B ≪≫
    isoOfHomeo (X := TopCat.of (Σ i, B i)) (Y := TopCat.of ↥(caps X d)) (capHomeo X d)
  refine MorphismProperty.Arrow.isoMk a b ?_
  apply Sigma.hom_ext; intro i
  change Sigma.ι A i ≫ (a.hom ≫ _) =
    Sigma.ι A i ≫ (Limits.Sigma.map (fun _ : Fin d => P.map) ≫ b.hom)
  rw [Limits.Sigma.ι_map_assoc]; simp only [a, b, Iso.trans_hom, Category.assoc,
    TopCat.sigmaIsoSigma_hom_ι_assoc]
  rw [TopCat.sigmaIsoSigma_hom_ι_assoc B i]; rfl

/- Inclusion of the upper cap and its band of intermediate heights on one labelled page. -/
def capLeg (i : Fin d) :
    TopPair.excisionSource (cone X) (coneLowerSet X) (coneUpperSet X) ⟶
      TopPair.excisionSource (TopCat.of (book X d)) (core X d) (caps X d) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun z => ⟨page X d (some i) z.val,
    (caps_iff X d _).mpr ⟨i, z.property, rfl⟩⟩,
    ((page X d (some i)).continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun z => ⟨page X d (some i) z.val,
      (some_core_iff X d i z.val).mpr z.property.1,
      (caps_iff X d _).mpr ⟨i, z.property.2, rfl⟩⟩,
      ((page X d (some i)).continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

lemma capPairIso_ι (i : Fin d) : TopPair.sigmaι _ i ≫ (capPairIso X d).hom = capLeg X d i := by
  let P := TopPair.excisionSource (cone X) (coneLowerSet X) (coneUpperSet X)
  apply MorphismProperty.Arrow.Hom.ext
  · change Sigma.ι (fun _ : Fin d => P.snd) i ≫ (TopCat.sigmaIsoSigma _).hom ≫ _ = _
    rw [TopCat.sigmaIsoSigma_hom_ι_assoc]; rfl
  · change Sigma.ι (fun _ : Fin d => P.fst) i ≫ (TopCat.sigmaIsoSigma _).hom ≫ _ = _
    rw [TopCat.sigmaIsoSigma_hom_ι_assoc]; rfl

end CommonBaseCones
