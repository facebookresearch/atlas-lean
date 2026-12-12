/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactOpenDescent
public import Mathlib.Topology.Compactness.LocallyFinite

/-!
# Gluing compact-open mapping spaces over closed covers

## References

* O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
  §25x, problems 25.Qx–25.Rx, p. 137.
-/

public noncomputable section

open Set Topology TopologicalSpace

namespace ContinuousMap.CompactOpenDescent

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- The compact-open refinement of the library's set-level coproduct equivalence.
private def sigmaHomeo (D : ι → Type*) [∀ i, TopologicalSpace (D i)] (Y : Type*)
    [TopologicalSpace Y] : (∀ i, C(D i, Y)) ≃ₜ C((Σ i, D i), Y) where
  toEquiv := sigmaEquiv Y D
  continuous_invFun := continuous_pi fun i => continuous_precomp (sigmaMk i)
  continuous_toFun := by
    apply continuous_compactOpen.mpr; intro K hK U hU
    obtain ⟨s, t, fin, ht, rfl⟩ := hK.sigma_exists_finite_sigma_eq K
    have eq : {g : ∀ i, C(D i, Y) | MapsTo (sigma g) (s.sigma t) U} =
        ⋂ i ∈ s, {g | MapsTo (g i) (t i) U} := by
      ext g; simp only [mem_ofPred_eq, mem_iInter]; constructor
      · intro h i hi z hz; exact h (x := ⟨i, z⟩) ⟨hi, hz⟩
      · rintro h ⟨i, z⟩ hz; exact h i hz.1 hz.2
    change IsOpen {g : ∀ i, C(D i, Y) | MapsTo (sigma g) (s.sigma t) U}; rw [eq]
    apply fin.isOpen_biInter; intro i _
    exact (isOpen_setOfPred_mapsTo (ht i) hU).preimage
      (continuous_apply (A := fun i => C(D i, Y)) i)

variable (S : ι → Set X)

private def project : C((Σ i, S i), X) := sigma fun _ => ⟨Subtype.val, continuous_subtype_val⟩

private lemma project_sigma (J : Set ι) (k : ∀ i, Set (S i)) :
    project S '' J.sigma k = ⋃ i ∈ J, Subtype.val '' k i := by
  ext x; constructor
  · rintro ⟨⟨i, z⟩, hz, rfl⟩; exact mem_biUnion hz.1 ⟨z, hz.2, rfl⟩
  · intro hx; obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨i, z⟩, ⟨hi, hz⟩, rfl⟩

/-- **Finite compact decompositions characterize the compact-open restriction topology.**
For subsets of a Hausdorff space, restriction induces the compact-open topology for
Sierpiński-valued functions exactly when every compact set is a finite union of compact
subsets taken from the pieces. Closedness and local finiteness of the pieces need not
be assumed for this characterization.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Qx–25.Rx, p. 137, for the finite closed cover and generalization problems. The exact
Sierpiński-valued criterion is derived here. -/
theorem compact_decompositions_iff [T2Space X] :
    (∀ K : Set X, IsCompact K → ∃ (J : Set ι) (k : ∀ i, Set (S i)), J.Finite ∧
      (∀ i ∈ J, IsCompact (k i)) ∧ (⋃ i ∈ J, Subtype.val '' k i) = K) ↔
      IsInducing (fun (f : C(X, Prop)) i => f.restrict (S i)) := by
  let e := (sigmaHomeo (fun i => S i) Prop).symm
  change _ ↔ IsInducing (e ∘ (fun f : C(X, Prop) => f.comp (project S)))
  rw [e.isInducing.of_comp_iff, ← compact_lifts_iff_sierpinski]
  constructor
  · intro h K hK; obtain ⟨J, k, fin, hk, eq⟩ := h K hK
    exact ⟨J.sigma k, Set.isCompact_sigma fin hk, (project_sigma S J k).trans eq⟩
  · intro h K hK; obtain ⟨L, hL, rfl⟩ := h K hK
    obtain ⟨J, k, fin, hk, rfl⟩ := hL.sigma_exists_finite_sigma_eq L
    exact ⟨J, k, fin, fun i _ => hk i, (project_sigma S J k).symm⟩

private lemma compact_lift_cover (hc : ∀ i, IsClosed (S i)) (hf : LocallyFinite S)
    (cov : ⋃ i, S i = univ) (K : Set X) (hK : IsCompact K) :
    ∃ L : Set (Σ i, S i), IsCompact L ∧ project S '' L = K := by
  let J := {i | (S i ∩ K).Nonempty}
  let k (i) : Set (S i) := Subtype.val ⁻¹' K
  refine ⟨J.sigma k, Set.isCompact_sigma (hf.finite_nonempty_inter_compact hK) fun i _ =>
    (hc i).isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
  ext x; constructor
  · rintro ⟨⟨i, z⟩, hz, rfl⟩; exact hz.2
  · intro hx; obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp cov x
    exact ⟨⟨i, x, hi⟩, ⟨⟨x, hi, hx⟩, hx⟩, rfl⟩

/-- **Joint restriction to a locally finite closed cover is a compact-open embedding.**
Restricting a continuous map to each member of a locally finite closed cover gives an
embedding into the product of the pieces' ordinary compact-open mapping spaces. Neither
the source nor the target needs a separation axiom.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Qx, p. 137, for finite closed covers; 25.Rx asks about generalizations.
The locally finite version is derived here. -/
theorem isEmbedding_restrictions (hc : ∀ i, IsClosed (S i)) (hf : LocallyFinite S)
    (cov : ⋃ i, S i = univ) : IsEmbedding (fun (f : C(X, Y)) i => f.restrict (S i)) :=
  (sigmaHomeo (fun i => S i) Y).symm.isEmbedding.comp
    (isEmbedding_precomp (project S) (compact_lift_cover S hc hf cov))

/-- **A finite closed cover embeds the space of maps by restriction.**
The compact-open topology on maps from the whole source is the topology induced by
restriction to a finite closed cover, and the restrictions determine the original map.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Qx, p. 137. -/
theorem isEmbedding_restrictions_finite [Finite ι] (hc : ∀ i, IsClosed (S i))
    (cov : ⋃ i, S i = univ) : IsEmbedding (fun (f : C(X, Y)) i => f.restrict (S i)) :=
  isEmbedding_restrictions S hc (locallyFinite_of_finite _) cov

/-- **Matching equations for maps on overlapping pieces.**
A family of continuous maps is matching if two pieces containing the same point assign
it the same value. Empty pieces, repeated pieces and infinite families are allowed.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Qx, p. 137, for the finite-cover embedding. These equations describe the families
needed for the image calculation here. -/
@[expose] def Matching (g : ∀ i, C(S i, Y)) : Prop :=
  ∀ i j x (a : x ∈ S i) (b : x ∈ S j), g i ⟨x, a⟩ = g j ⟨x, b⟩

/-- **Matching families on a locally finite closed cover form the space of global maps.**
A continuous map corresponds homeomorphically to its family of restrictions with equal
values on overlaps. The matching families have the subspace topology from the product
of compact-open spaces. The inverse pastes the family to a continuous map.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Qx–25.Rx, p. 137, for the finite-cover embedding problem and generalization question.
The description of the image and inverse for locally finite closed covers is derived here. -/
def matchingHomeomorph (hc : ∀ i, IsClosed (S i)) (hf : LocallyFinite S)
    (cov : ⋃ i, S i = univ) : C(X, Y) ≃ₜ {g : ∀ i, C(S i, Y) // Matching S g} := by
  let e := (isEmbedding_restrictions (Y := Y) S hc hf cov).toHomeomorph
  refine e.trans (Homeomorph.setCongr (t := {g | Matching S g}) (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨f, rfl⟩; exact fun _ _ _ _ _ => rfl
  · intro h
    let f := Set.liftCover S (fun i => (g i : S i → Y)) h cov
    have val (i) (z : S i) : f z = g i z :=
      Set.liftCover_coe (f := fun i => (g i : S i → Y)) (hf := h) (hS := cov) z
    have cont : Continuous f := hf.continuous cov hc fun i => by
      apply continuousOn_iff_continuous_domRestrict.mpr
      rw [show (S i).domRestrict f = g i from funext (val i)]
      exact (g i).continuous
    exact ⟨⟨f, cont⟩, funext fun i => ContinuousMap.ext (val i)⟩

@[simp] theorem matchingHomeomorph_apply (hc hf cov) (f : C(X, Y)) (i) (x : S i) :
    (matchingHomeomorph S hc hf cov f).val i x = f x := by rfl

@[simp] theorem matchingHomeomorph_symm_apply (hc hf cov)
    (g : {g : ∀ i, C(S i, Y) // Matching S g}) (i) (x : S i) :
    (matchingHomeomorph S hc hf cov).symm g x = g.val i x := by
  let e := matchingHomeomorph S hc hf cov (Y := Y)
  exact (matchingHomeomorph_apply S hc hf cov (e.symm g) i x).symm.trans
    (congrArg (fun v : {g : ∀ i, C(S i, Y) // Matching S g} => v.val i x) (e.apply_symm_apply g))

/-- **Matching families of maps into a Hausdorff space form a closed subspace.**
For any collection of subsets and a Hausdorff target, equality of values on every
overlap cuts out a closed subset of the product of compact-open mapping spaces.
The family need not cover the source or be locally finite for this closedness assertion.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Qx, p. 137, for the finite-cover embedding problem. Closedness of the matching locus
for Hausdorff targets is derived here. -/
theorem isClosed_matching [T2Space Y] : IsClosed {g : ∀ i, C(S i, Y) | Matching S g} := by
  simp only [Matching, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
      ((continuous_eval_const (⟨x, a⟩ : S i)).comp (continuous_apply i))
      ((continuous_eval_const (⟨x, b⟩ : S j)).comp (continuous_apply j))

end ContinuousMap.CompactOpenDescent
