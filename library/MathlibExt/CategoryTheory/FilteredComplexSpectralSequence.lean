/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FilteredComplexSpectralSequence.Pages

/-!
# The spectral sequence of a filtered chain complex

An increasing integer-indexed filtration by subcomplexes of an integer-indexed chain complex of
modules over an arbitrary ring gives a homological spectral sequence. Page zero consists of the
associated graded complexes. On positive pages the differential takes a representative to its
boundary. Each successor page is identified with the homology of the preceding page, without any
boundedness or convergence hypothesis.

## References

* [C. A. Weibel, *An Introduction to Homological Algebra* (§5.4)][weibel1994homological]
  (not read; unverified).
* [The Stacks Project Authors, *The Stacks Project* (Tag 012K, Definition 12.24.1 and
  Lemma 12.24.2)][stacks-project] (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

open Construction

/-- The homological spectral sequence of an increasing filtration of an integer-indexed
chain complex of modules over an arbitrary ring. A `Filtration C ℤ` consists of nested
subcomplexes, so the differential preserves each level. The consecutive quotient complexes
are the associated graded, and `E⁰_{p,q}` is their degree-`p + q` object, with its induced
differential; `E¹_{p,q}` is their degree-`p + q` homology.

For every `r ≥ 1`, the surjective representative map has kernel `pageRelations`, giving
`Eʳ_{p,q} = Zʳ_{p,p+q} / (Zʳ⁻¹_{p-1,p+q} + Bʳ⁻¹_{p,p+q})`. Its differential, of bidegree
`(-r, r - 1)`, sends a representative to its boundary. The page-one identification and
successor-page homology isomorphisms agree with these representative maps. Vanishing of
the differential is equivalent to adjusting the representative, without changing its page
class, so its boundary lies one level lower. No boundedness or convergence is assumed.

Sources: Weibel, *An Introduction to Homological Algebra*, Chapter 5,
https://doi.org/10.1017/CBO9781139644136.006; Stacks Project, Section 12.24,
Definition 12.24.1 and Lemma 12.24.2, https://stacks.math.columbia.edu/tag/012K,
revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, with cochain indexing reversed.
-/
@[nolint defsWithUnderscore]
public def filtered_complex_spectral_sequence
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : Filtration C ℤ) :
    { E : SpectralSequence (ModuleCat.{v} R)
        (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 0 //
      ∃ e₀ : ∀ p q : ℤ, (E.page 0).X (p, q) ≅ (gradedComplex F p).X (p + q),
      ∃ e₁ : ∀ p q : ℤ, (E.page 1).X (p, q) ≅ (gradedComplex F p).homology (p + q),
      ∃ π : ∀ (r p q : ℤ) (hr : 1 ≤ r),
          ModuleCat.of R (pageCycles F r p (p + q)) ⟶
            (E.page r (by omega)).X (p, q),
        (∀ p q : ℤ,
          (E.page 0).d (p, q) (p, q - 1) ≫ (e₀ p (q - 1)).hom =
            (e₀ p q).hom ≫ (gradedComplex F p).d (p + q) (p + (q - 1))) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r),
          Function.Surjective (π r p q hr) ∧
            LinearMap.ker (π r p q hr).hom = pageRelations F r p (p + q)) ∧
        (∀ (p q : ℤ) (x : pageCycles F 1 p (p + q)),
          ∃ (a : (F.obj p).X (p + q))
            (z : (gradedComplex F p).cycles (p + q))
            (w : (E.page 0).cycles (p, q)),
            (F.ι.app p).f (p + q) a = x.val ∧
            (gradedProjection F p).f (p + q) a =
              (gradedComplex F p).iCycles (p + q) z ∧
            (e₀ p q).hom ((E.page 0).iCycles (p, q) w) =
              (gradedProjection F p).f (p + q) a ∧
            (e₁ p q).hom (π 1 p q (by omega) x) =
              (gradedComplex F p).homologyπ (p + q) z ∧
            (E.iso 0 1 (p, q)).hom ((E.page 0).homologyπ (p, q) w) =
              π 1 p q (by omega) x) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r) (x : pageCycles F r p (p + q)),
          ∃ y : pageCycles F r (p - r) ((p - r) + (q + r - 1)),
            y.val = C.d (p + q) ((p - r) + (q + r - 1)) x.val ∧
            (E.page r (by omega)).d (p, q) (p - r, q + r - 1) (π r p q hr x) =
              π r (p - r) (q + r - 1) hr y) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r) (x : pageCycles F (r + 1) p (p + q)),
          ∃ (y : pageCycles F r p (p + q))
            (z : (E.page r (by omega)).cycles (p, q)),
            x.val = y.val ∧
            (E.page r (by omega)).iCycles (p, q) z = π r p q hr y ∧
            (E.iso r (r + 1) (p, q) rfl (by omega)).hom
                ((E.page r (by omega)).homologyπ (p, q) z) =
              π (r + 1) p q (by omega) x) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r) (x : pageCycles F r p (p + q)),
          (E.page r (by omega)).d (p, q) (p - r, q + r - 1) (π r p q hr x) = 0 ↔
            ∃ x' : pageCycles F r p (p + q),
              π r p q hr x' = π r p q hr x ∧
              C.d (p + q) (p + q - 1) x'.val ∈
                filtrationPiece F (p - r - 1) (p + q - 1)) } := by
  let π (r p q : ℤ) := ModuleCat.ofHom ((pageEquiv F r (p, q)).toLinearMap ∘ₗ cl F r p (p + q))
  refine ⟨sequence F, fun _ _ => Iso.refl _, fun p q => ((gradedCoordinates F p).successor
    (p + q)).symm, fun r p q _ => π r p q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    exact (Category.comp_id _).trans ((zeroPage_d F p q (q - 1)).trans
      (Category.id_comp ((gradedComplex F p).d (p + q) (p + (q - 1)))).symm)
  · intro r p q _
    refine ⟨(pageEquiv F r (p, q)).surjective.comp (pageRelations F r p (p + q)).mkQ_surjective,
      ?_⟩
    change LinearMap.ker ((pageEquiv F r (p, q)).toLinearMap ∘ₗ cl F r p (p + q)) = _
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  · intro p q x
    let P := pageCoordinates F 0
    let G := gradedCoordinates F p
    let y := weaken F 0 p (p + q) x
    refine ⟨preimage F 0 p _ y, G.lift _ x, P.lift (p, q) x, preimage_val F y,
      (G.lift_val _ x).symm, P.lift_val (p, q) x, ?_, P.successor_class (p, q) x⟩
    exact (G.classMap (p + q)).quotKerEquivOfSurjective_apply_mk (G.classMap_surjective _) x
  · intro r p q _ x
    let h := step_rel r p q
    exact ⟨boundary F r _ _ _ _ (step_p h) (step_n h) x, rfl,
      pageEquiv_comm F h (cl F r _ _ x)⟩
  · intro r p q _ x
    let P := pageCoordinates F r
    exact ⟨weaken F r _ _ x, P.lift (p, q) x, rfl, P.lift_val (p, q) x,
      congrArg (pageEquiv F (r + 1) (p, q)) (P.successor_class (p, q) x)⟩
  · intro r p q _ x
    let h := step_rel r p q
    change (page F r).d _ _ (pageEquiv F r (p, q) (cl F r _ _ x)) = 0 ↔ _
    rw [pageEquiv_comm F h, map_eq_zero_iff _ (pageEquiv F r _).injective]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := adjust F _ _ x hx
      refine ⟨weaken F r _ _ y, congrArg (pageEquiv F r (p, q)) hy, ?_⟩
      rw [show p - r - 1 = p - (r + 1) by omega]
      exact y.property.2
    · rintro ⟨x', he, hx'⟩
      have heq := (pageEquiv F r (p, q)).injective he
      rw [← heq]
      rw [show p - r - 1 = p - (r + 1) by omega] at hx'
      let y : pageCycles F (r + 1) p (p + q) := ⟨x'.val, x'.property.1, hx'⟩
      exact quotientD_weaken F _ _ y

end MathlibExt.CategoryTheory.FilteredComplexesWanted
