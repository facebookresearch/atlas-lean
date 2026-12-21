/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Algebra.Module.CharacterModule
import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Detecting integral homology by rational-circle cohomology

For the divisible group `ℚ/ℤ` the universal coefficient comparison has no extension term.
Characters with these values separate elements of an arbitrary abelian group; they need not
factor through a finite quotient. These two facts let one test an integral homology map, in
a single degree, by the contravariant map on cohomology with this single coefficient group.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  Theorem 3.2 and Corollary 3.4, pp. 195–196; relative cohomology and its functoriality,
  pp. 199–201. Ext vanishing for divisible coefficients is posed as an exercise in §3.F,
  Exercise 4, p. 320.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex Function

universe u

namespace AlgebraicTopology

/-- **Rational-circle coefficients.** The additive group $\mathbb Q/\mathbb Z$ consists of
rational numbers modulo integer translation. Characters here are homomorphisms of abstract
abelian groups into this group, with no continuity requirement.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.F, p. 320, where $\mathbb Q/\mathbb Z$ and the quotient map from $\mathbb Q$
appear in a question posed as an exercise in Exercise 5. -/
abbrev rationalCircleCoefficients : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} (AddCircle (1 : ℚ)))

private abbrev Ab := AddCommGrpCat.{u}
private abbrev D := preadditiveYoneda.obj rationalCircleCoefficients.{u}
private abbrev K := relativeSingularChainFunctor Ab.{u} singularIntegralCoefficients.{u}

/-- **Relative singular cohomology with rational-circle coefficients.** For a topological
pair $(X,A)$ and $n\ge0$, take the degree-$n$ cohomology of the cochains from relative
integral singular chains to $\mathbb Q/\mathbb Z$. A map of pairs acts by pullback.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–201, for arbitrary abelian coefficient groups. -/
abbrev relativeCharacterCohomology (n : ℕ) : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (relativeSingularChainFunctor AddCommGrpCat.{u} singularIntegralCoefficients.{u}).op ⋙
    homCochainComplexFunctor AddCommGrpCat rationalCircleCoefficients ⋙
    homologyFunctor _ (.up ℕ) n

private instance characterPreservesEpis : D.{u}.PreservesEpimorphisms :=
  (CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj _).mp
    (AddCommGrpCat.injective_of_divisible _)

private instance characterPreservesHomology : D.{u}.PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

private def compare (n : ℕ) : relativeCharacterCohomology.{u} n ≅
    (relativeSingularHomologyFunctor.{u} Ab.{u} singularIntegralCoefficients.{u} n).op ⋙ D := by
  let O := opFunctor Ab.{u} (.down ℕ)
  let a := Functor.isoWhiskerLeft (K.{u}.op ⋙ O) (D.mapHomologicalComplexHomologyIso (.up ℕ) n)
  let b := Functor.isoWhiskerLeft K.{u}.op
    (Functor.isoWhiskerRight (homologyOpNatIso Ab (.down ℕ) n) D)
  exact a ≪≫ b

private def unwrap (A : Ab.{u}) : (A ⟶ rationalCircleCoefficients) ≃+ CharacterModule A :=
  AddCommGrpCat.homAddEquiv.trans (AddEquiv.ulift.addMonoidHomCongrRight)

/-- **Rational-circle cohomology gives all characters of integral homology.** Let $(X,A)$ be
a topological pair and $n\ge0$. Its cohomology $H^n(X,A;\mathbb Q/\mathbb Z)$ is naturally
isomorphic to the group of all additive characters $H_n(X,A;\mathbb Z)\to\mathbb Q/\mathbb Z$.
No finite-generation or connectivity hypothesis is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Theorem 3.2 and its naturality, pp. 195–196, for free abelian chains.
Ext vanishing for divisible coefficients is posed as an exercise in §3.F, Exercise 4, p. 320.
The character formulation for pairs is derived here. -/
def relativeCharacterCohomologyEquiv (P : TopPair.{u}) (n : ℕ) :
    ((relativeCharacterCohomology n).obj (op P) : Type u) ≃+
      CharacterModule
        ((relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).obj P) :=
  ((compare n).app (op P)).addCommGroupIsoToAddEquiv.trans (unwrap _)

theorem relativeCharacterCohomologyEquiv_pullback {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ)
    (c : (relativeCharacterCohomology n).obj (op Q))
    (x : (relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).obj P) :
    relativeCharacterCohomologyEquiv P n ((relativeCharacterCohomology n).map f.op c) x =
      relativeCharacterCohomologyEquiv Q n c
        (((relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).map f) x) := by
  let u := ConcreteCategory.congr_hom ((compare n).hom.naturality f.op) c
  exact congrArg (fun t : _ ⟶ rationalCircleCoefficients => (t x).down) u

private theorem characterOnRepresentatives (S : ShortComplex Ab.{u})
    (φ : (S.op.map D).cycles) (z : S.cycles) :
    let e := (S.op.mapHomologyIso D) ≪≫ D.mapIso S.homologyOpIso
    (show S.homology ⟶ rationalCircleCoefficients from e.hom ((S.op.map D).homologyπ φ)).hom
      (S.homologyπ z) =
      (show S.X₂ ⟶ rationalCircleCoefficients from (S.op.map D).iCycles φ).hom (S.iCycles z) := by
  intro e
  -- Viewed in the opposite category, the quotient by boundaries represents dual cocycles.
  let L := S.rightHomologyData.op
  let B := L.map D
  let b : S.opcycles ⟶ rationalCircleCoefficients := B.cyclesIso.hom φ
  have ec : e.hom = B.homologyIso.hom ≫ D.map S.rightHomologyIso.symm.op.hom := by
    dsimp only [e, Iso.trans_hom, Functor.mapIso_hom]
    rw [L.mapHomologyIso_eq]
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, ← D.map_comp]
    congr 2
    change L.homologyIso.inv ≫ (L.homologyIso.hom ≫ _) = _
    exact L.homologyIso.inv_hom_id_assoc _
  have ec' := ConcreteCategory.congr_hom B.homologyπ_comp_homologyIso_hom φ
  have ei := ConcreteCategory.congr_hom B.cyclesIso_hom_comp_i φ
  have ev : e.hom ((S.op.map D).homologyπ φ) = S.homologyι ≫ b := by
    rw [ec]
    change _ ≫ B.homologyIso.hom ((S.op.map D).homologyπ φ) = _
    rw [show B.homologyIso.hom ((S.op.map D).homologyπ φ) = B.π b from ec']
    exact (Category.assoc ..).symm
  have ei' : S.pOpcycles ≫ b = ((S.op.map D).iCycles φ : S.X₂ ⟶ rationalCircleCoefficients) := ei
  rw [ev, ← ei']
  exact ConcreteCategory.congr_hom (congrArg (· ≫ b) S.homology_π_ι) z

/-- **The character of a relative cohomology class evaluates its cocycle on cycles.**
For a topological pair $(X,A)$, a relative integral $n$-cycle $z$, and a relative
$\mathbb Q/\mathbb Z$-valued $n$-cocycle $\phi$, the character corresponding to $[\phi]$
sends $[z]$ to $\phi(z)$, including in degree zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 191, for evaluation on representatives, and pp. 199–200 for the
relative cochain complex. -/
theorem relativeCharacterCohomologyEquiv_cycle (P : TopPair.{u}) (n : ℕ) :
    let A := (relativeSingularChainFunctor.{u} _ singularIntegralCoefficients.{u}).obj P
    let B := (homCochainComplexFunctor _ rationalCircleCoefficients).obj (op A)
    ∀ (φ : B.cycles n) (z : A.cycles n),
      relativeCharacterCohomologyEquiv P n (B.homologyπ n φ) (A.homologyπ n z) =
        ((show A.X n ⟶ rationalCircleCoefficients from B.iCycles n φ).hom
          (A.iCycles n z)).down := by
  intro A B φ z
  exact congrArg ULift.down (characterOnRepresentatives (A.sc n) φ z)

private theorem square {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    let e := fun X => (relativeCharacterCohomologyEquiv X n).toEquiv
    let h := (relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).map f
    e P ∘ ((relativeCharacterCohomology n).map f.op) =
      CharacterModule.dual h.hom.toIntLinearMap ∘ e Q := by
  intro e h
  funext c
  exact CharacterModule.ext _ (relativeCharacterCohomologyEquiv_pullback f n c)

/-- **Rational-circle pullback detects injectivity and surjectivity in integral homology.**
Let $f:(X,A)\to(Y,B)$ be a continuous map of pairs and $n\ge0$. Pullback on degree-$n$
cohomology with $\mathbb Q/\mathbb Z$ coefficients is injective exactly when $f_*$ on
integral degree-$n$ homology is surjective. It is surjective exactly when $f_*$ is injective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 195–196, for the natural universal coefficient sequence of free
abelian chain complexes. The single-coefficient tests for maps of pairs are derived here. -/
theorem relativeCharacterPullback_criteria {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    let c := (relativeCharacterCohomology n).map f.op
    let h := (relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).map f
    (Injective c ↔ Surjective h) ∧ (Surjective c ↔ Injective h) := by
  intro c h
  let e := fun X => (relativeCharacterCohomologyEquiv X n).toEquiv
  let d := CharacterModule.dual h.hom.toIntLinearMap
  have w : e P ∘ c = d ∘ e Q := square f n
  constructor
  · calc Injective c ↔ Injective (e P ∘ c) := (Equiv.comp_injective _ _).symm
         _ ↔ Injective (d ∘ e Q) := by rw [w]
         _ ↔ Injective d := Equiv.injective_comp _ _
         _ ↔ Surjective h := CharacterModule.dual_injective_iff_surjective
  · calc Surjective c ↔ Surjective (e P ∘ c) := (Equiv.comp_surjective _ _).symm
         _ ↔ Surjective (d ∘ e Q) := by rw [w]
         _ ↔ Surjective d := Equiv.surjective_comp _ _
         _ ↔ Injective h := CharacterModule.dual_surjective_iff_injective

/-- **One coefficient group detects integral homology isomorphisms degree by degree.**
For a map $f$ of topological pairs and $n\ge0$, $f^*$ on $H^n(-;\mathbb Q/\mathbb Z)$ is an
isomorphism if and only if $f_*$ on $H_n(-;\mathbb Z)$ is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Corollary 3.4, p. 196, for a homology equivalence of free abelian chain
complexes and arbitrary abelian coefficients. The degreewise equivalence for pairs with a
single detecting coefficient group is derived here. -/
theorem isIso_relativeCharacterPullback_iff {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    IsIso ((relativeCharacterCohomology n).map f.op) ↔
      IsIso ((relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective]
  obtain ⟨hi, hs⟩ := relativeCharacterPullback_criteria f n
  exact ⟨fun h => ⟨hs.mp h.2, hi.mp h.1⟩, fun h => ⟨hi.mpr h.2, hs.mpr h.1⟩⟩

private theorem valueOnCyclic {A : Type u} [AddCommGroup A] (a : A) (v : AddCircle (1 : ℚ))
    (hv : addOrderOf a • v = 0) : ∃ c : CharacterModule A, c a = v := by
  let l := LinearMap.toSpanSingleton ℤ (AddCircle (1 : ℚ)) v
  let d := Submodule.liftQSpanSingleton (addOrderOf a : ℤ) l
    (show l (addOrderOf a) = 0 by simpa [l] using hv)
  let s := CharacterModule.intSpanEquivQuotAddOrderOf a
  let χ : CharacterModule (ℤ ∙ a) := (d.comp s.toLinearMap).toAddMonoidHom
  obtain ⟨c, hc⟩ := CharacterModule.dual_surjective_of_injective _
    (Submodule.injective_subtype (ℤ ∙ a)) χ
  let g : ℤ ∙ a := ⟨a, Submodule.mem_span_singleton_self a⟩
  refine ⟨c, (congrArg (fun k : CharacterModule (ℤ ∙ a) => k g) hc).trans ?_⟩
  change d (s g) = v
  rw [show s g = Submodule.Quotient.mk 1 from
    CharacterModule.intSpanEquivQuotAddOrderOf_apply_self a]
  exact LinearMap.toSpanSingleton_apply_one ℤ _ v

/-- **The order of a homology class determines its possible rational-circle values.**
Let $x\in H_n(X,A;\mathbb Z)$ for a topological pair $(X,A)$ and $n\ge0$. If $x$ has finite
order $m$, its values under all classes in $H^n(X,A;\mathbb Q/\mathbb Z)$ are precisely the
elements of $\mathbb Q/\mathbb Z$ killed by $m$. If $x$ has infinite order, every element of
$\mathbb Q/\mathbb Z$ occurs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Theorem 3.2, p. 195, for free abelian chain complexes. Ext vanishing
for divisible coefficients is posed as an exercise in §3.F, Exercise 4, p. 320. The criterion
for the possible values on one class is derived here. -/
theorem exists_relativeCharacterCohomology_value (P : TopPair.{u}) (n : ℕ)
    (x : (relativeSingularHomologyFunctor.{u} _ singularIntegralCoefficients.{u} n).obj P)
    (v : AddCircle (1 : ℚ)) :
    (∃ c, relativeCharacterCohomologyEquiv P n c x = v) ↔ addOrderOf x • v = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    let χ := relativeCharacterCohomologyEquiv P n c
    exact (map_nsmul χ (addOrderOf x) x).symm.trans
      ((congrArg χ (addOrderOf_nsmul_eq_zero x)).trans (map_zero χ))
  · intro hv
    obtain ⟨c, hc⟩ := valueOnCyclic x v hv
    exact ⟨(relativeCharacterCohomologyEquiv P n).symm c,
      (congrArg (fun t : CharacterModule _ => t x)
        ((relativeCharacterCohomologyEquiv P n).apply_symm_apply c)).trans hc⟩

end AlgebraicTopology
