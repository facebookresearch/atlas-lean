/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.Topology.Category.TopCat.MappingCone

/-!
# A section of the relative boundary with reduced target from an ambient nullhomotopy

The inclusion need only contract in the ambient space. Its given homotopy gives a map
of pairs from the cone and its base; the cone-pair boundary isomorphism then supplies
a section after corestricting to reduced homology, rather than just showing that the
long exact sequence is short exact.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.2, Exercise 26(b), printed p. 157.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace AlgebraicTopology.NullInclusion

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
variable (R : C) (P : TopPair.{w})

private abbrev conePair (A : TopCat.{w}) := TopPair.of (TopCat.coneBase A)
  (TopCat.coneBase_isEmbedding A)

private instance cone_contractible (A : TopCat.{w}) : ContractibleSpace (TopCat.cone A) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨TopCat.conePoint A PUnit.unit, ?_⟩
  cases isEmpty_or_nonempty A with
  | inl h =>
    have eq : ContinuousMap.id (TopCat.cone A) =
        ContinuousMap.const _ (TopCat.conePoint A PUnit.unit) :=
      ContinuousMap.ext (TopCat.cone_eq_conePoint_of_isEmpty A)
    rw [eq]
  | inr h => exact ⟨TopCat.coneContractingHomotopy A⟩

private instance conePair_contractible (A : TopCat.{w}) : ContractibleSpace (conePair A).fst :=
  cone_contractible A

private def filling {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) :
    conePair P.snd ⟶ P := by
  let f : TopCat.cone P.snd ⟶ P.fst := pushout.desc h.h (TopCat.const x)
    (by rw [TopCat.Homotopy.ι₁_h]; rfl)
  refine TopPair.ofHom f (𝟙 _) ?_
  change 𝟙 _ ≫ P.map = TopCat.coneBase P.snd ≫ f
  rw [Category.id_comp, ← TopCat.ι₀_coneCylinder, Category.assoc]
  change _ = TopCat.ι₀ ≫ pushout.inl _ _ ≫ pushout.desc _ _ _
  rw [pushout.inl_desc, TopCat.Homotopy.ι₀_h]

private abbrev inc (X : TopCat.{w}) (n : ℕ) := (reducedSingularHomologyι C R n).app X
private lemma mono_inc (X : TopCat.{w}) (n : ℕ) : Mono (inc R X n) := by
  rw [inc, ← reducedSingularHomologyObjIso_hom_ι]; infer_instance

private lemma boundary_aug (n : ℕ) : (relativeSingularBoundary C R n).app P ≫
    (singularHomologyAugmentation C R n).app P.snd = 0 := by
  let F := (singularHomologyFunctor C n).obj R
  have he : F.map P.map ≫ F.map (TopCat.isTerminalPUnit.from P.fst) =
      F.map (TopCat.isTerminalPUnit.from P.snd) := by
    rw [← F.map_comp,
      TopCat.isTerminalPUnit.hom_ext (P.map ≫ _) (TopCat.isTerminalPUnit.from P.snd)]
  change _ ≫ F.map (TopCat.isTerminalPUnit.from P.snd) = 0
  erw [← he, ← Category.assoc]
  have hz : (relativeSingularBoundary C R n).app P ≫ F.map P.map = 0 :=
    (singularPairShortComplex_shortExact C R P).δ_comp (n + 1) n rfl
  erw [hz, zero_comp]

private def redBoundary (n : ℕ) : (relativeSingularHomologyFunctor C R (n + 1)).obj P ⟶
    reducedSingularHomology C R n P.snd :=
  kernel.lift _ ((relativeSingularBoundary C R n).app P) (boundary_aug R P n) ≫
    (reducedSingularHomologyObjIso C R n P.snd).inv

private lemma boundary_inc (n : ℕ) : redBoundary R P n ≫ inc R P.snd n =
    (relativeSingularBoundary C R n).app P := by
  erw [inc, ← reducedSingularHomologyObjIso_hom_ι, redBoundary, Category.assoc,
    Iso.inv_hom_id_assoc, kernel.lift_ι]

/-- **An ambient contraction of the subspace supplies a lift of its reduced homology classes.**
For a topological pair $(X,A)$, fix a homotopy in $X$ from the inclusion of $A$ to a
constant. In each degree $n\ge0$, send reduced $n$-dimensional classes of $A$ to relative
$(n+1)$-dimensional classes of $(X,A)$ by inverse cone-pair boundary and the map of pairs
induced by the homotopy. The coefficients may be any object of an abelian category with
coproducts indexed by the singular simplices.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 26(b), p. 157, for the integral splitting. This section for a chosen
contraction with general coefficients is derived here. -/
def coneSection {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    reducedSingularHomology C R n P.snd ⟶ (relativeSingularHomologyFunctor C R (n + 1)).obj P :=
  (relativeSingularHomologyReducedIsoOfContractibleAmbient C R (conePair P.snd) n).inv ≫
    (relativeSingularHomologyFunctor C R (n + 1)).map (filling P h)

/-- **The boundary of a cone-filled relative class recovers the given reduced class.**
Fix a nullhomotopy in the ambient space of a subspace inclusion. Lifting a reduced
homology class of the subspace through the cone of this nullhomotopy and then taking
the relative boundary gives the original class included in ordinary subspace homology.
This holds in every nonnegative degree with coefficients in an abelian category with
coproducts indexed by the singular simplices.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 26(b), p. 157, for the integral splitting. The boundary formula is derived here. -/
theorem section_boundary {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    coneSection R P h n ≫ (relativeSingularBoundary C R n).app P =
      (reducedSingularHomologyι C R n).app P.snd := by
  let Q := conePair P.snd
  let : ContractibleSpace Q.fst := conePair_contractible P.snd
  let e := relativeSingularHomologyReducedIsoOfContractibleAmbient C R Q n
  let f := filling P h
  have hn := (relativeSingularBoundary C R n).naturality f
  have hi : (TopPair.proj₂ ⋙ (singularHomologyFunctor C n).obj R).map f = 𝟙 _ :=
    ((singularHomologyFunctor C n).obj R).map_id _
  change (e.inv ≫ (relativeSingularHomologyFunctor C R (n + 1)).map f) ≫ _ = _
  erw [Category.assoc, hn, hi, Category.comp_id]
  rw [← relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_ι C R Q n]
  exact e.inv_hom_id_assoc _

private abbrev quotient (n : ℕ) := singularHomologyPairQuotientMap C R P n
private abbrev seq (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (quotient R P (n + 1)) (redBoundary R P n) (by
    let _ := mono_inc R P.snd n
    apply (cancel_mono (inc R P.snd n)).mp
    erw [Category.assoc, boundary_inc, zero_comp]
    exact (singularPairShortComplex_shortExact C R P).comp_δ (n + 1) n rfl)

private lemma exact_seq (n : ℕ) : (seq R P n).Exact := by
  let hs := singularPairShortComplex_shortExact C R P
  let T := ShortComplex.mk _ _ (hs.comp_δ (n + 1) n rfl)
  let f : seq R P n ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (inc R P.snd n)
    (Category.id_comp _ |>.trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (boundary_inc R P n).symm)
  have : Epi f.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono f.τ₃ := mono_inc R P.snd n
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr (hs.homology_exact₃ ..)

private lemma factor {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (k : ℕ) :
    let F := (singularHomologyFunctor C k).obj R
    F.map P.map = F.map (TopCat.isTerminalPUnit.from P.snd) ≫
      F.map (TopCat.const (X := TopCat.of PUnit.{w+1}) x) := by
  intro F
  exact (h.congr_homologyMap_singularChainComplexFunctor R k).trans
    (F.map_comp (TopCat.isTerminalPUnit.from P.snd) (TopCat.const x))

private def split {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    (seq R P n).Splitting := by
  have hz := isZero_singularHomology_punit C R (n + 1) (Nat.succ_ne_zero _)
  have hi := factor R P h (n + 1)
  let F := (singularHomologyFunctor C (n + 1)).obj R
  have hx : F.map (TopCat.const (X := TopCat.of PUnit.{w+1}) x) = 0 := hz.eq_of_src _ _
  have hi0 : F.map P.map = 0 := hi.trans ((congrArg (_ ≫ ·) hx).trans (comp_zero ..))
  apply ShortComplex.Splitting.ofExactOfSection _ (exact_seq R P n) (coneSection R P h n)
  · have := mono_inc R P.snd n
    apply (cancel_mono (inc R P.snd n)).mp
    change (coneSection R P h n ≫ redBoundary R P n) ≫ _ = _
    erw [Category.assoc, boundary_inc, section_boundary, Category.id_comp]
  · exact ((singularPairShortComplex_shortExact C R P).homology_exact₂ (n + 1)).mono_g_iff.mpr hi0

/-- **A nullhomotopy of the subspace inclusion splits relative singular homology.**
For a topological pair $(X,A)$ with a chosen homotopy of the inclusion to a constant in $X$,
relative homology in degree $n+1$ is the direct sum of reduced ambient homology in degree
$n+1$ and reduced subspace homology in degree $n$, for every $n\ge0$. Coefficients may be
any object of an abelian category admitting coproducts indexed by the singular simplices.
No deformation retraction or cofibration hypothesis is needed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 26(b), p. 157, for integral homology. The coefficient generality and
specified splitting for a chosen homotopy are derived here. -/
def relativeIso {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    (relativeSingularHomologyFunctor C R (n + 1)).obj P ≅
      reducedSingularHomology C R (n + 1) P.fst ⊞ reducedSingularHomology C R n P.snd :=
  (split R P h n).isoBinaryBiproduct ≪≫ biprod.mapIso
    (((reducedSingularHomologyFunctorIso C R (n + 1) (Nat.succ_ne_zero _)).app P.fst).symm)
    (Iso.refl _)

/-- **The subspace coordinate of the relative splitting is the connecting homomorphism.**
For a chosen ambient nullhomotopy of a subspace inclusion, the second coordinate in the
splitting of relative homology in degree $n+1$, followed by inclusion of reduced in
ordinary subspace homology in degree $n$, is the relative boundary, including at $n=0$.
Coefficients may be any object of an abelian category with coproducts indexed by the
singular simplices.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 26(b), p. 157, for the integral splitting; the coordinate formula is derived here. -/
theorem snd_boundary {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    (relativeIso R P h n).hom ≫ biprod.snd ≫ (reducedSingularHomologyι C R n).app P.snd =
      (relativeSingularBoundary C R n).app P := by
  simp only [relativeIso, Iso.trans_hom, Category.assoc, biprod.mapIso_hom,
    biprod.map_snd_assoc, Iso.refl_hom, Category.id_comp,
    ShortComplex.Splitting.isoBinaryBiproduct_hom, biprod.lift_snd_assoc]
  exact boundary_inc R P n

theorem inl_inv {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    biprod.inl ≫ (relativeIso R P h n).inv = (reducedSingularHomologyι C R (n + 1)).app P.fst ≫
      singularHomologyPairQuotientMap C R P (n + 1) := by
  simp only [relativeIso, Iso.trans_inv, biprod.mapIso_inv, biprod.inl_map_assoc,
    Iso.symm_inv, ShortComplex.Splitting.isoBinaryBiproduct_inv, biprod.inl_desc]
  rw [← NatTrans.congr_app (reducedSingularHomologyFunctorIso_hom C R (n + 1) (Nat.succ_ne_zero _))]
  rfl

theorem inr_inv {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) (n : ℕ) :
    biprod.inr ≫ (relativeIso R P h n).inv = coneSection R P h n := by
  simp only [relativeIso, Iso.trans_inv, biprod.mapIso_inv, biprod.inr_map_assoc, Iso.refl_inv,
    Category.id_comp, ShortComplex.Splitting.isoBinaryBiproduct_inv, biprod.inr_desc]
  rfl

/-- **Changing the ambient contraction changes a cone lift by a unique ambient class map.**
Choose two nullhomotopies of the same subspace inclusion in the ambient space; their
constant endpoints need not be equal. In degree $n\ge0$, the second cone lift minus the
first is the composite of a unique homomorphism from reduced subspace homology in degree
$n$ to reduced ambient homology in degree $n+1$ and the canonical map to relative homology.
With coefficients in an abelian category admitting the required coproducts, the same
assertion uses morphisms in that category.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 26(b), p. 157, for the integral splitting. The comparison of two specified
cone sections is derived here. -/
theorem change_contraction {x y : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x))
    (k : TopCat.Homotopy P.map (TopCat.const y)) (n : ℕ) :
    ∃! u : reducedSingularHomology C R n P.snd ⟶ reducedSingularHomology C R (n + 1) P.fst,
      u ≫ (reducedSingularHomologyι C R (n + 1)).app P.fst ≫
        singularHomologyPairQuotientMap C R P (n + 1) =
          coneSection R P k n - coneSection R P h n := by
  let d := coneSection R P k n - coneSection R P h n
  let e := relativeIso R P h n
  have := mono_inc R P.snd n
  have zero : d ≫ e.hom ≫ biprod.snd = 0 := by
    apply (cancel_mono (inc R P.snd n)).mp
    simp only [Category.assoc, e, inc, snd_boundary, d, Preadditive.sub_comp, zero_comp]
    exact sub_eq_zero.mpr ((section_boundary R P k n).trans (section_boundary R P h n).symm)
  have de : (d ≫ e.hom ≫ biprod.fst) ≫ biprod.inl = d ≫ e.hom := by
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inl_fst, Category.comp_id]
    · simp only [Category.assoc, biprod.inl_snd, comp_zero, zero]
  refine ⟨d ≫ e.hom ≫ biprod.fst, ?_, ?_⟩
  · rw [← inl_inv R P h n]
    change (d ≫ e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv = d
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.inv) de).trans (by simp))
  · intro u hu
    rw [← inl_inv R P h n] at hu
    change u ≫ biprod.inl ≫ e.inv = d at hu
    rw [← hu]; simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst, Category.comp_id]

private def complement {S : ShortComplex C} (t : S.Splitting) {A B : C}
    (i : A ⟶ S.X₂) (j : S.X₂ ⟶ B) [Epi j] (w : i ≫ j = 0)
    (ex : (ShortComplex.mk i j w).Exact) (a : A ⟶ S.X₃) [Epi a] (fac : i = a ≫ t.s) :
    S.X₁ ≅ B := by
  have ir : i ≫ t.r = 0 := by rw [fac, Category.assoc, t.s_r, comp_zero]
  let d : B ⟶ S.X₁ := ex.desc t.r ir
  have jd : j ≫ d = t.r := ex.g_desc t.r ir
  have sj : t.s ≫ j = 0 := (cancel_epi a).mp (by rw [← Category.assoc, ← fac, w, comp_zero])
  refine ⟨S.f ≫ j, d, ?_, ?_⟩
  · rw [Category.assoc, jd, t.f_r]
  · apply (cancel_epi j).mp
    rw [← Category.assoc, jd, ← Category.assoc, t.r_f, Preadditive.sub_comp,
      Category.assoc, sj, comp_zero, sub_zero, Category.id_comp, Category.comp_id]

/-- **Relative degree zero for a nonempty subspace contractible in the ambient space.**
If a nonempty subspace inclusion is homotopic in the ambient space to a constant,
then reduced zeroth ambient homology maps isomorphically onto ordinary relative zeroth
homology. The map is inclusion into ordinary ambient homology followed by passage to
relative chains. The ambient space need not be path connected. Coefficients may be any
object of an abelian category with coproducts indexed by the singular simplices.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 26(b), p. 157, for the integral splitting. This nonnegative-degree
endpoint with general coefficients is derived here. -/
theorem isIso_zero [Nonempty P.snd] {x : P.fst} (h : TopCat.Homotopy P.map (TopCat.const x)) :
    IsIso ((reducedSingularHomologyι C R 0).app P.fst ≫
      singularHomologyPairQuotientMap C R P 0) := by
  let b : TopCat.of PUnit.{w+1} ⟶ P.fst := TopCat.const x
  let t := reducedSingularHomologySplitting C R 0 b
  let F := (singularHomologyFunctor C 0).obj R
  let a := F.map (TopCat.isTerminalPUnit.from P.snd)
  have ha : Epi a := (reducedSingularHomologySplitting C R 0
    (TopCat.const (X := TopCat.of PUnit.{w+1}) (Classical.ofNonempty : P.snd))).epi_g
  let S := (singularPairShortComplexFunctor C R).obj P
  have hs : S.ShortExact := singularPairShortComplex_shortExact C R P
  have : Epi S.g := hs.epi_g
  let j := homologyMap S.g 0
  have hj : Epi j := epi_homologyMap_of_epi_of_not_rel S.g 0
    (fun k => by simp [ComplexShape.down_Rel])
  let e := @complement C _ _ _ t _ _ (F.map P.map) j hj
    (singularHomologyMap_snd_comp_singularHomologyPairQuotientMap C R P 0)
    (hs.homology_exact₂ 0) a ha (factor R P h 0)
  exact e.isIso_hom

end AlgebraicTopology.NullInclusion
