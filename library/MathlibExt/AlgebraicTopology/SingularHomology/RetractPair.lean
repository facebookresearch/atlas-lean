/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Splitting the singular homology of a retract pair

If the inclusion of a pair admits a retraction, passing to relative chains splits the chain
sequence. On homology a left inverse up to homotopy suffices. The two projections of the
direct sum decomposition are induced by the retraction and by passage to relative chains.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  “Split Exact Sequences”, pp. 147–148. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
variable (R : C) (P : TopPair.{w}) (r : P.fst ⟶ P.snd)

/-- **A retraction splits the singular chain sequence of a pair.**
Let $R$ be an object of an abelian category admitting coproducts indexed by sets of singular
simplices. If $r:X\to A$ retracts the inclusion $i:A\hookrightarrow X$, the sequence of singular
chain complexes $C_*(A;R)\to C_*(X;R)\to C_*(X,A;R)$ splits, with $r_*$ as its retraction.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 147–148, for the integral homology splitting. The chain-level
splitting with coefficients in an abelian category with coproducts is derived here. -/
@[expose] def singularPairChainSplittingOfRetraction (hr : P.map ≫ r = 𝟙 P.snd) :
    ((singularPairShortComplexFunctor C R).obj P).Splitting := by
  let K := (singularChainComplexFunctor C).obj R
  have S := singularPairShortComplex_shortExact C R P
  exact ShortComplex.Splitting.ofExactOfRetraction _ S.exact (K.map r)
    ((K.map_comp P.map r).symm.trans ((congrArg K.map hr).trans (K.map_id P.snd))) S.epi_g

@[simp]
theorem singularPairChainSplittingOfRetraction_r (hr : P.map ≫ r = 𝟙 P.snd) :
    (singularPairChainSplittingOfRetraction R P r hr).r =
      ((singularChainComplexFunctor C).obj R).map r := rfl

variable (h : TopCat.Homotopy (P.map ≫ r) (𝟙 P.snd))

include h

private theorem homology_leftInverse (n : ℕ) :
    let H := (singularHomologyFunctor C n).obj R
    H.map P.map ≫ H.map r = 𝟙 (H.obj P.snd) := by
  intro H
  exact (H.map_comp P.map r).symm.trans
    ((h.congr_homologyMap_singularChainComplexFunctor R n).trans (H.map_id P.snd))

/-- **The relative boundary vanishes for a homotopy retract.**
Let $R$ be an object of an abelian category admitting coproducts indexed by sets of singular
simplices. If the inclusion $A\hookrightarrow X$ has a left inverse up to homotopy, then the
boundary $H_{n+1}(X,A;R)\to H_n(A;R)$ is zero for every $n\ge0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 147, for a retraction with integral coefficients. The homotopy
retraction and coefficient generalizations are derived here. -/
theorem relativeSingularBoundary_eq_zero_of_homotopyRetraction (n : ℕ) :
    (relativeSingularBoundary C R n).app P = 0 := by
  let H := (singularHomologyFunctor C n).obj R
  have hm : Mono (H.map P.map) := (SplitMono.mk (H.map r) (homology_leftInverse R P r h n)).mono
  apply (cancel_mono (H.map P.map)).mp
  exact ((singularPairShortComplex_shortExact C R P).δ_comp (n + 1) n rfl).trans zero_comp.symm

private theorem quotient_epi (n : ℕ) : Epi (singularHomologyPairQuotientMap C R P n) := by
  let S := (singularPairShortComplexFunctor C R).obj P
  have hs := singularPairShortComplex_shortExact C R P
  cases n with
  | zero =>
    have : Epi S.g := hs.epi_g
    exact epi_homologyMap_of_epi_of_not_rel S.g 0 (fun j => by simp [ComplexShape.down_Rel])
  | succ n =>
    exact (hs.homology_exact₃ (n + 1) n rfl).epi_f
      (relativeSingularBoundary_eq_zero_of_homotopyRetraction R P r h n)

/-- **The homology sequence of a homotopy retract breaks into split short exact sequences.**
Let $R$ be an object of an abelian category admitting coproducts indexed by sets of singular
simplices. If $i:A\hookrightarrow X$ has a homotopy left inverse $r$, then in each degree
$n\ge0$ the short exact sequence $0\to H_n(A;R)\to H_n(X;R)\to H_n(X,A;R)\to0$ splits
with retraction $r_*$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 147–148, for integral homology of a retract pair. The statement
with a homotopy left inverse and more general coefficients is derived here. -/
def singularPairHomologySplitting (n : ℕ) :
    (((singularPairShortComplexFunctor C R).obj P).map (homologyFunctor C (.down ℕ) n)).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    ((singularPairShortComplex_shortExact C R P).homology_exact₂ n)
    (((singularHomologyFunctor C n).obj R).map r) (homology_leftInverse R P r h n)
    (quotient_epi R P r h n)

/-- **Ambient homology splits into subspace and relative homology.**
Let $R$ be an object of an abelian category admitting coproducts indexed by sets of singular
simplices. Let $r:X\to A$ be a left inverse up to homotopy to the inclusion $A\hookrightarrow X$.
For every $n\ge0$ there is an isomorphism $H_n(X;R)\cong H_n(A;R)\oplus H_n(X,A;R)$ whose
two projections are $r_*$ and the map $j_*$ induced by passage to relative chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Splitting Lemma and its application, pp. 147–148, for a retraction and
integral homology. The homotopy and coefficient generalizations are derived here. -/
def retractPairHomologyIso (n : ℕ) :
    let H := (singularHomologyFunctor C n).obj R
    H.obj P.fst ≅ H.obj P.snd ⊞ (relativeSingularHomologyFunctor C R n).obj P :=
  (singularPairHomologySplitting R P r h n).isoBinaryBiproduct

@[reassoc (attr := simp)]
theorem retractPairHomologyIso_hom_fst (n : ℕ) :
    (retractPairHomologyIso R P r h n).hom ≫ biprod.fst =
      ((singularHomologyFunctor C n).obj R).map r :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
theorem retractPairHomologyIso_hom_snd (n : ℕ) :
    (retractPairHomologyIso R P r h n).hom ≫ biprod.snd =
      singularHomologyPairQuotientMap C R P n :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)]
theorem retractPairHomologyIso_inl_inv (n : ℕ) :
    biprod.inl ≫ (retractPairHomologyIso R P r h n).inv =
      ((singularHomologyFunctor C n).obj R).map P.map :=
  biprod.inl_desc _ _

theorem retractPairHomologyIso_relativePart (n : ℕ) :
    let H := (singularHomologyFunctor C n).obj R
    singularHomologyPairQuotientMap C R P n ≫ biprod.inr ≫ (retractPairHomologyIso R P r h n).inv =
      𝟙 (H.obj P.fst) - H.map r ≫ H.map P.map := by
  intro H
  let t := singularPairHomologySplitting R P r h n
  have e : biprod.inr ≫ (retractPairHomologyIso R P r h n).inv = t.s := biprod.inr_desc _ _
  exact (congrArg (singularHomologyPairQuotientMap C R P n ≫ ·) e).trans t.g_s

theorem retractPairHomologyIso_naturality (Q : TopPair.{w}) (s : Q.fst ⟶ Q.snd)
    (k : TopCat.Homotopy (Q.map ≫ s) (𝟙 Q.snd)) (f : P ⟶ Q)
    (hf : TopCat.Homotopy (TopPair.Hom.fst f ≫ s) (r ≫ TopPair.Hom.snd f)) (n : ℕ) :
    let H := (singularHomologyFunctor C n).obj R
    H.map (TopPair.Hom.fst f) ≫ (retractPairHomologyIso R Q s k n).hom =
      (retractPairHomologyIso R P r h n).hom ≫
        biprod.map (H.map (TopPair.Hom.snd f)) ((relativeSingularHomologyFunctor C R n).map f) := by
  intro H
  apply biprod.hom_ext
  · simp only [Category.assoc, retractPairHomologyIso_hom_fst, biprod.map_fst,
      retractPairHomologyIso_hom_fst_assoc]
    exact (H.map_comp _ _).symm.trans
      ((hf.congr_homologyMap_singularChainComplexFunctor R n).trans (H.map_comp _ _))
  · let a := H.map (TopPair.Hom.snd f)
    let b := (relativeSingularHomologyFunctor C R n).map f
    let e := retractPairHomologyIso R P r h n
    calc
      _ = H.map (TopPair.Hom.fst f) ≫ singularHomologyPairQuotientMap C R Q n := by
        rw [Category.assoc, retractPairHomologyIso_hom_snd]
      _ = singularHomologyPairQuotientMap C R P n ≫ b :=
        (singularHomologyPairQuotientMap_naturality C R n f).symm
      _ = e.hom ≫ biprod.snd ≫ b := (retractPairHomologyIso_hom_snd_assoc R P r h n b).symm
      _ = (e.hom ≫ biprod.map a b) ≫ biprod.snd :=
        (congrArg (e.hom ≫ ·) (biprod.map_snd a b).symm).trans (Category.assoc _ _ _).symm

end AlgebraicTopology
