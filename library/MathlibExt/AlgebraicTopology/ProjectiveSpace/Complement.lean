/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.Algebra.Homology.HomCochainComplex
import MathlibExt.Algebra.Homology.HomCochainComplexQuasiIso
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.LocalAtTarget

/-!
# A projective subspace complement retracts onto its complementary subspace

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Theorem 3.19, pp. 220–221, diagram (ii) and the complement retraction on p. 221.
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open Set Topology ContinuousMap
open scoped LinearAlgebra.Projectivization

namespace Projectivization.CoordinateComplement

universe u

section Algebraic

variable (K V W : Type u) [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev outside : Set (ℙ K (V × W)) := ((LinearMap.fst K V W).ker.projectivization : Set _)ᶜ

variable {K V W} in
lemma mk_mem_outside_iff (v : V × W) (hv : v ≠ 0) :
    mk K v hv ∈ outside K V W ↔ v.1 ≠ 0 := Iff.rfl

end Algebraic

variable {K V W : Type u} [RCLike K] [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W]

private lemma fst_ne (p : outside K V W) : p.1.rep.1 ≠ 0 :=
  (mk_mem_outside_iff _ p.1.rep_ne_zero).mp (p.1.mk_rep.symm ▸ p.2)

variable (K V W) in
/-- **Inclusion of the complementary projective subspace.** For real or complex normed
vector spaces $V,W$, embed $\mathbb P(V)$ in $\mathbb P(V\oplus W)\setminus\mathbb P(W)$ by
$[v]\mapsto[v:0]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, pp. 220–221, for finite-dimensional coordinate
spaces; the normed-space formulation is derived here. -/
def inclusion : C(ℙ K V, outside K V W) := by
  let i := LinearMap.inl K V W
  have hi : Function.Injective i := LinearMap.inl_injective
  have hp (p : ℙ K V) : map i hi p ∈ outside K V W := by
    induction p using Projectivization.ind with | h v hv => exact hv
  exact ⟨fun p => ⟨map i hi p, hp p⟩,
    (continuous_map hi (continuous_id.prodMk continuous_const)).subtype_mk hp⟩

private def project (p : outside K V W) : ℙ K V := mk K p.1.rep.1 (fst_ne p)

private theorem project_mk (v : V × W) (h : v.1 ≠ 0) :
    project (⟨mk K v (fun e => h (congrArg Prod.fst e)), h⟩ : outside K V W) = mk K v.1 h := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v (fun e => h (congrArg Prod.fst e))
  exact (mk_eq_mk_iff K _ _ _ _).mpr ⟨a, congrArg Prod.fst ha⟩

private abbrev q := (outside K V W).restrictPreimage (mk' K)

private theorem openQuotient : IsOpenQuotientMap (q (K := K) (V := V) (W := W)) :=
  isOpenQuotientMap_mk'.restrictPreimage _

variable (K V W) in
/-- **Retraction on a projective complement.** On the complement of $\mathbb P(W)$ in the
projective space of a direct sum of real or complex normed vector spaces, the projection
$[v:w]\mapsto[v]$ is continuous.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, p. 221, endpoint of the coordinate deformation;
the normed-space formulation is derived here. -/
@[no_expose] def retraction : C(outside K V W, ℙ K V) where
  toFun := project
  continuous_toFun := by
    apply (openQuotient (K := K) (V := V) (W := W)).continuous_comp_iff.mp
    have h : project ∘ q (K := K) (V := V) (W := W) =
        fun p => mk K p.1.1.1 p.2 := by
      funext p
      exact project_mk p.1.1 p.2
    rw [h]
    exact continuous_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _

lemma retraction_apply_mk (v : V) (w : W) (hv : v ≠ 0) :
    retraction K V W ⟨mk K (v, w) (fun h => hv (congrArg Prod.fst h)), hv⟩ = mk K v hv :=
  project_mk (v, w) hv

private def scale (K : Type u) [RCLike K] {V W : Type u} [NormedAddCommGroup W] [NormedSpace K W]
    (t : unitInterval) (v : V × W) : V × W := (v.1, ((t : ℝ) : K) • v.2)

private def scaled (t : unitInterval) (p : outside K V W) : outside K V W :=
  ⟨mk K (scale K t p.1.rep) (fun e => fst_ne p (congrArg Prod.fst e)), fst_ne p⟩

private theorem scaled_mk (t : unitInterval) (v : V × W) (h : v.1 ≠ 0) :
    (scaled t (⟨mk K v (fun e => h (congrArg Prod.fst e)), h⟩ : outside K V W)).1 =
      mk K (scale K t v) (fun e => h (congrArg Prod.fst e)) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v (fun e => h (congrArg Prod.fst e))
  apply (mk_eq_mk_iff K _ _ _ _).mpr
  use a
  change a • scale K t v = scale K t (mk K v _).rep
  rw [← ha]
  exact Prod.ext rfl (smul_comm (a : K) ((t : ℝ) : K) v.2)

variable (K V W) in
/-- **Deformation of a projective complement onto the complementary subspace.** For real or
complex normed spaces $V,W$, the inclusion after projection on
$\mathbb P(V\oplus W)\setminus\mathbb P(W)$ is homotopic to the identity. In homogeneous
coordinates the time-$t$ map sends $[v:w]$ to $[v:t w]$, for $0\le t\le1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, p. 221, for the real and complex coordinate
subspaces; the normed-space formulation is derived here. -/
@[no_expose] def homotopy : ((inclusion K V W).comp (retraction K V W)).Homotopy (.id _) where
  toFun z := scaled z.1 z.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (IsOpenQuotientMap.id.prodMap openQuotient).continuous_comp_iff.mp
    have h : (fun z : unitInterval × outside K V W => (scaled z.1 z.2).1) ∘
        Prod.map id (q (K := K) (V := V) (W := W)) =
          fun p => mk K (scale K p.1 p.2.1.1) (fun e => p.2.2 (congrArg Prod.fst e)) := by
      funext p
      exact scaled_mk p.1 p.2.1.1 p.2.2
    change Continuous ((fun z : unitInterval × outside K V W => (scaled z.1 z.2).1) ∘
      Prod.map id (q (K := K) (V := V) (W := W)))
    rw [h]
    apply continuous_mk
    unfold scale
    fun_prop
  map_zero_left p := by
    apply Subtype.ext
    change mk K (scale K 0 p.1.rep) _ = mk K (p.1.rep.1, 0) _
    congr 1
    simp [scale]
  map_one_left p := by
    apply Subtype.ext
    change mk K (scale K 1 p.1.rep) _ = p.1
    convert p.1.mk_rep using 1
    simp [scale]

@[simp] theorem retraction_inclusion (p : ℙ K V) : retraction K V W (inclusion K V W p) = p := by
  induction p using Projectivization.ind with | h v hv => exact project_mk (K := K) (v, (0 : W)) hv

@[simp] theorem homotopy_fixed (p : ℙ K V) (t : unitInterval) :
    homotopy K V W (t, inclusion K V W p) = inclusion K V W p := by
  induction p using Projectivization.ind with
  | h v hv =>
    apply Subtype.ext
    exact (scaled_mk (K := K) t (v, (0 : W)) hv).trans (by simp [scale]; rfl)

lemma homotopy_apply_mk (t : unitInterval) (v : V) (w : W) (hv : v ≠ 0) :
    (homotopy K V W (t, ⟨mk K (v, w) (fun h => hv (congrArg Prod.fst h)), hv⟩)).1 =
      mk K (v, ((t : ℝ) : K) • w) (fun h => hv (congrArg Prod.fst h)) :=
  scaled_mk t (v, w) hv

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite

variable (K V W)

/-- **A projective space paired with its first summand.** For real or complex normed vector
spaces $V,W$, embed $\mathbb P(V)$ into $\mathbb P(V\oplus W)$ by the first-coordinate inclusion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, p. 221, diagram (ii), for the finite-dimensional
coordinate subspace. -/
def summandPair : TopPair.{u} :=
  TopPair.of (TopCat.ofHom ((⟨Subtype.val, continuous_subtype_val⟩ :
    C(outside K V W, ℙ K (V × W))).comp (inclusion K V W)))
    (IsEmbedding.subtypeVal.comp ((show Function.LeftInverse (retraction K V W) (inclusion K V W)
      from retraction_inclusion).isEmbedding (retraction K V W).continuous
        (inclusion K V W).continuous))

/-- **Inclusion into the projective complement pair.** The identity on $P=\mathbb P(V\oplus W)$
and the inclusion of $\mathbb P(V)$ into $P\setminus\mathbb P(W)$ give a map of pairs
$(P,\mathbb P(V))\to(P,P\setminus\mathbb P(W))$ for real or complex normed spaces $V,W$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, p. 221, diagram (ii), for coordinate subspaces. -/
def comparison : summandPair K V W ⟶ TopPair.ofSubset (X := TopCat.of (ℙ K (V × W)))
    (outside K V W) := TopPair.ofHom (𝟙 _) (TopCat.ofHom (inclusion K V W)) rfl

private lemma integralQuasiIso :
    QuasiIso ((relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients).map
      (comparison K V W)) := by
  let A := TopCat.of (ℙ K V)
  let B := TopCat.of (outside K V W)
  let i : A ⟶ B := TopCat.ofHom (inclusion K V W)
  let r : B ⟶ A := TopCat.ofHom (retraction K V W)
  let F := singularIntegralChainFunctor.{u}
  have e : i ≫ r = 𝟙 A := by ext p; exact retraction_inclusion p
  let h : TopCat.Homotopy (r ≫ i) (𝟙 B) := homotopy K V W
  let H : _root_.HomotopyEquiv (F.obj A) (F.obj B) :=
    { hom := F.map i, inv := F.map r
      homotopyHomInvId := _root_.Homotopy.ofEq (by rw [← F.map_comp, e, F.map_id])
      homotopyInvHomId := by
        rw [← F.map_comp, ← F.map_id B]
        exact h.singularChainComplexFunctorObjMap singularIntegralCoefficients }
  apply HomologySequence.quasiIso_τ₃ ((singularPairShortComplexFunctor.{u} AddCommGrpCat.{u}
    singularIntegralCoefficients).map (comparison K V W))
    (singularPairShortComplex_shortExact ..) (singularPairShortComplex_shortExact ..) H.quasiIso_hom
  change QuasiIso (F.map (𝟙 _))
  infer_instance

private lemma relativeTermProjective (P : TopPair.{u}) (n : ℕ) :
    Projective (((relativeSingularChainFunctor.{u} AddCommGrpCat.{u}
      singularIntegralCoefficients).obj P).X n) := by
  let S := ((singularPairShortComplexFunctor.{u} AddCommGrpCat.{u}
    singularIntegralCoefficients).obj P).map (eval AddCommGrpCat (.down ℕ) n)
  have hS : S.ShortExact := (singularPairShortComplex_shortExact AddCommGrpCat.{u}
    singularIntegralCoefficients.{u} P).map_of_exact (eval _ (.down ℕ) n)
  let f := (TopCat.toSSet.map P.map).app (op (SimplexCategory.mk n))
  let F := sigmaConst.obj singularIntegralCoefficients.{u}
  have hs : Nonempty (SplitMono S.f) := by
    change Nonempty (SplitMono (F.map f))
    cases isEmpty_or_nonempty ((TopCat.toSSet.obj P.snd).obj (op (SimplexCategory.mk n))) with
    | inl h => exact ⟨⟨0, (isZero_sigmaConst_of_isEmpty _ _ _).eq_of_src ..⟩⟩
    | inr h =>
      obtain ⟨g, hg⟩ := (injective_of_mono f).hasLeftInverse
      refine ⟨⟨F.map (↾g), ?_⟩⟩
      rw [← F.map_comp, show f ≫ (↾g) = 𝟙 _ from by ext a; exact hg a, F.map_id]
  let split := hs.some
  let s := ShortComplex.Splitting.ofExactOfRetraction S hS.exact split.retraction split.id hS.epi_g
  have hp : Projective S.X₂ := inferInstanceAs (Projective (∐ fun _ :
    (TopCat.toSSet.obj P.fst).obj (op (SimplexCategory.mk n)) => singularIntegralCoefficients.{u}))
  exact (show Retract S.X₃ S.X₂ from ⟨s.s, S.g, s.s_g⟩).projective

/-- **Relative cohomology comparison for complementary projective subspaces.** For real or
complex normed spaces $V,W$, let $P=\mathbb P(V\oplus W)$. For every abelian group $G$ and
$n\ge0$, the inclusion of pairs induces an isomorphism
$H^n(P,P\setminus\mathbb P(W);G)\to H^n(P,\mathbb P(V);G)$ in singular cohomology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, p. 221, diagram (ii), for finite-dimensional
projective spaces with the coefficients used there; the general form is derived here. -/
theorem isIso_relativeCohomology_comparison (G : AddCommGrpCat.{u}) (n : ℕ) :
    let f := (relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients).map
      (comparison K V W)
    IsIso (homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map f.op) n) := by
  intro f
  have hq : QuasiIso f := integralQuasiIso K V W
  let F := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients
  have hp (P : TopPair.{u}) (i : ℕ) : Projective ((F.obj P).X i) := relativeTermProjective P i
  have h := homCochainComplexFunctor_map_quasiIso_of_projective f G
  infer_instance

end Projectivization.CoordinateComplement
