/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.ProjectiveLinearHomotopy
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.AlgebraicTopology.SingularCohomology.Relative
public import MathlibExt.Topology.Category.TopCat.Subspace
import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod

/-!
# Changing linear inclusions in projective cohomology

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
  §2.1, Proposition 2.19, p. 118;
  §3.1, p. 201; §3.2, Theorem 3.19, pp. 220–221; §4.2, Examples 4.53–4.54, pp. 381–383.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Set Function CategoryTheory AlgebraicTopology
open scoped unitInterval LinearAlgebra.Projectivization

namespace Complex.LinearPencil

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g)

/-- **Cohomology restriction is independent of the complex linear inclusion.**
Two injective complex linear maps from the same finite-dimensional normed space into a
fixed complex normed target induce equal pullbacks on projective-space singular cohomology
in every nonnegative degree and for every abelian coefficient group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for the coordinate inclusions in
the projective ring calculation, and §3.1, p. 201, for homotopy invariance. Independence
of the choice of injection, with these coefficient and dimension ranges, is derived here. -/
theorem projective_pullback_eq (G : AddCommGrpCat.{u}) (k : ℕ) :
    (singularCohomologyFunctor G k).map (TopCat.ofHom (projectiveMap f hf)).op =
      (singularCohomologyFunctor G k).map (TopCat.ofHom (projectiveMap g hg)).op := by
  obtain ⟨H, _⟩ := projective_homotopy f g hf hg
  let H' : TopCat.Homotopy (TopCat.ofHom (projectiveMap f hf))
      (TopCat.ofHom (projectiveMap g hg)) := H
  let K := H'.singularChainComplexFunctorObjMap (singularIntegralCoefficients : AddCommGrpCat.{u})
  exact ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomotopy
    (K.mapLinearHomCochainComplex ℤ G)).homologyMap_eq k

variable (A : Set (ℙ ℂ E)) (B : Submodule ℂ F)

-- Bundle the existing induced projective map and its restriction to the marked subsets.
abbrev mapPair (A : Set (ℙ ℂ E)) (T : Set (ℙ ℂ F)) (f : E →ₗ[ℂ] F) (hf : Injective f)
    (hA : MapsTo (projectiveMap f hf) A T) :
    TopPair.ofSubset (X := TopCat.of (ℙ ℂ E)) A ⟶ TopPair.ofSubset (X := TopCat.of (ℙ ℂ F)) T :=
  let m := TopCat.ofHom (projectiveMap f hf)
  TopPair.ofHom m (TopCat.subspaceMap m hA) (by ext; rfl)

private lemma pullback_eq_of_path {S : Set (ℙ ℂ E)} {T : Set (ℙ ℂ F)}
    {af : MapsTo (projectiveMap f hf) S T} {ag : MapsTo (projectiveMap g hg) S T}
    (H : TopPair.Homotopy (mapPair S T f hf af) (mapPair S T g hg ag))
    (G : AddCommGrpCat.{u}) (k : ℕ) :
    (relativeSingularCohomologyFunctor G k).map (mapPair S T f hf af).op =
      (relativeSingularCohomologyFunctor G k).map (mapPair S T g hg ag).op := by
  let K := relativeSingularChainMapHomotopy (singularIntegralCoefficients : AddCommGrpCat.{u}) H
  exact ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomotopy
    (K.mapLinearHomCochainComplex ℤ G)).homologyMap_eq k

private def restrictPath (T : Set (ℙ ℂ F))
    {h₀ : MapsTo (projectiveMap f hf) A T} {h₁ : MapsTo (projectiveMap g hg) A T}
    (H : (projectiveMap f hf).Homotopy (projectiveMap g hg))
    (hm : ∀ t, MapsTo (fun x => H (t, x)) A T) :
    TopPair.Homotopy (mapPair A T f hf h₀) (mapPair A T g hg h₁) := by
  exact { fst := H
          snd := { toFun := fun q => ⟨H (q.1, q.2.val), hm q.1 q.2.property⟩
                   continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
                     (continuous_subtype_val.comp continuous_snd))).subtype_mk _
                   map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
                   map_one_left := fun x => Subtype.ext (H.apply_one x.val) }
          w := rfl }

private def restrictPencil (T : Set (ℙ ℂ F))
    {h₀ : MapsTo (projectiveMap f hf) A T} {h₁ : MapsTo (projectiveMap g hg) A T}
    (h : ∀ (z : ℂ) (hz : Injective (AffineMap.lineMap f g z)), MapsTo (projectiveMap _ hz) A T) :
    TopPair.Homotopy (mapPair A T f hf h₀) (mapPair A T g hg h₁) := by
  let H := (projective_homotopy f g hf hg).choose
  have hm (t : I) {x} (hx : x ∈ A) : H (t, x) ∈ T := by
    obtain ⟨p, hp, he⟩ := (projective_homotopy f g hf hg).choose_spec
    rw [show H (t, x) = _ from he t x]; exact h _ _ hx
  exact restrictPath f g hf hg A T H hm

private lemma mapsTo_pencil (hA : MapsTo (projectiveMap f hf) A B.projectivization)
    (hB : MapsTo (projectiveMap g hg) A B.projectivization) (z : ℂ)
    (hz : Injective (AffineMap.lineMap f g z)) :
    MapsTo (projectiveMap _ hz) A B.projectivization := by
  intro x
  induction x using Projectivization.ind with | h v hv =>
    intro hvA
    have hfv := (B.mk_mem_projectivization_iff (v := f v) _).mp (hA hvA)
    have hgv := (B.mk_mem_projectivization_iff (v := g v) _).mp (hB hvA)
    apply (B.mk_mem_projectivization_iff _).mpr
    exact B.add_mem (B.smul_mem z (B.sub_mem hgv hfv)) hfv

variable (hA : MapsTo (projectiveMap f hf) A B.projectivization)
  (hB : MapsTo (projectiveMap g hg) A B.projectivization)

/-- **Projective restriction with a prescribed subspace in the target.**
Let $A$ be any subset of the projective space of a finite-dimensional complex normed
space. If two injective linear maps send every line of $A$ into the same target linear
subspace $B$, their projective maps are homotopic as maps of pairs with marked sets $A$
and $\mathbb P(B)$. The restrictions to $A$ need not agree at the endpoints.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for the use of coordinate
projective subspaces, and §2.1, Proposition 2.19, p. 118, for homotopies of pairs.
The existence of this pair homotopy for arbitrary linear inclusions is derived here. -/
def projectivePairHomotopy :
    TopPair.Homotopy (mapPair A B.projectivization f hf hA)
      (mapPair A B.projectivization g hg hB) :=
  restrictPencil f g hf hg A B.projectivization (mapsTo_pencil f g hf hg A B hA hB)

/-- **Equal relative cohomology pullbacks for linear projective maps.**
Let two injective complex linear maps carry the lines of a marked subset $A$ in their
finite-dimensional source into a fixed linear subspace $B$ of their target. Their
pullbacks from projective cohomology relative to $\mathbb P(B)$ to projective cohomology
relative to $A$ agree in all nonnegative degrees, with arbitrary abelian coefficients.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.1, p. 201, for homotopy invariance of cohomology, and §3.2,
Theorem 3.19, pp. 220–221, for projective coordinate subspaces. The relative comparison
for arbitrary projective linear inclusions satisfying the specified condition is derived here. -/
theorem projective_relative_pullback_eq (G : AddCommGrpCat.{u}) (k : ℕ) :
    (relativeSingularCohomologyFunctor G k).map (mapPair A B.projectivization f hf hA).op =
      (relativeSingularCohomologyFunctor G k).map (mapPair A B.projectivization g hg hB).op := by
  let H := projectivePairHomotopy f g hf hg A B hA hB
  exact pullback_eq_of_path f g hf hg H G k

private lemma avoids_image (A : Set (ℙ ℂ E)) (h : EqOn (projectiveMap f hf) (projectiveMap g hg) A)
    (z : ℂ) (hz : Injective (AffineMap.lineMap f g z)) :
    MapsTo (projectiveMap _ hz) Aᶜ (projectiveMap f hf '' A)ᶜ := by
  intro x hx
  rintro ⟨y, hy, he⟩
  have e := projective_pencil_eq f g hf hg z hz y (h hy)
  exact hx ((Projectivization.map_injective _ hz (e.trans he)) ▸ hy)

/-- **Projective restrictions with support on common image lines.**
Let two injective complex linear maps with finite-dimensional source agree *projectively*
on a set $A$ of lines. In every nonnegative degree and for every abelian coefficient group,
the two cohomology pullbacks with support on the common image of $A$ agree, landing in
cohomology supported on $A$. No closedness is needed: these groups
are defined relative to the respective complements. In particular the statement applies to
a single marked line, even when its two vector representatives differ by a scalar.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for restriction on cohomology
relative to complements of projective coordinate subspaces and of their intersection point.
Equality for arbitrary supports of projective coincidence is derived here. -/
theorem supported_pullback_eq (h : EqOn (projectiveMap f hf) (projectiveMap g hg) A)
    (G : AddCommGrpCat.{u}) (k : ℕ) :
    let T := (projectiveMap f hf '' A)ᶜ
    ∃ (h₀ : MapsTo (projectiveMap f hf) Aᶜ T) (h₁ : MapsTo (projectiveMap g hg) Aᶜ T),
      (relativeSingularCohomologyFunctor G k).map (mapPair Aᶜ T f hf h₀).op =
        (relativeSingularCohomologyFunctor G k).map (mapPair Aᶜ T g hg h₁).op := by
  intro T
  have avoid := avoids_image f g hf hg A h
  have h₀ : MapsTo (projectiveMap f hf) Aᶜ T := by
    simpa only [AffineMap.lineMap_apply_zero] using
      avoid 0 (by rw [AffineMap.lineMap_apply_zero]; exact hf)
  have h₁ : MapsTo (projectiveMap g hg) Aᶜ T := by
    simpa only [AffineMap.lineMap_apply_one] using
      avoid 1 (by rw [AffineMap.lineMap_apply_one]; exact hg)
  refine ⟨h₀, h₁, ?_⟩
  let H := restrictPencil f g hf hg Aᶜ T (h₀ := h₀) (h₁ := h₁) avoid
  exact pullback_eq_of_path f g hf hg H G k

/-- **Projective pullback with support in a specified linear subspace.**
If two injective complex linear maps with finite-dimensional source have the same inverse
image $U$ of a target subspace $B$, their pullbacks on singular cohomology supported in
$\mathbb P(B)$ agree, with values in cohomology supported in $\mathbb P(U)$. Here supports
mean cohomology relative to the complements, in degree $k\ge0$ with any abelian coefficient
group. The images of $U$ inside $B$ need not agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for maps of pairs defined using
complements of projective coordinate subspaces. The comparison under the equal inverse-image
condition and for all abelian coefficient groups is derived here. -/
theorem linearSupport_pullback_eq (U : Submodule ℂ E) (B : Submodule ℂ F)
    (h₀ : B.comap f = U) (h₁ : B.comap g = U) (G : AddCommGrpCat.{u}) (k : ℕ) :
    let S := (U.projectivization : Set (ℙ ℂ E))ᶜ
    let T := (B.projectivization : Set (ℙ ℂ F))ᶜ
    ∃ (af : MapsTo (projectiveMap f hf) S T) (ag : MapsTo (projectiveMap g hg) S T),
      (relativeSingularCohomologyFunctor G k).map (mapPair S T f hf af).op =
        (relativeSingularCohomologyFunctor G k).map (mapPair S T g hg ag).op := by
  intro S T
  have off (L : E →ₗ[ℂ] F) (hi : Injective L) (h : B.comap L = U) :
      MapsTo (projectiveMap L hi) S T := by
    intro x
    induction x using Projectivization.ind with | h v hv =>
      change ¬Projectivization.mk ℂ v hv ∈ U.projectivization →
        ¬Projectivization.mk ℂ (L v) _ ∈ B.projectivization
      rw [U.mk_mem_projectivization_iff, B.mk_mem_projectivization_iff, ← h]; exact id
  refine ⟨off f hf h₀, off g hg h₁, ?_⟩
  obtain ⟨p, hp⟩ := exists_parameter_comap f g hf hg U B h₀ h₁
  let H := projectivePath f g hf hg p (fun t => (hp t).1)
  let H' := restrictPath f g hf hg S T (h₀ := off f hf h₀) (h₁ := off g hg h₁) H
    (fun t => by simpa only [H, projectivePath_apply] using off _ (hp t).1 (hp t).2)
  exact pullback_eq_of_path f g hf hg H' G k

end Complex.LinearPencil
