/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.FinitePunctures
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree

/-!
# The degree of a sphere map as a sum over a finite fiber

The comparison with homology relative to a puncture fixes the same orientation on every
local group. The inverse finite-puncture comparison then includes a single local summand
without any auxiliary choice of a neighborhood.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Proposition 2.30, pp. 135–136. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Set HomologicalComplex Preadditive

universe u

namespace AlgebraicTopology

private abbrev sphere' (n : ℕ) := TopCat.sphere.{0} n

local instance sphereT2 (n : ℕ) : T2Space (TopCat.sphere.{0} n) :=
  inferInstanceAs (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))

private abbrev rel (G : AddCommGrpCat.{0}) (n : ℕ) := relativeSingularHomologyFunctor.{0} _ G n

private theorem iso_at_point (G : AddCommGrpCat.{0}) (n : ℕ) (hn : n ≠ 0) (x : sphere' n) :
    IsIso (singularHomologyPairQuotientMap _ G (TopPair.ofSubset ({x}ᶜ : Set (sphere' n))) n) := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (sphere' n))
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have := contractibleSpace_sphere_compl_singleton n x.down
  have : ContractibleSpace P.snd := (uliftComplHomeomorph x.down).contractibleSpace
  let S := (singularPairShortComplexFunctor _ G).obj P
  let hS := singularPairShortComplex_shortExact _ G P
  change IsIso (homologyMap S.g n)
  have hz (j : ℕ) (hj : j ≠ 0) : IsZero (S.X₁.homology j) :=
    isZero_singularHomology_of_contractible _ G j hj P.snd
  have : Mono (homologyMap S.g n) := (hS.homology_exact₂ n).mono_g ((hz n hn).eq_zero_of_src _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have incl : Mono (homologyMap S.f k) := by
    cases k with
    | zero =>
      change Mono (((singularHomologyFunctor _ 0).obj G).map P.map)
      exact mono_of_mono_fac (TopCat.singularHomologyMap_comp_singularHomology₀ε P.map G)
    | succ j => exact (hz _ (Nat.succ_ne_zero _)).mono _
  have hδ : hS.δ (k + 1) k rfl = 0 := by
    apply (cancel_mono (homologyMap S.f k)).mp
    rw [zero_comp]
    exact hS.δ_comp (k + 1) k rfl
  have : Epi (homologyMap S.g (k + 1)) := (hS.homology_exact₃ (k + 1) k rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- **Top sphere homology maps isomorphically to homology relative to a puncture.**
Let $n>0$, $x\in S^n$, and $G$ be an abelian coefficient group. The quotient of chains
induces an isomorphism $H_n(S^n;G)\to H_n(S^n,S^n\setminus\{x\};G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Proposition 2.30, p. 136, for integer coefficients.
The same comparison with arbitrary abelian coefficients is derived here. -/
def spherePunctureIso (G : AddCommGrpCat.{0}) (n : ℕ) (hn : n ≠ 0) (x : TopCat.sphere.{0} n) :
    ((singularHomologyFunctor _ n).obj G).obj (TopCat.sphere.{0} n) ≅
      (relativeSingularHomologyFunctor _ G n).obj
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.sphere n))) :=
  @asIso _ _ _ _ _ (iso_at_point G n hn x)

private abbrev fiberSet {n : ℕ} (f : sphere' n ⟶ sphere' n) (y : sphere' n) := f ⁻¹' {y}

/-- **A map restricts to the complements of a fiber and its value.** For a continuous map
$f:X\to Y$ of topological spaces and $y\in Y$, restriction of $f$ to the complement of
$f^{-1}(y)$ gives the subspace part of the map of pairs
$(X,X\setminus f^{-1}(y))\to (Y,Y\setminus\{y\})$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, diagram for Proposition 2.30, p. 136, for a sphere self-map. -/
@[expose] def preimagePunctureMap {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) :
    TopPair.ofSubset (f ⁻¹' {y})ᶜ ⟶ TopPair.ofSubset ({y}ᶜ : Set Y) :=
  TopPair.ofHom f (TopCat.subspaceMap f (show MapsTo f (f ⁻¹' {y})ᶜ ({y}ᶜ : Set Y) from
    fun _ h => h)) (by ext; rfl)

private abbrev fiberMap {n : ℕ} (f : sphere' n ⟶ sphere' n) (y : sphere' n) :=
  preimagePunctureMap f y

private abbrev groupsAt (G : AddCommGrpCat.{0}) {n : ℕ} (S : Set (sphere' n)) (i : S) :=
  (rel G n).obj (TopPair.ofSubset ({i.val}ᶜ : Set (sphere' n)))

private def localOrientation (G : AddCommGrpCat.{0}) (n : ℕ) (hn : n ≠ 0) (x : sphere' n) :=
  (sphereHomologyDiagonalIso G n hn).symm ≪≫ spherePunctureIso G n hn x

/-- **The local degree measures the image of one oriented summand at a finite fiber.**
Let $n>0$, $f:S^n\to S^n$ be continuous, $f^{-1}(y)$ finite, $x\in f^{-1}(y)$, and $G$ an
abelian group. Orient the degree-$n$ local homology groups at $x$ and $y$ by the same sphere
orientation. The local degree endomorphism of $G$ includes the $x$-summand in homology relative
to the complement of the fiber and applies the map of pairs induced by $f$ to the local group
at $y$. For $G=\mathbb Z$ its value at $1$ is the integer local degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.30, pp. 135–136, for the integer local degree.
The summand description with arbitrary abelian coefficients is derived here. -/
def sphereLocalDegreeEndomorphism (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (y : TopCat.sphere.{0} n)
    [Finite (f ⁻¹' {y} : Set (TopCat.sphere n))] (x : ↥(f ⁻¹' {y})) : G ⟶ G :=
  (localOrientation G n hn x.val).hom ≫ biproduct.ι (groupsAt G (fiberSet f y)) x ≫
    (finitePunctureIso (fiberSet f y) G n).inv ≫
    (rel G n).map (fiberMap f y) ≫ (localOrientation G n hn y).inv

/-- **An isolating open neighborhood computes the local degree.** Let $f:S^n\to S^n$
be continuous, $n>0$, and let $x$ lie in a finite fiber $f^{-1}(y)$. For any open neighborhood
$U$ of $x$ containing no other point of the fiber and any abelian group $G$, the local degree
at $x$ is the map induced by $f:(U,U\setminus\{x\})\to(S^n,S^n\setminus\{y\})$ on
$H_n(-;G)$, after identifying source and target with $G$ by excision and the sphere orientation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, diagram for Proposition 2.30, p. 136, for integral coefficients. -/
theorem sphereLocalDegreeEndomorphism_eq_of_isolating (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (y : TopCat.sphere.{0} n)
    [Finite (f ⁻¹' {y} : Set (TopCat.sphere n))] (x : ↥(f ⁻¹' {y})) (U : Set (TopCat.sphere n))
    (ho : IsOpen U) (hm : x.val ∈ U) (honly : ∀ z : ↥(f ⁻¹' {y}), z.val ∈ U → z = x) :
    let o := fun z => (sphereHomologyDiagonalIso G n hn).symm ≪≫ spherePunctureIso G n hn z
    let c := isolatingPunctureIso (f ⁻¹' {y}) U x ho hm honly G n
    sphereLocalDegreeEndomorphism G hn f y x = (o x.val).hom ≫ c.inv ≫
      (relativeSingularHomologyFunctor _ G n).map
        (excisionTopPairHom _ (f ⁻¹' {y})ᶜ U ≫ preimagePunctureMap f y) ≫ (o y).inv := by
  intro o c
  let S := fiberSet f y
  let F := rel G n
  let E := finitePunctureIso S G n
  let K : F.obj (excisionSourcePair _ Sᶜ U) ⟶ F.obj (TopPair.ofSubset Sᶜ) :=
    F.map (excisionTopPairHom _ Sᶜ U)
  let i := biproduct.ι (groupsAt G S) x
  have w : c.hom ≫ i = K ≫ E.hom := isolatingPunctureIso_hom_ι S U x ho hm honly G n
  have leg : i ≫ E.inv = c.inv ≫ K := by
    apply (cancel_epi c.hom).mp
    rw [c.hom_inv_id_assoc, ← Category.assoc, w, Category.assoc, E.hom_inv_id, Category.comp_id]
  let g : F.obj (TopPair.ofSubset Sᶜ) ⟶ F.obj (TopPair.ofSubset ({y}ᶜ : Set (sphere' n))) :=
    F.map (preimagePunctureMap f y)
  have hcomp : F.map (excisionTopPairHom _ Sᶜ U ≫ preimagePunctureMap f y) = K ≫ g :=
    F.map_comp (excisionTopPairHom _ Sᶜ U) (preimagePunctureMap f y)
  change (o x.val).hom ≫ i ≫ E.inv ≫ g ≫ (o y).inv = (o x.val).hom ≫ c.inv ≫
    F.map (excisionTopPairHom _ Sᶜ U ≫ preimagePunctureMap f y) ≫ (o y).inv
  rw [hcomp, ← Category.assoc i E.inv, leg]
  simp only [Category.assoc]

private theorem orientation_restrict (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0)
    (S : Set (sphere' n)) [Finite S] (i : S) :
    (sphereHomologyDiagonalIso G n hn).inv ≫ singularHomologyPairQuotientMap _ G
      (TopPair.ofSubset Sᶜ) n ≫ (finitePunctureIso S G n).hom ≫ biproduct.π _ i =
      (localOrientation G n hn i.val).hom := by
  rw [finitePunctureIso_hom_π]
  erw [singularHomologyPairQuotientMap_naturality _ G n (forgetOtherPunctures S i)]
  change _ ≫ ((singularHomologyFunctor _ n).obj G).map (𝟙 _) ≫ _ = _
  erw [((singularHomologyFunctor AddCommGrpCat.{0} n).obj G).map_id, Category.id_comp]
  rfl

private theorem global_action (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0)
    (f : sphere' n ⟶ sphere' n) : (sphereHomologyDiagonalIso G n hn).inv ≫
      ((singularHomologyFunctor _ n).obj G).map f ≫ (sphereHomologyDiagonalIso G n hn).hom =
      reducedSphereDegreeEndomorphism G n f := by
  let e := reducedSingularHomologyFunctorIso AddCommGrpCat.{0} G n hn
  change ((reducedSphereHomologyIso G n).inv ≫ e.hom.app _) ≫ _ ≫
    e.inv.app _ ≫ (reducedSphereHomologyIso G n).hom = _
  rw [Category.assoc, ← e.hom.naturality_assoc f, ← Category.assoc (e.hom.app _),
    Iso.hom_inv_id_app, Category.id_comp]
  rfl

/-- **The degree of a sphere map is the sum of its local degrees over a finite fiber.**
Let $n>0$, $f:S^n\to S^n$ be continuous, and $y\in S^n$ have finite inverse image. With any
abelian coefficient group $G$, the degree endomorphism on $G$ induced by $f$ on top homology
is the sum of the local degree endomorphisms at the points of $f^{-1}(y)$. With integer
coefficients this gives $\deg f=\sum_{f(x)=y}\deg_x f$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.30, p. 136, for the integer local degree sum.
The endomorphism identity with arbitrary abelian coefficients is derived here. -/
theorem sphereDegree_eq_sum_localDegrees (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (y : TopCat.sphere.{0} n)
    [Fintype (f ⁻¹' {y} : Set (TopCat.sphere n))] : reducedSphereDegreeEndomorphism G n f =
      ∑ x : ↥(f ⁻¹' {y}), sphereLocalDegreeEndomorphism G hn f y x := by
  let S := fiberSet f y
  let E := finitePunctureIso S G n
  let Q := (TopPair.ofSubset Sᶜ : TopPair.{0})
  let J : ((singularHomologyFunctor _ n).obj G).obj (sphere' n) ⟶ (rel G n).obj Q :=
    singularHomologyPairQuotientMap _ G Q n
  let a := (sphereHomologyDiagonalIso G n hn).inv ≫ J ≫ E.hom
  let b := E.inv ≫ (rel G n).map (fiberMap f y) ≫ (localOrientation G n hn y).inv
  have loc (i : S) : sphereLocalDegreeEndomorphism G hn f y i =
      a ≫ (biproduct.π (groupsAt G S) i ≫ biproduct.ι (groupsAt G S) i) ≫ b := by
    have ha : a ≫ biproduct.π (groupsAt G S) i = (localOrientation G n hn i.val).hom := by
      dsimp only [a]
      erw [Category.assoc, Category.assoc]
      exact orientation_restrict G hn S i
    change _ = a ≫ (biproduct.π (groupsAt G S) i ≫ biproduct.ι _ i) ≫ b
    rw [Category.assoc (biproduct.π _ i), ← Category.assoc a, ha]
    rfl
  have total : (∑ i : S, sphereLocalDegreeEndomorphism G hn f y i) = a ≫ b := by
    simp_rw [loc, ← comp_sum, ← sum_comp, biproduct.total, Category.id_comp]
  rw [total, ← global_action G hn]
  have nat : J ≫ (rel G n).map (fiberMap f y) = ((singularHomologyFunctor _ n).obj G).map f ≫
      (spherePunctureIso G n hn y).hom := singularHomologyPairQuotientMap_naturality _ G n _
  dsimp only [a, b, localOrientation, Iso.trans_inv, Iso.symm_inv]
  conv_rhs =>
    erw [Category.assoc (sphereHomologyDiagonalIso G n hn).inv, Category.assoc J,
      E.hom_inv_id_assoc, ← Category.assoc J, nat,
      Category.assoc (((singularHomologyFunctor _ n).obj G).map f),
      (spherePunctureIso G n hn y).hom_inv_id_assoc]

theorem sphereDegree_eq_sum_localDegrees_apply (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (y : TopCat.sphere.{0} n)
    [Fintype (f ⁻¹' {y} : Set (TopCat.sphere n))] (g : G) :
    reducedSphereDegreeEndomorphism G n f g =
      ∑ x : ↥(f ⁻¹' {y}), sphereLocalDegreeEndomorphism G hn f y x g := by
  let ev : (G ⟶ G) →+ G :=
    (AddMonoidHom.eval g).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  exact (congrArg ev (sphereDegree_eq_sum_localDegrees G hn f y)).trans (map_sum ev _ _)

end AlgebraicTopology
