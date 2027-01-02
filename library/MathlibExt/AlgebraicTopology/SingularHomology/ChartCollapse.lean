/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import MathlibExt.Topology.Compactification.OnePoint.PartialProperMap
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietoris
import MathlibExt.Topology.Homeomorph.Set

/-!
# Collapsing the exterior of a Euclidean chart

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  Exercise 7, p. 258 (maps to spheres); proof of Corollary A.9, p. 527 (collapse of a ball
  exterior); §2.1, Theorem 2.20, p. 119 (excision). Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology Function
open scoped OnePoint

universe u

namespace AlgebraicTopology.ChartCollapse

variable {X Y : TopCat.{u}}

-- The actual map of pairs, with the support pulled back along the ambient map.
abbrev supportedMap (f : X ⟶ Y) (K : Set Y) :
    TopPair.ofSubset (X := X) (f ⁻¹' K)ᶜ ⟶ TopPair.ofSubset (X := Y) Kᶜ :=
  TopPair.ofHom f (TopCat.subspaceMap f fun _ h => h) rfl

private def cover {T : TopCat.{u}} (K V : Set T) (h : closure K ⊆ interior V) :
    OrderedTwoSetCover where
  X := T
  left := Kᶜ
  right := V
  interior_cover := by
    rw [interior_compl]
    intro x _; by_cases hx : x ∈ closure K
    · exact Or.inr (h hx)
    · exact Or.inl hx

private lemma map_iso (f : X ⟶ Y) (K V : Set Y) (h : closure K ⊆ interior V)
    (he : IsHomeomorph (V.restrictPreimage f)) (G : AddCommGrpCat.{u}) (i : ℤ) :
    IsIso ((relativeSingularHomologyIntFunctor _ G i).map (supportedMap f K)) := by
  have hX : closure (f ⁻¹' K) ⊆ interior (f ⁻¹' V) :=
    (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage f.hom.continuous)).trans
      ((preimage_mono h).trans
        (interior_maximal (preimage_mono interior_subset)
          (isOpen_interior.preimage f.hom.continuous)))
  let C := cover (f ⁻¹' K) (f ⁻¹' V) hX
  let D := cover K V h
  let g : C ⟶ D := { f, left_maps := fun _ hx => hx, right_maps := fun _ hx => hx }
  let e := he.homeomorph _
  let b : ↥((f ⁻¹' K)ᶜ ∩ f ⁻¹' V) ≃ₜ ↥(Kᶜ ∩ V) := e.inter fun _ => Iff.rfl
  let eqv : OrderedTwoSetCover.rightInterPairFunctor.obj C ≅
      OrderedTwoSetCover.rightInterPairFunctor.obj D :=
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo b) (TopCat.isoOfHomeo e) (by ext; rfl)
  let H := singularHomologyIntData AddCommGrpCat.{u} G
  change IsIso ((H.Hₚ i).map (OrderedTwoSetCover.spaceLeftPairFunctor.map g))
  apply (TopPair.HomologyTheoryData.IsExcisive.isIso_map_spaceLeftPairFunctor_map_iff H i g).mp
  have heq : OrderedTwoSetCover.rightInterPairFunctor.map g = eqv.hom := by ext <;> rfl
  rw [heq]; exact ((H.Hₚ i).mapIso eqv).isIso_hom

/-- **Homology of a map that is a homeomorphism near a support.**
Let $f:X\to Y$ be continuous and $K,V\subseteq Y$ with $\overline K\subseteq\operatorname{int}V$;
neither $K$ closed nor $V$ open is required. If $f^{-1}(V)\to V$ is a homeomorphism, the map
of pairs induced by $f$ gives an isomorphism
$H_i(X,X\setminus f^{-1}(K);G)\to H_i(Y,Y\setminus K;G)$ for every abelian group $G$ and
nonnegative degree $i$. The case $K\subseteq V$ with $K$ closed and $V$ open is a special case.
The map need not be injective away from the indicated sets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Theorem 2.20, p. 119, for excision with integer coefficients; §2.2,
p. 153, extends the results of §2.1 to abelian coefficient groups. The comparison for a map
that is a homeomorphism over a neighborhood of the support is derived here. -/
theorem isIso_supportedMap (f : X ⟶ Y) (K V : Set Y) (h : closure K ⊆ interior V)
    (he : IsHomeomorph (V.restrictPreimage f)) (G : AddCommGrpCat.{u}) (i : ℕ) :
    IsIso ((relativeSingularHomologyFunctor _ G i).map (supportedMap f K)) :=
  (NatIso.isIso_map_iff (relativeSingularHomologyNatToIntIso _ G i) _).mp
    (map_iso f K V h he G i)

section Collapse

variable {M V S : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace V] [TopologicalSpace S]
variable {U : Set M} (ho : IsOpen U) (e : U ≃ₜ V) (b : OnePoint V ≃ₜ S)

/-- **Collapse of the exterior of an open chart.**
Let $U$ be open in a Hausdorff space $M$, let $e:U\to V$ be a homeomorphism and identify the
one-point extension of $V$ with $S$ by a homeomorphism $b$. The chart collapse $q:M\to S$
is continuous, sends $x\in U$ to $b(e(x))$, and sends every point outside $U$ to $b(\infty)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Corollary A.9, p. 527, for collapsing the exterior of an open ball
in a compact manifold to a point of a sphere. The general chart map is derived here. -/
def collapse : C(M, S) :=
  let P := PointedOnePointMap.ofOpenProperMap U ho (⟨e, e.continuous⟩ : C(U, V)) e.isProperMap
  (⟨b, b.continuous⟩ : C(OnePoint V, S)).comp (P.extension.comp ⟨_, OnePoint.continuous_coe⟩)

lemma collapse_inside (x : U) : collapse ho e b x.val = b (e x : OnePoint V) :=
  congrArg b (PointedOnePointMap.ofOpenProperMap_extension_coe U ho
    ⟨e, e.continuous⟩ e.isProperMap x)

lemma collapse_outside {x : M} (hx : x ∉ U) : collapse ho e b x = b ∞ :=
  congrArg b (PointedOnePointMap.ofOpenProperMap_extension_of_notMem U ho
    ⟨e, e.continuous⟩ e.isProperMap x hx)

lemma preimage_finite (x : U) : (collapse ho e b) ⁻¹' {b (e x : OnePoint V)} = {x.val} := by
  ext y; change collapse ho e b y = b (e x : OnePoint V) ↔ y = x.val
  constructor
  · intro hy; by_cases h : y ∈ U
    · rw [collapse_inside ho e b ⟨y, h⟩] at hy
      exact congrArg Subtype.val (e.injective (OnePoint.coe_injective (b.injective hy)))
    · rw [collapse_outside ho e b h] at hy
      exact (OnePoint.coe_ne_infty _ (b.injective hy).symm).elim
  · rintro rfl; exact collapse_inside ho e b x

private lemma away (b : OnePoint V ≃ₜ S) : IsOpen ({b ∞}ᶜ : Set S) := by
  have eq : ({b ∞}ᶜ : Set S) = b.symm ⁻¹' ({∞}ᶜ : Set (OnePoint V)) := by
    ext z; exact b.symm_apply_eq.not.symm
  rw [eq]; exact OnePoint.isClosed_infty.isOpen_compl.preimage b.symm.continuous

private def awayEquiv : U ≃ₜ ↥({b ∞}ᶜ : Set S) :=
  e.trans (OnePoint.finitePartHomeomorph.trans
    (b.subtype (p := fun z => z ≠ ∞) (q := fun z => z ≠ b ∞) (fun _ => b.injective.ne_iff.symm)))

private lemma homeomorph_away :
    IsHomeomorph (({b ∞}ᶜ : Set S).restrictPreimage (collapse ho e b)) := by
  have hu : (collapse ho e b) ⁻¹' ({b ∞}ᶜ : Set S) = U := by
    ext x; change collapse ho e b x ≠ b ∞ ↔ x ∈ U
    constructor
    · intro h; exact by_contra fun hn => h (collapse_outside ho e b hn)
    · intro h; rw [collapse_inside ho e b ⟨x, h⟩]; exact b.injective.ne (OnePoint.coe_ne_infty _)
  let E := (Homeomorph.setCongr hu).trans (awayEquiv e b)
  have eq : ({b ∞}ᶜ : Set S).restrictPreimage (collapse ho e b) = E := by
    funext x; apply Subtype.ext
    exact collapse_inside ho e b ⟨x.val, (Set.ext_iff.mp hu x.val).mp x.property⟩
  rw [eq]; exact E.isHomeomorph

/-- **The chart collapse as a quotient map.**
For a compact Hausdorff space $M$ with a proper open subset $U$ homeomorphic to $V$, and a
space $S$ identified with the one-point extension of $V$, the chart collapse from $M$ to $S$
is a quotient map. No separation assumption on $S$ is needed: $V$ is locally compact
Hausdorff, so $S$ is automatically Hausdorff.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Corollary A.9, p. 527, for the open ball in a compact manifold. The
general compact Hausdorff version is derived here. -/
theorem isQuotientMap_collapse [CompactSpace M] (hne : Uᶜ.Nonempty) :
    IsQuotientMap (collapse ho e b) := by
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  have : LocallyCompactSpace V := e.symm.isOpenEmbedding.locallyCompactSpace
  have : T2Space V := e.symm.isEmbedding.t2Space
  have : T2Space S := b.symm.isEmbedding.t2Space
  apply IsQuotientMap.of_surjective_continuous _ (collapse ho e b).continuous
  intro y; obtain ⟨z, rfl⟩ := b.surjective y
  cases z using OnePoint.rec with
  | infty => obtain ⟨x, hx⟩ := hne; exact ⟨x, collapse_outside ho e b hx⟩
  | coe v =>
    use (e.symm v).val
    rw [collapse_inside, e.apply_symm_apply]

end Collapse

variable {M S : TopCat.{u}} {V : Type u} [TopologicalSpace V] [T2Space M]
variable {U : Set M} (ho : IsOpen U) (e : U ≃ₜ V) (b : OnePoint V ≃ₜ S)

/-- **Homology preserved by collapsing outside a chart.**
Let $q:M\to S$ collapse the exterior of an open chart in a Hausdorff space, with the chart
identified with $V$ and the target with its one-point extension. If $K$ is closed in $S$ and
omits the added point, then $q$ induces an isomorphism from $H_i(M,M\setminus q^{-1}(K);G)$
to $H_i(S,S\setminus K;G)$ for every $i\ge0$ and every abelian group $G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Corollary A.9, p. 527, for the collapse of the exterior of an open
ball in a closed manifold onto the added point of a sphere. The result for a general chart
and its effect on homology with closed support are derived here. -/
theorem isIso_collapse (K : Set S) (hc : IsClosed K) (hk : b ∞ ∉ K) (G : AddCommGrpCat.{u})
    (i : ℕ) : IsIso ((relativeSingularHomologyFunctor _ G i).map
      (supportedMap (X := M) (Y := S) (TopCat.ofHom (collapse ho e b)) K)) := by
  apply isIso_supportedMap _ K {b ∞}ᶜ _ (homeomorph_away ho e b)
  rw [hc.closure_eq, (away b).interior_eq]
  intro y hy he; exact hk (he ▸ hy)

section Sphere

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def sphereModel (n : ℕ) : OnePoint (Model n) ≃ₜ TopCat.sphere.{0} n :=
  (onePointEquivSphereOfFinrankEq (V := Model n) (ι := Fin (n + 1)) (by simp [Model])).trans
    Homeomorph.ulift.symm

variable {Z : TopCat.{0}} [T2Space Z] {W : Set Z} {n : ℕ} (hw : IsOpen W) (chart : W ≃ₜ Model n)

abbrev sphereMap : Z ⟶ TopCat.sphere.{0} n := TopCat.ofHom (collapse hw chart (sphereModel n))

private lemma unit_of_cyclic_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (v : A) (k : A →+ B) (a : A ≃+ ℤ) (h : Bijective (fun m : ℤ => m • k v)) :
    a v = 1 ∨ a v = -1 := by
  let q := AddEquiv.ofBijective (zmultiplesHom B (k v)) h
  let d := q.symm.toAddMonoidHom.comp (k.comp a.symm.toAddMonoidHom)
  have hq : q 1 = k v := one_zsmul _
  have h1 : d (a v) = 1 := by
    change q.symm (k (a.symm (a v))) = 1
    rw [a.symm_apply_apply, ← hq, q.symm_apply_apply]
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := d 1)
  have h2 : d (a v) = a v * d 1 := by
    simpa [zsmul_eq_mul] using d.map_zsmul (a v) (1 : ℤ)
  exact h2.symm.trans h1

local notation "ZC" => AddCommGrpCat.of ℤ

/-- **A locally generating class maps to a sphere generator.**
Suppose a Hausdorff space $M$ contains an open chart homeomorphic to $\mathbb R^n$, $n>0$.
If the image of $c\in H_n(M;\mathbb Z)$ at one chart point freely generates its local homology,
then the chart collapse sends $c$ to a generator of $H_n(S^n;\mathbb Z)$. In the fixed sphere
coordinate its image is $1$ or $-1$. No compactness or orientability assumption away from the
chart point is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Exercise 7, p. 258, where a degree-one map from a closed connected
orientable manifold to a sphere is posed as an exercise. The assertion for a specific chart
collapse and a class with a prescribed local generator property is derived here. -/
theorem sphereMap_generator (hn : n ≠ 0) (x : W)
    (c : ((singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj ZC).obj Z)
    (hc : Bijective (fun m : ℤ => m • singularHomologyPairQuotientMap _ ZC
      (TopPair.ofSubset (X := Z) ({x.val}ᶜ : Set Z)) n c)) :
    let H := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj ZC
    let a := (sphereHomologyDiagonalIso ZC n hn).hom (H.map (sphereMap hw chart) c)
    a = (1 : ℤ) ∨ a = (-1 : ℤ) := by
  let H := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj ZC
  let f := sphereMap hw chart
  let b := sphereModel n
  let y := b (chart x : OnePoint (Model n))
  let p := supportedMap f {y}
  let F := relativeSingularHomologyFunctor AddCommGrpCat.{0} ZC n
  have hpre : f ⁻¹' {y} = {x.val} := preimage_finite hw chart b x
  let js := singularHomologyPairQuotientMap _ ZC (TopPair.ofSubset (X := Z) (f ⁻¹' {y})ᶜ) n
  let jt := singularHomologyPairQuotientMap _ ZC (TopPair.ofSubset (X := TopCat.sphere n) {y}ᶜ) n
  have hs : Bijective (fun m : ℤ => m • js c) := by dsimp only [js]; rwa [hpre]
  have : T1Space (TopCat.sphere.{0} n) :=
    inferInstanceAs (T1Space (ULift.{0} (Metric.sphere (0 : Model (n + 1)) 1)))
  have hi : IsIso (F.map p) := isIso_collapse hw chart b {y} isClosed_singleton
    (fun h => OnePoint.coe_ne_infty (chart x) (b.injective h).symm) ZC n
  have nat : F.map p (js c) = jt (H.map f c) :=
    ConcreteCategory.congr_hom (singularHomologyPairQuotientMap_naturality _ ZC n p) c
  apply unit_of_cyclic_image (H.map f c) jt.hom
    (sphereHomologyDiagonalIso ZC n hn).addCommGroupIsoToAddEquiv
  have eq : (fun m : ℤ => m • jt (H.map f c)) = (F.map p) ∘ (fun m : ℤ => m • js c) := by
    funext m; change _ = (F.map p).hom (m • js c)
    rw [map_zsmul, nat]
  exact (congrArg Bijective eq).mpr ((asIso (F.map p)).addCommGroupIsoToAddEquiv.bijective.comp hs)

end Sphere

end AlgebraicTopology.ChartCollapse
