/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.Topology.Category.TopCat.Subspace
import MathlibExt.Topology.Sphere.StandardCover

/-!
# Cellular chains from successive skeleta

In the cellular chain complex the group in degree $n$ is the relative homology of two
successive skeleta in that degree. The differential is the pair boundary followed by the
next quotient. At the bottom of the filtration the previous skeleton is empty, not the
zero-skeleton again.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.2,
  Lemma 2.34(a), pp. 137–138, and the cellular complex before Theorem 2.35, p. 139;
  “Homology with Coefficients”, p. 153, and §3.B, pp. 270–271 (cellular maps).
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Topology Set

universe u

namespace AlgebraicTopology

variable (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]

/-- **The pair of successive CW skeleta.** For a Hausdorff CW complex $X$ and $n\ge 0$,
this is the inclusion $X^{n-1}\hookrightarrow X^n$, where $X^{-1}=\varnothing$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(a), pp. 137–138. -/
@[expose] def cellularSkeletonPair (n : ℕ) : TopPair.{u} :=
  let h : (CWComplex.skeletonLT (univ : Set X) n : Set X) ⊆
      CWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) :=
    CWComplex.skeletonLT_mono (ENat.natCast_le_natCast.mpr (Nat.le_succ n))
  TopPair.of (TopCat.subspaceInclOfSubset h) (IsEmbedding.inclusion h)

variable (G : AddCommGrpCat.{u})

/-- **The cellular boundary from the pair sequence.** For a Hausdorff CW complex $X$,
an abelian coefficient group $G$ and $n\ge0$, the differential from degree $n+1$ to degree
$n$ sends $H_{n+1}(X^{n+1},X^n;G)$ to $H_n(X^n,X^{n-1};G)$ by the connecting map into
$H_n(X^n;G)$ followed by the map to relative homology. Here $X^{-1}=\varnothing$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, construction before Theorem 2.35, p. 139, and pp. 153–154. -/
def cellularSkeletalBoundary (n : ℕ) :
    (relativeSingularHomologyFunctor _ G (n + 1)).obj (cellularSkeletonPair X (n + 1)) ⟶
      (relativeSingularHomologyFunctor _ G n).obj (cellularSkeletonPair X n) :=
  (relativeSingularBoundary _ G n).app (cellularSkeletonPair X (n + 1)) ≫
    singularHomologyPairQuotientMap _ G (cellularSkeletonPair X n) n

theorem cellularSkeletalBoundary_comp (n : ℕ) :
    cellularSkeletalBoundary X G (n + 1) ≫ cellularSkeletalBoundary X G n = 0 := by
  let P := cellularSkeletonPair X (n + 1)
  have hz : singularHomologyPairQuotientMap _ G P (n + 1) ≫ (relativeSingularBoundary _ G n).app P =
      0 := (singularPairShortComplex_shortExact _ G P).comp_δ _ _ rfl
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hz).trans zero_comp))).trans comp_zero

/-- **The cellular chain complex of successive skeleta.** Let $X$ be a Hausdorff CW complex
and $G$ an abelian group. Its degree-$n$ chain group is $H_n(X^n,X^{n-1};G)$ for $n\ge0$,
with the empty space in place of $X^{-1}$. Its differential is the pair boundary followed
by passage to relative homology, and two consecutive differentials compose to zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 139 (cellular complex) and pp. 153–154 (coefficients). -/
@[expose] def cellularSkeletalChainComplex : ChainComplex AddCommGrpCat.{u} ℕ :=
  ChainComplex.of (fun n => (relativeSingularHomologyFunctor _ G n).obj (cellularSkeletonPair X n))
    (cellularSkeletalBoundary X G) (cellularSkeletalBoundary_comp X G)

@[simp]
theorem cellularSkeletalChainComplex_d (n : ℕ) : (cellularSkeletalChainComplex X G).d (n + 1) n =
    cellularSkeletalBoundary X G n :=
  ChainComplex.of_d
    (fun k => (relativeSingularHomologyFunctor _ G k).obj (cellularSkeletonPair X k))
    (cellularSkeletalBoundary X G) n

private abbrev stage (k : ℕ) : Set X := CWComplex.skeletonLT (univ : Set X) k

private def verticesEquiv : RelCWComplex.cell (univ : Set X) 0 ≃ stage X 1 := by
  let v (a : RelCWComplex.cell (univ : Set X) 0) : X := RelCWComplex.map 0 a ![]
  have mem (a : RelCWComplex.cell (univ : Set X) 0) : v a ∈ stage X 1 := by
    change v a ∈ CWComplex.skeleton (univ : Set X) 0
    apply CWComplex.mem_skeleton_iff.mpr
    refine ⟨0, by simp, a, ?_⟩
    rw [CWComplex.openCell_zero_eq_singleton]
    exact mem_singleton _
  refine Equiv.ofBijective (fun a => (⟨v a, mem a⟩ : stage X 1)) ⟨?_, ?_⟩
  · intro a b h
    exact CWComplex.injective_map_zero _ (congrArg Subtype.val h)
  · intro x
    obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeleton_iff.mp (show x.val ∈
      CWComplex.skeleton (univ : Set X) 0 from x.property)
    have : m = 0 := Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.mp hm)
    subst m
    exact ⟨j, Subtype.ext (CWComplex.openCell_zero_eq_singleton (j := j) ▸ hj).symm⟩

private lemma verticesDiscrete : DiscreteTopology (stage X 1) := by
  apply discreteTopology_iff_forall_isClosed.mpr
  intro s
  let A : Set X := Subtype.val '' s
  have h : IsClosed A := by
    apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := univ)
      (subset_univ A)
    intro n hn j
    exact Or.inl ((CWComplex.disjoint_skeletonLT_openCell (C := (univ : Set X))
      (j := j) (show (1 : ℕ∞) ≤ n from ENat.natCast_le_natCast.mpr hn)).mono_left (by
        rintro _ ⟨x, _, rfl⟩; exact x.property))
  have h' : IsClosed ((Subtype.val : stage X 1 → X) ⁻¹' A) := h.preimage continuous_subtype_val
  exact (preimage_image_eq s Subtype.val_injective) ▸ h'

private lemma zeroPairEmpty : IsEmpty (cellularSkeletonPair X 0).snd := by
  change IsEmpty (stage X 0)
  exact ⟨fun x => (show x.val ∈ (∅ : Set X) from
    CWComplex.skeletonLT_zero_eq_empty (C := (univ : Set X)) ▸ x.property).elim⟩

/-- **Cellular zero-chains have one coefficient summand per vertex.** For a Hausdorff CW complex
$X$ and an abelian group $G$, the cellular chain group in degree zero is isomorphic to the
direct sum of one copy of $G$ for each zero-cell. In particular no base vertex is removed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, case $n=0$ of Lemma 2.34(a), pp. 137–138, and pp. 153–154 for
coefficients. -/
def cellularSkeletalZeroIso : (cellularSkeletalChainComplex X G).X 0 ≅
    ∐ fun _ : RelCWComplex.cell (univ : Set X) 0 => G := by
  let P := cellularSkeletonPair X 0
  have : IsEmpty P.snd := zeroPairEmpty X
  have : DiscreteTopology (stage X 1) := verticesDiscrete X
  let e : ZerothHomotopy (stage X 1) ≃ RelCWComplex.cell (univ : Set X) 0 :=
    zerothHomotopyDiscreteEquiv.trans (verticesEquiv X).symm
  exact (singularHomologyEmptyPairObjIso _ G P 0).symm ≪≫ P.fst.singularHomology₀Iso G ≪≫
    (sigmaConst.obj G).mapIso e.toIso

/-- **Positive homology vanishes on the zero-skeleton.** For a Hausdorff CW complex $X$, an
abelian group $G$ and $k>0$, the relative group $H_k(X^0,\varnothing;G)$ is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, case $n=0$ of Lemma 2.34(a,b), pp. 137–138, and p. 153 for
coefficients. -/
theorem isZero_cellularSkeletonPair_zero_succ (k : ℕ) :
    IsZero ((relativeSingularHomologyFunctor _ G (k + 1)).obj (cellularSkeletonPair X 0)) := by
  let P := cellularSkeletonPair X 0
  have : IsEmpty P.snd := zeroPairEmpty X
  have : DiscreteTopology P.fst := verticesDiscrete X
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ (k + 1) G P.fst
    (Nat.succ_ne_zero k)).of_iso (singularHomologyEmptyPairObjIso _ G P (k + 1)).symm

section Maps

variable {X} {Y : TopCat.{u}} [T2Space Y] [CWComplex (univ : Set Y)]
variable (f : X ⟶ Y) (hf : ∀ k : ℕ, MapsTo f (CWComplex.skeletonLT (univ : Set X) k : Set X)
  (CWComplex.skeletonLT (univ : Set Y) k : Set Y))

/-- **A cellular map on adjacent skeleta.** A continuous map $f:X\to Y$ of Hausdorff CW
complexes preserving the skeleta gives a map $(X^n,X^{n-1})\to(Y^n,Y^{n-1})$ by restriction
for each $n\ge0$, including the empty subspaces at $n=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.B, before Lemma 3B.2, p. 270. -/
@[expose] def cellularSkeletonPairMap (n : ℕ) :
    cellularSkeletonPair X n ⟶ cellularSkeletonPair Y n :=
  TopPair.ofHom (TopCat.subspaceMap f (hf (n + 1))) (TopCat.subspaceMap f (hf n)) (by ext; rfl)

private lemma paste {C : Type*} [Category C] {A B D A' B' D' : C}
    {i : A ⟶ B} {j : B ⟶ D} {i' : A' ⟶ B'} {j' : B' ⟶ D'}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} (hi : a ≫ i' = i ≫ b) (hj : b ≫ j' = j ≫ d) :
    a ≫ i' ≫ j' = (i ≫ j) ≫ d := by rw [← Category.assoc, hi, Category.assoc, hj, Category.assoc]

/-- **The chain map induced by a cellular map.** Let $f:X\to Y$ be a continuous map of
Hausdorff CW complexes that takes every skeleton into the corresponding skeleton, and let
$G$ be an abelian group. The maps induced by $f$ on the relative homology of successive
skeleta commute with the cellular boundaries and define a chain map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.B, pp. 270–271, and §2.2, p. 153 for coefficients. -/
def cellularSkeletalChainMap :
    cellularSkeletalChainComplex X G ⟶ cellularSkeletalChainComplex Y G :=
  ChainComplex.ofHom (fun n => (relativeSingularHomologyFunctor _ G n).map
    (cellularSkeletonPairMap f hf n)) fun n => by
      rw [cellularSkeletalChainComplex_d, cellularSkeletalChainComplex_d]
      exact paste ((relativeSingularBoundary _ G n).naturality (cellularSkeletonPairMap f hf (n+1)))
        (singularHomologyPairQuotientMap_naturality _ G n (cellularSkeletonPairMap f hf n)).symm

@[simp]
theorem cellularSkeletalChainMap_f (n : ℕ) : (cellularSkeletalChainMap G f hf).f n =
    (relativeSingularHomologyFunctor _ G n).map (cellularSkeletonPairMap f hf n) := by
  unfold cellularSkeletalChainMap
  rfl

@[simp]
theorem cellularSkeletalChainMap_id :
    cellularSkeletalChainMap G (𝟙 X) (fun _ _ hx => hx) = 𝟙 (cellularSkeletalChainComplex X G) := by
  apply HomologicalComplex.hom_ext
  intro n
  erw [cellularSkeletalChainMap_f]
  have h : cellularSkeletonPairMap (𝟙 X) (fun _ _ hx => hx) n = 𝟙 (cellularSkeletonPair X n) := by
    ext <;> rfl
  exact (congrArg (relativeSingularHomologyFunctor _ G n).map h).trans
    ((relativeSingularHomologyFunctor _ G n).map_id (cellularSkeletonPair X n))

variable {Z : TopCat.{u}} [T2Space Z] [CWComplex (univ : Set Z)]

theorem cellularSkeletalChainMap_comp (g : Y ⟶ Z)
    (hg : ∀ k : ℕ, MapsTo g (CWComplex.skeletonLT (univ : Set Y) k : Set Y)
      (CWComplex.skeletonLT (univ : Set Z) k : Set Z)) :
    cellularSkeletalChainMap G (f ≫ g) (fun k => (hg k).comp (hf k)) =
      cellularSkeletalChainMap G f hf ≫ cellularSkeletalChainMap G g hg := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, cellularSkeletalChainMap_f, cellularSkeletalChainMap_f,
    cellularSkeletalChainMap_f]
  have h : cellularSkeletonPairMap (f ≫ g) (fun k => (hg k).comp (hf k)) n =
      cellularSkeletonPairMap f hf n ≫ cellularSkeletonPairMap g hg n := by ext <;> rfl
  exact (congrArg (relativeSingularHomologyFunctor _ G n).map h).trans (Functor.map_comp _ _ _)

end Maps

end AlgebraicTopology
