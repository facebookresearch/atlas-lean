/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Angles between resolution cones at a tritomy

Dissimilarity maps on the leaf set $[n]$ are vectors indexed by the unordered pairs of distinct
leaves, with the Euclidean inner product (`DissimilaritySpace`). The block, partition and split
pseudometrics are `blockDelta`, `partitionDelta` and `splitDelta`. For a family $G$ of
dissimilarity maps and a dissimilarity map $v$, `resolutionRay G v` is the component of $v$
orthogonal to the span of $G$, and `resolutionAngle G v w` is the angle between two such
components. A tritomy of a ranked rooted tree is described through a family of partitions with
the properties of the tree's chain of partitions (`EquidistantTritomy`), and a tritomy of an
unrooted tree through a family of splits with the properties of the tree's splits
(`UnrootedTritomy`).

## Main results

* `EquidistantTritomy.resolutionRay_equidistant`: the explicit component $p_{AB}$.
* `EquidistantTritomy.resolutionAngle_equidistant`: the angle between the resolution cones
  joining $C$ with $A$ and with $B$ is $\arccos(-c / \sqrt{(a + c)(b + c)})$.
* `EquidistantTritomy.finrank_span_resolutionRay_equidistant`: the three components span a plane.
* `EquidistantTritomy.resolutionAngles_equidistant_eq_iff` and
  `EquidistantTritomy.resolutionAngles_equidistant_of_card_eq`: the three angles are equal if and
  only if $a = b = c$, and they are then $2\pi/3$.
* `UnrootedTritomy.resolutionRay_unrooted`: the explicit component for the split
  $A \cup B \mid C \cup D$.
* `UnrootedTritomy.resolutionAngle_unrooted`: the angle between the resolution cones of the splits
  $A \cup B \mid C \cup D$ and $A \cup C \mid B \cup D$ is
  $\arccos(-(bc + ad) / \sqrt{(a + b)(a + c)(b + d)(c + d)})$.
* `UnrootedTritomy.finrank_span_resolutionRay_unrooted`: the three components span a plane.
* `UnrootedTritomy.resolutionAngles_unrooted_of_card_eq_one`: for block sizes $(a, 1, 1, 1)$ the
  three angles are $2\pi/3$.

## Not covered

The module defines pseudometrics and orthogonal components, not cones of tree metrics, and does not
state these facts from [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a
polytomy*][davidson2013polytomy]: the tree metrics compatible with a phylogenetic tree form a
simplicial cone whose extreme rays are the split pseudometrics of the tree's edges (Proposition 2.2,
p. 3); the equidistant tree metrics compatible with a maximal chain of partitions form a simplicial
cone whose extreme rays are the pseudometrics of the chain's partitions other than the one-block
partition (Proposition 2.4, p. 4); the cone $C_T$ of a tree $T$ with a single tritomy is the
intersection of the cones of its three binary resolutions and has dimension one less than each, and
around a generic point of $C_T$ the space of tree metrics is locally a product
$\mathbb R^k \times K_T$ with $k = \dim C_T$ (§3, p. 5). The angle is defined directly through the
orthogonal components.

## References

* [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
  (§§2–3)][davidson2013polytomy]
-/

public section

namespace Domains.Biology.Phylogenetics.TritomyResolutionAngles

open Finset InnerProductGeometry
open scoped InnerProductSpace

variable {n : ℕ}

/-- The ambient space of dissimilarity maps on the leaf set $[n]$: all real vectors indexed by the
unordered pairs of distinct leaves, with the Euclidean inner product
$\langle u, v \rangle = \sum_{\{i, j\}} u_{ij} v_{ij}$ (one term for each unordered pair). The
dissimilarity maps are its vectors with nonnegative entries; the module works in the whole space.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy* (§2,
p. 3, and, for the inner product, proof of Lemma 3.3, p. 8)][davidson2013polytomy]. -/
abbrev DissimilaritySpace (n : ℕ) : Type := EuclideanSpace ℝ {z : Sym2 (Fin n) // ¬z.IsDiag}

/-- The indicator vector of a set $s$ of unordered pairs of distinct leaves of $[n]$: the
dissimilarity map equal to $1$ on the pairs in $s$ and to $0$ on the other pairs.

Source: derived here. -/
noncomputable def pairIndicator (s : Finset {z : Sym2 (Fin n) // ¬z.IsDiag}) :
    DissimilaritySpace n :=
  WithLp.toLp 2 fun z => if z ∈ s then 1 else 0

theorem pairIndicator_apply (s : Finset {z : Sym2 (Fin n) // ¬z.IsDiag})
    (z : {z : Sym2 (Fin n) // ¬z.IsDiag}) :
    pairIndicator s z = if z ∈ s then 1 else 0 := by
  rw [pairIndicator]

/-- For sets of leaves $A, B \subseteq [n]$, the set of unordered pairs $\{i, j\}$ of distinct
leaves with $i \in A$ and $j \in B$.

Source: derived here. -/
def crossPairs (A B : Finset (Fin n)) : Finset {z : Sym2 (Fin n) // ¬z.IsDiag} :=
  univ.filter fun z => ∃ a ∈ A, ∃ b ∈ B, z.1 = s(a, b)

theorem mem_crossPairs {A B : Finset (Fin n)} {z : {z : Sym2 (Fin n) // ¬z.IsDiag}} :
    z ∈ crossPairs A B ↔ ∃ a ∈ A, ∃ b ∈ B, z.1 = s(a, b) := by
  simp [crossPairs]

theorem inner_pairIndicator_left (s : Finset {z : Sym2 (Fin n) // ¬z.IsDiag})
    (v : DissimilaritySpace n) :
    ⟪pairIndicator s, v⟫_ℝ = ∑ z ∈ s, v z := by
  simp [PiLp.inner_apply, pairIndicator_apply, Finset.sum_ite_mem]

theorem inner_pairIndicator_pairIndicator (s t : Finset {z : Sym2 (Fin n) // ¬z.IsDiag}) :
    ⟪pairIndicator s, pairIndicator t⟫_ℝ = #(s ∩ t) := by
  rw [inner_pairIndicator_left]
  simp [pairIndicator_apply]

theorem card_crossPairs {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    #(crossPairs A B) = #A * #B := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p hp => ⟨s(p.1, p.2), ?_⟩) ?_ ?_ ?_
  · rw [Finset.mem_product] at hp
    rw [Sym2.mk_isDiag_iff]
    rintro h
    exact Finset.disjoint_left.mp hAB hp.1 (h ▸ hp.2)
  · intro p hp
    rw [Finset.mem_product] at hp
    exact mem_crossPairs.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · intro p hp q hq h
    rw [Finset.mem_product] at hp hq
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hq.2) (Finset.disjoint_left.mp hAB hp.1)
  · intro z hz
    obtain ⟨a, ha, b, hb, hz⟩ := mem_crossPairs.mp hz
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, Subtype.ext hz.symm⟩

theorem pairIndicator_union {s t : Finset {z : Sym2 (Fin n) // ¬z.IsDiag}} (h : Disjoint s t) :
    pairIndicator (s ∪ t) = pairIndicator s + pairIndicator t := by
  ext z
  simp only [PiLp.add_apply, pairIndicator_apply, Finset.mem_union]
  by_cases hs : z ∈ s
  · simp [hs, Finset.disjoint_left.mp h hs]
  · simp [hs]

theorem mk_mem_crossPairs {A B : Finset (Fin n)} {x y : Fin n} (h : ¬(s(x, y)).IsDiag) :
    (⟨s(x, y), h⟩ : {z : Sym2 (Fin n) // ¬z.IsDiag}) ∈ crossPairs A B ↔
      (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
  rw [mem_crossPairs]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨x, hx, y, hy, rfl⟩
    · exact ⟨y, hy, x, hx, Sym2.eq_swap⟩

theorem crossPairs_comm (A B : Finset (Fin n)) : crossPairs A B = crossPairs B A := by
  ext ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ x y => rw [mk_mem_crossPairs, mk_mem_crossPairs]; tauto

-- Main's `splitMetric` (`SplitDecompositionCanonicalDecompResidueEqZeroOfTreeLike`) is a function
-- of ordered pairs and covers only splits `A | Aᶜ`; the vectors here are indexed by unordered
-- pairs, so that norms count each pair once, and allow disjoint blocks that do not cover `[n]`.
/-- The **block pseudometric** $\delta_{A|B}$ of two sets of leaves $A, B \subseteq [n]$: the
dissimilarity map equal to $1$ on each unordered pair $\{i, j\}$ of distinct leaves with
$i \in A$ and $j \in B$, and to $0$ on every other pair. For a split $A \mid B$ of $[n]$ this is
the split pseudometric.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Definition 2.1, p. 3)][davidson2013polytomy], which defines it for disjoint $A$ and $B$. -/
noncomputable def blockDelta (A B : Finset (Fin n)) : DissimilaritySpace n :=
  pairIndicator (crossPairs A B)

theorem blockDelta_def (A B : Finset (Fin n)) :
    blockDelta A B = pairIndicator (crossPairs A B) := by
  rw [blockDelta]

theorem blockDelta_comm (A B : Finset (Fin n)) : blockDelta A B = blockDelta B A := by
  rw [blockDelta_def, blockDelta_def, crossPairs_comm]

/-- **Norm of a block pseudometric.** For disjoint sets of leaves $A, B \subseteq [n]$, the
squared Euclidean norm of the block pseudometric $\delta_{A|B}$ (equal to $1$ on the unordered
pairs $\{i, j\}$ with $i \in A$, $j \in B$ and to $0$ on the other pairs of distinct leaves) is
$|A|\,|B|$.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(proof of Lemma 3.3, p. 8)][davidson2013polytomy]. -/
theorem norm_blockDelta_sq {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    ‖blockDelta A B‖ ^ 2 = #A * #B := by
  rw [← real_inner_self_eq_norm_sq, blockDelta_def, inner_pairIndicator_pairIndicator,
    Finset.inter_self, card_crossPairs hAB]
  push_cast
  ring

theorem inner_blockDelta_self {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    ⟪blockDelta A B, blockDelta A B⟫_ℝ = #A * #B := by
  rw [real_inner_self_eq_norm_sq, norm_blockDelta_sq hAB]

-- Cross pairs of two pairs of blocks with no common leaf pair are disjoint.
theorem disjoint_crossPairs {A B A' B' : Finset (Fin n)}
    (h₁ : Disjoint A A' ∨ Disjoint B B') (h₂ : Disjoint A B' ∨ Disjoint B A') :
    Disjoint (crossPairs A B) (crossPairs A' B') := by
  rw [Finset.disjoint_left]
  rintro ⟨z, hz⟩ hmem hmem'
  induction z using Sym2.ind with
  | _ x y =>
    rw [mk_mem_crossPairs] at hmem hmem'
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hmem' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
    first
    | exact Finset.disjoint_left.mp h₁ hx hx'
    | exact Finset.disjoint_left.mp h₁ hy hy'
    | exact Finset.disjoint_left.mp h₂ hy hy'
    | exact Finset.disjoint_left.mp h₂ hx hx'

-- Block pseudometrics of two pairs of blocks with no common leaf pair are orthogonal.
theorem inner_blockDelta_eq_zero {A B A' B' : Finset (Fin n)}
    (h₁ : Disjoint A A' ∨ Disjoint B B') (h₂ : Disjoint A B' ∨ Disjoint B A') :
    ⟪blockDelta A B, blockDelta A' B'⟫_ℝ = 0 := by
  rw [blockDelta_def, blockDelta_def, inner_pairIndicator_pairIndicator,
    Finset.disjoint_iff_inter_eq_empty.mp (disjoint_crossPairs h₁ h₂), Finset.card_empty,
    Nat.cast_zero]

/-- For a partition $\pi$ of $[n]$, given as an equivalence relation, the set of unordered pairs
$\{i, j\}$ of distinct leaves lying in different classes of $\pi$.

Source: derived here. -/
noncomputable def separatedPairs (π : Setoid (Fin n)) :
    Finset {z : Sym2 (Fin n) // ¬z.IsDiag} := by
  classical
  exact univ.filter fun z => ∀ a b, z.1 = s(a, b) → ¬π a b

theorem mk_mem_separatedPairs {π : Setoid (Fin n)} {x y : Fin n} (h : ¬(s(x, y)).IsDiag) :
    (⟨s(x, y), h⟩ : {z : Sym2 (Fin n) // ¬z.IsDiag}) ∈ separatedPairs π ↔ ¬π x y := by
  classical
  rw [separatedPairs]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun hall => hall x y rfl
  · intro hxy a b hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact fun hba => hxy (π.symm hba)

/-- The **partition pseudometric** $\delta_\pi$ of a partition $\pi$ of $[n]$, given as an
equivalence relation: the dissimilarity map equal to $1$ on each unordered pair of distinct
leaves in different classes of $\pi$ and to $0$ on each pair in a common class. For the
partition into the blocks $A_1, \dots, A_k$ this is $\delta_{A_1|\cdots|A_k}$.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Definition 2.1, p. 3)][davidson2013polytomy]. -/
noncomputable def partitionDelta (π : Setoid (Fin n)) : DissimilaritySpace n :=
  pairIndicator (separatedPairs π)

theorem partitionDelta_def (π : Setoid (Fin n)) :
    partitionDelta π = pairIndicator (separatedPairs π) := by
  rw [partitionDelta]

/-- The **split pseudometric** $\delta_{S \mid S^c}$ of the split of the leaf set $[n]$ into a
set $S$ and its complement $S^c$: the dissimilarity map equal to $1$ on each unordered pair of
distinct leaves with exactly one leaf in $S$ and to $0$ on the other pairs.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Definition 2.1, p. 3)][davidson2013polytomy]. -/
noncomputable def splitDelta (S : Finset (Fin n)) : DissimilaritySpace n :=
  blockDelta S Sᶜ

theorem splitDelta_def (S : Finset (Fin n)) : splitDelta S = blockDelta S Sᶜ := by
  rw [splitDelta]

theorem splitDelta_compl (S : Finset (Fin n)) : splitDelta Sᶜ = splitDelta S := by
  rw [splitDelta_def, splitDelta_def, compl_compl, blockDelta_comm]

/-! ### Resolution rays and angles -/

/-- The **resolution ray** of a dissimilarity map $v$ over a family $G$ of dissimilarity maps on
$[n]$: the component of $v$ orthogonal to the linear span of $G$. For the extreme rays $G$ of the
cone $C_T$ of a tree $T$ with a single tritomy and the extreme ray $v$ that the cone of a binary
resolution of $T$ adds to them, the nonnegative multiples of this vector form the ray of that
resolution in the fan $K_T$.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(§3, p. 5, Lemma 3.3, p. 7, and §3.2, p. 9)][davidson2013polytomy]. -/
noncomputable def resolutionRay (G : Set (DissimilaritySpace n)) (v : DissimilaritySpace n) :
    DissimilaritySpace n :=
  (Submodule.span ℝ G)ᗮ.starProjection v

theorem resolutionRay_def (G : Set (DissimilaritySpace n)) (v : DissimilaritySpace n) :
    resolutionRay G v = (Submodule.span ℝ G)ᗮ.starProjection v := by
  rw [resolutionRay]

/-- The **angle between two resolution cones**: for a family $G$ of dissimilarity maps on $[n]$
and two dissimilarity maps $v$ and $w$, the angle between the components of $v$ and $w$
orthogonal to the linear span of $G$ (the angle is $\pi / 2$ when one of these components is
zero). For the extreme rays $G$ of the cone $C_T$ of a tree $T$ with a single tritomy and the
extreme rays $v$ and $w$ that the cones of two binary resolutions of $T$ add to them, this is the
angle between the rays of those two cones in the fan $K_T$.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(§3, p. 5, and proof of Theorem 3.5, p. 8)][davidson2013polytomy]. -/
noncomputable def resolutionAngle (G : Set (DissimilaritySpace n))
    (v w : DissimilaritySpace n) : ℝ :=
  angle (resolutionRay G v) (resolutionRay G w)

theorem resolutionAngle_def (G : Set (DissimilaritySpace n)) (v w : DissimilaritySpace n) :
    resolutionAngle G v w = angle (resolutionRay G v) (resolutionRay G w) := by
  rw [resolutionAngle]

-- The resolution ray of `v` over `G` is the vector `q` orthogonal to every member of `G` with
-- `v - q` in the span of `G`.
theorem resolutionRay_eq {G : Set (DissimilaritySpace n)} {v q : DissimilaritySpace n}
    (hq : ∀ g ∈ G, ⟪g, q⟫_ℝ = 0) (hvq : v - q ∈ Submodule.span ℝ G) :
    resolutionRay G v = q := by
  rw [resolutionRay_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg => exact hq g hg
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  · intro w hw
    exact Submodule.inner_right_of_mem_orthogonal hvq hw

/-! ### Equidistant trees -/

/-- A **tritomy in a family of partitions** of $[n]$: a set $K$ of partitions of $[n]$ (given as
equivalence relations) containing two partitions $\sigma$ and $\tau$, together with three
nonempty pairwise disjoint classes $A$, $B$ and $C$ of $\sigma$, such that $\tau$ is obtained
from $\sigma$ by merging $A$, $B$ and $C$ into one class and every member of $K$ refines $\sigma$
or is refined by $\tau$. The chain of partitions of a ranked rooted tree with a single tritomy is
such a family, with $A$, $B$, $C$ the daughter clades of the tritomy and $\sigma$, $\tau$ the
partitions of the chain just below and just above it.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(§3.1, pp. 6–7)][davidson2013polytomy]. -/
structure EquidistantTritomy (n : ℕ) where
  /-- The family $K$ of partitions of $[n]$ of a tritomy in a family of partitions. -/
  K : Set (Setoid (Fin n))
  /-- The partition $\sigma$ of $[n]$ just below a tritomy in a family of partitions, of which
  the daughter clades of the tritomy are classes. -/
  below : Setoid (Fin n)
  /-- The partition $\tau$ of $[n]$ just above a tritomy in a family of partitions, which merges
  the daughter clades of the tritomy into one class. -/
  above : Setoid (Fin n)
  /-- The first daughter clade $A \subseteq [n]$ of a tritomy in a family of partitions. -/
  A : Finset (Fin n)
  /-- The second daughter clade $B \subseteq [n]$ of a tritomy in a family of partitions. -/
  B : Finset (Fin n)
  /-- The third daughter clade $C \subseteq [n]$ of a tritomy in a family of partitions. -/
  C : Finset (Fin n)
  below_mem : below ∈ K
  above_mem : above ∈ K
  A_nonempty : A.Nonempty
  B_nonempty : B.Nonempty
  C_nonempty : C.Nonempty
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_BC : Disjoint B C
  below_A : ∀ x ∈ A, ∀ y, below x y ↔ y ∈ A
  below_B : ∀ x ∈ B, ∀ y, below x y ↔ y ∈ B
  below_C : ∀ x ∈ C, ∀ y, below x y ↔ y ∈ C
  above_iff : ∀ x y, above x y ↔ below x y ∨ (x ∈ A ∪ B ∪ C ∧ y ∈ A ∪ B ∪ C)
  le_below_or_above_le : ∀ π ∈ K, π ≤ below ∨ above ≤ π

/-- For a tritomy $T$ in a family of partitions of $[n]$ (`EquidistantTritomy`), with partition
$\sigma$ just below it, and sets of leaves $X$ and $Y$, the partition $\rho$ **resolves** $T$
by joining $X$ and $Y$ when $\rho$ is $\sigma$ with $X$ and $Y$ merged: two leaves are in a
common class of $\rho$ exactly when they are in a common class of $\sigma$ or both lie in
$X \cup Y$. For two daughter clades $X$ and $Y$ of $T$, adding $\rho$ to the chain of partitions
of a ranked rooted tree with this tritomy gives the chain of its binary resolution $T_{XY}$, in
which $X \cup Y$ is a clade.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(§3.1, pp. 6–7)][davidson2013polytomy]. -/
def EquidistantTritomy.Resolves (T : EquidistantTritomy n) (X Y : Finset (Fin n))
    (ρ : Setoid (Fin n)) : Prop :=
  ∀ x y, ρ x y ↔ T.below x y ∨ (x ∈ X ∪ Y ∧ y ∈ X ∪ Y)

theorem EquidistantTritomy.resolves_iff (T : EquidistantTritomy n) (X Y : Finset (Fin n))
    (ρ : Setoid (Fin n)) :
    T.Resolves X Y ρ ↔ ∀ x y, ρ x y ↔ T.below x y ∨ (x ∈ X ∪ Y ∧ y ∈ X ∪ Y) := by
  rw [EquidistantTritomy.Resolves]

section RootedCore

variable {σ τ ρ π : Setoid (Fin n)} {X Y Z : Finset (Fin n)}

-- Each leaf lies in at most one of three pairwise disjoint sets.
private theorem mem_cases (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (x : Fin n) :
    (x ∈ X ∧ x ∉ Y ∧ x ∉ Z) ∨ (x ∉ X ∧ x ∈ Y ∧ x ∉ Z) ∨ (x ∉ X ∧ x ∉ Y ∧ x ∈ Z) ∨
      (x ∉ X ∧ x ∉ Y ∧ x ∉ Z) := by
  by_cases hx : x ∈ X
  · exact Or.inl ⟨hx, Finset.disjoint_left.mp hXY hx, Finset.disjoint_left.mp hXZ hx⟩
  · by_cases hy : x ∈ Y
    · exact Or.inr (Or.inl ⟨hx, hy, Finset.disjoint_left.mp hYZ hy⟩)
    · by_cases hz : x ∈ Z
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, hz⟩))

private theorem separatedPairs_below (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hσX : ∀ x ∈ X, ∀ y, σ x y ↔ y ∈ X)
    (hσY : ∀ x ∈ Y, ∀ y, σ x y ↔ y ∈ Y) (hσZ : ∀ x ∈ Z, ∀ y, σ x y ↔ y ∈ Z)
    (hτ : ∀ x y, τ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∪ Z ∧ y ∈ X ∪ Y ∪ Z)) :
    separatedPairs σ =
      separatedPairs τ ∪ (crossPairs X Y ∪ (crossPairs X Z ∪ crossPairs Y Z)) := by
  have hσX' : ∀ y ∈ X, ∀ x, σ x y ↔ x ∈ X := fun y hy x => by rw [σ.comm']; exact hσX y hy x
  have hσY' : ∀ y ∈ Y, ∀ x, σ x y ↔ x ∈ Y := fun y hy x => by rw [σ.comm']; exact hσY y hy x
  have hσZ' : ∀ y ∈ Z, ∀ x, σ x y ↔ x ∈ Z := fun y hy x => by rw [σ.comm']; exact hσZ y hy x
  ext ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_union, mk_mem_separatedPairs, mk_mem_crossPairs, hτ]
    rcases mem_cases hXY hXZ hYZ x with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases mem_cases hXY hXZ hYZ y with
      ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
    simp [h1, h2, h3, h4, h5, h6, hσX, hσY, hσZ, hσX', hσY', hσZ']

private theorem separatedPairs_resolves (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hσX : ∀ x ∈ X, ∀ y, σ x y ↔ y ∈ X)
    (hσY : ∀ x ∈ Y, ∀ y, σ x y ↔ y ∈ Y) (hσZ : ∀ x ∈ Z, ∀ y, σ x y ↔ y ∈ Z)
    (hτ : ∀ x y, τ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∪ Z ∧ y ∈ X ∪ Y ∪ Z))
    (hρ : ∀ x y, ρ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∧ y ∈ X ∪ Y)) :
    separatedPairs ρ = separatedPairs τ ∪ (crossPairs X Z ∪ crossPairs Y Z) := by
  have hσX' : ∀ y ∈ X, ∀ x, σ x y ↔ x ∈ X := fun y hy x => by rw [σ.comm']; exact hσX y hy x
  have hσY' : ∀ y ∈ Y, ∀ x, σ x y ↔ x ∈ Y := fun y hy x => by rw [σ.comm']; exact hσY y hy x
  have hσZ' : ∀ y ∈ Z, ∀ x, σ x y ↔ x ∈ Z := fun y hy x => by rw [σ.comm']; exact hσZ y hy x
  ext ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_union, mk_mem_separatedPairs, mk_mem_crossPairs, hτ, hρ]
    rcases mem_cases hXY hXZ hYZ x with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases mem_cases hXY hXZ hYZ y with
      ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
    simp [h1, h2, h3, h4, h5, h6, hσX, hσY, hσZ, hσX', hσY', hσZ']

private theorem inner_partitionDelta_blockDelta_of_le (hπ : π ≤ σ) (hXY : Disjoint X Y)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, ¬σ x y) :
    ⟪partitionDelta π, blockDelta X Y⟫_ℝ = #X * #Y := by
  rw [partitionDelta_def, blockDelta_def, inner_pairIndicator_pairIndicator]
  have : separatedPairs π ∩ crossPairs X Y = crossPairs X Y := by
    refine Finset.inter_eq_right.mpr fun ⟨z, hz⟩ hmem => ?_
    induction z using Sym2.ind with
    | _ x y =>
      rw [mk_mem_crossPairs] at hmem
      rw [mk_mem_separatedPairs]
      intro hxy
      rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hsep x hx y hy (Setoid.le_def.mp hπ hxy)
      · exact hsep y hy x hx (σ.symm (Setoid.le_def.mp hπ hxy))
  rw [this, card_crossPairs hXY]
  push_cast
  ring

private theorem inner_partitionDelta_blockDelta_of_ge (hπ : τ ≤ π)
    (hrel : ∀ x ∈ X, ∀ y ∈ Y, τ x y) :
    ⟪partitionDelta π, blockDelta X Y⟫_ℝ = 0 := by
  rw [partitionDelta_def, blockDelta_def, inner_pairIndicator_pairIndicator]
  norm_cast
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨z, hz⟩ hmem
  induction z using Sym2.ind with
  | _ x y =>
    rw [Finset.mem_inter, mk_mem_crossPairs, mk_mem_separatedPairs] at hmem
    rcases hmem with ⟨hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact hxy (Setoid.le_def.mp hπ (hrel x hx y hy))
    · exact hxy (π.symm (Setoid.le_def.mp hπ (hrel y hy x hx)))

-- The resolution ray of the partition joining `X` and `Y`, with coefficient
-- `c = (|X||Z| + |Y||Z|) / (|X||Y| + |X||Z| + |Y||Z|)`.
private theorem resolutionRay_rooted {K : Set (Setoid (Fin n))} (hσK : σ ∈ K) (hτK : τ ∈ K)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hσX : ∀ x ∈ X, ∀ y, σ x y ↔ y ∈ X) (hσY : ∀ x ∈ Y, ∀ y, σ x y ↔ y ∈ Y)
    (hσZ : ∀ x ∈ Z, ∀ y, σ x y ↔ y ∈ Z)
    (hτ : ∀ x y, τ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∪ Z ∧ y ∈ X ∪ Y ∪ Z))
    (hK : ∀ π ∈ K, π ≤ σ ∨ τ ≤ π)
    (hρ : ∀ x y, ρ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∧ y ∈ X ∪ Y)) :
    resolutionRay (partitionDelta '' K) (partitionDelta ρ) =
      (-(((#X : ℝ) * #Z + #Y * #Z) / (#X * #Y + #X * #Z + #Y * #Z))) • blockDelta X Y +
        (1 - ((#X : ℝ) * #Z + #Y * #Z) / (#X * #Y + #X * #Z + #Y * #Z)) •
          (blockDelta X Z + blockDelta Y Z) := by
  set c : ℝ := ((#X : ℝ) * #Z + #Y * #Z) / (#X * #Y + #X * #Z + #Y * #Z) with hc
  have hx : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have hy : (0 : ℝ) < #Y := by exact_mod_cast hY.card_pos
  have hz : (0 : ℝ) < #Z := by exact_mod_cast hZ.card_pos
  have hS : (0 : ℝ) < #X * #Y + #X * #Z + #Y * #Z := by positivity
  have hcS : c * (#X * #Y + #X * #Z + #Y * #Z) = #X * #Z + #Y * #Z := by
    rw [hc]; field_simp
  have dXY := Finset.disjoint_left.mp hXY
  have dXZ := Finset.disjoint_left.mp hXZ
  have dYZ := Finset.disjoint_left.mp hYZ
  have hτrel : ∀ U V : Finset (Fin n), U ⊆ X ∪ Y ∪ Z → V ⊆ X ∪ Y ∪ Z →
      Disjoint (separatedPairs τ) (crossPairs U V) := by
    intro U V hU hV
    rw [Finset.disjoint_left]
    rintro ⟨z, hz⟩ hmem hmem'
    induction z using Sym2.ind with
    | _ x y =>
      rw [mk_mem_separatedPairs, hτ] at hmem
      rw [mk_mem_crossPairs] at hmem'
      rcases hmem' with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hmem (Or.inr ⟨hU hx, hV hy⟩)
      · exact hmem (Or.inr ⟨hV hx, hU hy⟩)
  have hXs : X ⊆ X ∪ Y ∪ Z := fun x hx => by simp [hx]
  have hYs : Y ⊆ X ∪ Y ∪ Z := fun x hx => by simp [hx]
  have hZs : Z ⊆ X ∪ Y ∪ Z := fun x hx => by simp [hx]
  have hd1 : Disjoint (crossPairs X Z) (crossPairs Y Z) :=
    disjoint_crossPairs (Or.inl hXY) (Or.inl hXZ)
  have hd2 : Disjoint (crossPairs X Y) (crossPairs X Z ∪ crossPairs Y Z) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_crossPairs (Or.inr hYZ) (Or.inl hXZ),
      disjoint_crossPairs (Or.inl hXY) (Or.inl hXZ)⟩
  have hσδ : partitionDelta σ =
      partitionDelta τ + (blockDelta X Y + (blockDelta X Z + blockDelta Y Z)) := by
    rw [partitionDelta_def, partitionDelta_def, separatedPairs_below hXY hXZ hYZ hσX hσY hσZ hτ,
      pairIndicator_union, pairIndicator_union hd2, pairIndicator_union hd1, blockDelta_def,
      blockDelta_def, blockDelta_def]
    exact Finset.disjoint_union_right.mpr ⟨hτrel X Y hXs hYs,
      Finset.disjoint_union_right.mpr ⟨hτrel X Z hXs hZs, hτrel Y Z hYs hZs⟩⟩
  have hρδ : partitionDelta ρ = partitionDelta τ + (blockDelta X Z + blockDelta Y Z) := by
    rw [partitionDelta_def, partitionDelta_def,
      separatedPairs_resolves hXY hXZ hYZ hσX hσY hσZ hτ hρ, pairIndicator_union,
      pairIndicator_union hd1, blockDelta_def, blockDelta_def]
    exact Finset.disjoint_union_right.mpr ⟨hτrel X Z hXs hZs, hτrel Y Z hYs hZs⟩
  refine resolutionRay_eq ?_ ?_
  · rintro _ ⟨π, hπ, rfl⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right]
    rcases hK π hπ with hle | hge
    · have sep : ∀ U V : Finset (Fin n), (∀ u ∈ U, ∀ v, σ u v ↔ v ∈ U) → Disjoint U V →
          ∀ u ∈ U, ∀ v ∈ V, ¬σ u v := fun U V hU hUV u hu v hv h =>
        Finset.disjoint_left.mp hUV ((hU u hu v).mp h) hv
      rw [inner_partitionDelta_blockDelta_of_le hle hXY (sep X Y hσX hXY),
        inner_partitionDelta_blockDelta_of_le hle hXZ (sep X Z hσX hXZ),
        inner_partitionDelta_blockDelta_of_le hle hYZ (sep Y Z hσY hYZ)]
      linear_combination (-1 : ℝ) * hcS
    · have rel : ∀ U V : Finset (Fin n), U ⊆ X ∪ Y ∪ Z → V ⊆ X ∪ Y ∪ Z →
          ∀ u ∈ U, ∀ v ∈ V, τ u v := fun U V hU hV u hu v hv =>
        (hτ u v).mpr (Or.inr ⟨hU hu, hV hv⟩)
      rw [inner_partitionDelta_blockDelta_of_ge hge (rel X Y hXs hYs),
        inner_partitionDelta_blockDelta_of_ge hge (rel X Z hXs hZs),
        inner_partitionDelta_blockDelta_of_ge hge (rel Y Z hYs hZs)]
      ring
  · have hvq : partitionDelta ρ - ((-c) • blockDelta X Y + (1 - c) • (blockDelta X Z +
        blockDelta Y Z)) = (1 - c) • partitionDelta τ + c • partitionDelta σ := by
      rw [hρδ, hσδ]
      module
    rw [hvq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, hτK, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hσK, rfl⟩))

-- An angle whose cosine has numerator `k * s` and squared norms `k * P`, `k * Q`.
private theorem angle_eq_arccos_of_inner {u v : DissimilaritySpace n} {k s P Q : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hQ : 0 < Q) (huv : ⟪u, v⟫_ℝ = k * s) (huu : ⟪u, u⟫_ℝ = k * P)
    (hvv : ⟪v, v⟫_ℝ = k * Q) : angle u v = Real.arccos (s / √(P * Q)) := by
  have hnorm : ‖u‖ * ‖v‖ = k * √(P * Q) := by
    rw [norm_eq_sqrt_real_inner u, norm_eq_sqrt_real_inner v, huu, hvv,
      ← Real.sqrt_mul (by positivity), show k * P * (k * Q) = k ^ 2 * (P * Q) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
  have hPQ : 0 < √(P * Q) := Real.sqrt_pos.mpr (by positivity)
  rw [InnerProductGeometry.angle, huv, hnorm]
  congr 1
  field_simp

-- Three vectors summing to zero, two of which have a positive Gram determinant, span a plane.
private theorem finrank_span_triple {u v w : DissimilaritySpace n} (hw : u + v + w = 0)
    (hgram : 0 < ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2) :
    Module.finrank ℝ (Submodule.span ℝ {u, v, w}) = 2 := by
  have hw' : w = -u - v := by rw [← sub_eq_zero, ← hw]; abel
  have hspan : Submodule.span ℝ ({u, v, w} : Set (DissimilaritySpace n)) =
      Submodule.span ℝ (Set.range ![u, v]) := by
    rw [Matrix.range_cons_cons_empty]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · rw [hw']
        exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
          (Submodule.subset_span (by simp))
    · exact Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto)
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s * ⟪u, u⟫_ℝ + t * ⟪u, v⟫_ℝ = 0 := by
      have := congrArg (fun x => ⟪u, x⟫_ℝ) hst
      simpa [inner_add_right, real_inner_smul_right, real_inner_comm] using this
    have h2 : s * ⟪u, v⟫_ℝ + t * ⟪v, v⟫_ℝ = 0 := by
      have := congrArg (fun x => ⟪v, x⟫_ℝ) hst
      simpa [inner_add_right, real_inner_smul_right, real_inner_comm] using this
    have hs : s * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2) = 0 := by
      linear_combination ⟪v, v⟫_ℝ * h1 - ⟪u, v⟫_ℝ * h2
    have ht : t * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2) = 0 := by
      linear_combination ⟪u, u⟫_ℝ * h2 - ⟪u, v⟫_ℝ * h1
    exact ⟨(mul_eq_zero.mp hs).resolve_right hgram.ne',
      (mul_eq_zero.mp ht).resolve_right hgram.ne'⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

-- For positive `a`, `b`, `c`, the number `-a / √((a + b)(a + c))` lies in `[-1, 1]`.
private theorem neg_div_sqrt_mem {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -1 ≤ -a / √((a + b) * (a + c)) ∧ -a / √((a + b) * (a + c)) ≤ 1 := by
  have hP : 0 < √((a + b) * (a + c)) := Real.sqrt_pos.mpr (by positivity)
  have hle : a ≤ √((a + b) * (a + c)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_pos hb hc, mul_pos ha hb, mul_pos ha hc])
  constructor
  · rw [neg_div, neg_le_neg_iff, div_le_one hP]
    exact hle
  · rw [neg_div]
    have : 0 ≤ a / √((a + b) * (a + c)) := by positivity
    linarith

-- For positive `a`, `b`, `c`: `-a / √((a + b)(a + c)) = -b / √((a + b)(b + c))` iff `a = b`.
private theorem neg_div_sqrt_eq_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -a / √((a + b) * (a + c)) = -b / √((a + b) * (b + c)) ↔ a = b := by
  constructor
  · intro h
    have hP : 0 < (a + b) * (a + c) := by positivity
    have hQ : 0 < (a + b) * (b + c) := by positivity
    have hsq := congrArg (· ^ 2) h
    simp only [div_pow, neg_sq, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le] at hsq
    rw [div_eq_div_iff hP.ne' hQ.ne'] at hsq
    have : (a - b) * ((a + b) * (a * b + a * c + b * c)) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exfalso
      have : 0 < (a + b) * (a * b + a * c + b * c) := by positivity
      linarith
  · rintro rfl
    rfl

-- `arccos (-1/2) = 2 Real.pi / 3`.
private theorem arccos_neg_one_half : Real.arccos (-(1 / 2)) = 2 * Real.pi / 3 := by
  rw [Real.arccos_neg, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
    (by linarith [Real.pi_pos])]
  ring

-- A combination of the three block pseudometrics of three clades.
private noncomputable def comb3 (X Y Z : Finset (Fin n)) (α β γ : ℝ) : DissimilaritySpace n :=
  α • blockDelta X Y + β • blockDelta X Z + γ • blockDelta Y Z

private theorem inner_comb3 (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) :
    ⟪comb3 X Y Z α₁ β₁ γ₁, comb3 X Y Z α₂ β₂ γ₂⟫_ℝ =
      α₁ * α₂ * (#X * #Y) + β₁ * β₂ * (#X * #Z) + γ₁ * γ₂ * (#Y * #Z) := by
  simp only [comb3, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_blockDelta_self hXY, inner_blockDelta_self hXZ, inner_blockDelta_self hYZ]
  simp only [inner_blockDelta_eq_zero, hXY, hXZ, hYZ, hXY.symm, hXZ.symm, hYZ.symm, true_or,
    or_true]
  ring

-- The resolution ray joining `X` and `Y`, in the basis of the three block pseudometrics.
private theorem rayXY_rooted {K : Set (Setoid (Fin n))} {x y z S : ℝ} (hXx : (#X : ℝ) = x)
    (hYy : (#Y : ℝ) = y) (hZz : (#Z : ℝ) = z) (hS : x * y + x * z + y * z = S)
    (hσK : σ ∈ K) (hτK : τ ∈ K) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hσX : ∀ x ∈ X, ∀ y, σ x y ↔ y ∈ X) (hσY : ∀ x ∈ Y, ∀ y, σ x y ↔ y ∈ Y)
    (hσZ : ∀ x ∈ Z, ∀ y, σ x y ↔ y ∈ Z)
    (hτ : ∀ x y, τ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∪ Z ∧ y ∈ X ∪ Y ∪ Z))
    (hK : ∀ π ∈ K, π ≤ σ ∨ τ ≤ π)
    (hρ : ∀ x y, ρ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∧ y ∈ X ∪ Y)) :
    resolutionRay (partitionDelta '' K) (partitionDelta ρ) =
      comb3 X Y Z (-((x * z + y * z) / S)) (x * y / S) (x * y / S) := by
  have hx : (0 : ℝ) < x := hXx ▸ Nat.cast_pos.mpr hX.card_pos
  have hy : (0 : ℝ) < y := hYy ▸ Nat.cast_pos.mpr hY.card_pos
  have hz : (0 : ℝ) < z := hZz ▸ Nat.cast_pos.mpr hZ.card_pos
  have hS0 : 0 < S := hS ▸ by positivity
  have hU : ∀ U : Finset (Fin n), U = X ∪ Y ∪ Z →
      ∀ a b, τ a b ↔ σ a b ∨ (a ∈ U ∧ b ∈ U) := by
    rintro U rfl
    exact hτ
  rw [resolutionRay_rooted hσK hτK hX hY hZ hXY hXZ hYZ hσX hσY hσZ hτ hK hρ, hXx, hYy, hZz,
    hS, show 1 - (x * z + y * z) / S = x * y / S by rw [← hS]; field_simp; ring, comb3]
  module

-- The resolution ray joining `X` and `Z`, in the basis of the three block pseudometrics.
private theorem rayXZ_rooted {K : Set (Setoid (Fin n))} {x y z S : ℝ} (hXx : (#X : ℝ) = x)
    (hYy : (#Y : ℝ) = y) (hZz : (#Z : ℝ) = z) (hS : x * y + x * z + y * z = S)
    (hσK : σ ∈ K) (hτK : τ ∈ K) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hσX : ∀ x ∈ X, ∀ y, σ x y ↔ y ∈ X) (hσY : ∀ x ∈ Y, ∀ y, σ x y ↔ y ∈ Y)
    (hσZ : ∀ x ∈ Z, ∀ y, σ x y ↔ y ∈ Z)
    (hτ : ∀ x y, τ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∪ Z ∧ y ∈ X ∪ Y ∪ Z))
    (hK : ∀ π ∈ K, π ≤ σ ∨ τ ≤ π)
    (hρ : ∀ x y, ρ x y ↔ σ x y ∨ (x ∈ X ∪ Z ∧ y ∈ X ∪ Z)) :
    resolutionRay (partitionDelta '' K) (partitionDelta ρ) =
      comb3 X Y Z (x * z / S) (-(y * (x + z) / S)) (x * z / S) := by
  have hx : (0 : ℝ) < x := hXx ▸ Nat.cast_pos.mpr hX.card_pos
  have hy : (0 : ℝ) < y := hYy ▸ Nat.cast_pos.mpr hY.card_pos
  have hz : (0 : ℝ) < z := hZz ▸ Nat.cast_pos.mpr hZ.card_pos
  have hS0 : 0 < S := hS ▸ by positivity
  have hU : ∀ U : Finset (Fin n), U = X ∪ Y ∪ Z →
      ∀ a b, τ a b ↔ σ a b ∨ (a ∈ U ∧ b ∈ U) := by
    rintro U rfl
    exact hτ
  have hXZY : X ∪ Z ∪ Y = X ∪ Y ∪ Z := by rw [Finset.union_right_comm]
  rw [resolutionRay_rooted hσK hτK hX hZ hY hXZ hXY hYZ.symm hσX hσZ hσY (hU _ hXZY) hK hρ,
    blockDelta_comm Z Y, hXx, hYy, hZz,
    show (x * y + z * y) / (x * z + x * y + z * y) = y * (x + z) / S by
      rw [div_eq_div_iff (by positivity) hS0.ne', ← hS]; ring,
    show 1 - y * (x + z) / S = x * z / S by rw [← hS]; field_simp; ring, comb3]
  module

-- The resolution ray joining `Y` and `Z`, in the basis of the three block pseudometrics.
private theorem rayYZ_rooted {K : Set (Setoid (Fin n))} {x y z S : ℝ} (hXx : (#X : ℝ) = x)
    (hYy : (#Y : ℝ) = y) (hZz : (#Z : ℝ) = z) (hS : x * y + x * z + y * z = S)
    (hσK : σ ∈ K) (hτK : τ ∈ K) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hσX : ∀ x ∈ X, ∀ y, σ x y ↔ y ∈ X) (hσY : ∀ x ∈ Y, ∀ y, σ x y ↔ y ∈ Y)
    (hσZ : ∀ x ∈ Z, ∀ y, σ x y ↔ y ∈ Z)
    (hτ : ∀ x y, τ x y ↔ σ x y ∨ (x ∈ X ∪ Y ∪ Z ∧ y ∈ X ∪ Y ∪ Z))
    (hK : ∀ π ∈ K, π ≤ σ ∨ τ ≤ π)
    (hρ : ∀ x y, ρ x y ↔ σ x y ∨ (x ∈ Y ∪ Z ∧ y ∈ Y ∪ Z)) :
    resolutionRay (partitionDelta '' K) (partitionDelta ρ) =
      comb3 X Y Z (y * z / S) (y * z / S) (-(x * (y + z) / S)) := by
  have hx : (0 : ℝ) < x := hXx ▸ Nat.cast_pos.mpr hX.card_pos
  have hy : (0 : ℝ) < y := hYy ▸ Nat.cast_pos.mpr hY.card_pos
  have hz : (0 : ℝ) < z := hZz ▸ Nat.cast_pos.mpr hZ.card_pos
  have hS0 : 0 < S := hS ▸ by positivity
  have hU : ∀ U : Finset (Fin n), U = X ∪ Y ∪ Z →
      ∀ a b, τ a b ↔ σ a b ∨ (a ∈ U ∧ b ∈ U) := by
    rintro U rfl
    exact hτ
  have hYZX : Y ∪ Z ∪ X = X ∪ Y ∪ Z := by
    rw [Finset.union_comm _ X, ← Finset.union_assoc]
  rw [resolutionRay_rooted hσK hτK hY hZ hX hYZ hXY.symm hXZ.symm hσY hσZ hσX (hU _ hYZX) hK
    hρ, blockDelta_comm Y X, blockDelta_comm Z X, hXx, hYy, hZz,
    show (y * x + z * x) / (y * z + y * x + z * x) = x * (y + z) / S by
      rw [div_eq_div_iff (by positivity) hS0.ne', ← hS]; ring,
    show 1 - x * (y + z) / S = y * z / S by rw [← hS]; field_simp; ring, comb3]
  module

-- Inner products of the three resolution rays of a tritomy with clades `X`, `Y`, `Z`.
private theorem inner_rays_rooted {x y z S : ℝ} (hXx : (#X : ℝ) = x) (hYy : (#Y : ℝ) = y)
    (hZz : (#Z : ℝ) = z) (hS : x * y + x * z + y * z = S) (hX : X.Nonempty)
    (hY : Y.Nonempty) (hZ : Z.Nonempty) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) :
    ⟪comb3 X Y Z (-((x * z + y * z) / S)) (x * y / S) (x * y / S),
        comb3 X Y Z (-((x * z + y * z) / S)) (x * y / S) (x * y / S)⟫_ℝ =
        x * y * z / S * (x + y) ∧
      ⟪comb3 X Y Z (x * z / S) (-(y * (x + z) / S)) (x * z / S),
        comb3 X Y Z (x * z / S) (-(y * (x + z) / S)) (x * z / S)⟫_ℝ =
        x * y * z / S * (x + z) ∧
      ⟪comb3 X Y Z (y * z / S) (y * z / S) (-(x * (y + z) / S)),
        comb3 X Y Z (y * z / S) (y * z / S) (-(x * (y + z) / S))⟫_ℝ =
        x * y * z / S * (y + z) ∧
      ⟪comb3 X Y Z (-((x * z + y * z) / S)) (x * y / S) (x * y / S),
        comb3 X Y Z (x * z / S) (-(y * (x + z) / S)) (x * z / S)⟫_ℝ = x * y * z / S * (-x) ∧
      ⟪comb3 X Y Z (-((x * z + y * z) / S)) (x * y / S) (x * y / S),
        comb3 X Y Z (y * z / S) (y * z / S) (-(x * (y + z) / S))⟫_ℝ = x * y * z / S * (-y) ∧
      ⟪comb3 X Y Z (x * z / S) (-(y * (x + z) / S)) (x * z / S),
        comb3 X Y Z (y * z / S) (y * z / S) (-(x * (y + z) / S))⟫_ℝ = x * y * z / S * (-z) ∧
      comb3 X Y Z (-((x * z + y * z) / S)) (x * y / S) (x * y / S) +
        comb3 X Y Z (x * z / S) (-(y * (x + z) / S)) (x * z / S) +
        comb3 X Y Z (y * z / S) (y * z / S) (-(x * (y + z) / S)) = 0 := by
  have hx : (0 : ℝ) < x := hXx ▸ Nat.cast_pos.mpr hX.card_pos
  have hy : (0 : ℝ) < y := hYy ▸ Nat.cast_pos.mpr hY.card_pos
  have hz : (0 : ℝ) < z := hZz ▸ Nat.cast_pos.mpr hZ.card_pos
  subst hS
  simp only [inner_comb3 hXY hXZ hYZ, hXx, hYy, hZz]
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
    by field_simp; ring, by field_simp; ring, ?_⟩
  have h1 : -((x * z + y * z) / (x * y + x * z + y * z)) + x * z / (x * y + x * z + y * z) +
      y * z / (x * y + x * z + y * z) = 0 := by field_simp; ring
  have h2 : x * y / (x * y + x * z + y * z) + -(y * (x + z) / (x * y + x * z + y * z)) +
      y * z / (x * y + x * z + y * z) = 0 := by field_simp; ring
  have h3 : x * y / (x * y + x * z + y * z) + x * z / (x * y + x * z + y * z) +
      -(x * (y + z) / (x * y + x * z + y * z)) = 0 := by field_simp; ring
  rw [comb3, comb3, comb3]
  calc _ = (-((x * z + y * z) / (x * y + x * z + y * z)) + x * z / (x * y + x * z + y * z) +
          y * z / (x * y + x * z + y * z)) • blockDelta X Y +
        (x * y / (x * y + x * z + y * z) + -(y * (x + z) / (x * y + x * z + y * z)) +
          y * z / (x * y + x * z + y * z)) • blockDelta X Z +
        (x * y / (x * y + x * z + y * z) + x * z / (x * y + x * z + y * z) +
          -(x * (y + z) / (x * y + x * z + y * z))) • blockDelta Y Z := by module
    _ = 0 := by rw [h1, h2, h3]; simp

end RootedCore

namespace EquidistantTritomy

variable (T : EquidistantTritomy n) {ρAB ρAC ρBC : Setoid (Fin n)}

-- The sum `ab + ac + bc` of products of clade sizes.
private noncomputable def sz : ℝ := (#T.A : ℝ) * #T.B + #T.A * #T.C + #T.B * #T.C

private theorem rayAB (hAB : T.Resolves T.A T.B ρAB) :
    resolutionRay (partitionDelta '' T.K) (partitionDelta ρAB) =
      comb3 T.A T.B T.C (-(((#T.A : ℝ) * #T.C + #T.B * #T.C) / T.sz)) (#T.A * #T.B / T.sz)
        (#T.A * #T.B / T.sz) :=
  rayXY_rooted rfl rfl rfl (by rw [sz]) T.below_mem T.above_mem T.A_nonempty T.B_nonempty
    T.C_nonempty T.disjoint_AB T.disjoint_AC T.disjoint_BC T.below_A T.below_B T.below_C
    T.above_iff T.le_below_or_above_le hAB

private theorem rayAC (hAC : T.Resolves T.A T.C ρAC) :
    resolutionRay (partitionDelta '' T.K) (partitionDelta ρAC) =
      comb3 T.A T.B T.C (#T.A * #T.C / T.sz) (-((#T.B : ℝ) * (#T.A + #T.C) / T.sz))
        (#T.A * #T.C / T.sz) :=
  rayXZ_rooted rfl rfl rfl (by rw [sz]) T.below_mem T.above_mem T.A_nonempty T.B_nonempty
    T.C_nonempty T.disjoint_AB T.disjoint_AC T.disjoint_BC T.below_A T.below_B T.below_C
    T.above_iff T.le_below_or_above_le hAC

private theorem rayBC (hBC : T.Resolves T.B T.C ρBC) :
    resolutionRay (partitionDelta '' T.K) (partitionDelta ρBC) =
      comb3 T.A T.B T.C (#T.B * #T.C / T.sz) (#T.B * #T.C / T.sz)
        (-((#T.A : ℝ) * (#T.B + #T.C) / T.sz)) :=
  rayYZ_rooted rfl rfl rfl (by rw [sz]) T.below_mem T.above_mem T.A_nonempty T.B_nonempty
    T.C_nonempty T.disjoint_AB T.disjoint_AC T.disjoint_BC T.below_A T.below_B T.below_C
    T.above_iff T.le_below_or_above_le hBC

/-- **The resolution ray at an equidistant tritomy.** Consider the dissimilarity maps on $[n]$ as
vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner product, and for
a partition $\pi$ of $[n]$ let $\delta_\pi$ be the dissimilarity map equal to $1$ on the pairs in
different classes of $\pi$ and $0$ on the others. Let $T$ be a tritomy in a family $K$ of partitions
of $[n]$ (`EquidistantTritomy`): $K$ contains partitions $\sigma$ and $\tau$, the daughter clades
$A$, $B$, $C$ are three nonempty pairwise disjoint classes of $\sigma$, $\tau$ merges them into one
class, and every member of $K$ refines $\sigma$ or is refined by $\tau$. Write $a$, $b$, $c$ for the
sizes of $A$, $B$, $C$, and $\rho_{XY}$ for the partition $\sigma$ with the clades $X$ and $Y$
merged. Then the component of $\delta_{\rho_{AB}}$ orthogonal to the span of the vectors
$\delta_\pi$, $\pi \in K$, is

$$
p_{AB} = -\frac{ac + bc}{ab + ac + bc}\,\delta_{A|B} +
  \frac{ab}{ab + ac + bc}\,(\delta_{A|C} + \delta_{B|C}),
$$

where $\delta_{X|Y}$ is $1$ on the pairs with one leaf in $X$ and the other in $Y$, and $0$ on
the others.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Lemma 3.3, p. 7)][davidson2013polytomy], which is stated there for the chain of partitions of a
ranked rooted tree with a single tritomy. -/
theorem resolutionRay_equidistant (hAB : T.Resolves T.A T.B ρAB) :
    resolutionRay (partitionDelta '' T.K) (partitionDelta ρAB) =
      (-(((#T.A : ℝ) * #T.C + #T.B * #T.C) / (#T.A * #T.B + #T.A * #T.C + #T.B * #T.C))) •
          blockDelta T.A T.B +
        ((#T.A : ℝ) * #T.B / (#T.A * #T.B + #T.A * #T.C + #T.B * #T.C)) •
          (blockDelta T.A T.C + blockDelta T.B T.C) := by
  rw [resolutionRay_rooted T.below_mem T.above_mem T.A_nonempty T.B_nonempty T.C_nonempty
    T.disjoint_AB T.disjoint_AC T.disjoint_BC T.below_A T.below_B T.below_C T.above_iff
    T.le_below_or_above_le hAB]
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  congr 2
  field_simp
  ring

/-- **Angle between resolution cones at an equidistant tritomy.** Consider the dissimilarity maps on
$[n]$ as vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner
product, and for a partition $\pi$ of $[n]$ let $\delta_\pi$ be the dissimilarity map equal to $1$
on the pairs in different classes of $\pi$ and $0$ on the others. Let $T$ be a tritomy in a family
$K$ of partitions of $[n]$ (`EquidistantTritomy`): $K$ contains partitions $\sigma$ and $\tau$, the
daughter clades $A$, $B$, $C$ are three nonempty pairwise disjoint classes of $\sigma$, $\tau$
merges them into one class, and every member of $K$ refines $\sigma$ or is refined by $\tau$. Write
$a$, $b$, $c$ for the sizes of $A$, $B$, $C$, and $\rho_{XY}$ for the partition $\sigma$ with the
clades $X$ and $Y$ merged. Then the angle between the components of $\delta_{\rho_{AC}}$ and
$\delta_{\rho_{BC}}$ orthogonal to the span of the vectors $\delta_\pi$, $\pi \in K$, is

$$
\arccos\Big(\frac{-c}{\sqrt{(a + c)(b + c)}}\Big).
$$

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Theorem 3.5, p. 8)][davidson2013polytomy], which is stated there for the cones of the
resolutions $T_{AC}$ and $T_{BC}$ of a ranked rooted tree $T$ with a single tritomy. -/
theorem resolutionAngle_equidistant (hAC : T.Resolves T.A T.C ρAC)
    (hBC : T.Resolves T.B T.C ρBC) :
    resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAC) (partitionDelta ρBC) =
      Real.arccos (-(#T.C : ℝ) / √((#T.A + #T.C) * (#T.B + #T.C))) := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  obtain ⟨-, h2, h3, -, -, h6, -⟩ := inner_rays_rooted (rfl : (#T.A : ℝ) = #T.A) rfl rfl
    (by rw [sz] : _ = T.sz) T.A_nonempty T.B_nonempty T.C_nonempty T.disjoint_AB T.disjoint_AC
    T.disjoint_BC
  rw [resolutionAngle_def, T.rayAC hAC, T.rayBC hBC]
  exact angle_eq_arccos_of_inner (by rw [sz]; positivity) (by positivity) (by positivity) h6 h2 h3

-- The three angles between the resolution cones of `T`.
private theorem angles (hAB : T.Resolves T.A T.B ρAB) (hAC : T.Resolves T.A T.C ρAC)
    (hBC : T.Resolves T.B T.C ρBC) :
    resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρAC) =
        Real.arccos (-(#T.A : ℝ) / √((#T.A + #T.B) * (#T.A + #T.C))) ∧
      resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρBC) =
        Real.arccos (-(#T.B : ℝ) / √((#T.A + #T.B) * (#T.B + #T.C))) ∧
      resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAC) (partitionDelta ρBC) =
        Real.arccos (-(#T.C : ℝ) / √((#T.A + #T.C) * (#T.B + #T.C))) := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  have hk : 0 < (#T.A : ℝ) * #T.B * #T.C / T.sz := by rw [sz]; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := inner_rays_rooted (rfl : (#T.A : ℝ) = #T.A) rfl rfl
    (by rw [sz] : _ = T.sz) T.A_nonempty T.B_nonempty T.C_nonempty T.disjoint_AB T.disjoint_AC
    T.disjoint_BC
  simp only [resolutionAngle_def, T.rayAB hAB, T.rayAC hAC, T.rayBC hBC]
  exact ⟨angle_eq_arccos_of_inner hk (by positivity) (by positivity) h4 h1 h2,
    angle_eq_arccos_of_inner hk (by positivity) (by positivity) h5 h1 h3,
    angle_eq_arccos_of_inner hk (by positivity) (by positivity) h6 h2 h3⟩

/-- **The fan at an equidistant tritomy spans a plane.** Consider the dissimilarity maps on $[n]$ as
vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner product, and for
a partition $\pi$ of $[n]$ let $\delta_\pi$ be the dissimilarity map equal to $1$ on the pairs in
different classes of $\pi$ and $0$ on the others. Let $T$ be a tritomy in a family $K$ of partitions
of $[n]$ (`EquidistantTritomy`): $K$ contains partitions $\sigma$ and $\tau$, the daughter clades
$A$, $B$, $C$ are three nonempty pairwise disjoint classes of $\sigma$, $\tau$ merges them into one
class, and every member of $K$ refines $\sigma$ or is refined by $\tau$. Write $a$, $b$, $c$ for the
sizes of $A$, $B$, $C$, and $\rho_{XY}$ for the partition $\sigma$ with the clades $X$ and $Y$
merged. Then the components of $\delta_{\rho_{AB}}$, $\delta_{\rho_{AC}}$ and $\delta_{\rho_{BC}}$
orthogonal to the span of the vectors $\delta_\pi$, $\pi \in K$, span a $2$-dimensional subspace.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Corollary 3.4, p. 8)][davidson2013polytomy], which is stated there for a ranked rooted tree with
a single tritomy. -/
theorem finrank_span_resolutionRay_equidistant (hAB : T.Resolves T.A T.B ρAB)
    (hAC : T.Resolves T.A T.C ρAC) (hBC : T.Resolves T.B T.C ρBC) :
    Module.finrank ℝ (Submodule.span ℝ
      {resolutionRay (partitionDelta '' T.K) (partitionDelta ρAB),
        resolutionRay (partitionDelta '' T.K) (partitionDelta ρAC),
        resolutionRay (partitionDelta '' T.K) (partitionDelta ρBC)}) = 2 := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  obtain ⟨h1, h2, -, h4, -, -, h7⟩ := inner_rays_rooted (rfl : (#T.A : ℝ) = #T.A) rfl rfl
    (by rw [sz] : _ = T.sz) T.A_nonempty T.B_nonempty T.C_nonempty T.disjoint_AB T.disjoint_AC
    T.disjoint_BC
  rw [T.rayAB hAB, T.rayAC hAC, T.rayBC hBC]
  refine finrank_span_triple h7 ?_
  rw [h1, h2, h4, show (#T.A : ℝ) * #T.B * #T.C / T.sz * (#T.A + #T.B) *
      (#T.A * #T.B * #T.C / T.sz * (#T.A + #T.C)) - (#T.A * #T.B * #T.C / T.sz * -#T.A) ^ 2 =
      (#T.A * #T.B * #T.C / T.sz) ^ 2 * T.sz by rw [sz]; ring, sz]
  positivity

/-- **Equal angles at an equidistant tritomy.** Consider the dissimilarity maps on $[n]$ as vectors
indexed by the unordered pairs of distinct leaves, with the Euclidean inner product, and for a
partition $\pi$ of $[n]$ let $\delta_\pi$ be the dissimilarity map equal to $1$ on the pairs in
different classes of $\pi$ and $0$ on the others. Let $T$ be a tritomy in a family $K$ of partitions
of $[n]$ (`EquidistantTritomy`): $K$ contains partitions $\sigma$ and $\tau$, the daughter clades
$A$, $B$, $C$ are three nonempty pairwise disjoint classes of $\sigma$, $\tau$ merges them into one
class, and every member of $K$ refines $\sigma$ or is refined by $\tau$. Write $a$, $b$, $c$ for the
sizes of $A$, $B$, $C$, and $\rho_{XY}$ for the partition $\sigma$ with the clades $X$ and $Y$
merged. Then the three angles between the components of $\delta_{\rho_{AB}}$, $\delta_{\rho_{AC}}$
and $\delta_{\rho_{BC}}$ orthogonal to the span of the vectors $\delta_\pi$, $\pi \in K$, are all
equal if and only if $a = b = c$.

Source: the ATLAS roadmap page *Angles between resolution cones at a tritomy*. -/
theorem resolutionAngles_equidistant_eq_iff (hAB : T.Resolves T.A T.B ρAB)
    (hAC : T.Resolves T.A T.C ρAC) (hBC : T.Resolves T.B T.C ρBC) :
    (resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρAC) =
        resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρBC) ∧
      resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρBC) =
        resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAC) (partitionDelta ρBC)) ↔
      #T.A = #T.B ∧ #T.B = #T.C := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  obtain ⟨e1, e2, e3⟩ := T.angles hAB hAC hBC
  rw [e1, e2, e3]
  set a : ℝ := (#T.A : ℝ)
  set b : ℝ := (#T.B : ℝ)
  set c : ℝ := (#T.C : ℝ)
  have m1 := neg_div_sqrt_mem ha hb hc
  have m2 := neg_div_sqrt_mem hb ha hc
  have m3 := neg_div_sqrt_mem hc ha hb
  rw [add_comm b a] at m2
  rw [show (c + a) * (c + b) = (a + c) * (b + c) by ring] at m3
  rw [Real.arccos_inj m1.1 m1.2 m2.1 m2.2, Real.arccos_inj m2.1 m2.2 m3.1 m3.2,
    neg_div_sqrt_eq_iff ha hb hc,
    show (a + b) * (b + c) = (b + c) * (b + a) by ring,
    show (a + c) * (b + c) = (b + c) * (c + a) by ring, neg_div_sqrt_eq_iff hb hc ha]
  simp only [a, b, c, Nat.cast_inj]

/-- **Balanced equidistant tritomies.** Consider the dissimilarity maps on $[n]$ as vectors indexed
by the unordered pairs of distinct leaves, with the Euclidean inner product, and for a partition
$\pi$ of $[n]$ let $\delta_\pi$ be the dissimilarity map equal to $1$ on the pairs in different
classes of $\pi$ and $0$ on the others. Let $T$ be a tritomy in a family $K$ of partitions of $[n]$
(`EquidistantTritomy`): $K$ contains partitions $\sigma$ and $\tau$, the daughter clades $A$, $B$,
$C$ are three nonempty pairwise disjoint classes of $\sigma$, $\tau$ merges them into one class, and
every member of $K$ refines $\sigma$ or is refined by $\tau$. Write $a$, $b$, $c$ for the sizes of
$A$, $B$, $C$, and $\rho_{XY}$ for the partition $\sigma$ with the clades $X$ and $Y$ merged. If
$a = b = c$, then each of the three angles between the components of $\delta_{\rho_{AB}}$,
$\delta_{\rho_{AC}}$ and $\delta_{\rho_{BC}}$ orthogonal to the span of the vectors $\delta_\pi$,
$\pi \in K$, is $2\pi/3$.

Source: the ATLAS roadmap page *Angles between resolution cones at a tritomy*. -/
theorem resolutionAngles_equidistant_of_card_eq (hAB : T.Resolves T.A T.B ρAB)
    (hAC : T.Resolves T.A T.C ρAC) (hBC : T.Resolves T.B T.C ρBC) (h₁ : #T.A = #T.B)
    (h₂ : #T.B = #T.C) :
    resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρAC) =
        2 * Real.pi / 3 ∧
      resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAB) (partitionDelta ρBC) =
        2 * Real.pi / 3 ∧
      resolutionAngle (partitionDelta '' T.K) (partitionDelta ρAC) (partitionDelta ρBC) =
        2 * Real.pi / 3 := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  obtain ⟨e1, e2, e3⟩ := T.angles hAB hAC hBC
  rw [e1, e2, e3, ← h₂, ← h₁]
  have : -(#T.A : ℝ) / √((#T.A + #T.A) * (#T.A + #T.A)) = -(1 / 2) := by
    rw [show ((#T.A : ℝ) + #T.A) * (#T.A + #T.A) = (2 * #T.A) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp
  rw [this, arccos_neg_one_half]
  exact ⟨rfl, rfl, rfl⟩

end EquidistantTritomy

/-! ### Unrooted trees -/

section UnrootedCore

variable {U V W X Y Z : Finset (Fin n)}

private theorem crossPairs_union_left (A₁ A₂ B : Finset (Fin n)) :
    crossPairs (A₁ ∪ A₂) B = crossPairs A₁ B ∪ crossPairs A₂ B := by
  ext ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_union, mk_mem_crossPairs]
    tauto

private theorem blockDelta_union_left {A₁ A₂ B : Finset (Fin n)} (h₁₂ : Disjoint A₁ A₂)
    (h₁ : Disjoint A₁ B) :
    blockDelta (A₁ ∪ A₂) B = blockDelta A₁ B + blockDelta A₂ B := by
  rw [blockDelta_def, crossPairs_union_left, pairIndicator_union
    (disjoint_crossPairs (Or.inl h₁₂) (Or.inl h₁)), blockDelta_def, blockDelta_def]

private theorem blockDelta_union_right {A B₁ B₂ : Finset (Fin n)} (h₁₂ : Disjoint B₁ B₂)
    (h₁ : Disjoint B₁ A) :
    blockDelta A (B₁ ∪ B₂) = blockDelta A B₁ + blockDelta A B₂ := by
  rw [blockDelta_comm, blockDelta_union_left h₁₂ h₁, blockDelta_comm B₁, blockDelta_comm B₂]

-- A split with a side inside the block `W` meets the pairs between `W` and a block `V`.
private theorem inner_splitDelta_blockDelta (hU : U ⊆ W) (hWV : Disjoint W V) :
    ⟪splitDelta U, blockDelta W V⟫_ℝ = #U * #V := by
  have hUV : Disjoint U V := Finset.disjoint_of_subset_left hU hWV
  rw [splitDelta_def, blockDelta_def, blockDelta_def, inner_pairIndicator_pairIndicator]
  have : crossPairs U Uᶜ ∩ crossPairs W V = crossPairs U V := by
    ext ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      have h1 : x ∈ U → x ∈ W := fun h => hU h
      have h2 : y ∈ U → y ∈ W := fun h => hU h
      have h3 : x ∈ W → x ∉ V := fun h => Finset.disjoint_left.mp hWV h
      have h4 : y ∈ W → y ∉ V := fun h => Finset.disjoint_left.mp hWV h
      simp only [Finset.mem_inter, mk_mem_crossPairs, Finset.mem_compl]
      tauto
  rw [this, card_crossPairs hUV]
  push_cast
  ring

-- A split with a side inside the block `W` misses the pairs between two blocks other than `W`.
private theorem inner_splitDelta_blockDelta_eq_zero (hU : U ⊆ W) (hWX : Disjoint W X)
    (hWY : Disjoint W Y) : ⟪splitDelta U, blockDelta X Y⟫_ℝ = 0 := by
  rw [splitDelta_def, blockDelta_def, blockDelta_def, inner_pairIndicator_pairIndicator]
  norm_cast
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨z, hz⟩ hmem
  induction z using Sym2.ind with
  | _ x y =>
    have h1 : x ∈ U → x ∉ X := fun h => Finset.disjoint_left.mp hWX (hU h)
    have h2 : y ∈ U → y ∉ X := fun h => Finset.disjoint_left.mp hWX (hU h)
    have h3 : x ∈ U → x ∉ Y := fun h => Finset.disjoint_left.mp hWY (hU h)
    have h4 : y ∈ U → y ∉ Y := fun h => Finset.disjoint_left.mp hWY (hU h)
    simp only [Finset.mem_inter, mk_mem_crossPairs, Finset.mem_compl] at hmem
    tauto

-- A combination of the six block pseudometrics of four blocks.
private noncomputable def comb6 (W X Y Z : Finset (Fin n)) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    DissimilaritySpace n :=
  c₁ • blockDelta W X + c₂ • blockDelta W Y + c₃ • blockDelta W Z + c₄ • blockDelta X Y +
    c₅ • blockDelta X Z + c₆ • blockDelta Y Z

private theorem inner_comb6 (hWX : Disjoint W X) (hWY : Disjoint W Y) (hWZ : Disjoint W Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (c₁ c₂ c₃ c₄ c₅ c₆ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) :
    ⟪comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆, comb6 W X Y Z d₁ d₂ d₃ d₄ d₅ d₆⟫_ℝ =
      c₁ * d₁ * (#W * #X) + c₂ * d₂ * (#W * #Y) + c₃ * d₃ * (#W * #Z) + c₄ * d₄ * (#X * #Y) +
        c₅ * d₅ * (#X * #Z) + c₆ * d₆ * (#Y * #Z) := by
  simp only [comb6, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_blockDelta_self hWX, inner_blockDelta_self hWY, inner_blockDelta_self hWZ,
    inner_blockDelta_self hXY, inner_blockDelta_self hXZ, inner_blockDelta_self hYZ]
  simp only [inner_blockDelta_eq_zero, hWX, hWY, hWZ, hXY, hXZ, hYZ, hWX.symm, hWY.symm,
    hWZ.symm, hXY.symm, hXZ.symm, hYZ.symm, true_or, or_true]
  ring

-- The split pseudometric of one of four blocks covering the leaves.
private theorem splitDelta_block (hcover : W ∪ X ∪ Y ∪ Z = univ) (hWX : Disjoint W X)
    (hWY : Disjoint W Y) (hWZ : Disjoint W Z) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) :
    splitDelta W = blockDelta W X + blockDelta W Y + blockDelta W Z := by
  have hc : Wᶜ = X ∪ Y ∪ Z := by
    ext a
    simp only [Finset.mem_compl, Finset.mem_union]
    constructor
    · intro ha
      have : a ∈ W ∪ X ∪ Y ∪ Z := hcover ▸ Finset.mem_univ a
      simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h
      · exact absurd h ha
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h) hW
      · exact Finset.disjoint_left.mp hWX hW h
      · exact Finset.disjoint_left.mp hWY hW h
      · exact Finset.disjoint_left.mp hWZ hW h
  rw [splitDelta_def, hc, blockDelta_union_right (Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩)
    (Finset.disjoint_union_left.mpr ⟨hWX.symm, hWY.symm⟩), blockDelta_union_right hXY hWX.symm]

-- The split pseudometric of the union of two of four blocks covering the leaves.
private theorem splitDelta_union_block (hcover : W ∪ X ∪ Y ∪ Z = univ) (hWX : Disjoint W X)
    (hWY : Disjoint W Y) (hWZ : Disjoint W Z) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) :
    splitDelta (W ∪ X) =
      blockDelta W Y + blockDelta W Z + blockDelta X Y + blockDelta X Z := by
  have hc : (W ∪ X)ᶜ = Y ∪ Z := by
    ext a
    simp only [Finset.mem_compl, Finset.mem_union]
    constructor
    · intro ha
      have : a ∈ W ∪ X ∪ Y ∪ Z := hcover ▸ Finset.mem_univ a
      simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h
      · exact absurd (Or.inl h) ha
      · exact absurd (Or.inr h) ha
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h) (hW | hW)
      · exact Finset.disjoint_left.mp hWY hW h
      · exact Finset.disjoint_left.mp hXY hW h
      · exact Finset.disjoint_left.mp hWZ hW h
      · exact Finset.disjoint_left.mp hXZ hW h
  rw [splitDelta_def, hc, blockDelta_union_left hWX (Finset.disjoint_union_right.mpr ⟨hWY, hWZ⟩),
    blockDelta_union_right hYZ hWY.symm, blockDelta_union_right hYZ hXY.symm]
  abel

private theorem inner_splitDelta_comb6_W (hU : U ⊆ W) (hWX : Disjoint W X) (hWY : Disjoint W Y)
    (hWZ : Disjoint W Z) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ⟪splitDelta U, comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆⟫_ℝ = #U * (#X * c₁ + #Y * c₂ + #Z * c₃) := by
  simp only [comb6, inner_add_right, real_inner_smul_right,
    inner_splitDelta_blockDelta hU hWX, inner_splitDelta_blockDelta hU hWY,
    inner_splitDelta_blockDelta hU hWZ, inner_splitDelta_blockDelta_eq_zero hU hWX hWY,
    inner_splitDelta_blockDelta_eq_zero hU hWX hWZ, inner_splitDelta_blockDelta_eq_zero hU hWY hWZ]
  ring

private theorem inner_splitDelta_comb6_X (hU : U ⊆ X) (hWX : Disjoint W X) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ⟪splitDelta U, comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆⟫_ℝ = #U * (#W * c₁ + #Y * c₄ + #Z * c₅) := by
  simp only [comb6, inner_add_right, real_inner_smul_right, blockDelta_comm W X,
    inner_splitDelta_blockDelta hU hWX.symm, inner_splitDelta_blockDelta hU hXY,
    inner_splitDelta_blockDelta hU hXZ, inner_splitDelta_blockDelta_eq_zero hU hWX.symm hXY,
    inner_splitDelta_blockDelta_eq_zero hU hWX.symm hXZ,
    inner_splitDelta_blockDelta_eq_zero hU hXY hXZ]
  ring

private theorem inner_splitDelta_comb6_Y (hU : U ⊆ Y) (hWY : Disjoint W Y) (hXY : Disjoint X Y)
    (hYZ : Disjoint Y Z) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ⟪splitDelta U, comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆⟫_ℝ = #U * (#W * c₂ + #X * c₄ + #Z * c₆) := by
  simp only [comb6, inner_add_right, real_inner_smul_right, blockDelta_comm W Y,
    blockDelta_comm X Y, inner_splitDelta_blockDelta hU hWY.symm,
    inner_splitDelta_blockDelta hU hXY.symm, inner_splitDelta_blockDelta hU hYZ,
    inner_splitDelta_blockDelta_eq_zero hU hWY.symm hXY.symm,
    inner_splitDelta_blockDelta_eq_zero hU hWY.symm hYZ,
    inner_splitDelta_blockDelta_eq_zero hU hXY.symm hYZ]
  ring

private theorem inner_splitDelta_comb6_Z (hU : U ⊆ Z) (hWZ : Disjoint W Z) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ⟪splitDelta U, comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆⟫_ℝ = #U * (#W * c₃ + #X * c₅ + #Y * c₆) := by
  simp only [comb6, inner_add_right, real_inner_smul_right, blockDelta_comm W Z,
    blockDelta_comm X Z, blockDelta_comm Y Z, inner_splitDelta_blockDelta hU hWZ.symm,
    inner_splitDelta_blockDelta hU hXZ.symm, inner_splitDelta_blockDelta hU hYZ.symm,
    inner_splitDelta_blockDelta_eq_zero hU hWZ.symm hXZ.symm,
    inner_splitDelta_blockDelta_eq_zero hU hWZ.symm hYZ.symm,
    inner_splitDelta_blockDelta_eq_zero hU hXZ.symm hYZ.symm]
  ring

-- The resolution ray of the split `W ∪ X | Y ∪ Z` over a split family whose members have a side
-- inside one of the four blocks.
private theorem resolutionRay_unrooted_core {Sp : Set (Finset (Fin n))} {w x y z N : ℝ}
    (hWw : (#W : ℝ) = w) (hXx : (#X : ℝ) = x) (hYy : (#Y : ℝ) = y) (hZz : (#Z : ℝ) = z)
    (hN : (w * x + y * z) * (w * y + x * z) + (w * x + y * z) * (w * z + x * y) +
      (w * y + x * z) * (w * z + x * y) = N)
    (hW : W.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hWX : Disjoint W X) (hWY : Disjoint W Y) (hWZ : Disjoint W Z) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hcover : W ∪ X ∪ Y ∪ Z = univ)
    (hWm : W ∈ Sp) (hXm : X ∈ Sp) (hYm : Y ∈ Sp) (hZm : Z ∈ Sp)
    (hside : ∀ U ∈ Sp, ∃ V, (V = W ∨ V = X ∨ V = Y ∨ V = Z) ∧ (U ⊆ V ∨ Uᶜ ⊆ V)) :
    resolutionRay (splitDelta '' Sp) (splitDelta (W ∪ X)) =
      (2 / N) • comb6 W X Y Z (-((w + x) * y * z * (y + z))) (x * z * (x * y + w * z))
        (x * y * (w * y + x * z)) (w * z * (w * y + x * z)) (w * y * (x * y + w * z))
        (-(w * x * (w + x) * (y + z))) := by
  have hw : (0 : ℝ) < w := hWw ▸ Nat.cast_pos.mpr hW.card_pos
  have hx : (0 : ℝ) < x := hXx ▸ Nat.cast_pos.mpr hX.card_pos
  have hy : (0 : ℝ) < y := hYy ▸ Nat.cast_pos.mpr hY.card_pos
  have hz : (0 : ℝ) < z := hZz ▸ Nat.cast_pos.mpr hZ.card_pos
  have hN0 : 0 < N := hN ▸ by positivity
  refine resolutionRay_eq ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨V, hV, hUV⟩ := hside U hU
    clear hU
    wlog hsub : U ⊆ V generalizing U
    · rw [← splitDelta_compl]
      exact this Uᶜ (by rw [compl_compl]; exact hUV.symm) (hUV.resolve_left hsub)
    rw [real_inner_smul_right]
    rcases hV with rfl | rfl | rfl | rfl
    · rw [inner_splitDelta_comb6_W hsub hWX hWY hWZ, hXx, hYy, hZz]; ring
    · rw [inner_splitDelta_comb6_X hsub hWX hXY hXZ, hWw, hYy, hZz]; ring
    · rw [inner_splitDelta_comb6_Y hsub hWY hXY hYZ, hWw, hXx, hZz]; ring
    · rw [inner_splitDelta_comb6_Z hsub hWZ hXZ hYZ, hWw, hXx, hYy]; ring
  · have sW := splitDelta_block hcover hWX hWY hWZ hXY hXZ hYZ
    have sX := splitDelta_block (W := X) (X := W) (Y := Y) (Z := Z) (by rw [← hcover]; ac_rfl)
      hWX.symm hXY hXZ hWY hWZ hYZ
    have sY := splitDelta_block (W := Y) (X := W) (Y := X) (Z := Z) (by rw [← hcover]; ac_rfl)
      hWY.symm hXY.symm hYZ hWX hWZ hXZ
    have sZ := splitDelta_block (W := Z) (X := W) (Y := X) (Z := Y) (by rw [← hcover]; ac_rfl)
      hWZ.symm hXZ.symm hYZ.symm hWX hWY hXY
    have sWX := splitDelta_union_block hcover hWX hWY hWZ hXY hXZ hYZ
    rw [blockDelta_comm X W] at sX
    rw [blockDelta_comm Y W, blockDelta_comm Y X] at sY
    rw [blockDelta_comm Z W, blockDelta_comm Z X, blockDelta_comm Z Y] at sZ
    set c₁ := -((w + x) * y * z * (y + z))
    set c₂ := x * z * (x * y + w * z)
    set c₃ := x * y * (w * y + x * z)
    set c₄ := w * z * (w * y + x * z)
    set c₅ := w * y * (x * y + w * z)
    set c₆ := -(w * x * (w + x) * (y + z))
    have key : N • splitDelta (W ∪ X) - (2 : ℝ) • comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆ =
        (-c₁ - c₂ + c₄) • splitDelta W + (-c₁ - c₄ + c₂) • splitDelta X +
          (-c₂ - c₆ + c₃) • splitDelta Y + (-c₃ - c₆ + c₂) • splitDelta Z := by
      rw [sWX, sW, sX, sY, sZ, comb6, ← hN]
      simp only [c₁, c₂, c₃, c₄, c₅, c₆]
      module
    have hvq : splitDelta (W ∪ X) - (2 / N) • comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆ =
        N⁻¹ • (N • splitDelta (W ∪ X) - (2 : ℝ) • comb6 W X Y Z c₁ c₂ c₃ c₄ c₅ c₆) := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hN0.ne', one_smul, div_eq_inv_mul]
    rw [hvq, key]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by assumption, rfl⟩)

private theorem comb6_perm_ACBD (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    comb6 W Y X Z c₁ c₂ c₃ c₄ c₅ c₆ = comb6 W X Y Z c₂ c₁ c₃ c₄ c₆ c₅ := by
  simp only [comb6, blockDelta_comm Y X]
  module

private theorem comb6_perm_ADBC (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    comb6 W Z X Y c₁ c₂ c₃ c₄ c₅ c₆ = comb6 W X Y Z c₂ c₃ c₁ c₆ c₄ c₅ := by
  simp only [comb6, blockDelta_comm Z X, blockDelta_comm Z Y]
  module

end UnrootedCore

/-- A **tritomy of an unrooted tree, given by its splits**: a family of subsets of $[n]$, each
standing for the split of $[n]$ into it and its complement, together with four nonempty pairwise
disjoint sets $A$, $B$, $C$, $D$ covering $[n]$, such that the four splits into one of
$A$, $B$, $C$, $D$ and its complement belong to the family and every split in the family has a
side contained in one of $A$, $B$, $C$, $D$. For a phylogenetic tree on $[n]$ whose only
polytomy is a vertex $p$ of degree four, the splits of its edges, with $A$, $B$, $C$, $D$ the
leaf sets of the four components left after removing $p$, form such a family.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(§3.2 and proof of Lemma 3.7, pp. 9–10)][davidson2013polytomy]. -/
structure UnrootedTritomy (n : ℕ) where
  /-- The family of splits of $[n]$ of a tritomy of an unrooted tree given by its splits, each
  split given by one of its two sides. -/
  splits : Set (Finset (Fin n))
  /-- The first block $A \subseteq [n]$ of a tritomy of an unrooted tree given by its splits. -/
  A : Finset (Fin n)
  /-- The second block $B \subseteq [n]$ of a tritomy of an unrooted tree given by its splits. -/
  B : Finset (Fin n)
  /-- The third block $C \subseteq [n]$ of a tritomy of an unrooted tree given by its splits. -/
  C : Finset (Fin n)
  /-- The fourth block $D \subseteq [n]$ of a tritomy of an unrooted tree given by its splits. -/
  D : Finset (Fin n)
  A_nonempty : A.Nonempty
  B_nonempty : B.Nonempty
  C_nonempty : C.Nonempty
  D_nonempty : D.Nonempty
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_AD : Disjoint A D
  disjoint_BC : Disjoint B C
  disjoint_BD : Disjoint B D
  disjoint_CD : Disjoint C D
  union_eq_univ : A ∪ B ∪ C ∪ D = univ
  A_mem : A ∈ splits
  B_mem : B ∈ splits
  C_mem : C ∈ splits
  D_mem : D ∈ splits
  side_subset : ∀ S ∈ splits, ∃ X, (X = A ∨ X = B ∨ X = C ∨ X = D) ∧ (S ⊆ X ∨ Sᶜ ⊆ X)

namespace UnrootedTritomy

variable (T : UnrootedTritomy n)

-- The resolution rays of `T`, up to the common positive factor `2 / N`.
private noncomputable def uAB : DissimilaritySpace n :=
  let a : ℝ := #T.A; let b : ℝ := #T.B; let c : ℝ := #T.C; let d : ℝ := #T.D
  comb6 T.A T.B T.C T.D (-((a + b) * c * d * (c + d))) (b * d * (b * c + a * d))
    (b * c * (a * c + b * d)) (a * d * (a * c + b * d)) (a * c * (b * c + a * d))
    (-(a * b * (a + b) * (c + d)))

private noncomputable def uAC : DissimilaritySpace n :=
  let a : ℝ := #T.A; let b : ℝ := #T.B; let c : ℝ := #T.C; let d : ℝ := #T.D
  comb6 T.A T.B T.C T.D (c * d * (c * b + a * d)) (-((a + c) * b * d * (b + d)))
    (c * b * (a * b + c * d)) (a * d * (a * b + c * d)) (-(a * c * (a + c) * (b + d)))
    (a * b * (c * b + a * d))

private noncomputable def uAD : DissimilaritySpace n :=
  let a : ℝ := #T.A; let b : ℝ := #T.B; let c : ℝ := #T.C; let d : ℝ := #T.D
  comb6 T.A T.B T.C T.D (d * c * (d * b + a * c)) (d * b * (a * b + d * c))
    (-((a + d) * b * c * (b + c))) (-(a * d * (a + d) * (b + c))) (a * c * (a * b + d * c))
    (a * b * (d * b + a * c))

-- The common normalizing constant of the three resolution rays.
private noncomputable def nrm : ℝ :=
  ((#T.A : ℝ) * #T.B + #T.C * #T.D) * (#T.A * #T.C + #T.B * #T.D) +
    (#T.A * #T.B + #T.C * #T.D) * (#T.A * #T.D + #T.B * #T.C) +
    (#T.A * #T.C + #T.B * #T.D) * (#T.A * #T.D + #T.B * #T.C)

private theorem rays :
    resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.B)) = (2 / T.nrm) • T.uAB ∧
      resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.C)) = (2 / T.nrm) • T.uAC ∧
      resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.D)) = (2 / T.nrm) • T.uAD := by
  have hside := T.side_subset
  refine ⟨?_, ?_, ?_⟩
  · exact resolutionRay_unrooted_core rfl rfl rfl rfl (by rw [nrm]) T.A_nonempty T.B_nonempty
      T.C_nonempty T.D_nonempty T.disjoint_AB T.disjoint_AC T.disjoint_AD T.disjoint_BC
      T.disjoint_BD T.disjoint_CD T.union_eq_univ T.A_mem T.B_mem T.C_mem T.D_mem hside
  · rw [resolutionRay_unrooted_core (W := T.A) (X := T.C) (Y := T.B) (Z := T.D) (N := T.nrm) rfl rfl
      rfl rfl (by rw [nrm]; ring) T.A_nonempty T.C_nonempty T.B_nonempty T.D_nonempty
      T.disjoint_AC T.disjoint_AB T.disjoint_AD T.disjoint_BC.symm T.disjoint_CD T.disjoint_BD
      (by rw [← T.union_eq_univ]; ac_rfl) T.A_mem T.C_mem T.B_mem T.D_mem
      (fun S hS => by
        obtain ⟨X, hX, hSX⟩ := hside S hS
        exact ⟨X, by tauto, hSX⟩), comb6_perm_ACBD, uAC]
  · rw [resolutionRay_unrooted_core (W := T.A) (X := T.D) (Y := T.B) (Z := T.C) (N := T.nrm) rfl rfl
      rfl rfl (by rw [nrm]; ring) T.A_nonempty T.D_nonempty T.B_nonempty T.C_nonempty
      T.disjoint_AD T.disjoint_AB T.disjoint_AC T.disjoint_BD.symm T.disjoint_CD.symm
      T.disjoint_BC (by rw [← T.union_eq_univ]; ac_rfl) T.A_mem T.D_mem T.B_mem T.C_mem
      (fun S hS => by
        obtain ⟨X, hX, hSX⟩ := hside S hS
        exact ⟨X, by tauto, hSX⟩), comb6_perm_ADBC, uAD]

private theorem inner_rays :
    let a : ℝ := #T.A; let b : ℝ := #T.B; let c : ℝ := #T.C; let d : ℝ := #T.D
    let K := T.nrm * (a * b * c * d)
    ⟪T.uAB, T.uAB⟫_ℝ = K * ((a + b) * (c + d)) ∧ ⟪T.uAC, T.uAC⟫_ℝ = K * ((a + c) * (b + d)) ∧
      ⟪T.uAD, T.uAD⟫_ℝ = K * ((a + d) * (b + c)) ∧ ⟪T.uAB, T.uAC⟫_ℝ = K * (-(b * c + a * d)) ∧
      ⟪T.uAB, T.uAD⟫_ℝ = K * (-(b * d + a * c)) ∧ ⟪T.uAC, T.uAD⟫_ℝ = K * (-(c * d + a * b)) ∧
      T.uAB + T.uAC + T.uAD = 0 := by
  intro a b c d K
  have i := inner_comb6 T.disjoint_AB T.disjoint_AC T.disjoint_AD T.disjoint_BC T.disjoint_BD
    T.disjoint_CD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [uAB]; rw [i]; simp only [K, nrm, a, b, c, d]; ring
  · simp only [uAC]; rw [i]; simp only [K, nrm, a, b, c, d]; ring
  · simp only [uAD]; rw [i]; simp only [K, nrm, a, b, c, d]; ring
  · simp only [uAB, uAC]; rw [i]; simp only [K, nrm, a, b, c, d]; ring
  · simp only [uAB, uAD]; rw [i]; simp only [K, nrm, a, b, c, d]; ring
  · simp only [uAC, uAD]; rw [i]; simp only [K, nrm, a, b, c, d]; ring
  · simp only [uAB, uAC, uAD, comb6]
    module

private theorem nrm_pos : 0 < T.nrm := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  have hd : (0 : ℝ) < #T.D := Nat.cast_pos.mpr T.D_nonempty.card_pos
  rw [nrm]
  positivity

/-- **The resolution ray at an unrooted tritomy.** Consider the dissimilarity maps on $[n]$ as
vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner product, and for
$S \subseteq [n]$ let $\delta_{S \mid S^c}$ be the dissimilarity map equal to $1$ on the pairs with
exactly one leaf in $S$ and $0$ on the others. Let $T$ be a tritomy of an unrooted tree given by its
splits (`UnrootedTritomy`): a family of subsets of $[n]$, each standing for a split, and four
nonempty pairwise disjoint blocks $A$, $B$, $C$, $D$ covering $[n]$, of sizes $a$, $b$, $c$, $d$,
such that $A$, $B$, $C$, $D$ belong to the family and each member of the family or its complement
lies inside one of the blocks. Put
$N = (ab + cd)(ac + bd) + (ab + cd)(ad + bc) + (ac + bd)(ad + bc)$, and let $\delta_{X|Y}$ be the
dissimilarity map equal to $1$ on the pairs with one leaf in $X$ and the other in $Y$, and $0$ on
the others. Then the component of $\delta_{A \cup B \mid C \cup D}$ orthogonal to the span of the
vectors $\delta_{S \mid S^c}$, $S$ in the family, is $2/N$ times

$$
-(a + b)cd(c + d)\,\delta_{A|B} + bd(bc + ad)\,\delta_{A|C} + bc(ac + bd)\,\delta_{A|D} +
  ad(ac + bd)\,\delta_{B|C} + ac(bc + ad)\,\delta_{B|D} - ab(a + b)(c + d)\,\delta_{C|D}.
$$

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(proof of Theorem 3.8, pp. 10–11)][davidson2013polytomy], which gives these six coefficients up
to a common scalar factor, for an unrooted tree with a single tritomy; the factor $2/N$ is derived
here. -/
theorem resolutionRay_unrooted :
    resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.B)) =
      (2 / (((#T.A : ℝ) * #T.B + #T.C * #T.D) * (#T.A * #T.C + #T.B * #T.D) +
          (#T.A * #T.B + #T.C * #T.D) * (#T.A * #T.D + #T.B * #T.C) +
          (#T.A * #T.C + #T.B * #T.D) * (#T.A * #T.D + #T.B * #T.C))) •
        ((-(((#T.A : ℝ) + #T.B) * #T.C * #T.D * (#T.C + #T.D))) • blockDelta T.A T.B +
          ((#T.B : ℝ) * #T.D * (#T.B * #T.C + #T.A * #T.D)) • blockDelta T.A T.C +
          ((#T.B : ℝ) * #T.C * (#T.A * #T.C + #T.B * #T.D)) • blockDelta T.A T.D +
          ((#T.A : ℝ) * #T.D * (#T.A * #T.C + #T.B * #T.D)) • blockDelta T.B T.C +
          ((#T.A : ℝ) * #T.C * (#T.B * #T.C + #T.A * #T.D)) • blockDelta T.B T.D +
          (-((#T.A : ℝ) * #T.B * (#T.A + #T.B) * (#T.C + #T.D))) • blockDelta T.C T.D) := by
  rw [T.rays.1, uAB, nrm, comb6]

/-- **Angle between resolution cones at an unrooted tritomy.** Consider the dissimilarity maps on
$[n]$ as vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner
product, and for $S \subseteq [n]$ let $\delta_{S \mid S^c}$ be the dissimilarity map equal to $1$
on the pairs with exactly one leaf in $S$ and $0$ on the others. Let $T$ be a tritomy of an unrooted
tree given by its splits (`UnrootedTritomy`): a family of subsets of $[n]$, each standing for a
split, and four nonempty pairwise disjoint blocks $A$, $B$, $C$, $D$ covering $[n]$, of sizes $a$,
$b$, $c$, $d$, such that $A$, $B$, $C$, $D$ belong to the family and each member of the family or
its complement lies inside one of the blocks. Then the angle between the components of
$\delta_{A \cup B \mid C \cup D}$ and $\delta_{A \cup C \mid B \cup D}$ orthogonal to the span of
the vectors $\delta_{S \mid S^c}$, $S$ in the family, is

$$
\arccos\Big(-\frac{bc + ad}{\sqrt{(a + b)(a + c)(b + d)(c + d)}}\Big).
$$

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Theorem 3.8, p. 10)][davidson2013polytomy], which is stated there for the cones of the
resolutions $T_{AB}$ and $T_{AC}$ of an unrooted tree $T$ with a single tritomy. -/
theorem resolutionAngle_unrooted :
    resolutionAngle (splitDelta '' T.splits) (splitDelta (T.A ∪ T.B)) (splitDelta (T.A ∪ T.C)) =
      Real.arccos (-((#T.B : ℝ) * #T.C + #T.A * #T.D) /
        √((#T.A + #T.B) * (#T.A + #T.C) * (#T.B + #T.D) * (#T.C + #T.D))) := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  have hd : (0 : ℝ) < #T.D := Nat.cast_pos.mpr T.D_nonempty.card_pos
  have hN := T.nrm_pos
  obtain ⟨h1, h2, -, h4, -, -, -⟩ := T.inner_rays
  rw [resolutionAngle_def, T.rays.1, T.rays.2.1, angle_smul_left_of_pos _ _ (by positivity),
    angle_smul_right_of_pos _ _ (by positivity),
    angle_eq_arccos_of_inner (by positivity) (by positivity) (by positivity) h4 h1 h2]
  congr 3
  ring

/-- **The fan at an unrooted tritomy spans a plane.** Consider the dissimilarity maps on $[n]$ as
vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner product, and for
$S \subseteq [n]$ let $\delta_{S \mid S^c}$ be the dissimilarity map equal to $1$ on the pairs with
exactly one leaf in $S$ and $0$ on the others. Let $T$ be a tritomy of an unrooted tree given by its
splits (`UnrootedTritomy`): a family of subsets of $[n]$, each standing for a split, and four
nonempty pairwise disjoint blocks $A$, $B$, $C$, $D$ covering $[n]$, of sizes $a$, $b$, $c$, $d$,
such that $A$, $B$, $C$, $D$ belong to the family and each member of the family or its complement
lies inside one of the blocks. Then the components of $\delta_{A \cup B \mid C \cup D}$,
$\delta_{A \cup C \mid B \cup D}$ and $\delta_{A \cup D \mid B \cup C}$ orthogonal to the span of
the vectors $\delta_{S \mid S^c}$, $S$ in the family, span a $2$-dimensional subspace.

Source: [R. Davidson and S. Sullivant, *Distance-based phylogenetic methods around a polytomy*
(Corollary 3.9, p. 11)][davidson2013polytomy], which is stated there for an unrooted tree with a
single tritomy. -/
theorem finrank_span_resolutionRay_unrooted :
    Module.finrank ℝ (Submodule.span ℝ
      {resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.B)),
        resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.C)),
        resolutionRay (splitDelta '' T.splits) (splitDelta (T.A ∪ T.D))}) = 2 := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hb : (0 : ℝ) < #T.B := Nat.cast_pos.mpr T.B_nonempty.card_pos
  have hc : (0 : ℝ) < #T.C := Nat.cast_pos.mpr T.C_nonempty.card_pos
  have hd : (0 : ℝ) < #T.D := Nat.cast_pos.mpr T.D_nonempty.card_pos
  have hN := T.nrm_pos
  obtain ⟨h1, h2, -, h4, -, -, h7⟩ := T.inner_rays
  obtain ⟨r1, r2, r3⟩ := T.rays
  rw [r1, r2, r3]
  refine finrank_span_triple (by rw [← smul_add, ← smul_add, h7, smul_zero]) ?_
  simp only [real_inner_smul_left, real_inner_smul_right, h1, h2, h4]
  have : 2 / T.nrm * (2 / T.nrm * (T.nrm * (#T.A * #T.B * #T.C * #T.D) *
      ((#T.A + #T.B) * (#T.C + #T.D)))) * (2 / T.nrm * (2 / T.nrm * (T.nrm *
      (#T.A * #T.B * #T.C * #T.D) * ((#T.A + #T.C) * (#T.B + #T.D))))) -
      (2 / T.nrm * (2 / T.nrm * (T.nrm * (#T.A * #T.B * #T.C * #T.D) *
      -((#T.B : ℝ) * #T.C + #T.A * #T.D)))) ^ 2 =
      (2 / T.nrm) ^ 4 * (T.nrm * (#T.A * #T.B * #T.C * #T.D)) ^ 2 * T.nrm := by
    rw [nrm]; ring
  rw [this]
  positivity

/-- **Equal angles at an unrooted tritomy with three single leaves.** Consider the dissimilarity
maps on $[n]$ as vectors indexed by the unordered pairs of distinct leaves, with the Euclidean inner
product, and for $S \subseteq [n]$ let $\delta_{S \mid S^c}$ be the dissimilarity map equal to $1$
on the pairs with exactly one leaf in $S$ and $0$ on the others. Let $T$ be a tritomy of an unrooted
tree given by its splits (`UnrootedTritomy`): a family of subsets of $[n]$, each standing for a
split, and four nonempty pairwise disjoint blocks $A$, $B$, $C$, $D$ covering $[n]$, of sizes $a$,
$b$, $c$, $d$, such that $A$, $B$, $C$, $D$ belong to the family and each member of the family or
its complement lies inside one of the blocks. If $b = c = d = 1$ ($a$ arbitrary), then each of the
three angles between the components of $\delta_{A \cup B \mid C \cup D}$,
$\delta_{A \cup C \mid B \cup D}$ and $\delta_{A \cup D \mid B \cup C}$ orthogonal to the span of
the vectors $\delta_{S \mid S^c}$, $S$ in the family, is $2\pi/3$.

Source: the ATLAS roadmap page *Angles between resolution cones at a tritomy*. -/
theorem resolutionAngles_unrooted_of_card_eq_one (hB : #T.B = 1) (hC : #T.C = 1)
    (hD : #T.D = 1) :
    resolutionAngle (splitDelta '' T.splits) (splitDelta (T.A ∪ T.B)) (splitDelta (T.A ∪ T.C)) =
        2 * Real.pi / 3 ∧
      resolutionAngle (splitDelta '' T.splits) (splitDelta (T.A ∪ T.B))
          (splitDelta (T.A ∪ T.D)) = 2 * Real.pi / 3 ∧
      resolutionAngle (splitDelta '' T.splits) (splitDelta (T.A ∪ T.C))
          (splitDelta (T.A ∪ T.D)) = 2 * Real.pi / 3 := by
  have ha : (0 : ℝ) < #T.A := Nat.cast_pos.mpr T.A_nonempty.card_pos
  have hN := T.nrm_pos
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := T.inner_rays
  obtain ⟨r1, r2, r3⟩ := T.rays
  simp only [resolutionAngle_def, r1, r2, r3]
  simp only [angle_smul_left_of_pos _ _ (show (0 : ℝ) < 2 / T.nrm by positivity),
    angle_smul_right_of_pos _ _ (show (0 : ℝ) < 2 / T.nrm by positivity)]
  simp only [hB, hC, hD, Nat.cast_one] at h1 h2 h3 h4 h5 h6
  have hK : 0 < T.nrm * (#T.A * 1 * 1 * 1) := by positivity
  have e : ∀ s P Q : ℝ, s = -(#T.A + 1) → P = (#T.A + 1) * 2 → Q = (#T.A + 1) * 2 →
      Real.arccos (s / √(P * Q)) = 2 * Real.pi / 3 := by
    rintro s P Q rfl rfl rfl
    rw [show ((#T.A : ℝ) + 1) * 2 * ((#T.A + 1) * 2) = (2 * (#T.A + 1)) ^ 2 by ring,
      Real.sqrt_sq (by positivity), show -((#T.A : ℝ) + 1) / (2 * (#T.A + 1)) = -(1 / 2) by
        field_simp, arccos_neg_one_half]
  refine ⟨?_, ?_, ?_⟩
  · rw [angle_eq_arccos_of_inner hK (by positivity) (by positivity) h4 h1 h2]
    exact e _ _ _ (by ring) (by ring) (by ring)
  · rw [angle_eq_arccos_of_inner hK (by positivity) (by positivity) h5 h1 h3]
    exact e _ _ _ (by ring) (by ring) (by ring)
  · rw [angle_eq_arccos_of_inner hK (by positivity) (by positivity) h6 h2 h3]
    exact e _ _ _ (by ring) (by ring) (by ring)

end UnrootedTritomy

end Domains.Biology.Phylogenetics.TritomyResolutionAngles
