/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# The identity of the cube for bilinear maps

For additive commutative monoids `M`, `N`, an abelian group `P`, a biadditive map
`B : M →+ N →+ P` and families `x : ι → M`, `y : ι → N` indexed by a finite type with more than
two elements, the alternating sum of `B (x_I) (y_I)` over all subsets `I`, where
`x_I = ∑ i ∈ I, x i` and `y_I = ∑ i ∈ I, y i`, vanishes. For `ι = Fin 3` this is the identity of
the cube.

* `AddMonoidHom.sum_neg_one_pow_card_smul_eq_zero`: the identity for any finite index type with
  more than two elements;
* `AddMonoidHom.cube_identity`: the identity of the cube, `ι = Fin 3`;
* `LinearMap.cube_identity`: the same for a bilinear map `B : M →ₗ[R] N →ₗ[R] P` over a
  commutative semiring `R`, with `M`, `N` modules and `P` a module whose additive group is an
  abelian group.
-/

open Finset

variable {ι M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommGroup P]

/-- The alternating sum of `(-1) ^ #I` over the subsets `I` containing two given elements of a
finite type with more than two elements vanishes. -/
private theorem sum_neg_one_pow_card_of_mem_of_mem [Fintype ι] [DecidableEq ι]
    (hι : 2 < Fintype.card ι) (i j : ι) :
    ∑ I : Finset ι with i ∈ I ∧ j ∈ I, (-1 : ℤ) ^ #I = 0 := by
  set s : Finset ι := {i, j}
  have hs : sᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    intro h
    have : Fintype.card ι ≤ 2 := by
      rw [← card_univ, ← h]
      exact card_le_two
    omega
  have himage : ({I : Finset ι | i ∈ I ∧ j ∈ I} : Finset (Finset ι)) =
      sᶜ.powerset.image (s ∪ ·) := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨hi, hj⟩
      refine ⟨I \ s, fun a ha => ?_, union_sdiff_of_subset ?_⟩
      · exact mem_compl.2 (mem_sdiff.1 ha).2
      · intro a ha
        rcases mem_insert.1 ha with rfl | ha
        exacts [hi, mem_singleton.1 ha ▸ hj]
    · rintro ⟨J, -, rfl⟩
      exact ⟨mem_union_left _ (mem_insert_self _ _),
        mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩
  rw [himage, sum_image]
  · rw [sum_congr rfl fun J hJ => by
      rw [card_union_of_disjoint (disjoint_of_subset_right (mem_powerset.1 hJ)
        disjoint_compl_right), pow_add], ← mul_sum, sum_powerset_neg_one_pow_card_of_nonempty hs,
      mul_zero]
  · intro J hJ K hK hJK
    have hJ' := disjoint_of_subset_right (mem_powerset.1 hJ) (disjoint_compl_right (a := s))
    have hK' := disjoint_of_subset_right (mem_powerset.1 hK) (disjoint_compl_right (a := s))
    simp only at hJK
    rw [← union_sdiff_cancel_left hJ', hJK, union_sdiff_cancel_left hK']

namespace AddMonoidHom

/-- **The identity of the cube for biadditive maps, for any number of variables.** Let $M$ and
$N$ be commutative monoids and $P$ an abelian group, all written additively,
$B \colon M \times N \to P$ a biadditive map, $\iota$ a finite set with more than two elements,
and $x \in M^\iota$, $y \in N^\iota$. For $I \subseteq \iota$ write $x_I = \sum_{i \in I} x_i$
and $y_I = \sum_{i \in I} y_i$. Then

$$\sum_{I \subseteq \iota} (-1)^{\# I} \, B(x_I, y_I) = 0.$$

By biadditivity the sum is $\sum_{i, j} c_{ij} \, B(x_i, y_j)$, where $c_{ij}$ is the
alternating sum of $(-1)^{\# I}$ over the $I$ containing $\{i, j\}$, which vanishes because the
complement of $\{i, j\}$ is nonempty. -/
theorem sum_neg_one_pow_card_smul_eq_zero [Fintype ι] (hι : 2 < Fintype.card ι)
    (B : M →+ N →+ P) (x : ι → M) (y : ι → N) :
    ∑ I : Finset ι, ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ j ∈ I, y j) = 0 := by
  classical
  have hexp : ∀ I : Finset ι, ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ j ∈ I, y j) =
      ∑ i ∈ I, ∑ j ∈ I, ((-1 : ℤ) ^ #I) • B (x i) (y j) := by
    intro I
    simp only [map_sum, AddMonoidHom.finsetSum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  simp_rw [hexp]
  rw [sum_comm' (t' := univ) (s' := fun i => {I : Finset ι | i ∈ I}) (by simp)]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm' (t' := univ) (s' := fun j => {I : Finset ι | i ∈ I ∧ j ∈ I})
    (by simp +contextual)]
  refine sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, sum_neg_one_pow_card_of_mem_of_mem hι i j, zero_smul]

/-- **The identity of the cube for biadditive maps.** Let $M$ and $N$ be commutative monoids and
$P$ an abelian group, all written additively, and $B \colon M \times N \to P$ a biadditive map. For
$x = (x_1, x_2, x_3) \in M^3$, $y = (y_1, y_2, y_3) \in N^3$ and $I \subseteq \{1, 2, 3\}$ write
$x_I = \sum_{i \in I} x_i$ and $y_I = \sum_{i \in I} y_i$ (so $x_\emptyset = 0$). Then

$$\sum_{I \subseteq \{1, 2, 3\}} (-1)^{\# I} \, B(x_I, y_I) = 0.$$

This declaration states only the identity over all subsets. The version over the nonempty $I$ is
a separate corollary, obtained by dropping the term of $I = \emptyset$, which is $0$.

When $M$ and $N$ are abelian groups, in the notation of
`MathlibExt/Algebra/Group/CrossEffect.lean` the identity reads
`crossEffect 3 (fun z : M × N => B z.1 z.2) (fun i => (x i, y i)) = 0`: there
$\mathcal{D}_3(f)(z) = \sum_{\emptyset \ne I} (-1)^{3 + \# I} f(z_I)$, which for
$f(z) = B(z_1, z_2)$ is minus the sum above, as $B(0, 0) = 0$. Its diagonal case, $M = N$ and
$x = y$, is `AddMonoidHom.isPointedOfDegree_two_apply_self`: the map $x \mapsto B(x, x)$ is
pointed of degree $2$.

This is the case of three variables of `AddMonoidHom.sum_neg_one_pow_card_smul_eq_zero`. It gives
the step of the converse part of the proof of Proposition 2.1 of Chapter II of L. Moret-Bailly,
*Pinceaux de variétés abéliennes*, Astérisque 129 (1985), p. 49, where, for a metric $v_1$ whose
curvature form is translation invariant, "la norme $\mathcal{D}_3(v_1)$ est encore à courbure
constante"; there the biadditive map is that curvature form, a translation-invariant form, read
on the tangent space at the origin. -/
theorem cube_identity (B : M →+ N →+ P) (x : Fin 3 → M) (y : Fin 3 → N) :
    ∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ i ∈ I, y i) = 0 :=
  sum_neg_one_pow_card_smul_eq_zero (by simp) B x y

end AddMonoidHom

namespace LinearMap

variable {R : Type*} [CommSemiring R] [Module R M] [Module R N] [Module R P]

/-- **The identity of the cube for bilinear maps.** Let $R$ be a commutative semiring, $M$ and $N$
be $R$-modules, and $P$ an $R$-module whose additive group is an abelian group. For an
$R$-bilinear map $B \colon M \times N \to P$ and $x \in M^3$, $y \in N^3$, the alternating sum
$\sum_{I \subseteq \{1, 2, 3\}} (-1)^{\# I} \, B(x_I, y_I)$ vanishes, where
$x_I = \sum_{i \in I} x_i$ and $y_I = \sum_{i \in I} y_i$; see `AddMonoidHom.cube_identity`. -/
theorem cube_identity (B : M →ₗ[R] N →ₗ[R] P) (x : Fin 3 → M) (y : Fin 3 → N) :
    ∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ i ∈ I, y i) = 0 :=
  AddMonoidHom.cube_identity (LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom) x y

end LinearMap
