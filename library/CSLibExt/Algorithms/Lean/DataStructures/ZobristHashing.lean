/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing
public import CSLibExt.Algorithms.SAT.MaxSAT.ThreeWise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset

/-!
# Zobrist hashing

**Question.** A game program stores the positions it has already searched in a table indexed by
a hash of the position. The hash of A. L. Zobrist gives every feature of a position, such as a
piece on a square, a random key, and adds the keys of the features present. How likely are two
positions to share a hash, and what does a move cost?

**Setting.** For a finite set $F$ of features and a uniform table of keys $k : F \to G$ with
values in a finite additive group $G$, the hash of a position $S \subseteq F$ is
$z_k(S) = \sum_{f \in S} k(f)$. A probability is a fraction of the $|G|^{|F|}$ tables. For
$G = (\mathbb{Z}/2)^b$, the strings of $b$ bits, the sum is the exclusive or (XOR) and
$|G| = 2^b$.

* `zobrist`: the hash $z_k(S)$.
* `zobrist_symmDiff`: in a group in which $x + x = 0$ for every $x$, the hash of the symmetric
  difference $S \mathbin{\triangle} T$ is $z_k(S) + z_k(T)$.
* `card_collision`: two different positions collide with probability exactly $1/|G|$.
* `card_pair`: for two different nonempty positions, the pair of their hashes is uniform on
  $G \times G$.
* `isUniversalOn`: through any bijection of $G$ with $\{0, \dots, |G| - 1\}$, the hashes form a
  universal family; the exact number of collisions is that of `card_collision`.
* `card_someCollision_le`: some two of $N$ fixed different positions collide with probability at
  most $N(N - 1)/(2|G|)$.

**Reading.** With XOR, one XOR per feature added or removed is enough to update the hash, two for a
move that removes a feature and adds one (`zobrist_symmDiff`). The hashes of two different nonempty
positions are independent and uniform, but three hashes need not be independent: with XOR the hash
of $S_1 \mathbin{\triangle} S_2$ is the XOR of the hashes of $S_1$ and $S_2$ for every table (an
example is in the tests).

## References

* A. L. Zobrist, *A new hashing method with application for game playing*, Technical Report 88,
  Computer Sciences Department, University of Wisconsin (1970).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ZobristHashing

open Finset

variable {F G : Type*} [AddCommGroup G]

/-- **The Zobrist hash of a position, for a table of keys with values in a commutative additive
group.** For a set $F$ of features, a commutative additive group $G$, a table of keys
$k : F \to G$ and a finite position $S \subseteq F$, the hash of $S$ is the sum
$z_k(S) = \sum_{f \in S} k(f)$ of the keys of its features. For the strings of $b$ bits under
exclusive or, it is the XOR of the keys.

Source: in substance, A. L. Zobrist, *A new hashing method with application for game playing*,
Technical Report 88, Computer Sciences Department, University of Wisconsin (1970). -/
def zobrist (k : F → G) (S : Finset F) : G := ∑ f ∈ S, k f

-- The hash is additive in the table.
private theorem zobrist_add (k k' : F → G) (S : Finset F) :
    zobrist (k + k') S = zobrist k S + zobrist k' S :=
  sum_add_distrib

-- The hash under the table with one key `a` at the feature `f` and `0` elsewhere.
private theorem zobrist_single [DecidableEq F] (f : F) (a : G) (S : Finset F) :
    zobrist (Pi.single f a) S = if f ∈ S then a else 0 :=
  sum_pi_single' f a S

/-- **In a commutative additive group in which $x + x = 0$ for every $x$, the Zobrist hash of a
symmetric difference is the sum of the hashes.** Let $G$ be a commutative additive group with
$x + x = 0$ for every $x \in G$, let $k : F \to G$ be a table of keys and let $S$ and $T$ be finite
positions. Then

$$z_k(S \mathbin{\triangle} T) = z_k(S) + z_k(T).$$

For the strings of $b$ bits under exclusive or, adding or removing a feature changes the hash by one
XOR, and a move, which removes a feature and adds one, by two.

Source: in substance, A. L. Zobrist, *A new hashing method with application for game playing*,
Technical Report 88, Computer Sciences Department, University of Wisconsin (1970). -/
theorem zobrist_symmDiff [DecidableEq F] (hG : ∀ x : G, x + x = 0) (k : F → G)
    (S T : Finset F) : zobrist k (symmDiff S T) = zobrist k S + zobrist k T := by
  have hS := sum_sdiff (f := k) (inter_subset_left : S ∩ T ⊆ S)
  have hT := sum_sdiff (f := k) (inter_subset_right : S ∩ T ⊆ T)
  rw [sdiff_inter_self_left] at hS
  rw [sdiff_inter_self_right] at hT
  rw [zobrist, zobrist, zobrist, symmDiff_def,
    sum_union (disjoint_sdiff_sdiff : Disjoint (S \ T) (T \ S)), ← hS, ← hT,
    add_add_add_comm, hG, add_zero]

-- The difference of the hashes of two positions, as an additive map of the table.
private def diffHom (S T : Finset F) : (F → G) →+ G :=
  AddMonoidHom.mk' (fun k => zobrist k S - zobrist k T) fun k k' => by
    simp only [zobrist_add, add_sub_add_comm]

-- For two different positions, every difference of hashes is attained.
private theorem diffHom_surjective {S T : Finset F} (hST : S ≠ T) :
    Function.Surjective (diffHom (G := G) S T) := by
  classical
  intro g
  obtain ⟨f, hf⟩ := symmDiff_nonempty.2 hST
  rcases mem_symmDiff.1 hf with ⟨hS, hT⟩ | ⟨hT, hS⟩
  · exact ⟨Pi.single f g, by simp [diffHom, zobrist_single, hS, hT]⟩
  · exact ⟨Pi.single f (-g), by simp [diffHom, zobrist_single, hS, hT]⟩

-- The pair of hashes of two positions, as an additive map of the table.
private def pairHom (S T : Finset F) : (F → G) →+ G × G :=
  AddMonoidHom.mk' (fun k => (zobrist k S, zobrist k T)) fun k k' => by
    simp only [zobrist_add, Prod.mk_add_mk]

-- For two different nonempty positions, every pair of hashes is attained.
private theorem pairHom_surjective {S T : Finset F} (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : S ≠ T) : Function.Surjective (pairHom (G := G) S T) := by
  classical
  rintro ⟨x, y⟩
  by_cases hsub : S ⊆ T
  · obtain ⟨g, hgT, hgS⟩ := not_subset.1 fun h => hST (subset_antisymm hsub h)
    obtain ⟨f, hf⟩ := hS
    refine ⟨Pi.single f x + Pi.single g (y - x), ?_⟩
    simp [pairHom, zobrist_add, zobrist_single, hf, hsub hf, hgT, hgS]
  · obtain ⟨f, hfS, hfT⟩ := not_subset.1 hsub
    obtain ⟨g, hg⟩ := hT
    refine ⟨Pi.single f (x - if g ∈ S then y else 0) + Pi.single g y, ?_⟩
    by_cases hgS : g ∈ S <;> simp [pairHom, zobrist_add, zobrist_single, hfS, hfT, hg, hgS]

variable [Fintype F] [DecidableEq F] [Fintype G]

/-- **For a finite set of features and a uniform table of keys with values in a finite additive
group $G$, the Zobrist hashes of two positions form a universal family through any bijection of $G$
with $\{0, \dots, |G| - 1\}$.** Let $F$ be a finite set of features, $G$ a finite commutative
additive group and $e$ a bijection of $G$ with $\{0, \dots, |G| - 1\}$. Indexed by the $|G|^{|F|}$
tables $k : F \to G$, the functions $S \mapsto e(z_k(S))$ on the positions $S \subseteq F$ form a
universal family: for two different positions, the tables under which they collide are at most a
fraction $1/|G|$ of all tables; it is exactly that fraction, by the count of the collisions of two
different positions.

Source: in substance, A. L. Zobrist, *A new hashing method with application for game playing*,
Technical Report 88, Computer Sciences Department, University of Wisconsin (1970); universal
families are those of J. L. Carter and M. N. Wegman, *Universal classes of hash functions*,
Journal of Computer and System Sciences 18 (1979). -/
theorem isUniversalOn (e : G ≃ Fin (Fintype.card G)) :
    UniversalHashing.IsUniversalOn (univ : Finset (F → G)) fun k S => e (zobrist k S) := by
  classical
  refine ⟨Fintype.card_pos, univ_nonempty, fun S T hST => le_of_eq ?_⟩
  have h := SAT.MaxSAT.ThreeWise.card_fiber_mul (diffHom (G := G) S T)
    (diffHom_surjective hST) 0
  rw [card_univ, ← h]
  congr 2
  ext k
  simp [diffHom, sub_eq_zero]

variable [DecidableEq G]

/-- **For a finite set of features and a uniform table of keys with values in a finite additive
group $G$, two different positions collide with probability exactly $1/|G|$.** Let $F$ be a
finite set of features, $G$ a finite commutative additive group and $S \ne T$ two positions.
Among the $|G|^{|F|}$ tables $k : F \to G$, the number of those with $z_k(S) = z_k(T)$, multiplied
by $|G|$, is $|G|^{|F|}$. For the strings of $b$ bits under exclusive or the probability is
$2^{-b}$.

Source: in substance, A. L. Zobrist, *A new hashing method with application for game playing*,
Technical Report 88, Computer Sciences Department, University of Wisconsin (1970). -/
theorem card_collision {S T : Finset F} (hST : S ≠ T) :
    #{k : F → G | zobrist k S = zobrist k T} * Fintype.card G =
      Fintype.card G ^ Fintype.card F := by
  have h := SAT.MaxSAT.ThreeWise.card_fiber_mul (diffHom (G := G) S T)
    (diffHom_surjective hST) 0
  rw [Fintype.card_fun] at h
  rw [← h]
  congr 2
  ext k
  simp [diffHom, sub_eq_zero]

/-- **For a finite set of features and a uniform table of keys with values in a finite additive
group $G$, the hashes of two different nonempty positions form a uniform pair on $G \times G$.** Let
$F$ be a finite set of features, $G$ a finite commutative additive group, $S \ne T$ two nonempty
positions and $x, y \in G$. Among the $|G|^{|F|}$ tables $k : F \to G$, the number of those with
$z_k(S) = x$ and $z_k(T) = y$, multiplied by $|G|^2$, is $|G|^{|F|}$: the hashes of two positions
are independent and uniform. Three hashes need not be independent: with exclusive or, the hash of
$S \mathbin{\triangle} T$ is the sum of those of $S$ and $T$.

Source: in substance, A. L. Zobrist, *A new hashing method with application for game playing*,
Technical Report 88, Computer Sciences Department, University of Wisconsin (1970). -/
theorem card_pair {S T : Finset F} (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ≠ T) (x y : G) :
    #{k : F → G | zobrist k S = x ∧ zobrist k T = y} * Fintype.card G ^ 2 =
      Fintype.card G ^ Fintype.card F := by
  have h := SAT.MaxSAT.ThreeWise.card_fiber_mul (pairHom (G := G) S T)
    (pairHom_surjective hS hT hST) (x, y)
  rw [Fintype.card_prod, Fintype.card_fun] at h
  rw [sq, ← h]
  congr 2

/-- **For a finite set of features and a uniform table of keys with values in a finite additive
group $G$, some two of $N$ fixed different positions collide with probability at most
$N(N - 1)/(2|G|)$.** Let $F$ be a finite set of features, $G$ a finite commutative additive group
and $P$ a finite set of $N$ positions. Among the $|G|^{|F|}$ tables $k : F \to G$, the number of
those under which two different positions of $P$ share a hash, multiplied by $|G|$, is at most
$\binom{N}{2} |G|^{|F|}$.

Source: in substance, A. L. Zobrist, *A new hashing method with application for game playing*,
Technical Report 88, Computer Sciences Department, University of Wisconsin (1970). -/
theorem card_someCollision_le (P : Finset (Finset F)) :
    #{k : F → G | ∃ S ∈ P, ∃ T ∈ P, S ≠ T ∧ zobrist k S = zobrist k T} * Fintype.card G ≤
      P.card.choose 2 * Fintype.card G ^ Fintype.card F := by
  set C : Finset (Finset F) → Finset (F → G) :=
    fun Q => {k | ∀ S ∈ Q, ∀ T ∈ Q, zobrist k S = zobrist k T} with hC
  have hsub : ({k : F → G | ∃ S ∈ P, ∃ T ∈ P, S ≠ T ∧ zobrist k S = zobrist k T} :
      Finset (F → G)) ⊆ (P.powersetCard 2).biUnion C := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    obtain ⟨S, hS, T, hT, hST, h⟩ := hk
    rw [mem_biUnion]
    refine ⟨{S, T}, mem_powersetCard.2 ⟨insert_subset hS (singleton_subset_iff.2 hT),
      Finset.card_pair hST⟩, ?_⟩
    simp only [hC, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rintro A (rfl | rfl) B (rfl | rfl) <;> simp [h]
  have hcard : ∀ Q ∈ P.powersetCard 2, #(C Q) * Fintype.card G =
      Fintype.card G ^ Fintype.card F := by
    intro Q hQ
    obtain ⟨S, T, hST, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hQ).2
    rw [← card_collision (G := G) hST]
    congr 2
    ext k
    simp only [hC, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      exact h S (Or.inl rfl) T (Or.inr rfl)
    · rintro h A (rfl | rfl) B (rfl | rfl) <;> simp [h]
  calc _ ≤ #((P.powersetCard 2).biUnion C) * Fintype.card G :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ Q ∈ P.powersetCard 2, #(C Q)) * Fintype.card G :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ Q ∈ P.powersetCard 2, #(C Q) * Fintype.card G := sum_mul _ _ _
    _ = ∑ _Q ∈ P.powersetCard 2, Fintype.card G ^ Fintype.card F := sum_congr rfl hcard
    _ = P.card.choose 2 * Fintype.card G ^ Fintype.card F := by
        rw [sum_const, card_powersetCard, smul_eq_mul]

end Cslib.Algorithms.Lean.ZobristHashing
