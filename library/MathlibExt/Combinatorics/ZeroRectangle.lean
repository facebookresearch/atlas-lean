/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover
import Mathlib.Tactic

/-! # Zero rectangles and the size of a bipartite matching -/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.ZeroRectangle

variable {R C : Type*}

/-- **Matching a specified set of rows.**
For a Boolean bipartite adjacency matrix, true entries are edges and false entries are zeros.
A finite row set $S$ is matchable if its rows can be sent injectively to columns along edges.
The matching need not cover rows outside $S$ or columns outside its image.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§3.2, Theorem 3.2.2, p. 60, uses distinct representatives for a bipartite matching. The encoding
by an embedding on the row subtype is used here for partial as well as full matchings. -/
def Matchable (M : Matrix R C Bool) (S : Finset R) : Prop :=
  ∃ f : S ↪ C, ∀ i : S, M i (f i) = true

/-- **An all-zero row-column rectangle.**
For finite sets $I$ of rows and $J$ of columns in a Boolean adjacency matrix, the rectangle
$I\times J$ is zero if none of its pairs is an edge. Either side may be empty, in which case
the condition holds regardless of the other side.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for row and column sets with no crossing edge in a square matrix.
The rectangular Boolean predicate, including empty sides, is defined here. -/
def IsZero (M : Matrix R C Bool) (I : Finset R) (J : Finset C) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, M i j = false

-- The bipartite graph on `R ⊕ C` with one edge per `true` entry of `M`.
private def rcGraph (M : Matrix R C Bool) : SimpleGraph (R ⊕ C) where
  Adj x y := (∃ i j, x = .inl i ∧ y = .inr j ∧ M i j = true) ∨
    (∃ i j, x = .inr j ∧ y = .inl i ∧ M i j = true)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨i, j, h1, h2, h3⟩ | ⟨i, j, h1, h2, h3⟩
    exacts [Or.inr ⟨i, j, h2, h1, h3⟩, Or.inl ⟨i, j, h2, h1, h3⟩]⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨i, j, rfl, h, _⟩ | ⟨i, j, rfl, h, _⟩ <;> cases h⟩

@[simp] private theorem rcGraph_inl_inr {M : Matrix R C Bool} {i : R} {j : C} :
    (rcGraph M).Adj (.inl i) (.inr j) ↔ M i j = true := by simp [rcGraph]
@[simp] private theorem rcGraph_inr_inl {M : Matrix R C Bool} {i : R} {j : C} :
    (rcGraph M).Adj (.inr j) (.inl i) ↔ M i j = true := by simp [rcGraph]
@[simp] private theorem rcGraph_inl_inl {M : Matrix R C Bool} {i k : R} :
    ¬ (rcGraph M).Adj (.inl i) (.inl k) := by simp [rcGraph]
@[simp] private theorem rcGraph_inr_inr {M : Matrix R C Bool} {j k : C} :
    ¬ (rcGraph M).Adj (.inr j) (.inr k) := by simp [rcGraph]

variable [Fintype R] [Fintype C]

-- The matched rows of I have distinct neighbors outside J; the rest are unmatched rows.
private theorem rectangle_bound {M : Matrix R C Bool} {S I : Finset R} {J : Finset C}
    (matched : Matchable M S) (zero : IsZero M I J) :
    I.card + J.card + S.card ≤ Fintype.card R + Fintype.card C := by
  classical
  obtain ⟨f, hf⟩ := matched
  let g (i : ↥(I ∩ S)) : ↥(Jᶜ) :=
    ⟨f ⟨i, (mem_inter.mp i.property).2⟩, mem_compl.mpr fun hj => by
      have edge := hf ⟨i, (mem_inter.mp i.property).2⟩
      rw [zero i (mem_inter.mp i.property).1 _ hj] at edge
      contradiction⟩
  have inj : Function.Injective g := by
    intro i k e
    exact Subtype.ext (congrArg (fun j : S => (j : R)) (f.injective (congrArg Subtype.val e)))
  have bound := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_coe, card_compl] at bound
  have sub : I \ S ⊆ Sᶜ := fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have miss := card_le_card sub
  rw [card_compl] at miss
  have split := card_sdiff_add_card_inter I S
  have := S.card_le_univ; have := J.card_le_univ
  omega

/-- **Zero-rectangle criterion for a prescribed matching deficiency.**
Let a Boolean matrix have $r$ rows and $c$ columns, both finite, and fix a nonnegative integer
$d$. A matching leaves at most $d$ rows unmatched if and only if every all-zero rectangle
with row set $I$ and column set $J$ satisfies $|I|+|J|\le c+d$. Matching means choosing
one true entry in each matched row, with distinct columns. No assumption $r=c$ is needed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for a witness to failure of perfect matching in the square case.
The equivalence for rectangular matrices and arbitrary allowed row deficiency is derived here
using finite Hall matching. -/
theorem matchable_with_deficit_iff (M : Matrix R C Bool) (d : ℕ) :
    (∃ S : Finset R, Matchable M S ∧ Fintype.card R ≤ S.card + d) ↔
      ∀ I J, IsZero M I J → I.card + J.card ≤ Fintype.card C + d := by
  classical
  constructor
  · rintro ⟨S, mat, size⟩ I J z
    have := rectangle_bound mat z
    omega
  · intro bound
    let N (i : R) := Finset.univ.filter fun j : C => M i j = true
    let T (i : R) := (N i).disjSum (Finset.univ : Finset (Fin d))
    have hall (I : Finset R) : I.card ≤ (I.biUnion T).card := by
      by_cases ne : I.Nonempty
      · have z : IsZero M I (I.biUnion N)ᶜ := by
          intro i hi j hj
          cases e : M i j with
          | false => rfl
          | true => exact False.elim ((mem_compl.mp hj) (mem_biUnion.mpr
              ⟨i, hi, mem_filter.mpr ⟨mem_univ _, e⟩⟩))
        have b := bound _ _ z
        rw [card_compl] at b
        have hN := (I.biUnion N).card_le_univ
        have U : I.biUnion T = (I.biUnion N).disjSum (Finset.univ : Finset (Fin d)) := by
          ext x
          cases x with
          | inl j => simp [T]
          | inr j => simpa [T] using (show ∃ a, a ∈ I from ⟨ne.choose, ne.choose_spec⟩)
        rw [U, card_disjSum, card_univ, Fintype.card_fin]; omega
      · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 hall
    let S := Finset.univ.filter fun i : R => (f i).isLeft
    have left (i : S) := (mem_filter.mp i.property).2
    let g (i : S) := (f i).getLeft (left i)
    have gl (i : S) : Sum.inl (g i) = f i := Sum.inl_getLeft ..
    have right (i : ↥(Sᶜ)) : (f i).isRight := by
      have h := mem_compl.mp i.property
      cases E : f i <;> simp_all [S]
    let extra (i : ↥(Sᶜ)) := (f i).getRight (right i)
    have er (i : ↥(Sᶜ)) : Sum.inr (extra i) = f i := Sum.inr_getRight ..
    have boundExtra := Fintype.card_le_of_injective extra (show Function.Injective extra by
      intro i j e
      exact Subtype.ext (inj ((er i).symm.trans ((congrArg Sum.inr e).trans (er j)))))
    simp only [Fintype.card_coe, card_compl, Fintype.card_fin] at boundExtra
    refine ⟨S, ⟨⟨g, fun i j e => Subtype.ext (inj ((gl i).symm.trans
      ((congrArg Sum.inl e).trans (gl j))))⟩, ?_⟩, by omega⟩
    intro i
    have h := good i
    rw [← gl i] at h
    exact (mem_filter.mp (inl_mem_disjSum.mp h)).2

/-- **A missing perfect matching has an oversized zero rectangle, and conversely.**
In an $n\times n$ Boolean matrix a perfect matching is a permutation selecting a true entry
in every row. No such permutation exists if and only if one can choose rows $I$ and columns
$J$ with $|I|+|J|>n$ and all entries of $I\times J$ false. The threshold concerns the sum
of the two sizes, not the area. The equivalence also covers $n=0$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for the rectangle when there is no perfect matching. The proof,
converse and explicit empty-matrix case are provided here. -/
theorem no_perfect_iff_zero_rectangle {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    (¬ ∃ π : Equiv.Perm (Fin n), ∀ i, M i (π i) = true) ↔
      ∃ I J, IsZero M I J ∧ n < I.card + J.card := by
  classical
  have allRows : (∃ S : Finset (Fin n), Matchable M S ∧ n ≤ S.card + 0) ↔
      ∃ π : Equiv.Perm (Fin n), ∀ i, M i (π i) = true := by
    constructor
    · rintro ⟨S, ⟨f, hf⟩, big⟩
      have eq := eq_univ_of_card S (show S.card = Fintype.card (Fin n) by
        have := S.card_le_univ; simp at this ⊢; omega)
      subst S
      let g (i : Fin n) := f ⟨i, mem_univ _⟩
      have inj : Function.Injective g := fun _ _ e => congrArg Subtype.val (f.injective e)
      exact ⟨Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩,
        fun i => hf ⟨i, mem_univ _⟩⟩
    · rintro ⟨π, hπ⟩
      refine ⟨univ, ⟨⟨fun i => π i, fun _ _ e => Subtype.ext (π.injective e)⟩, fun i => hπ _⟩, ?_⟩
      simp
  have criterion := matchable_with_deficit_iff M 0
  simp only [Fintype.card_fin, Nat.add_zero] at criterion allRows
  rw [← allRows, criterion]; push Not; rfl

-- Kőnig's theorem on `rcGraph M`: a matching, and the rows and columns off a minimum cover.
open MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted in
private theorem konig_rect (M : Matrix R C Bool) :
    ∃ S I : Finset R, ∃ J : Finset C, Matchable M S ∧ IsZero M I J ∧
      Fintype.card R + Fintype.card C ≤ S.card + I.card + J.card := by
  classical
  have bip : (rcGraph M).IsBipartite :=
    SimpleGraph.IsBipartiteWith.isBipartite (s := Set.range Sum.inl) (t := Set.range Sum.inr)
      ⟨Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h),
        by rintro (i | j) (k | l) h <;> simp_all⟩
  obtain ⟨N, K, hN, hK, eq⟩ :=
    konig_matching_cover_general (rcGraph M) bip
  let S := univ.filter fun i : R => Sum.inl i ∈ N.verts
  let I := univ.filter fun i : R => Sum.inl i ∉ K
  let J := univ.filter fun j : C => Sum.inr j ∉ K
  have part (i : S) : ∃ j, N.Adj (.inl i) (.inr j) := by
    obtain ⟨w, hw, _⟩ := hN (mem_filter.mp i.property).2
    rcases w with k | j
    · exact absurd (N.adj_sub hw) rcGraph_inl_inl
    · exact ⟨j, hw⟩
  let f (i : S) : C := (part i).choose
  have hf (i : S) : N.Adj (.inl i) (.inr (f i)) := (part i).choose_spec
  have inj : Function.Injective f := by
    intro a b e
    have ha := (hf a).symm; have hb := (hf b).symm; rw [e] at ha
    obtain ⟨_, _, u⟩ := hN ha.fst_mem
    exact Subtype.ext (Sum.inl_injective ((u _ ha).trans (u _ hb).symm))
  have mat : Matchable M S := ⟨⟨f, inj⟩, fun i => rcGraph_inl_inr.mp (N.adj_sub (hf i))⟩
  have zero : IsZero M I J := by
    intro i hi j hj
    cases e : M i j with
    | false => rfl
    | true =>
      rcases hK (rcGraph_inl_inr.mpr e) with h | h
      · exact absurd h (mem_filter.mp hi).2
      · exact absurd h (mem_filter.mp hj).2
  -- The matching has at most `S.card` edges.
  have edges : N.edgeSet.ncard ≤ S.card := by
    let g (i : S) : N.edgeSet := hN.toEdge ⟨.inl i, (mem_filter.mp i.property).2⟩
    have sur : Function.Surjective g := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h x y =>
        have hxy : N.Adj x y := he
        rcases x with i | j <;> rcases y with k | l
        · exact absurd (N.adj_sub hxy) rcGraph_inl_inl
        · exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hxy.fst_mem⟩⟩, hN.toEdge_eq_of_adj hxy⟩
        · refine ⟨⟨k, mem_filter.mpr ⟨mem_univ _, hxy.snd_mem⟩⟩, ?_⟩
          rw [show g _ = _ from hN.toEdge_eq_of_adj hxy.symm]
          exact Subtype.ext Sym2.eq_swap
        · exact absurd (N.adj_sub hxy) rcGraph_inr_inr
    have := Nat.card_le_card_of_surjective g sur
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at this
  have cover : K.ncard + I.card + J.card = Fintype.card R + Fintype.card C := by
    have split : (K.toFinset)ᶜ = I.disjSum J := by
      ext x; rcases x with i | j <;> simp [I, J]
    have := congrArg Finset.card split
    rw [card_compl, card_disjSum, Fintype.card_sum, ← Set.ncard_eq_toFinset_card'] at this
    have := Set.ncard_le_ncard (Set.subset_univ K)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum] at this
    omega
  exact ⟨S, I, J, mat, zero, by omega⟩

/-- **A maximum matching and a sharp zero-rectangle witness.**
Let $M$ be a finite Boolean bipartite adjacency matrix with $r$ rows and $c$ columns. There
are a matchable row set $S$ of largest size and an all-zero rectangle $I\times J$ of largest
side-size sum. They satisfy $|S|+|I|+|J|=r+c$, with $J$ consisting of precisely those columns
having no neighbor in $I$. Thus the number of rows missed by a maximum matching is exactly
$|I|-|N(I)|$, where $N(I)$ is the set of neighbors of $I$. No square or nonemptiness
assumption is necessary, and empty sides of a zero rectangle are allowed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§3.2.1, Lemma 3.2.5, p. 62 (not read; unverified), for the duality between maximum
matchings and minimum covers. The matrix form of the certificate, with its canonical column
set, is derived here from Kőnig's theorem `konig_matching_cover_general`. -/
theorem maximum_matching_witness (M : Matrix R C Bool) :
    ∃ S I : Finset R, ∃ J : Finset C,
      Matchable M S ∧ IsZero M I J ∧ (∀ T, Matchable M T → T.card ≤ S.card) ∧
      (∀ A B, IsZero M A B → A.card + B.card ≤ I.card + J.card) ∧
      (∀ j, j ∈ J ↔ ∀ i ∈ I, M i j = false) ∧
      S.card + I.card + J.card = Fintype.card R + Fintype.card C := by
  classical
  obtain ⟨S, I, J₀, mat, z₀, big⟩ := konig_rect M
  let J := univ.filter fun j : C => ∀ i ∈ I, M i j = false
  have z : IsZero M I J := fun i hi j hj => (mem_filter.mp hj).2 i hi
  have sub : J₀ ⊆ J := fun j hj => mem_filter.mpr ⟨mem_univ _, fun i hi => z₀ i hi j hj⟩
  have cap := rectangle_bound mat z
  have eq : S.card + I.card + J.card = Fintype.card R + Fintype.card C := by
    have := card_le_card sub; omega
  refine ⟨S, I, J, mat, z, fun T hT => ?_, fun A B hAB => ?_, fun j => by simp [J], eq⟩
  · have := rectangle_bound hT z; omega
  · have := rectangle_bound mat hAB; omega

end MathlibExt.Combinatorics.ZeroRectangle
