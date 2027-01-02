/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum
import MathlibExt.Combinatorics.Hall.FiniteBidegree

/-!
# Latin rectangles and completion

Hall's row extension theorem and Ryser's criterion for completing a Latin rectangle
in the upper left corner of a Latin square.

The square case uses the same array and injectivity conditions as the `LatinSquare`
structure for odd-order transversals. Its rows and columns are permutations. Unlike
`LatinSquareCompletionFeasible`, which allows blanks anywhere and labels the symbols
from one, the prescribed cells here form a rectangle and the symbols start at zero.
-/

open Finset Function

namespace MetaMathlibExt

variable {r s n : ℕ}

/-- **Latin rectangle.** For nonnegative integers $r,s,n$, an $r\times s$ array with
symbols in $\{0,\ldots,n-1\}$ is Latin if no symbol repeats in a row or in a column.
When $r=s=n$ this is a Latin square of order $n$. Empty rows or columns are allowed.

Source: J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed.,
Cambridge University Press, 2001. -/
public structure IsLatinRectangle (L : Fin r → Fin s → Fin n) : Prop where
  row : ∀ i, Injective (L i)
  col : ∀ j, Injective fun i => L i j

namespace IsLatinRectangle

-- A matching must cover both all the rows and all symbols with degree exactly d.
-- Give the extra rows access only to symbols of degree strictly less than d.
private theorem matching (F : Fin r → Finset (Fin n)) (hr : r ≤ n) {d : ℕ} (hd : 0 < d)
    (hrow : ∀ i, #(F i) = d) (hsym : ∀ x, #{i | x ∈ F i} ≤ d) :
    ∃ f : Fin r → Fin n, Injective f ∧ (∀ i, f i ∈ F i) ∧
      ∀ x, #{i | x ∈ F i} = d → ∃ i, f i = x := by
  let E : Fin r ⊕ Fin (n - r) → Finset (Fin n) :=
    Sum.elim F fun _ => univ.filter fun x => #{i | x ∈ F i} < d
  have hall : ∀ A : Finset (Fin r ⊕ Fin (n - r)), #A ≤ #(A.biUnion E) := by
    intro A
    have hA := card_toLeft_add_card_toRight (u := A)
    have edge (i) (hi : i ∈ A.toLeft) (x) (hx : x ∈ F i) : x ∈ A.biUnion E :=
      mem_biUnion.mpr ⟨.inl i, mem_toLeft.mp hi, hx⟩
    rcases A.toRight.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · -- Without extra rows the usual degree bounds suffice.
      have hl := finiteRelationHall_of_bidegree (fun i x => x ∈ F i) d hd
        (fun i => by simp [hrow]) hsym A.toLeft
      rw [← hA, h, card_empty, Nat.add_zero]
      refine hl.trans (card_le_card ?_)
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨i, hi, hi'⟩ := hx
      exact edge i hi x hi'
    · -- Every symbol outside the neighbourhood now has d neighbours, all outside A.
      have hc : #(A.biUnion E)ᶜ * d ≤ #(A.toLeftᶜ) * d := by
        apply card_mul_le_card_mul' (fun i x => x ∈ F i)
        · intro x hx
          have hfull : d ≤ #{i | x ∈ F i} := by
            refine le_of_not_gt fun hlt => mem_compl.mp hx (mem_biUnion.mpr ?_)
            exact ⟨.inr j, mem_toRight.mp hj, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
          refine hfull.trans (card_le_card ?_)
          intro i hi
          have hi' := (mem_filter.mp hi).2
          exact mem_filter.mpr ⟨mem_compl.mpr fun ha => mem_compl.mp hx (edge i ha x hi'), hi'⟩
        · intro i _
          rw [← hrow i]
          exact card_le_card fun x hx => (mem_filter.mp hx).2
      have hc' := Nat.le_of_mul_le_mul_right hc hd
      rw [card_compl, card_compl, Fintype.card_fin, Fintype.card_fin] at hc'
      have := card_finset_fin_le A.toRight
      have := card_finset_fin_le A.toLeft
      omega
  obtain ⟨g, hg, hgE⟩ := (all_card_le_biUnion_card_iff_exists_injective E).mp hall
  have hg' : Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg, by simp [Nat.add_sub_of_le hr]⟩
  refine ⟨fun i => g (.inl i), hg.comp Sum.inl_injective, fun i => hgE (.inl i), ?_⟩
  intro x hx
  obtain ⟨i | j, rfl⟩ := hg'.surjective x
  · exact ⟨i, rfl⟩
  · have hlt : #{i | g (.inr j) ∈ F i} < d := (mem_filter.mp (hgE (.inr j))).2
    omega

variable {L : Fin r → Fin s → Fin n}

private def gaps (L : Fin r → Fin s → Fin n) (x : Fin n) : Finset (Fin r) :=
  {i | x ∉ univ.image (L i)}

-- Each column of M has an occurrence of x. These occupy distinct rows, none of which
-- can come from a row of L that misses x.
private theorem gaps_bound (hr : r ≤ n) {M : Fin n → Fin s → Fin n}
    (hM : IsLatinRectangle M) (he : ∀ i j, M (i.castLE hr) j = L i j) (x : Fin n) :
    #(gaps L x) ≤ n - s := by
  choose f hf using fun j => (Finite.injective_iff_surjective.mp (hM.col j)) x
  change ∀ j, M (f j) j = x at hf
  have hinj : Injective f := by
    intro j k h
    apply hM.row (f j)
    rw [hf j, h, hf k]
  have hdisj : Disjoint ((gaps L x).image (Fin.castLE hr)) (univ.image f) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, hj⟩ := mem_image.mp hb
    exact (mem_filter.mp hi).2 (mem_image.mpr ⟨j, mem_univ _, by rw [← he, ← hj, hf]⟩)
  have h := card_finset_fin_le ((gaps L x).image (Fin.castLE hr) ∪ univ.image f)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (Fin.castLE_injective _),
    card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h
  omega

private theorem addColumn (hL : IsLatinRectangle L) (hr : r ≤ n) (hs : s < n)
    (hb : ∀ x, #(gaps L x) ≤ n - s) :
    ∃ M : Fin r → Fin (s + 1) → Fin n, IsLatinRectangle M ∧
      (∀ i j, M i j.castSucc = L i j) ∧ ∀ x, #(gaps M x) ≤ n - (s + 1) := by
  let F (i : Fin r) := (univ.image (L i))ᶜ
  have hrow (i) : #(F i) = n - s := by
    simp [F, card_compl, card_image_of_injective _ (hL.row i)]
  have hF (x) : (univ.filter fun i => x ∈ F i) = gaps L x := by ext; simp [gaps, F]
  obtain ⟨f, hf, hfF, hsat⟩ := matching F hr (Nat.sub_pos_of_lt hs) hrow
    (fun x => by rw [hF]; exact hb x)
  let M : Fin r → Fin (s + 1) → Fin n := fun i => Fin.snoc (L i) (f i)
  have he (i) (j : Fin s) : M i j.castSucc = L i j := by simp [M]
  refine ⟨M, ⟨?_, ?_⟩, he, ?_⟩
  · intro i
    apply Fin.snoc_injective_of_injective (hL.row i)
    rintro ⟨j, hj⟩
    exact mem_compl.mp (hfF i) (mem_image.mpr ⟨j, mem_univ _, hj⟩)
  · intro j
    cases j using Fin.lastCases with
    | last => simpa [M] using hf
    | cast j => simpa [M] using hL.col j
  · intro x
    have hsub : gaps M x ⊆ gaps L x := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp hi).2 ?_⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j.castSucc, mem_univ _, he i j⟩
    suffices #(gaps M x) < n - s by omega
    rcases (hb x).lt_or_eq with hlt | heq
    · exact (card_le_card hsub).trans_lt hlt
    obtain ⟨i, rfl⟩ := hsat x (by rw [hF, heq])
    rw [← heq]
    apply card_lt_card
    refine ⟨hsub, fun h => ?_⟩
    have hi : i ∈ gaps L (f i) := mem_filter.mpr ⟨mem_univ _, mem_compl.mp (hfF i)⟩
    exact (mem_filter.mp (h hi)).2 (mem_image.mpr ⟨Fin.last s, mem_univ _, by simp [M]⟩)

private theorem fillColumns (hL : IsLatinRectangle L) (hr : r ≤ n) (hs : s ≤ n)
    (hb : ∀ x, #(gaps L x) ≤ n - s) :
    ∃ M : Fin r → Fin n → Fin n, IsLatinRectangle M ∧ ∀ i j, M i (j.castLE hs) = L i j := by
  induction hs using Nat.decreasingInduction with
  | self => exact ⟨L, hL, fun _ _ => rfl⟩
  | of_succ s hs ih =>
    obtain ⟨M, hM, he, hb'⟩ := hL.addColumn hr hs hb
    obtain ⟨N, hN, he'⟩ := ih hM hb'
    exact ⟨N, hN, fun i j => (he' i j.castSucc).trans (he i j)⟩

/-- **Hall's extension theorem for Latin rectangles.** For integers $0\le r<n$, every
$r\times n$ Latin rectangle on $n$ symbols extends by one row to an $(r+1)\times n$
Latin rectangle on the same symbols. The first $r$ rows stay fixed, including when
there are no prescribed rows.

Source: M. Hall Jr., An existence theorem for Latin squares, Bull. Amer. Math. Soc.
51 (1945), 387–388. -/
public theorem hall_extension {L : Fin r → Fin n → Fin n} (hL : IsLatinRectangle L)
    (hr : r < n) : ∃ M : Fin (r + 1) → Fin n → Fin n,
      IsLatinRectangle M ∧ ∀ i j, M i.castSucc j = L i j := by
  have ht : IsLatinRectangle (fun j i => L i j) := ⟨hL.col, hL.row⟩
  obtain ⟨M, hM, he, _⟩ := ht.addColumn le_rfl hr (gaps_bound le_rfl ht (fun _ _ => rfl))
  exact ⟨fun i j => M j i, ⟨hM.col, hM.row⟩, fun i j => he j i⟩

/-- **Hall's completion theorem for Latin rectangles.** For integers $0\le r\le n$,
every $r\times n$ Latin rectangle on $n$ symbols is the first $r$ rows of a Latin
square of order $n$. This includes the empty square at $n=0$.

Source: M. Hall Jr., An existence theorem for Latin squares, Bull. Amer. Math. Soc.
51 (1945), 387–388. -/
public theorem hall_completion {L : Fin r → Fin n → Fin n} (hL : IsLatinRectangle L)
    (hr : r ≤ n) : ∃ S : Fin n → Fin n → Fin n,
      IsLatinRectangle S ∧ ∀ i j, S (i.castLE hr) j = L i j := by
  induction hr using Nat.decreasingInduction with
  | self => exact ⟨L, hL, fun _ _ => rfl⟩
  | of_succ r hr ih =>
    obtain ⟨M, hM, he⟩ := hL.hall_extension hr
    obtain ⟨S, hS, he'⟩ := ih hM
    exact ⟨S, hS, fun i j => (he' i.castSucc j).trans (he i j)⟩

/-- **Ryser's completion theorem for Latin rectangles.** Let $0\le r,s\le n$ be integers
and let $L$ be an $r\times s$ Latin rectangle on $n$ symbols. There is a Latin square of
order $n$ with $L$ in its upper left corner if and only if each symbol occurs in at least
$\max(0,r+s-n)$ rows of $L$. Each row contains at most one occurrence of that symbol.
The condition is automatic when $r+s\le n$, in particular for an empty rectangle.

Source: H. J. Ryser, A combinatorial theorem with an application to Latin rectangles,
Proc. Amer. Math. Soc. 2 (1951), 550–552. -/
public theorem ryser_completion (hL : IsLatinRectangle L) (hr : r ≤ n) (hs : s ≤ n) :
    (∃ S : Fin n → Fin n → Fin n, IsLatinRectangle S ∧
      ∀ i j, S (i.castLE hr) (j.castLE hs) = L i j) ↔
    ∀ x : Fin n, r + s - n ≤ #{i | x ∈ univ.image (L i)} := by
  have counts (x : Fin n) : #{i | x ∈ univ.image (L i)} + #(gaps L x) = r := by
    unfold gaps
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨S, hS, he⟩ x
    have hM : IsLatinRectangle (fun i (j : Fin s) => S i (j.castLE hs)) :=
      ⟨fun i => (hS.row i).comp (Fin.castLE_injective hs), fun j => hS.col (j.castLE hs)⟩
    have := gaps_bound hr hM he x
    have := counts x
    omega
  · intro h
    have hb (x) : #(gaps L x) ≤ n - s := by
      have := h x
      have := counts x
      omega
    obtain ⟨M, hM, he⟩ := hL.fillColumns hr hs hb
    obtain ⟨S, hS, he'⟩ := hM.hall_completion hr
    exact ⟨S, hS, fun i j => (he' i (j.castLE hs)).trans (he i j)⟩

end IsLatinRectangle

end MetaMathlibExt
