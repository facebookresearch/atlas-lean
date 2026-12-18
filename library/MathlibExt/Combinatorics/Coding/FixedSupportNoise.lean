/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Random substitutions on fixed coordinates of an arbitrary code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.5, Theorem 7.5.1, pp. 147–151. The book gives an asymptotic
fixed-support isolation bound with distance slack and a sufficiently large alphabet. Here the
error fraction is bounded by a finite count using size-$r$ witnesses.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.FixedSupportNoise
open Finset

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Received words on a prescribed error support.** Fix a word $c$ of length $n$ on a finite
alphabet and a set $S$ of positions. This is the set of all words that disagree with $c$
precisely at the positions in $S$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.5, Theorem 7.5.1, pp. 147–151 (fixed-location noise model). -/
def words (c : Fin n → α) (S : Finset (Fin n)) : Finset (Fin n → α) :=
  Fintype.piFinset fun i ↦ if i ∈ S then univ.erase (c i) else {c i}

/-- **Ambiguous outputs on prescribed positions.** For length-$n$ words over a finite alphabet,
fix a finite code $C$, a reference word $c$ and a set $S$ of positions. Keep the outputs
differing from $c$ exactly on $S$ and at Hamming distance at most $|S|$ from some $w\in C$
other than $c$. Hamming distance counts unequal coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.5, Theorem 7.5.1, pp. 147–151 (competing codewords). -/
def bad (C : Finset (Fin n → α)) (c : Fin n → α) (S : Finset (Fin n)) :=
  (words c S).filter fun y ↦ ∃ w ∈ C, w ≠ c ∧ hammingDist w y ≤ S.card

private lemma mem_words {c y : Fin n → α} {S : Finset (Fin n)} :
    y ∈ words c S ↔ ∀ i, y i ≠ c i ↔ i ∈ S := by
  rw [words, Fintype.mem_piFinset]; apply forall_congr'; intro i
  by_cases h : i ∈ S <;> simp [h]

omit [Fintype α] in
private lemma dist_le {u v : Fin n → α} {B : Finset (Fin n)} (h : ∀ i ∉ B, u i = v i) :
    hammingDist u v ≤ B.card := by
  apply card_le_card; intro i hi; exact not_not.mp fun hn ↦ (mem_filter.mp hi).2 (h i hn)

private lemma card_words (c : Fin n → α) (S : Finset (Fin n)) :
    (words c S).card = (Fintype.card α - 1)^S.card := by
  simp [words, Fintype.card_piFinset, apply_ite]

private def bucket (C : Finset (Fin n → α)) (c : Fin n → α) (S B : Finset (Fin n)) :=
  (words c S).filter fun y ↦ ∃ w ∈ C, w ≠ c ∧ ∀ i ∉ B, w i = y i

private lemma bucket_bound {C : Finset (Fin n → α)} {c : Fin n → α} {S B : Finset (Fin n)}
    {d : ℕ} (hC : (C : Set (Fin n → α)).Pairwise (fun u v ↦ d ≤ hammingDist u v))
    (hc : c ∈ C) (hB : B.card = S.card) (hd : S.card < d) :
    (bucket C c S B).card * (Fintype.card α - 1)^(d-S.card-1) ≤ (words c S).card := by
  classical
  let A := bucket C c S B
  rcases A.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · change A.card * _ ≤ _; simp [h]
  obtain ⟨hyS, w, hw, hwc, hwy⟩ := mem_filter.mp hy
  have hsized : d ≤ B.card + (S \ B).card := by
    have hs : hammingDist w c ≤ (B ∪ (S \ B)).card := dist_le fun i hi ↦ by
      have hb : i ∉ B := fun h ↦ hi (mem_union_left _ h)
      have hs : i ∉ S := fun h ↦ hi (mem_union_right _ (mem_sdiff.mpr ⟨h,hb⟩))
      exact (hwy i hb).trans (not_ne_iff.mp (mt ((mem_words.mp hyS) i).mp hs))
    exact (hC hw hc hwc).trans (hs.trans (card_union_le _ _))
  obtain ⟨H, hH, hcard⟩ := exists_subset_card_eq (show d-S.card-1 ≤ (S \ B).card by omega)
  have hHS : H ⊆ S := hH.trans sdiff_subset
  let eraseH (z : Fin n → α) (i : Fin n) := if i ∈ H then c i else z i
  have hinj : (A : Set _).InjOn eraseH := by
    intro z hz z' hz' he
    obtain ⟨_, u, hu, _, huz⟩ := mem_filter.mp hz
    obtain ⟨_, v, hv, _, hvz⟩ := mem_filter.mp hz'
    have hout (i) (hi : i ∉ H) : z i = z' i := by simpa [eraseH, hi] using congrFun he i
    have huv : u = v := by
      by_contra hne
      have hs : hammingDist u v ≤ (B ∪ H).card := dist_le fun i hi ↦ by
        obtain ⟨hb, hh⟩ := not_or.mp (mt mem_union.mpr hi)
        exact (huz i hb).trans ((hout i hh).trans (hvz i hb).symm)
      have h₁ := hs.trans (card_union_le _ _); have h₂ := hC hu hv hne
      omega
    subst v; funext i; by_cases hi : i ∈ H
    · have hb := (mem_sdiff.mp (hH hi)).2
      exact (huz i hb).symm.trans (hvz i hb)
    · exact hout i hi
  have hmap : (A : Set _).MapsTo eraseH (words c (S \ H)) := by
    intro z hz; apply mem_words.mpr; intro i
    have hh := mem_words.mp (mem_filter.mp hz).1 i
    by_cases hi : i ∈ H <;> simp [eraseH, hi, hh]
  have hle := card_le_card_of_injOn eraseH hmap hinj
  change A.card * _ ≤ _
  rw [card_words] at hle ⊢
  calc _ ≤ (Fintype.card α - 1)^((S \ H).card) * (Fintype.card α - 1)^H.card := by
           rw [hcard]; exact Nat.mul_le_mul_right _ hle
       _ = _ := by rw [← pow_add, card_sdiff_add_card_eq_card hHS]

/-- **Fixed-support ambiguity bound.** Let $C$ be a finite code of length $n$ over a finite
alphabet of $q$ symbols, with distance at least $d$ between distinct codewords. Fix $c\in C$
and a set $S$ of $r<d$ positions. There are $T=\max\{q-1,0\}^r$ words differing from $c$ on
precisely $S$. Let $B$ count those within Hamming distance $r$ of a second codeword. Then
$B\max\{q-1,0\}^{\max\{d-r-1,0\}}\le\binom{n}{r}T$. If $2r<d$ then $B=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.5, Theorem 7.5.1, pp. 147–151. The proof counts agreement masks
to bound the large-alphabet exceptional fraction. Here masks of exactly $r$ possible
disagreements yield the binomial factor and the finite exponent $d-r-1$; when $2r<d$ no rival
exists. -/
theorem fixed_support_bound (C : Finset (Fin n → α)) (c : Fin n → α) (S : Finset (Fin n))
    {d : ℕ} (hc : c ∈ C) (hd : S.card < d)
    (hC : (C : Set (Fin n → α)).Pairwise (fun u v ↦ d ≤ hammingDist u v)) :
    (words c S).card = (Fintype.card α - 1)^S.card ∧
    (bad C c S).card * (Fintype.card α - 1)^(d-S.card-1) ≤ n.choose S.card * (words c S).card ∧
    (2*S.card < d → bad C c S = ∅) := by
  classical
  refine ⟨card_words .., ?_, ?_⟩
  · let Bs := (univ : Finset (Fin n)).powersetCard S.card
    have hcov : bad C c S ⊆ Bs.biUnion (bucket C c S) := by
      intro y hy
      obtain ⟨hyS, w, hw, hne, hdist⟩ := mem_filter.mp hy
      obtain ⟨B, hsub, _, heq⟩ := exists_subsuperset_card_eq
        (subset_univ (univ.filter fun i ↦ w i ≠ y i)) hdist (card_le_univ S)
      exact mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨subset_univ _, heq⟩,
        mem_filter.mpr ⟨hyS, w, hw, hne, fun i hi ↦ not_ne_iff.mp fun h ↦
          hi (hsub (mem_filter.mpr ⟨mem_univ i, h⟩))⟩⟩
    calc _ ≤ (∑ B ∈ Bs, (bucket C c S B).card) * _ :=
             Nat.mul_le_mul_right _ ((card_le_card hcov).trans card_biUnion_le)
         _ ≤ ∑ _B ∈ Bs, (words c S).card := by
             rw [sum_mul]
             exact sum_le_sum fun B hB ↦ bucket_bound hC hc (mem_powersetCard.mp hB).2 hd
         _ = _ := by simp [Bs]
  · intro h; apply eq_empty_iff_forall_notMem.mpr; intro y hy
    obtain ⟨hyS,w,hw,hne,hwy⟩ := mem_filter.mp hy
    have hyc := dist_le (B := S) (fun i hi ↦ not_ne_iff.mp (mt (mem_words.mp hyS i).mp hi))
    have hbad := (hC hw hc hne).trans (hammingDist_triangle w y c)
    omega

/-- **Finite exponential estimate.** Let a length-$n$ code have minimum pairwise distance at
least $d$ over $q\ge 2$ symbols. Fix a transmitted codeword and a support of size $r$. For
integers $b,s\ge0$ satisfying $2^b\le q-1$, $n\le bs$, and $r+1+2s\le d$, at most a
fraction $(q-1)^{-s}$ of the independent uniform substitutions on that support have a
competing codeword within distance $r$. The inequality is stated without division.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.5, Theorem 7.5.1, pp. 147–151, states asymptotic decay with
relative-distance slack. Here $2^b\le q-1$, $n\le bs$ and $r+1+2s\le d$ give the explicit
finite fraction $(q-1)^{-s}$. -/
theorem exponential_bound (C : Finset (Fin n → α)) (c : Fin n → α) (S : Finset (Fin n))
    {d b s : ℕ} (hc : c ∈ C) (hC : (C : Set (Fin n → α)).Pairwise (fun u v ↦ d ≤ hammingDist u v))
    (hq : 2 ^ b ≤ Fintype.card α - 1) (hn : n ≤ b * s) (hg : S.card + 1 + 2 * s ≤ d) :
    (bad C c S).card * (Fintype.card α - 1)^s ≤ (words c S).card := by
  let Q := Fintype.card α - 1
  have hQ : 0 < Q := (Nat.two_pow_pos _).trans_le hq
  have hn' : n.choose S.card ≤ Q^s := calc
    _ ≤ 2^n := Nat.choose_le_two_pow ..
    _ ≤ 2^(b*s) := Nat.pow_le_pow_right (by decide) hn
    _ = (2^b)^s := pow_mul ..
    _ ≤ Q^s := Nat.pow_le_pow_left hq s
  have hcount := (fixed_support_bound C c S hc (by omega : S.card < d) hC).2.1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Q^s from Nat.pow_pos hQ)
  calc (bad C c S).card * Q^s * Q^s = (bad C c S).card * Q^(s+s) := by rw [pow_add, mul_assoc]
       _ ≤ (bad C c S).card * Q^(d-S.card-1) :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by omega))
       _ ≤ _ := hcount
       _ ≤ _ := by rw [mul_comm (words c S).card]; exact Nat.mul_le_mul_right _ hn'

end MathlibExt.Combinatorics.Coding.FixedSupportNoise
