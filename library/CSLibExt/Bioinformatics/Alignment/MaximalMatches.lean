/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Occurrences
public import CSLibExt.Bioinformatics.Indexing.LCPComplexity
public import Mathlib.Data.Set.Card

/-!
# Maximal exact matches and maximal unique matches

MUMmer seeds a whole-genome alignment with the exact matches between a reference `R` and a query
`Q` that are maximal in length and at least `L` letters long: all of them, the maximal exact
matches (MEMs); only those whose string occurs exactly once in the reference, the maximal unique
matches (MUMs), which the `mummer` program of the MUMmer3 NUCmer pipeline finds by default
(Marçais et al. 2018, MUMmer3 implementation); or those whose string occurs exactly once in both
strings.

Positions are zero-based: the match `(i, j, len)` pairs the window `R[i, i + len)` with the window
`Q[j, j + len)`, and is the match `(i + 1, j + 1, len)` of one-based positions.

## Main definitions

* `IsMaximalMatch U R Q L i j len`: `(i, j, len)` is a maximal exact match of length at least `L`
  whose string occurs exactly once in each list of `U`. MEMs are the case `U = []`, MUMs the case
  `U = [R]`, and the matches unique in both strings the case `U = [R, Q]`.

## Main statements

* `eq_and_eq_of_isMaximalMatch`: when `U` contains `R`, two maximal matches at the same query
  position coincide.
* `encard_isMaximalMatch_le`: hence there are at most `|Q|` of them.
* `encard_isMaximalMatch_flatten_replicate`: the reference `(ba)^k` and the query `(ca)^l` have
  exactly `k * l` MEMs of length at least one, quadratically many; they are listed by
  `isMaximalMatch_flatten_replicate_iff`.
* `isMaximalMatch_nil_iff_suffixArray`: for `L ≥ 1`, the MEMs at a query position `j` are read off
  the suffix array of `R`: their reference positions are the entries of those rows whose suffix
  starts with `Q[j, j + L)` that give a match maximal to the left, and their lengths are
  longest-common-prefix lengths.
* `isMaximalMatch_iff_saSearch`: a MEM is unique in a text exactly when the suffix-array interval
  of its string in that text has width one.

## Implementation notes

Occurrences are counted with `StringMatching.occurrences`, overlapping occurrences included. The
`O(n + m + z)` enumeration of the MEMs or MUMs from a suffix tree or an enhanced suffix array,
which needs suffix links or child tables and a linear-time index construction, is not covered
here.

## References

* A. L. Delcher, S. Kasif, R. D. Fleischmann, J. Peterson, O. White and S. L. Salzberg,
  *Alignment of whole genomes*, Nucleic Acids Res. 27 (1999), 2369–2376,
  <https://doi.org/10.1093/nar/27.11.2369>: the first version of MUMmer, which aligns genomes
  from maximal unique matches found with a suffix tree.
* M. I. Abouelhoda, S. Kurtz and E. Ohlebusch, *Replacing suffix trees with enhanced suffix
  arrays*, J. Discrete Algorithms 2 (2004), 53–86,
  <https://doi.org/10.1016/S1570-8667(03)00065-0>.
* G. Marçais, A. L. Delcher, A. M. Phillippy, R. Coston, S. L. Salzberg and A. Zimin,
  *MUMmer4: A fast and versatile genome alignment system*, PLoS Comput. Biol. 14 (2018),
  e1005944, section Design and implementation, <https://doi.org/10.1371/journal.pcbi.1005944>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Alignment.MaximalMatches

open Cslib.Algorithms.Lean.StringMatching

variable {α : Type*}

-- Two windows are equal exactly when their letters agree position by position.
private theorem take_drop_eq_take_drop_iff {R Q : List α} {i j len : ℕ} :
    (R.drop i).take len = (Q.drop j).take len ↔ ∀ t < len, R[i + t]? = Q[j + t]? := by
  constructor
  · intro h t ht
    have h' := congrArg (·[t]?) h
    simpa [List.getElem?_take, List.getElem?_drop, ht] using h'
  · intro h
    apply List.ext_getElem?
    intro t
    by_cases ht : t < len
    · simp [List.getElem?_drop, ht, h t ht]
    · simp [ht]

-- The letters of the list `(x y)^k`: `x` at the even positions below `2k`, `y` at the odd ones.
private theorem getElem?_flatten_replicate_pair (x y : α) (k p : ℕ) :
    ((List.replicate k [x, y]).flatten)[p]? =
      if p < 2 * k then some (if p % 2 = 0 then x else y) else none := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases p with _ | _ | p
    · simp
    · have h₁ : 1 < 2 * (k + 1) := by omega
      simp [h₁]
    · have h₁ : p + 1 + 1 < 2 * (k + 1) ↔ p < 2 * k := by omega
      have h₂ : (p + 1 + 1) % 2 = p % 2 := by omega
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, ih, h₁, h₂]

private theorem getElem?_flatten_replicate_pair_of_even {x y : α} {k p : ℕ} (hp : p < 2 * k)
    (h₂ : p % 2 = 0) : ((List.replicate k [x, y]).flatten)[p]? = some x := by
  simp [getElem?_flatten_replicate_pair, hp, h₂]

private theorem getElem?_flatten_replicate_pair_of_odd {x y : α} {k p : ℕ} (hp : p < 2 * k)
    (h₂ : p % 2 = 1) : ((List.replicate k [x, y]).flatten)[p]? = some y := by
  have h₂' : p % 2 ≠ 0 := by omega
  simp [getElem?_flatten_replicate_pair, hp, h₂']

private theorem length_flatten_replicate_pair (x y : α) (k : ℕ) :
    ((List.replicate k [x, y]).flatten).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

section DecidableEq

variable [DecidableEq α]

/-- **Maximal exact matches and maximal unique matches** (MUMmer: Delcher et al. 1999; MUMmer4,
Marçais et al. 2018). Let $R$ (the reference, of length $n$) and $Q$ (the query, of length $m$)
be lists over a type with decidable equality, let $L$ be a natural number (the minimum length)
and let $U$ be a list of lists (the texts in which the match must be unique). Positions are
zero-based. A triple $(i, j, \lambda)$ of natural numbers is an *exact match* when
$\lambda \ge 1$, $i + \lambda \le n$, $j + \lambda \le m$ and the windows $R[i, i + \lambda)$ and
$Q[j, j + \lambda)$ are equal. It is *maximal* when it extends neither to the left ($i = 0$, or
$j = 0$, or $R[i - 1] \ne Q[j - 1]$) nor to the right ($i + \lambda = n$, or $j + \lambda = m$, or
$R[i + \lambda] \ne Q[j + \lambda]$). The predicate holds when $(i, j, \lambda)$ is a maximal
exact match with $\lambda \ge L$ whose string $R[i, i + \lambda)$ occurs exactly once in each
list of $U$, overlapping occurrences counted.

With $U$ empty these are the *maximal exact matches* (MEMs) of length at least $L$; with
$U = [R]$ the *maximal unique matches* (MUMs), unique in the reference, which the `mummer` program
of the MUMmer3 NUCmer pipeline finds by default (Marçais et al. 2018, MUMmer3 implementation); and
with $U = [R, Q]$ the stricter matches unique in both the reference and the query.
The triple $(i, j, \lambda)$ is the match $(i + 1, j + 1, \lambda)$ of one-based positions. -/
def IsMaximalMatch (U : List (List α)) (R Q : List α) (L i j len : ℕ) : Prop :=
  0 < len ∧ i + len ≤ R.length ∧ j + len ≤ Q.length ∧
    (R.drop i).take len = (Q.drop j).take len ∧
    (i = 0 ∨ j = 0 ∨ R[i - 1]? ≠ Q[j - 1]?) ∧
    (i + len = R.length ∨ j + len = Q.length ∨ R[i + len]? ≠ Q[j + len]?) ∧
    L ≤ len ∧ ∀ T ∈ U, (occurrences ((R.drop i).take len) T).length = 1

/-- Whether a triple is a maximal match is decidable: each clause of `IsMaximalMatch` is. -/
instance decidableIsMaximalMatch (U : List (List α)) (R Q : List α) (L i j len : ℕ) :
    Decidable (IsMaximalMatch U R Q L i j len) := by
  unfold IsMaximalMatch
  infer_instance

variable {U : List (List α)} {R Q : List α} {L i i' j len len' : ℕ}

private theorem eq_and_eq_of_isMaximalMatch_of_le (hR : R ∈ U) (h : IsMaximalMatch U R Q L i j len)
    (h' : IsMaximalMatch U R Q L i' j len') (hle : len ≤ len') : i = i' ∧ len = len' := by
  obtain ⟨-, hi, -, hw, -, hright, -, huniq⟩ := h
  obtain ⟨-, hi', hj', hw', -, -, -, -⟩ := h'
  -- The string of the shorter match is a prefix of that of the longer one, so it occurs at `i'`.
  have hpre : (R.drop i').take len = (R.drop i).take len :=
    calc (R.drop i').take len = ((R.drop i').take len').take len := by
          rw [List.take_take, Nat.min_eq_left hle]
      _ = ((Q.drop j).take len').take len := by rw [hw']
      _ = (Q.drop j).take len := by rw [List.take_take, Nat.min_eq_left hle]
      _ = (R.drop i).take len := hw.symm
  have hlen : ((R.drop i).take len).length = len := by
    simp only [List.length_take, List.length_drop]
    omega
  have hmem : i ∈ occurrences ((R.drop i).take len) R := by
    rw [mem_occurrences_iff_take_drop, hlen]
    exact ⟨hi, rfl⟩
  have hmem' : i' ∈ occurrences ((R.drop i).take len) R := by
    rw [mem_occurrences_iff_take_drop, hlen]
    exact ⟨by omega, hpre⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (huniq R hR)
  rw [ha, List.mem_singleton] at hmem hmem'
  obtain rfl : i = i' := hmem.trans hmem'.symm
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hlt : len < len' := lt_of_le_of_ne hle hne
  -- The longer match shows that the shorter one extends to the right.
  have hnext : R[i + len]? = Q[j + len]? := take_drop_eq_take_drop_iff.mp hw' len hlt
  rcases hright with hend | hend | hend
  · omega
  · omega
  · exact hend hnext

/-- **Distinct maximal unique matches start at distinct query positions.** Let $R$ and $Q$ be
lists over a type with decidable equality, $L$ a natural number and $U$ a list of lists that
contains $R$. If $(i, j, \lambda)$ and $(i', j, \lambda')$ are maximal exact matches of $R$ and $Q$
of length at least $L$ whose strings occur exactly once in each list of $U$ (`IsMaximalMatch`),
then $i = i'$ and $\lambda = \lambda'$.

This covers the maximal unique matches ($U = [R]$) and the stricter matches unique in both the
reference and the query ($U = [R, Q]$). -/
theorem eq_and_eq_of_isMaximalMatch (hR : R ∈ U) (h : IsMaximalMatch U R Q L i j len)
    (h' : IsMaximalMatch U R Q L i' j len') : i = i' ∧ len = len' := by
  rcases le_total len len' with hle | hle
  · exact eq_and_eq_of_isMaximalMatch_of_le hR h h' hle
  · obtain ⟨h₁, h₂⟩ := eq_and_eq_of_isMaximalMatch_of_le hR h' h hle
    exact ⟨h₁.symm, h₂.symm⟩

/-- **At most $m$ maximal unique matches.** Let $R$ and $Q$ be lists over a type with decidable
equality, $Q$ of length $m$, let $L$ be a natural number and $U$ a list of lists that contains
$R$. The set of triples $(i, j, \lambda)$ that are maximal exact matches of $R$ and $Q$ of length
at least $L$ whose strings occur exactly once in each list of $U$ (`IsMaximalMatch`) is finite
with at most $m$ elements.

This covers the maximal unique matches ($U = [R]$) and the stricter matches unique in both the
reference and the query ($U = [R, Q]$). -/
theorem encard_isMaximalMatch_le (hR : R ∈ U) (Q : List α) (L : ℕ) :
    {t : ℕ × ℕ × ℕ | IsMaximalMatch U R Q L t.1 t.2.1 t.2.2}.encard ≤ Q.length := by
  set S := {t : ℕ × ℕ × ℕ | IsMaximalMatch U R Q L t.1 t.2.1 t.2.2}
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.2.1) S := by
    rintro ⟨i, j, len⟩ h ⟨i', j', len'⟩ h' hjj
    simp only at hjj
    subst hjj
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_isMaximalMatch hR h h'
    rfl
  have hsub : (fun t : ℕ × ℕ × ℕ => t.2.1) '' S ⊆ ↑(Finset.range Q.length) := by
    rintro _ ⟨⟨i, j, len⟩, h, rfl⟩
    obtain ⟨hpos, -, hj, -⟩ := h
    dsimp only at hpos hj
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  calc S.encard = ((fun t : ℕ × ℕ × ℕ => t.2.1) '' S).encard := hinj.encard_image.symm
    _ ≤ (↑(Finset.range Q.length) : Set ℕ).encard := Set.encard_le_encard hsub
    _ = Q.length := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

theorem isMaximalMatch_flatten_replicate_iff {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k l i j len : ℕ) :
    IsMaximalMatch [] (List.replicate k [b, a]).flatten (List.replicate l [c, a]).flatten 1 i j
        len ↔
      ∃ s < k, ∃ t < l, 2 * s + 1 = i ∧ 2 * t + 1 = j ∧ 1 = len := by
  set R := (List.replicate k [b, a]).flatten with hRdef
  set Q := (List.replicate l [c, a]).flatten with hQdef
  have hReven {p : ℕ} (hp : p < 2 * k) (h₂ : p % 2 = 0) : R[p]? = some b :=
    getElem?_flatten_replicate_pair_of_even hp h₂
  have hRodd {p : ℕ} (hp : p < 2 * k) (h₂ : p % 2 = 1) : R[p]? = some a :=
    getElem?_flatten_replicate_pair_of_odd hp h₂
  have hQeven {p : ℕ} (hp : p < 2 * l) (h₂ : p % 2 = 0) : Q[p]? = some c :=
    getElem?_flatten_replicate_pair_of_even hp h₂
  have hQodd {p : ℕ} (hp : p < 2 * l) (h₂ : p % 2 = 1) : Q[p]? = some a :=
    getElem?_flatten_replicate_pair_of_odd hp h₂
  have hRlen : R.length = 2 * k := length_flatten_replicate_pair b a k
  have hQlen : Q.length = 2 * l := length_flatten_replicate_pair c a l
  constructor
  · rintro ⟨hpos, hi, hj, hw, -, -, -, -⟩
    rw [hRlen] at hi
    rw [hQlen] at hj
    have hw' := take_drop_eq_take_drop_iff.mp hw
    have h₀ : R[i]? = Q[j]? := by simpa using hw' 0 hpos
    have hiodd : i % 2 = 1 := by
      by_contra hne
      rw [hReven (by omega) (by omega)] at h₀
      rcases Nat.mod_two_eq_zero_or_one j with hj₂ | hj₂
      · rw [hQeven (by omega) hj₂] at h₀
        exact hbc (Option.some_inj.mp h₀)
      · rw [hQodd (by omega) hj₂] at h₀
        exact hab (Option.some_inj.mp h₀).symm
    have hjodd : j % 2 = 1 := by
      by_contra hne
      rw [hRodd (by omega) hiodd, hQeven (by omega) (by omega)] at h₀
      exact hac (Option.some_inj.mp h₀)
    have hlen : len = 1 := by
      by_contra hne
      have h₁ := hw' 1 (by omega)
      rw [hReven (by omega) (by omega), hQeven (by omega) (by omega)] at h₁
      exact hbc (Option.some_inj.mp h₁)
    exact ⟨i / 2, by omega, j / 2, by omega, by omega, by omega, hlen.symm⟩
  · rintro ⟨s, hs, t, ht, rfl, rfl, rfl⟩
    refine ⟨Nat.one_pos, by omega, by omega, ?_, ?_, ?_, le_rfl, by simp⟩
    · rw [take_drop_eq_take_drop_iff]
      intro u hu
      obtain rfl : u = 0 := by omega
      rw [hRodd (by omega) (by omega), hQodd (by omega) (by omega)]
    · right
      right
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hReven (by omega) (by omega),
        hQeven (by omega) (by omega)]
      exact fun h => hbc (Option.some_inj.mp h)
    · rw [hRlen, hQlen]
      by_cases hsk : 2 * s + 1 + 1 = 2 * k
      · exact Or.inl hsk
      by_cases htl : 2 * t + 1 + 1 = 2 * l
      · exact Or.inr (Or.inl htl)
      right
      right
      rw [hReven (by omega) (by omega), hQeven (by omega) (by omega)]
      exact fun h => hbc (Option.some_inj.mp h)

/-- **Quadratically many maximal exact matches.** Let $a$, $b$ and $c$ be pairwise distinct
elements of a type with decidable equality and let $k$ and $l$ be natural numbers. For the
reference $R = (b a)^k$, of length $n = 2k$, and the query $Q = (c a)^l$, of length $m = 2l$, the
set of triples that are maximal exact matches of $R$ and $Q$ of length at least $1$
(`IsMaximalMatch` with no uniqueness condition) has exactly $k l = n m / 4$ elements. -/
theorem encard_isMaximalMatch_flatten_replicate {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k l : ℕ) :
    {t : ℕ × ℕ × ℕ | IsMaximalMatch [] (List.replicate k [b, a]).flatten
        (List.replicate l [c, a]).flatten 1 t.1 t.2.1 t.2.2}.encard = (k * l : ℕ) := by
  have key : {t : ℕ × ℕ × ℕ | IsMaximalMatch [] (List.replicate k [b, a]).flatten
      (List.replicate l [c, a]).flatten 1 t.1 t.2.1 t.2.2} =
      (fun st : ℕ × ℕ => (2 * st.1 + 1, 2 * st.2 + 1, 1)) ''
        ↑(Finset.range k ×ˢ Finset.range l) := by
    ext ⟨i, j, len⟩
    simp only [Set.mem_ofPred_eq, isMaximalMatch_flatten_replicate_iff hab hac hbc,
      Set.mem_image, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨s, hs, t, ht, h⟩
      exact ⟨s, t, ⟨hs, ht⟩, h⟩
    · rintro ⟨s, t, ⟨hs, ht⟩, h⟩
      exact ⟨s, hs, t, ht, h⟩
  have hinj : Set.InjOn (fun st : ℕ × ℕ => (2 * st.1 + 1, 2 * st.2 + 1, 1))
      ↑(Finset.range k ×ˢ Finset.range l) := by
    rintro ⟨s, t⟩ - ⟨s', t'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rw [key, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_product,
    Finset.card_range, Finset.card_range]

-- `occurrences` and `LCPComplexity.occurrenceCount` count the same offsets.
private theorem length_occurrences_eq_occurrenceCount (w T : List α) :
    (occurrences w T).length = Indexing.LCPComplexity.occurrenceCount T w := by
  unfold occurrences Indexing.LCPComplexity.occurrenceCount
  congr 1
  apply List.filter_congr
  intro off hoff
  rw [List.mem_range] at hoff
  rw [Bool.eq_iff_iff, decide_eq_true_iff, matchAt_iff, List.isPrefixOf_iff_prefix]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

end DecidableEq

section LinearOrder

variable [LinearOrder α]

open Cslib.Algorithms.Lean.SuffixArray Cslib.Bioinformatics.Indexing.SuffixArraySearch
  Cslib.Bioinformatics.Indexing.LCPComplexity

/-- For an exact match, maximality to the right says that its length is the
longest-common-prefix length of the two suffixes. -/
private theorem right_iff_lcp_eq {R Q : List α} {i j len : ℕ} (hi : i + len ≤ R.length)
    (hj : j + len ≤ Q.length) (hw : (R.drop i).take len = (Q.drop j).take len) :
    (i + len = R.length ∨ j + len = Q.length ∨ R[i + len]? ≠ Q[j + len]?) ↔
      lcp (suffix R i) (suffix Q j) = len := by
  have hge : len ≤ lcp (suffix R i) (suffix Q j) := by
    rw [le_lcp_iff]
    refine ⟨?_, hw⟩
    simp only [suffix, List.length_drop]
    omega
  constructor
  · intro hright
    refine le_antisymm ?_ hge
    by_contra hlt
    obtain ⟨hmin, htake⟩ := le_lcp_iff.mp (Nat.succ_le_of_lt (not_le.mp hlt))
    simp only [suffix, List.length_drop] at hmin htake
    have hnext := take_drop_eq_take_drop_iff.mp htake len (Nat.lt_succ_self len)
    rcases hright with h | h | h
    · omega
    · omega
    · exact h hnext
  · intro heq
    by_contra hcon
    simp only [not_or, ne_eq, not_not] at hcon
    obtain ⟨hRend, hQend, hnext⟩ := hcon
    have hsucc : len + 1 ≤ lcp (suffix R i) (suffix Q j) := by
      rw [le_lcp_iff]
      refine ⟨?_, ?_⟩
      · simp only [suffix, List.length_drop]
        omega
      · simp only [suffix]
        rw [take_drop_eq_take_drop_iff]
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact take_drop_eq_take_drop_iff.mp hw t ht
        · exact hnext
    omega

/-- **Maximal exact matches from the suffix array of the reference.** Let $R$ and $Q$ be lists
over a linearly ordered alphabet, $Q$ of length $m$, let $L \ge 1$ and $j$ be natural numbers, and
let $P$ be the prefix of length $L$ of the suffix of $Q$ at $j$ (that whole suffix if it is
shorter). Let $[sp, ep)$ be the interval of rows of the suffix array of $R$ that suffix-array
search returns for $P$ (`saSearch`), the rows whose suffix starts with $P$, and write $SA[r]$
for the entry of row $r$. Then a triple $(i, j, \lambda)$ is a maximal exact match of $R$ and $Q$
of length at least $L$ (`IsMaximalMatch` with no uniqueness condition) if and only if
$j + L \le m$ and there is a row $r$ with $sp \le r < ep$ such that $SA[r] = i$, $\lambda$ is the
length of the longest common prefix of the suffix of $R$ at $i$ and the suffix of $Q$ at $j$, and
$i = 0$, or $j = 0$, or $R[i - 1] \ne Q[j - 1]$.

So the maximal exact matches at query position $j$ are given by the rows of one suffix-array
interval whose match is maximal to the left, each with a longest-common-prefix length. -/
theorem isMaximalMatch_nil_iff_suffixArray (R Q : List α) {L : ℕ} (hL : 1 ≤ L) (i j len : ℕ) :
    IsMaximalMatch [] R Q L i j len ↔
      j + L ≤ Q.length ∧ ∃ r, (saSearch R ((Q.drop j).take L)).1 ≤ r ∧
        r < (saSearch R ((Q.drop j).take L)).2 ∧ (suffixArray R).getD r 0 = i ∧
        lcp (suffix R i) (suffix Q j) = len ∧ (i = 0 ∨ j = 0 ∨ R[i - 1]? ≠ Q[j - 1]?) := by
  set P := (Q.drop j).take L with hP
  constructor
  · rintro ⟨hpos, hi, hj, hw, hleft, hright, hLlen, -⟩
    refine ⟨by omega, ?_⟩
    have hin : i < R.length := by omega
    obtain ⟨r, hr, hri⟩ := List.mem_iff_getElem.mp (mem_suffixArray_iff.mpr hin)
    have hgetD : (suffixArray R).getD r 0 = i := (List.getElem_eq_getD (h := hr) 0).symm.trans hri
    rw [suffixArray_length] at hr
    have hwL : (R.drop i).take L = P := by
      rw [hP, ← Nat.min_eq_left hLlen, ← List.take_take, hw, List.take_take]
    have hpre : P <+: suffix R ((suffixArray R).getD r 0) := by
      rw [hgetD, ← hwL]
      exact List.take_prefix L _
    obtain ⟨h₁, h₂⟩ := (saSearch_spec R P r hr).mpr hpre
    exact ⟨r, h₁, h₂, hgetD, (right_iff_lcp_eq hi hj hw).mp hright, hleft⟩
  · rintro ⟨hjL, r, h₁, h₂, hri, hlcp, hleft⟩
    have hb := saSearch_bounds R P
    have hr : r < R.length := by omega
    have hpre := (saSearch_spec R P r hr).mp ⟨h₁, h₂⟩
    rw [hri] at hpre
    have hPlen : P.length = L := by
      simp only [hP, List.length_take, List.length_drop]
      omega
    have hLle : L ≤ lcp (suffix R i) (suffix Q j) := by
      rw [le_lcp_iff]
      refine ⟨?_, ?_⟩
      · have hlen := hpre.length_le
        simp only [suffix, List.length_drop] at hlen ⊢
        omega
      · rw [← hPlen, ← List.prefix_iff_eq_take.mp hpre, hPlen, hP]
        rfl
    have hmin := Nat.le_min.mpr
      ⟨lcp_le_left (suffix R i) (suffix Q j), lcp_le_right (suffix R i) (suffix Q j)⟩
    rw [hlcp] at hLle hmin
    simp only [suffix, List.length_drop] at hmin
    have hw : (R.drop i).take len = (Q.drop j).take len := by
      have h := take_lcp_eq (suffix R i) (suffix Q j)
      rw [hlcp] at h
      exact h
    have hi : i + len ≤ R.length := by
      have : len ≤ R.length - i := le_trans hmin (Nat.min_le_left _ _)
      omega
    have hj : j + len ≤ Q.length := by
      have : len ≤ Q.length - j := le_trans hmin (Nat.min_le_right _ _)
      omega
    exact ⟨by omega, hi, hj, hw, hleft, (right_iff_lcp_eq hi hj hw).mpr hlcp, hLle, by simp⟩

/-- **Uniqueness of a maximal match read off suffix-array intervals.** Let $R$ and $Q$ be lists
over a linearly ordered alphabet, $L$ a natural number and $U$ a list of lists. A triple
$(i, j, \lambda)$ is a maximal exact match of $R$ and $Q$ of length at least $L$ whose string
occurs exactly once in each list of $U$ (`IsMaximalMatch`) if and only if it is a maximal exact
match of length at least $L$ with no uniqueness condition and, for every list $T$ of $U$, the
interval $[sp, ep)$ of rows of the suffix array of $T$ that suffix-array search returns for the
string $R[i, i + \lambda)$ (`saSearch`) has width $ep - sp = 1$.

In particular a maximal unique match ($U = [R]$) is a maximal exact match whose string has a
suffix-array interval of width one in $R$. -/
theorem isMaximalMatch_iff_saSearch (U : List (List α)) (R Q : List α) (L i j len : ℕ) :
    IsMaximalMatch U R Q L i j len ↔ IsMaximalMatch [] R Q L i j len ∧
      ∀ T ∈ U, (saSearch T ((R.drop i).take len)).2 - (saSearch T ((R.drop i).take len)).1 = 1 := by
  have hne (hpos : 0 < len) (hi : i + len ≤ R.length) : (R.drop i).take len ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp only [List.length_take, List.length_drop]
    omega
  constructor
  · rintro ⟨hpos, hi, hj, hw, hleft, hright, hL, huniq⟩
    refine ⟨⟨hpos, hi, hj, hw, hleft, hright, hL, by simp⟩, fun T hT => ?_⟩
    rw [← occurrenceCount_eq_interval T _ (hne hpos hi), ← length_occurrences_eq_occurrenceCount]
    exact huniq T hT
  · rintro ⟨⟨hpos, hi, hj, hw, hleft, hright, hL, -⟩, hwidth⟩
    refine ⟨hpos, hi, hj, hw, hleft, hright, hL, fun T hT => ?_⟩
    rw [length_occurrences_eq_occurrenceCount, occurrenceCount_eq_interval T _ (hne hpos hi)]
    exact hwidth T hT

end LinearOrder

end Cslib.Bioinformatics.Alignment.MaximalMatches
