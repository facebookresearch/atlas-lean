/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Metric
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges
import CSLibExt.Bioinformatics.Filtering.KmerSpectrumFilter
import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

/-!
# Substring density and its sensitivity to edits

The maximum number of distinct length-`k` substrings divided by `k` is attained, including
for the empty word. Window counts bound its change under arbitrary edit distance. For one
deletion the finite additive increase is strictly below one and the ratio strictly below 3/2;
appending a new symbol to a nonempty unary word realizes the doubling bound for insertion.
-/

@[expose] public section

namespace Cslib.CombinatoricsOnWords

/-- The number of distinct contiguous substring values of `T` having length `k`. -/
noncomputable def distinctSubstringCount {α : Type*} (T : List α) (k : ℕ) : ℕ :=
  {s : List α | s.IsInfix T ∧ s.length = k}.ncard

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (mem_kmers_iff)
open Cslib.Algorithms.Lean (editDistance editDistance_comm)

/-- **Distinct substrings are the support of the window list.**
For any finite word and any natural length $k$, counting distinct infix values is equivalent to
counting the distinct entries among its length-$k$ windows, including overlapping occurrences.

Source: Kociumaka, Navarro and Prezza, [Definition II.1, p. 3](https://arxiv.org/pdf/1910.02151v3#page=3),
for the positive-length count. The list representation also covers the empty window here. -/
theorem distinctSubstringCount_eq_card {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) :
    distinctSubstringCount T k = (kmers k T).toFinset.card := by
  unfold distinctSubstringCount
  have eq : {s : List α | s.IsInfix T ∧ s.length = k} = ↑(kmers k T).toFinset := by
    ext w; simp [mem_kmers_iff, and_comm]
  rw [eq, Set.ncard_coe_finset]

private theorem count_past_end {α : Type*} (T : List α) {k : ℕ} (hk : T.length < k) :
    distinctSubstringCount T k = 0 := by
  classical
  rw [distinctSubstringCount_eq_card]; simp [kmers, show T.length + 1 - k = 0 by omega]

-- One extra positive width gives a nonempty search even for the empty input.
private def widths (n : ℕ) := Finset.Icc 1 (n + 1)
private theorem widths_nonempty (n : ℕ) : (widths n).Nonempty := ⟨1, Finset.mem_Icc.mpr (by omega)⟩

/-- **Finite computation of the maximum substring density.**
Enumerate the distinct windows for widths $1$ through $|T|+1$ and maximize their count divided
by their width in the rationals. The extra width contributes zero and handles the empty word.

Source: Kociumaka, Navarro and Prezza, [Definition II.1, p. 3](https://arxiv.org/pdf/1910.02151v3#page=3),
for the maximum through the length of a nonempty text. The padded finite search is derived here. -/
def maxSubstringDensity {α : Type*} [DecidableEq α] (T : List α) : ℚ :=
  (Finset.Icc 1 (T.length + 1)).sup' ⟨1, Finset.mem_Icc.mpr (by omega)⟩ fun k ↦
    ((kmers k T).toFinset.card : ℚ) / k

/-- **The finite density scan attains the unrestricted maximum.**
The rational returned by the finite scan is attained at a positive width, and bounds the
substring density at every positive width, including widths longer than the text.

Source: Kociumaka, Navarro and Prezza, [Definition II.1, p. 3](https://arxiv.org/pdf/1910.02151v3#page=3),
for the nonempty finite maximum. The unrestricted and empty-word cases are verified here. -/
theorem maxSubstringDensity_isGreatest {α : Type*} [DecidableEq α] (T : List α) :
    IsGreatest {r : ℚ | ∃ k : ℕ, 1 ≤ k ∧ r = (distinctSubstringCount T k : ℚ) / k}
      (maxSubstringDensity T) := by
  let f (k : ℕ) : ℚ := ((kmers k T).toFinset.card : ℚ) / k
  obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_sup' (widths_nonempty T.length) f
  have maxeq : maxSubstringDensity T = f j := eq
  refine ⟨⟨j, (Finset.mem_Icc.mp hj).1, ?_⟩, ?_⟩
  · rwa [distinctSubstringCount_eq_card]
  · rintro r ⟨k, hk, rfl⟩
    by_cases endpt : k ≤ T.length + 1
    · rw [distinctSubstringCount_eq_card]
      exact Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hk, endpt⟩)
    · rw [count_past_end T (by omega), Nat.cast_zero, zero_div, maxeq]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Substring complexity.** For a finite string `T`, the substring complexity is
`δ(T) = max_{k ≥ 1} d_k(T) / k`, where `d_k(T)` counts distinct contiguous substring values
of length `k`. Strings are modeled as finite lists over an arbitrary alphabet. The set of
infix values is finite; repeated or overlapping occurrences contribute only once.

The quotient is rational, and `IsGreatest` requires both attainment and an upper bound over
all positive lengths. No empty substring participates. Lengths exceeding `T.length` have
count zero, so the empty string has complexity zero, attained at any positive length.

Sources: Sofya Raskhodnikova, Dana Ron, Ronitt Rubinfeld, and Adam Smith,
*Sublinear Algorithms for Approximating String Compressibility*, Algorithmica 65(3) (2013);
Tomasz Kociumaka, Gonzalo Navarro, and Nicola Prezza,
*Toward a Definitive Compressibility Measure for Repetitive Sequences*, IEEE Transactions
on Information Theory 69(4) (2023), LATIN (2020), arXiv:1910.02151. -/
noncomputable def substringComplexity {α : Type*} (T : List α) :
    {δ : ℚ // IsGreatest
      {r : ℚ | ∃ k : ℕ, 1 ≤ k ∧ r = (distinctSubstringCount T k : ℚ) / (k : ℚ)} δ} := by
  classical
  exact ⟨_, maxSubstringDensity_isGreatest T⟩

/-- **Substring complexity agrees with the finite rational maximum.**
For every finite word, the maximum density over all positive widths equals the finite scan,
so examples can be evaluated without computing a set cardinality or choosing an optimizer.

Source: Kociumaka, Navarro and Prezza, [Definition II.1, p. 3](https://arxiv.org/pdf/1910.02151v3#page=3),
for the nonempty-word maximum; the equality with the padded executable scan is proved here. -/
theorem substringComplexity_eq_max {α : Type*} [DecidableEq α] (T : List α) :
    (substringComplexity T).val = maxSubstringDensity T :=
  (substringComplexity T).property.unique (maxSubstringDensity_isGreatest T)

private theorem ratio_le {α : Type*} (T : List α) {k : ℕ} (hk : 0 < k) :
    (distinctSubstringCount T k : ℚ) / k ≤ (substringComplexity T).val :=
  (substringComplexity T).property.2 ⟨k, hk, rfl⟩

private theorem support_bound {α : Type*} [DecidableEq α] (A B : Multiset α) :
    A.toFinset.card ≤ B.toFinset.card + (A - B).card := by
  have sub : A.toFinset \ B.toFinset ⊆ (A - B).toFinset := by
    intro a h
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp h
    rw [Multiset.mem_toFinset] at ha hb ⊢
    apply Multiset.count_pos.mp
    rw [Multiset.count_sub, Multiset.count_eq_zero_of_notMem hb, Nat.sub_zero]
    exact Multiset.count_pos.mpr ha
  have h := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  have incl := Finset.card_sdiff_add_card_inter A.toFinset B.toFinset
  have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := A.toFinset) (s₂ := B.toFinset))
  omega

private theorem window_support_bound {α : Type*} [DecidableEq α] (S T : List α) (k : ℕ) :
    distinctSubstringCount S k ≤ distinctSubstringCount T k +
      ((kmers k S : Multiset (List α)) - (kmers k T : Multiset (List α))).card := by
  simpa only [distinctSubstringCount_eq_card, List.toFinset_coe] using
    support_bound (kmers k S : Multiset (List α)) (kmers k T : Multiset (List α))

-- Equality-based edit costs do not depend on the names of letters. This also lets a proof
-- use the finite alphabet actually present in two words, without imposing `Fintype α`.
open Cslib.Algorithms.Lean (nwScoreAux) in
private theorem editDistance_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (inj : Function.Injective f) (X Y : List α) :
    (editDistance (X.map f) (Y.map f)).ret.distance = (editDistance X Y).ret.distance := by
  have aux (n : ℕ) (S T : List α) :
      nwScoreAux (fun a b : β ↦ if a == b then 0 else -1) (-1) n (S.map f) (T.map f) =
        nwScoreAux (fun a b : α ↦ if a == b then 0 else -1) (-1) n S T := by
    induction n generalizing S T with
    | zero => rfl
    | succ n ih =>
      cases S with
      | nil => cases T <;> simp [nwScoreAux]
      | cons a S =>
        cases T with
        | nil => simp [nwScoreAux]
        | cons b T =>
          have h₁ := ih S T
          have h₂ := ih S (b :: T)
          have h₃ := ih (a :: S) T
          simp only [List.map_cons] at h₂ h₃ ⊢
          rw [nwScoreAux, nwScoreAux, h₁, h₂, h₃]
          simp only [beq_iff_eq, inj.eq_iff]
  apply Int.ofNat_inj.mp
  rw [Cslib.Algorithms.Lean.editDistance_distance_eq_neg_nwScore,
    Cslib.Algorithms.Lean.editDistance_distance_eq_neg_nwScore]
  simp only [Cslib.Algorithms.Lean.nwScore, List.length_map, aux]

private theorem count_map_injective {α β : Type*}
    (f : α → β) (hinj : Function.Injective f) (S : List α) (k : ℕ) :
    distinctSubstringCount (S.map f) k = distinctSubstringCount S k := by
  classical
  have eq : kmers k (S.map f) = (kmers k S).map (List.map f) := by
    simp [kmers, List.map_map, Function.comp_def, List.map_take, List.map_drop]
  simp only [distinctSubstringCount_eq_card, eq]
  have img : ((kmers k S).map (List.map f)).toFinset =
      (kmers k S).toFinset.image (List.map f) := by ext; simp
  rw [img, Finset.card_image_of_injective _ (List.map_injective_iff.mpr hinj)]

-- Decompose both occurrence multisets into their common part and their one-sided deficits.
-- If the target has more windows in total, the reverse deficit is larger by that difference.
private theorem finite_count_gain {α : Type*} [Finite α] [DecidableEq α] (S T : List α)
    {k : ℕ} (hk : 0 < k) :
    distinctSubstringCount S k + ((T.length + 1 - k) - (S.length + 1 - k)) ≤
      distinctSubstringCount T k + k * (editDistance S T).ret.distance := by
  let _ : Fintype α := Fintype.ofFinite α
  let A : Multiset (List α) := kmers k S
  let B : Multiset (List α) := kmers k T
  have ca : A.card = S.length + 1 - k := by simp [A, kmers]
  have cb : B.card = T.length + 1 - k := by simp [B, kmers]
  have ab := congrArg Multiset.card (Multiset.sub_add_inter A B)
  have ba := congrArg Multiset.card (Multiset.sub_add_inter B A)
  rw [Multiset.inter_comm B A] at ba
  simp only [Multiset.card_add] at ab ba
  have dir (X Y : List α) :
      ((kmers k X : Multiset (List α)) - (kmers k Y : Multiset (List α))).card ≤
        k * (editDistance X Y).ret.distance := by
    have h := Cslib.Bioinformatics.Filtering.KmerSpectrumFilter.pos_spectrum_sub_le hk X Y
    rw [Cslib.Bioinformatics.Filtering.KmerSpectrumFilter.pos_spectrum_sub_eq_card] at h
    exact_mod_cast h
  have lhs : (A - B).card ≤ k * (editDistance S T).ret.distance := dir S T
  have rhs : (B - A).card ≤ k * (editDistance S T).ret.distance := by
    rw [editDistance_comm]; exact dir T S
  have support : distinctSubstringCount S k ≤ distinctSubstringCount T k + (A - B).card :=
    window_support_bound S T k
  omega

/-- **A length-corrected edit bound for distinct substrings of fixed width.**
Let $N_X=\max\{|X|+1-k,0\}$ count all width-$k$ windows of a word $X$, including repetitions.
For positive $k$, the increase $d_k(S)-d_k(T)$ in distinct values, plus
$\max\{N_T-N_S,0\}$, is at most $k$ times the edit distance. This also applies when either
word is shorter than the window, over any alphabet with decidable equality.

Source: Akagi, Funakoshi and Inenaga, [Theorem 2, proof, p. 12](https://arxiv.org/pdf/2107.08615v4#page=12),
for the single-edit counts. The two-word length correction is derived here by comparing
the two window multisets in both directions. -/
theorem distinctSubstringCount_gain_le {α : Type*} [DecidableEq α] (S T : List α) {k : ℕ}
    (hk : 0 < k) : distinctSubstringCount S k + ((T.length + 1 - k) - (S.length + 1 - k)) ≤
      distinctSubstringCount T k + k * (editDistance S T).ret.distance := by
  let letters := S.toFinset ∪ T.toFinset
  let _ : BEq (↥letters) := instBEqOfDecidableEq
  let X := S.attachWith (· ∈ letters)
    (fun _ ha ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr ha))
  let Y := T.attachWith (· ∈ letters)
    (fun _ ha ↦ Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
  let f : letters → α := Subtype.val
  have sx : X.map f = S := List.attachWith_map_subtype_val _
  have ty : Y.map f = T := List.attachWith_map_subtype_val _
  rw [← sx, ← ty, count_map_injective f Subtype.val_injective,
    count_map_injective f Subtype.val_injective, List.length_map, List.length_map,
    editDistance_relabel f Subtype.val_injective]
  exact finite_count_gain X Y hk

/-- **Substring complexity changes by at most the edit distance.**
For any two finite words, the absolute difference of their maximum substring densities is at
most their unit-cost Levenshtein distance. This includes empty words and requires no finite
alphabet: a single insertion, deletion or substitution changes the density by at most one.

Source: Akagi, Funakoshi and Inenaga, [*Sensitivity of string compressors and repetitiveness measures*, Theorem 2 and proof, p. 12](https://arxiv.org/pdf/2107.08615v4#page=12),
for the single-edit window bounds. The two-sided, arbitrary-distance formulation follows here. -/
theorem abs_substringComplexity_sub_le_editDistance {α : Type*} [DecidableEq α] (S T : List α) :
    |(substringComplexity S).val - (substringComplexity T).val| ≤
      ((editDistance S T).ret.distance : ℚ) := by
  have one (X Y : List α) : (substringComplexity X).val ≤ (substringComplexity Y).val +
      ((editDistance X Y).ret.distance : ℚ) := by
    obtain ⟨k, hk, eq⟩ := (substringComplexity X).property.1
    have hc := (Nat.le_add_right _ _).trans (distinctSubstringCount_gain_le X Y hk)
    have cast : (distinctSubstringCount X k : ℚ) ≤ distinctSubstringCount Y k +
        (k : ℚ) * (editDistance X Y).ret.distance := by exact_mod_cast hc
    have hp : (0 : ℚ) < k := by exact_mod_cast hk
    rw [eq]; apply (div_le_iff₀ hp).2
    have bound := (div_le_iff₀ hp).mp (ratio_le Y hk)
    linarith only [cast, bound]
  rw [abs_le]
  have forward := one S T
  have backward := one T S
  rw [editDistance_comm T S] at backward
  constructor <;> linarith

/-- **Deleting one letter increases substring complexity by strictly less than one.**
Remove the middle letter of $uav$ to obtain $uv$. At every positive width $k$, at most $k-1$
new windows cross the join, rather than $k$. Evaluating this bound at a maximizing width for
$uv$ gives a strict additive bound, including when $uv$ is empty.

Source: Akagi, Funakoshi and Inenaga, [Theorem 2, proof, p. 12](https://arxiv.org/pdf/2107.08615v4#page=12),
for the $k-1$ window count. The finite strict inequality follows here by attainment. -/
theorem substringComplexity_delete_lt {α : Type*} (u v : List α) (a : α) :
    (substringComplexity (u ++ v)).val < (substringComplexity (u ++ a :: v)).val + 1 := by
  classical
  obtain ⟨k, hk, eq⟩ := (substringComplexity (u ++ v)).property.1
  have tail : (editDistance v (a :: v)).ret.distance ≤ 1 := by
    simpa [Cslib.Algorithms.Lean.editDistance_self, Cslib.Algorithms.Lean.editDistance_nil_left]
      using Cslib.Algorithms.Lean.editDistance_append_le [] v [a] v
  have hh := Cslib.Algorithms.Lean.editDistance_append_le u v u (a :: v)
  have dist : (editDistance (u ++ v) (u ++ a :: v)).ret.distance ≤ 1 := by
    simpa [Cslib.Algorithms.Lean.editDistance_self] using hh.trans (Nat.add_le_add_left tail _)
  have hlt : distinctSubstringCount (u ++ v) k < distinctSubstringCount (u ++ a :: v) k + k := by
    by_cases fits : k ≤ (u ++ v).length
    · have gain := distinctSubstringCount_gain_le (u ++ v) (u ++ a :: v) hk
      have cost := Nat.mul_le_mul_left k dist
      simp only [List.length_append, List.length_cons, Nat.mul_one] at gain fits cost
      omega
    · rw [count_past_end _ (by omega)]; omega
  have hp : (0 : ℚ) < k := by exact_mod_cast hk
  have h := (div_le_iff₀ hp).mp (ratio_le (u ++ a :: v) hk)
  have cast : (distinctSubstringCount (u ++ v) k : ℚ) < distinctSubstringCount (u ++ a :: v) k +
      (k : ℚ) := by exact_mod_cast hlt
  rw [eq]; apply (div_lt_iff₀ hp).2
  linarith only [cast, h]

private theorem singletons {α : Type*} [DecidableEq α] (T : List α) :
    distinctSubstringCount T 1 = T.toFinset.card := by
  rw [distinctSubstringCount_eq_card, ← Finset.card_image_of_injective T.toFinset
    (f := fun x ↦ [x]) List.singleton_injective]
  congr 1
  ext s; simp only [List.mem_toFinset, mem_kmers_iff, Finset.mem_image]
  constructor
  · rintro ⟨len, sub⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨x, sub.subset (by simp), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hx
    exact ⟨rfl, p, q, by simp⟩

private theorem alphabet_le {α : Type*} [DecidableEq α] (T : List α) :
    (T.toFinset.card : ℚ) ≤ (substringComplexity T).val := by
  simpa only [singletons, Nat.cast_one, div_one] using ratio_le T (k := 1) (by decide)

private theorem unary_le_one {α : Type*} (T : List α) (a : α) (only : ∀ b ∈ T, b = a) :
    (substringComplexity T).val ≤ 1 := by
  classical
  obtain ⟨k, hk, eq⟩ := (substringComplexity T).property.1
  have sub : (kmers k T).toFinset ⊆ {List.replicate k a} := by
    intro s hs
    obtain ⟨hl, inf⟩ := mem_kmers_iff.mp (List.mem_toFinset.mp hs)
    exact Finset.mem_singleton.mpr (List.eq_replicate_iff.mpr
      ⟨hl, fun b hb ↦ only b (inf.subset hb)⟩)
  have hcard : (kmers k T).toFinset.card ≤ 1 := (Finset.card_le_card sub).trans_eq (by simp)
  rw [eq, distinctSubstringCount_eq_card, div_le_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k), one_mul]
  exact_mod_cast hcard.trans hk

/-- **A finite deletion has substring-density ratio strictly below three halves.**
For finite words $u,v$ and a letter $a$, deleting $a$ from $uav$ gives a word of density
strictly less than $3\delta(uav)/2$. In a unary word deletion cannot increase density; with
at least two letters the original density is at least two, and the additive gain is below one.

Source: Akagi, Funakoshi and Inenaga, [Theorem 2, p. 12](https://arxiv.org/pdf/2107.08615v4#page=12),
for the limiting upper bound of $3/2$ and the unary split. The strict pointwise inequality
uses the finite maximizing width; no attainment of the limiting ratio is asserted. -/
theorem substringComplexity_delete_lt_three_halves {α : Type*} (u v : List α) (a : α) :
    (substringComplexity (u ++ v)).val < 3 / 2 * (substringComplexity (u ++ a :: v)).val := by
  classical
  let T := u ++ a :: v
  have ha : a ∈ T := by simp [T]
  have lower := alphabet_le T
  have positive : 1 ≤ T.toFinset.card := Finset.one_le_card.mpr ⟨a, List.mem_toFinset.mpr ha⟩
  by_cases small : T.toFinset.card ≤ 1
  · have one : (1 : ℚ) ≤ (substringComplexity T).val := (by exact_mod_cast positive :
        (1 : ℚ) ≤ T.toFinset.card).trans lower
    have h := unary_le_one (u ++ v) a (by
      intro b hb
      apply Finset.card_le_one.mp small b _ a (List.mem_toFinset.mpr ha)
      apply List.mem_toFinset.mpr
      rcases List.mem_append.mp hb with h | h <;> simp [T, h])
    change _ < 3 / 2 * (substringComplexity T).val
    linarith
  · have two : (2 : ℚ) ≤ (substringComplexity T).val := (by
        exact_mod_cast (show 2 ≤ T.toFinset.card by omega) : (2 : ℚ) ≤ T.toFinset.card).trans lower
    have h := substringComplexity_delete_lt u v a
    change _ < (substringComplexity T).val + 1 at h
    change _ < 3 / 2 * (substringComplexity T).val
    linarith

/-- **A single edit at most doubles the density of a nonempty word.**
If the original word is nonempty and the unit-cost edit distance is at most one, the new
substring complexity is at most twice the original. This includes insertions and substitutions;
for deletions the strict three-halves estimate is stronger.

Source: Akagi, Funakoshi and Inenaga, [Theorem 2, p. 12](https://arxiv.org/pdf/2107.08615v4#page=12),
for the multiplicative upper bound via the additive bound and density at least one. -/
theorem substringComplexity_le_twice {α : Type*} [DecidableEq α] {S T : List α}
    (nonempty : S ≠ []) (oneEdit : (editDistance S T).ret.distance ≤ 1) :
    (substringComplexity T).val ≤ 2 * (substringComplexity S).val := by
  have h := (abs_le.mp (abs_substringComplexity_sub_le_editDistance S T)).1
  have hc : 1 ≤ S.toFinset.card := Finset.one_le_card.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun e ↦ nonempty ((List.toFinset_eq_empty_iff S).mp e)))
  have pos : (1 : ℚ) ≤ (substringComplexity S).val := (by exact_mod_cast hc :
    (1 : ℚ) ≤ S.toFinset.card).trans (alphabet_le S)
  have hd : ((editDistance S T).ret.distance : ℚ) ≤ 1 := by exact_mod_cast oneEdit
  linarith

/-- **Adding a new letter to a unary word attains the single-edit bound.**
For $n>0$ and different letters $a,b$, the word $a^n$ has density one and $a^nb$ has density two.
Thus the additive increase one and multiplicative factor two are attained by appending $b$,
and also by changing the last letter of $a^{n+1}$ to $b$.

Source: Akagi, Funakoshi and Inenaga, [Theorem 1, substitution and insertion cases, p. 10](https://arxiv.org/pdf/2107.08615v4#page=10). -/
theorem substringComplexity_unary_append {α : Type*} {a b : α} (hab : a ≠ b) {n : ℕ} (hn : 0 < n) :
    (substringComplexity (List.replicate n a)).val = 1 ∧
      (substringComplexity (List.replicate n a ++ [b])).val = 2 := by
  classical
  let S := List.replicate n a
  have letters : S.toFinset = {a} := by ext x; simp [S, List.mem_replicate, hn.ne']
  have base : (substringComplexity S).val = 1 := by
    refine le_antisymm (unary_le_one S a (fun x hx ↦ (List.mem_replicate.mp hx).2)) ?_
    simpa [letters] using alphabet_le S
  have d := Cslib.Algorithms.Lean.editDistance_append_le S [] S [b]
  have one : (editDistance S (S ++ [b])).ret.distance ≤ 1 := by
    simpa [Cslib.Algorithms.Lean.editDistance_self,
      Cslib.Algorithms.Lean.editDistance_nil_left] using d
  have ne : S ≠ [] := by intro e; have h := congrArg List.length e; simp [S, hn.ne'] at h
  have upper := substringComplexity_le_twice ne one
  have lower := alphabet_le (S ++ [b])
  rw [List.toFinset_append, letters] at lower
  have two : (({a} : Finset α) ∪ [b].toFinset).card = 2 := by simp [hab]
  rw [two] at lower
  exact ⟨base, le_antisymm (by simpa [base] using upper) (by exact_mod_cast lower)⟩

end Cslib.CombinatoricsOnWords
