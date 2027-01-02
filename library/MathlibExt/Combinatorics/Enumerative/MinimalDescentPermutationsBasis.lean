/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Set.Finite.Lattice
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutations
public import MathlibExt.Combinatorics.Enumerative.PatternContainment
public import MathlibExt.Combinatorics.Enumerative.PermutationStatistics

/-!
# Minimal permutations with `d` descents

A permutation `σ` of `Fin n` is *minimal with `d` descents* when it has exactly `d` descents and
no pattern of `σ` with fewer entries has `d` descents (`IsMinimalWithDescents`), patterns being
classical patterns (`HasPattern`). Following M. Bouvel and E. Pergola, *Posets and permutations in
the duplication-loss model: minimal permutations with d descents*, Theoretical Computer Science
411 (2010), 2487–2501 (arXiv:0806.1494; theorems and propositions are numbered as in its version
v1), this file proves:

* the number of descents never grows when one passes to a pattern
  (`permDescents_le_of_hasPattern`), and drops by at most one when one entry is deleted;
* the local characterization of minimal permutations with `d ≥ 1` descents: every ascent
  `σ i < σ (i + 1)` has `1 ≤ i`, `i + 2 < n` and `σ (i - 1) σ i σ (i + 1) σ (i + 2)` forms the
  pattern `2143` or `3142` (`isMinimalWithDescents_iff_ascents`, the source's Theorem 4), which
  is `descent_minimal_iff` read for permutations of `Fin n` (`oneBased`);
* every ascent of such a permutation is surrounded by descents and its size `n` satisfies
  `d + 1 ≤ n ≤ 2 d` (Proposition 2);
* the minimal permutations with `d ≥ 1` descents are the minimal permutations, for the pattern
  order, among those with at least `d` descents, which gives the basis of the class of
  permutations with fewer than `d` descents (`isMinimalWithDescents_iff_basis`,
  `exists_isMinimalWithDescents_hasPattern`; Proposition 1 and Theorem 3).

Descents are counted on lists (`listDescents`), where deleting entries is taking a sublist; the
one-line notation `List.ofFn σ` of a permutation carries the results over to `permDescents`. A
list of distinct entries has one more maximal increasing substring than descents
(`length_splitBy_lt`).
-/

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

variable {α : Type*} [LinearOrder α]

/-! ### Descents of lists -/

-- The number of descents of a list: adjacent entries `a, b` (in this order) with `b < a`.
def listDescents : List α → ℕ
  | a :: b :: l => (if b < a then 1 else 0) + listDescents (b :: l)
  | _ => 0

-- `1` if both entries are present and the second is smaller, `0` otherwise.
def descentIndicator : Option α → Option α → ℕ
  | some a, some b => if b < a then 1 else 0
  | _, _ => 0

@[simp] theorem listDescents_nil : listDescents ([] : List α) = 0 := rfl

@[simp] theorem listDescents_singleton (a : α) : listDescents [a] = 0 := rfl

theorem listDescents_cons_cons (a b : α) (l : List α) :
    listDescents (a :: b :: l) = (if b < a then 1 else 0) + listDescents (b :: l) := rfl

@[simp] theorem descentIndicator_none_left (b : Option α) : descentIndicator none b = 0 := by
  cases b <;> rfl

@[simp] theorem descentIndicator_none_right (a : Option α) : descentIndicator a none = 0 := by
  cases a <;> rfl

@[simp] theorem descentIndicator_some_some (a b : α) :
    descentIndicator (some a) (some b) = if b < a then 1 else 0 := rfl

theorem descentIndicator_le_one (a b : Option α) : descentIndicator a b ≤ 1 := by
  unfold descentIndicator
  split
  · split_ifs <;> omega
  · omega

theorem listDescents_cons (a : α) (l : List α) :
    listDescents (a :: l) = descentIndicator (some a) l.head? + listDescents l := by
  cases l with
  | nil => simp
  | cons b l => simp [listDescents_cons_cons]

theorem listDescents_append (l₁ l₂ : List α) :
    listDescents (l₁ ++ l₂) =
      listDescents l₁ + descentIndicator l₁.getLast? l₂.head? + listDescents l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, listDescents_cons, ih, listDescents_cons]
    cases t with
    | nil => simp
    | cons b t =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      omega

-- Deleting the entry `x` from `u ++ x :: v`, in terms of the neighbours of `x`.
theorem listDescents_append_cons_add (u v : List α) (x : α) :
    listDescents (u ++ x :: v) + descentIndicator u.getLast? v.head? =
      listDescents (u ++ v) + descentIndicator u.getLast? (some x) +
        descentIndicator (some x) v.head? := by
  rw [listDescents_append, listDescents_append, listDescents_cons, List.head?_cons]
  omega

theorem listDescents_le_cons (a : α) (l : List α) : listDescents l ≤ listDescents (a :: l) := by
  rw [listDescents_cons]
  omega

theorem listDescents_cons_le_cons_cons (a x : α) (l : List α) :
    listDescents (a :: l) ≤ listDescents (a :: x :: l) := by
  cases l with
  | nil => simp
  | cons b l =>
    rw [listDescents_cons_cons, listDescents_cons_cons, listDescents_cons_cons]
    by_cases h1 : b < a <;> by_cases h2 : x < a <;> by_cases h3 : b < x <;>
      simp only [h1, h2, h3, ite_true, ite_false] <;> try omega
    exact absurd h1 (not_lt.2 ((not_lt.1 h2).trans (not_lt.1 h3)))

-- Taking a sublist never increases the number of descents.
theorem listDescents_le_of_sublist {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    listDescents l₁ ≤ listDescents l₂ := by
  suffices H : listDescents l₁ ≤ listDescents l₂ ∧
      ∀ a, listDescents (a :: l₁) ≤ listDescents (a :: l₂) from H.1
  induction h with
  | slnil => exact ⟨le_rfl, fun _ => le_rfl⟩
  | cons x _ ih =>
    exact ⟨ih.1.trans (listDescents_le_cons x _),
      fun a => (ih.2 a).trans (listDescents_cons_le_cons_cons a x _)⟩
  | cons_cons x _ ih =>
    refine ⟨ih.2 x, fun a => ?_⟩
    rw [listDescents_cons_cons, listDescents_cons_cons]
    have := ih.2 x
    omega

theorem listDescents_le_length_sub_one (l : List α) : listDescents l ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [listDescents_cons]
    cases t with
    | nil => simp
    | cons b t =>
      have := descentIndicator_le_one (some a) (some b)
      simp only [List.length_cons, List.head?_cons] at ih ⊢
      omega

-- Deleting one entry lowers the number of descents by at most one.
theorem listDescents_le_eraseIdx_add_one (l : List α) (j : ℕ) :
    listDescents l ≤ listDescents (l.eraseIdx j) + 1 := by
  by_cases hj : j < l.length
  · have hl : l = l.take j ++ l[j] :: l.drop (j + 1) := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    have he : l.eraseIdx j = l.take j ++ l.drop (j + 1) := List.eraseIdx_eq_take_drop_succ ..
    have key := listDescents_append_cons_add (l.take j) (l.drop (j + 1)) l[j]
    rw [← hl, ← he] at key
    -- the two indicators around `l[j]` cannot both be one unless the outer one is
    have : descentIndicator (l.take j).getLast? (some l[j]) +
        descentIndicator (some l[j]) (l.drop (j + 1)).head? ≤
          1 + descentIndicator (l.take j).getLast? (l.drop (j + 1)).head? := by
      rcases (l.take j).getLast? with _ | c
      · have := descentIndicator_le_one (some l[j]) (l.drop (j + 1)).head?
        simp only [descentIndicator_none_left]
        omega
      rcases (l.drop (j + 1)).head? with _ | b
      · have := descentIndicator_le_one (some c) (some l[j])
        simp only [descentIndicator_none_right]
        omega
      simp only [descentIndicator_some_some]
      split_ifs with h1 h2 h3 <;> try omega
      exact absurd (h2.trans h1) h3
    omega
  · rw [List.eraseIdx_of_length_le (by omega)]
    omega

theorem listDescents_eq_zero_iff (l : List α) : listDescents l = 0 ↔ l.IsChain (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [listDescents_cons_cons, List.isChain_cons_cons, ← ih]
      by_cases h : b < a
      · simp only [h, ite_true]
        exact ⟨fun h' => by omega, fun h' => absurd h'.1 (not_le.2 h)⟩
      · simp only [h, ite_false, zero_add]
        exact ⟨fun h' => ⟨not_lt.1 h, h'⟩, fun h' => h'.2⟩

omit [LinearOrder α] in
private theorem exists_eraseIdx_of_sublist {l₁ l₂ : List α} (h : List.Sublist l₁ l₂)
    (hlt : l₁.length < l₂.length) : ∃ j < l₂.length, List.Sublist l₁ (l₂.eraseIdx j) := by
  induction h with
  | slnil => simp at hlt
  | cons x h _ => exact ⟨0, by simp, by simpa using h⟩
  | cons_cons x h ih =>
    obtain ⟨j, hj, hs⟩ := ih (by simpa using hlt)
    exact ⟨j + 1, by simpa using hj, by simpa using hs.cons_cons x⟩

/-! ### Descents of one-line notations and of patterns -/

variable {n k : ℕ}

theorem card_descents_eq_listDescents (f : Fin n → α) :
    (Finset.univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, f ⟨i.val + 1, h⟩ < f i).card =
      listDescents (List.ofFn f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, listDescents_cons, ← ih (fun i => f i.succ), Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    · cases n with
      | zero =>
        rw [ite_eq_right (fun ⟨h, _⟩ => absurd h (by simp))]
        simp
      | succ n =>
        rw [List.ofFn_succ, List.head?_cons, descentIndicator_some_some]
        refine if_congr ⟨fun ⟨_, h'⟩ => lt_of_eq_of_lt (congrArg f (Fin.ext (by simp))) h',
          fun h' => ⟨by simp, lt_of_eq_of_lt (congrArg f (Fin.ext (by simp))) h'⟩⟩ rfl rfl
    · apply Finset.sum_congr rfl
      intro i _
      refine if_congr ⟨fun ⟨h, h'⟩ => ⟨?_, lt_of_eq_of_lt (congrArg f (Fin.ext ?_)) h'⟩,
        fun ⟨h, h'⟩ => ⟨?_, lt_of_eq_of_lt (congrArg f (Fin.ext ?_)) h'⟩⟩ rfl rfl <;>
        simp only [Fin.val_succ] at h ⊢ <;> omega

theorem permDescents_eq_listDescents (σ : Equiv.Perm (Fin n)) :
    permDescents σ = listDescents (List.ofFn σ) :=
  card_descents_eq_listDescents σ

omit [LinearOrder α] in
-- The one-line notation of `f ∘ e`, for increasing positions `e`, is a sublist of that of `f`.
theorem ofFn_comp_sublist (f : Fin n → α) {e : Fin k → Fin n} (he : StrictMono e) :
    List.Sublist (List.ofFn (f ∘ e)) (List.ofFn f) := by
  have h1 : List.Sublist (List.ofFn e) (List.finRange n) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· < ·))
    · exact (List.nodup_ofFn.2 he.injective).subperm (fun x _ => List.mem_finRange x)
    · exact List.pairwise_ofFn.2 fun i j hij => he hij
    · exact List.pairwise_lt_finRange n
  have h2 := h1.map f
  rwa [List.map_ofFn, ← List.ofFn_eq_map] at h2

omit [LinearOrder α] in
-- A sublist of the one-line notation of `f` is the one-line notation of `f ∘ e` for some increasing
-- positions `e`.
theorem exists_strictMono_of_sublist_ofFn (f : Fin n → α) {l : List α}
    (h : List.Sublist l (List.ofFn f)) :
    ∃ e : Fin l.length → Fin n, StrictMono e ∧ List.ofFn (f ∘ e) = l := by
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 h
  refine ⟨fun i => Fin.cast (List.length_ofFn) (g i), fun i j hij => ?_, ?_⟩
  · change (g i : ℕ) < g j
    exact g.strictMono hij
  · apply List.ext_getElem (by simp)
    intro m h1 h2
    have := hg ⟨m, h2⟩
    simp only [List.get_eq_getElem] at this
    rw [List.getElem_ofFn, this, List.getElem_ofFn]
    rfl

theorem hasPattern_refl (σ : Equiv.Perm (Fin n)) : HasPattern σ σ :=
  ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩

theorem hasPattern_trans {m : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    {τ : Fin m → Fin m} (h₁ : HasPattern σ π) (h₂ : HasPattern π τ) : HasPattern σ τ := by
  obtain ⟨e₁, he₁, hi₁⟩ := h₁
  obtain ⟨e₂, he₂, hi₂⟩ := h₂
  exact ⟨e₁ ∘ e₂, fun i j h => he₁ _ _ (he₂ _ _ h), fun i j => (hi₁ _ _).trans (hi₂ i j)⟩

theorem permDescents_eq_of_lt_iff {π : Equiv.Perm (Fin k)} {g : Fin k → α}
    (h : ∀ i j, g i < g j ↔ π i < π j) : permDescents π = listDescents (List.ofFn g) := by
  rw [← card_descents_eq_listDescents g]
  unfold permDescents
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ => (h _ _).symm

-- Passing to a pattern never increases the number of descents.
theorem permDescents_le_of_hasPattern {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : HasPattern σ π) : permDescents π ≤ permDescents σ := by
  obtain ⟨e, he, hi⟩ := h
  rw [permDescents_eq_of_lt_iff (g := σ ∘ e) hi, permDescents_eq_listDescents]
  exact listDescents_le_of_sublist (ofFn_comp_sublist σ fun _ _ h => he _ _ h)

-- Every injective sequence is order-isomorphic to a permutation.
theorem exists_perm_lt_iff_of_injective (g : Fin k → α) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j, g i < g j ↔ π i < π j := by
  refine ⟨(Tuple.sort g)⁻¹, fun i j => ?_⟩
  have hmono : StrictMono (g ∘ Tuple.sort g) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp (Tuple.sort g).injective)
  have hi : g i = (g ∘ Tuple.sort g) ((Tuple.sort g)⁻¹ i) := by simp
  have hj : g j = (g ∘ Tuple.sort g) ((Tuple.sort g)⁻¹ j) := by simp
  rw [hi, hj, hmono.lt_iff_lt]

theorem exists_hasPattern_of_strictMono (σ : Equiv.Perm (Fin n)) {e : Fin k → Fin n}
    (he : StrictMono e) :
    ∃ π : Equiv.Perm (Fin k), HasPattern σ π ∧
      permDescents π = listDescents (List.ofFn (σ ∘ e)) := by
  obtain ⟨π, hπ⟩ := exists_perm_lt_iff_of_injective (σ ∘ e) (σ.injective.comp he.injective)
  exact ⟨π, ⟨e, fun i j h => he h, hπ⟩, permDescents_eq_of_lt_iff hπ⟩

-- Every sublist of the one-line notation of `σ` gives a pattern of `σ` with as many entries and
-- descents.
theorem exists_hasPattern_of_sublist (σ : Equiv.Perm (Fin n)) {l : List (Fin n)}
    (h : List.Sublist l (List.ofFn σ)) :
    ∃ π : Equiv.Perm (Fin l.length), HasPattern σ π ∧ permDescents π = listDescents l := by
  obtain ⟨e, he, hl⟩ := exists_strictMono_of_sublist_ofFn σ h
  obtain ⟨π, hπ, hd⟩ := exists_hasPattern_of_strictMono σ he
  exact ⟨π, hπ, hd.trans (by rw [hl])⟩

-- Deleting one entry of a nonempty permutation gives a pattern with at most one descent fewer.
theorem exists_hasPattern_delete (σ : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    ∃ k < n, ∃ π : Equiv.Perm (Fin k), HasPattern σ π ∧ permDescents σ ≤ permDescents π + 1 := by
  obtain ⟨π, hπ, hd⟩ := exists_hasPattern_of_sublist σ (List.eraseIdx_sublist (List.ofFn σ) 0)
  refine ⟨_, ?_, π, hπ, ?_⟩
  · rw [List.length_eraseIdx_of_lt (by simp; omega), List.length_ofFn]
    omega
  · rw [hd, permDescents_eq_listDescents]
    exact listDescents_le_eraseIdx_add_one _ 0

/-! ### Minimal permutations with `d` descents -/

/-- **Minimal permutations with $d$ descents.** Let $d$ be a natural number and let $\sigma$ be a
permutation of $\{0, 1, \dots, n - 1\}$. A descent of a permutation $\tau$ of
$\{0, 1, \dots, k - 1\}$ is a position $i$ with $i + 1 < k$ and $\tau(i + 1) < \tau(i)$, and
$\tau$ occurs in $\sigma$ if there are positions $e_0 < e_1 < \dots < e_{k-1}$ in
$\{0, 1, \dots, n - 1\}$ such that $\sigma(e_a) < \sigma(e_b)$ holds exactly when
$\tau(a) < \tau(b)$. Then $\sigma$ is minimal with $d$ descents if $\sigma$ has exactly $d$
descents and no permutation $\tau$ of $\{0, 1, \dots, k - 1\}$ with $k < n$ that occurs in
$\sigma$ has exactly $d$ descents.

Positions and entries are numbered from $0$ here and from $1$ on the page. The page asks this
only of the permutations $\tau$ with $0 < k$; here the permutation with no entries, which occurs
in every $\sigma$ and has no descents, counts too. The two notions agree for $d \ge 1$; for
$d = 0$ they differ only at $n = 1$, where the page counts the permutation of one entry as minimal
and this definition does not.

Source: as stated on the repository page `descent-minimal-iff.md` in the folder
`minimal-permutations-with-given-descents/` of
`graph/roadmap/Combinatorics/permutations/permutation-statistics/`, which credits [Stefano
Bilotta, Elisabetta Grazzini, and Elisa Pergola, *Enumeration of Two Particular Sets of Minimal
Permutations*][bilotta2015enumeration] (Theorem 11) (not read; unverified). -/
def IsMinimalWithDescents (d : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  permDescents σ = d ∧
    ∀ (k : ℕ) (π : Equiv.Perm (Fin k)), k < n → HasPattern σ π → permDescents π ≠ d

-- Minimality only needs the deletions of single entries.
theorem isMinimalWithDescents_iff_eraseIdx {d : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMinimalWithDescents d σ ↔ listDescents (List.ofFn σ) = d ∧
      ∀ j < n, listDescents ((List.ofFn σ).eraseIdx j) < d := by
  rw [IsMinimalWithDescents, permDescents_eq_listDescents]
  refine and_congr_right fun hd => ⟨fun h j hj => ?_, fun h k π hk hπ => ?_⟩
  · have hs := List.eraseIdx_sublist (List.ofFn σ) j
    obtain ⟨π, hπ, hdπ⟩ := exists_hasPattern_of_sublist σ hs
    have hlen : ((List.ofFn σ).eraseIdx j).length < n := by
      rw [List.length_eraseIdx_of_lt (by simpa using hj), List.length_ofFn]
      omega
    have h1 := h _ π hlen hπ
    have h2 := permDescents_le_of_hasPattern hπ
    rw [permDescents_eq_listDescents σ, hd] at h2
    omega
  · obtain ⟨e, he, hi⟩ := hπ
    have hs := ofFn_comp_sublist σ (e := e) fun _ _ h => he _ _ h
    obtain ⟨j, hj, hsj⟩ := exists_eraseIdx_of_sublist hs (by simpa using hk)
    rw [permDescents_eq_of_lt_iff (g := σ ∘ e) hi]
    have := listDescents_le_of_sublist hsj
    have := h j (by simpa using hj)
    omega

/-! ### The local characterization -/

omit [LinearOrder α] in
private theorem ne_of_getElem?_eq_some {l : List α} (hl : l.Nodup) {i j : ℕ} {a b : α}
    (ha : l[i]? = some a) (hb : l[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  rintro rfl
  obtain ⟨hi, hia⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hj, hjb⟩ := List.getElem?_eq_some_iff.1 hb
  exact hij ((hl.getElem_inj_iff).1 (hia.trans hjb.symm))

/-- **Ascents framed by the patterns $2143$ and $3142$.** Let $l = (l_0, l_1, \dots, l_{m-1})$ be
a list with entries in a linearly ordered set. An ascent of $l$ is a position $i$ with $i + 1 < m$
and $l_i < l_{i+1}$. The list $l$ has this property if every ascent $i$ of $l$ satisfies
$1 \le i$ and $i + 2 < m$, and either $l_i < l_{i-1} < l_{i+2} < l_{i+1}$ or
$l_i < l_{i+2} < l_{i-1} < l_{i+1}$; that is, the entries at positions $i - 1$, $i$, $i + 1$ and
$i + 2$ form the pattern $2143$ or $3142$.

Positions are numbered from $0$ here and from $1$ on the page, which states this condition for a
permutation of $\{1, \dots, n\}$ as one side of its characterization. Allowing any list with
entries in a linearly ordered set is introduced here.

Source: as stated on the repository page `descent-minimal-iff.md` in the folder
`minimal-permutations-with-given-descents/` of
`graph/roadmap/Combinatorics/permutations/permutation-statistics/`, which credits [Stefano
Bilotta, Elisabetta Grazzini, and Elisa Pergola, *Enumeration of Two Particular Sets of Minimal
Permutations*][bilotta2015enumeration] (Theorem 11) (not read; unverified). -/
def AscentsAreDiamonds (l : List α) : Prop :=
  ∀ i a b, l[i]? = some a → l[i + 1]? = some b → a < b →
    1 ≤ i ∧ ∃ c e, l[i - 1]? = some c ∧ l[i + 2]? = some e ∧
      ((a < c ∧ c < e ∧ e < b) ∨ (a < e ∧ e < c ∧ c < b))

namespace MinimalDescentPermutations

omit [LinearOrder α] in
theorem getElem?_ofFn_eq_some {f : Fin n → α} {i : ℕ} {a : α} :
    (List.ofFn f)[i]? = some a ↔ ∃ h : i < n, f ⟨i, h⟩ = a := by
  rw [List.getElem?_ofFn]
  split_ifs with h <;> simp [h]

end MinimalDescentPermutations

open MinimalDescentPermutations

theorem ascentsAreDiamonds_ofFn_iff (σ : Equiv.Perm (Fin n)) :
    AscentsAreDiamonds (List.ofFn σ) ↔
      ∀ (i : ℕ) (hi : i + 1 < n), σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ →
        ∃ (h₁ : 1 ≤ i) (h₂ : i + 2 < n),
          (σ ⟨i, by omega⟩ < σ ⟨i - 1, by omega⟩ ∧ σ ⟨i - 1, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧
              σ ⟨i + 2, h₂⟩ < σ ⟨i + 1, hi⟩) ∨
            (σ ⟨i, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧ σ ⟨i + 2, h₂⟩ < σ ⟨i - 1, by omega⟩ ∧
              σ ⟨i - 1, by omega⟩ < σ ⟨i + 1, hi⟩) := by
  constructor
  · intro A i hi hlt
    obtain ⟨h₁, c, e, hc, he, H⟩ := A i _ _ (getElem?_ofFn_eq_some.2 ⟨by omega, rfl⟩)
      (getElem?_ofFn_eq_some.2 ⟨hi, rfl⟩) hlt
    obtain ⟨hc', rfl⟩ := getElem?_ofFn_eq_some.1 hc
    obtain ⟨he', rfl⟩ := getElem?_ofFn_eq_some.1 he
    exact ⟨h₁, he', H⟩
  · intro A i a b ha hb hab
    obtain ⟨hi, rfl⟩ := getElem?_ofFn_eq_some.1 ha
    obtain ⟨hi', rfl⟩ := getElem?_ofFn_eq_some.1 hb
    obtain ⟨h₁, h₂, H⟩ := A i hi' hab
    exact ⟨h₁, _, _, getElem?_ofFn_eq_some.2 ⟨by omega, rfl⟩,
      getElem?_ofFn_eq_some.2 ⟨h₂, rfl⟩, H⟩

theorem two_le_of_listDescents_ofFn {d : ℕ} (hd : 1 ≤ d) {σ : Equiv.Perm (Fin n)}
    (h : listDescents (List.ofFn σ) = d) : 2 ≤ n := by
  have := listDescents_le_length_sub_one (List.ofFn σ)
  simp only [List.length_ofFn] at this
  omega

/-! ### Positions and values from `1`

`descent_minimal_iff` states the local characterization for maps `ℕ → ℕ` that permute
`{1, …, n}`; `oneBased f` reads a map `f : Fin k → Fin n` that way. -/

-- `f`, read on the positions `1, …, k` with the values `1, …, n` (and `0` elsewhere).
private def oneBased {k n : ℕ} (f : Fin k → Fin n) : ℕ → ℕ := fun i =>
  if h : 1 ≤ i ∧ i ≤ k then (f ⟨i - 1, by omega⟩ : ℕ) + 1 else 0

private theorem oneBased_of_mem {k n : ℕ} (f : Fin k → Fin n) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ k) :
    oneBased f i = (f ⟨i - 1, by omega⟩ : ℕ) + 1 := by
  simp [oneBased, h₁, h₂]

private theorem oneBased_succ {k n : ℕ} (f : Fin k → Fin n) {j : ℕ} (hj : j < k) :
    oneBased f (j + 1) = (f ⟨j, hj⟩ : ℕ) + 1 := by
  rw [oneBased_of_mem f (by omega) (by omega)]
  rfl

private theorem oneBased_mem {k n : ℕ} (f : Fin k → Fin n) {i : ℕ} (hi : i ∈ Set.Icc 1 k) :
    oneBased f i ∈ Set.Icc 1 n := by
  obtain ⟨h1, h2⟩ := hi
  rw [oneBased_of_mem f h1 h2]
  exact ⟨by omega, by have := (f ⟨i - 1, by omega⟩).isLt; omega⟩

private theorem bijOn_oneBased {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set.BijOn (oneBased σ) (Set.Icc 1 n) (Set.Icc 1 n) := by
  refine ⟨fun i hi => oneBased_mem σ hi, fun a ha b hb hab => ?_, fun y hy => ?_⟩
  · obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    rw [oneBased_of_mem σ ha1 ha2, oneBased_of_mem σ hb1 hb2] at hab
    have h1 : σ ⟨a - 1, by omega⟩ = σ ⟨b - 1, by omega⟩ := Fin.ext (by omega)
    have h2 := congrArg Fin.val (σ.injective h1)
    simp only at h2
    omega
  · obtain ⟨hy1, hy2⟩ := hy
    refine ⟨(σ.symm ⟨y - 1, by omega⟩ : ℕ) + 1,
      ⟨by omega, by have := (σ.symm ⟨y - 1, by omega⟩).isLt; omega⟩, ?_⟩
    rw [oneBased_succ σ (σ.symm _).isLt]
    simp only [Fin.eta, Equiv.apply_symm_apply]
    omega

-- The descents of a map agreeing with `oneBased f` on `{1, …, k}` are those of `f`.
private theorem card_filter_oneBased {k m : ℕ} (f : Fin k → Fin m) (g : ℕ → ℕ)
    (hg : ∀ i ∈ Set.Icc 1 k, g i = oneBased f i) :
    (Finset.filter (fun i => g (i + 1) < g i) (Finset.Icc 1 (k - 1))).card =
      (Finset.univ.filter fun i : Fin k => ∃ h : i.val + 1 < k, f ⟨i.val + 1, h⟩ < f i).card := by
  symm
  apply Finset.card_nbij (fun j : Fin k => j.val + 1)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, hlt⟩ := hj
    simp only [Finset.coe_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hg _ ⟨by omega, by omega⟩, hg _ ⟨by omega, by omega⟩, oneBased_succ f h,
      oneBased_succ f j.isLt]
    simpa using hlt
  · intro a _ b _ hab
    exact Fin.ext (by simpa using hab)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨h₁, h₂⟩, hlt⟩ := hi
    refine ⟨⟨i - 1, by omega⟩, ?_, by simp only; omega⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    refine ⟨by simp only; omega, ?_⟩
    rw [hg _ ⟨by omega, by omega⟩, hg _ ⟨by omega, by omega⟩,
      oneBased_of_mem f (by omega) (by omega), oneBased_of_mem f (by omega) (by omega)] at hlt
    have e : (⟨i + 1 - 1, by omega⟩ : Fin k) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e] at hlt
    simpa using hlt

-- For `d ≥ 1`, minimality as `descent_minimal_iff` states it, read through `oneBased`.
private theorem isMinimalWithDescents_iff_oneBased {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n)) :
    IsMinimalWithDescents d σ ↔
      ((Finset.filter (fun i => oneBased σ (i + 1) < oneBased σ i)
          (Finset.Icc 1 (n - 1))).card = d ∧
        ∀ (k : ℕ) (τ : ℕ → ℕ), 0 < k → k < n → Set.BijOn τ (Set.Icc 1 k) (Set.Icc 1 k) →
          (∃ φ : ℕ → ℕ, Set.MapsTo φ (Set.Icc 1 k) (Set.Icc 1 n) ∧
            (∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k, a < b → φ a < φ b) ∧
            ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k,
              (τ a < τ b ↔ oneBased σ (φ a) < oneBased σ (φ b))) →
          (Finset.filter (fun i => τ (i + 1) < τ i) (Finset.Icc 1 (k - 1))).card ≠ d) := by
  rw [card_filter_oneBased σ (oneBased σ) fun _ _ => rfl]
  refine and_congr_right fun _ => ⟨fun h k τ hk0 hkn hτ hocc => ?_, fun h k π hkn hπ => ?_⟩
  · obtain ⟨φ, hφm, hφs, hφi⟩ := hocc
    have hτk : ∀ j : Fin k, τ (j.val + 1) - 1 < k := fun j => by
      obtain ⟨h1, h2⟩ := hτ.mapsTo (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)
      omega
    have hτ1 : ∀ j : Fin k, 1 ≤ τ (j.val + 1) := fun j =>
      (hτ.mapsTo (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)).1
    have hinj : Function.Injective fun j : Fin k => (⟨τ (j.val + 1) - 1, hτk j⟩ : Fin k) := by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      have h1 := hτ1 i
      have h2 := hτ1 j
      have := hτ.injOn (show i.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)
        (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩) (by omega)
      exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    have hφn : ∀ j : Fin k, φ (j.val + 1) - 1 < n := fun j => by
      obtain ⟨h1, h2⟩ := hφm (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)
      omega
    have hφ1 : ∀ j : Fin k, 1 ≤ φ (j.val + 1) := fun j =>
      (hφm (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)).1
    have hpat : HasPattern σ π := by
      refine ⟨fun j => ⟨φ (j.val + 1) - 1, hφn j⟩, fun i j hij => ?_, fun i j => ?_⟩
      · have := hφs _ (show i.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩) _
          (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)
          (by rw [Fin.lt_def] at hij; omega)
        have := hφ1 i
        rw [Fin.lt_def]
        simp only
        omega
      · have key := hφi _ (show i.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩) _
          (show j.val + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)
        rw [oneBased_of_mem σ (hφ1 i) (by have := hφn i; omega),
          oneBased_of_mem σ (hφ1 j) (by have := hφn j; omega)] at key
        have h1 := hτ1 i
        have h2 := hτ1 j
        simp only [π, Equiv.ofBijective_apply, Fin.lt_def]
        constructor
        · intro hlt
          have := key.2 (by omega)
          omega
        · intro hlt
          have := key.1 (by omega)
          omega
    have hdesc := card_filter_oneBased π τ fun i hi => by
      rw [oneBased_of_mem π hi.1 hi.2]
      simp only [π, Equiv.ofBijective_apply]
      have := hτ1 ⟨i - 1, by have := hi.2; omega⟩
      simp only at this
      rw [show i - 1 + 1 = i by have := hi.1; omega] at this ⊢
      omega
    rw [hdesc]
    exact h k π hkn hpat
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : permDescents π = 0 := by rw [permDescents_eq_listDescents]; simp
      omega
    obtain ⟨e, he, hei⟩ := hπ
    have := h k (oneBased π) hk0 hkn (bijOn_oneBased π) ⟨oneBased e,
      fun a ha => oneBased_mem e ha, fun a ha b hb hab => ?_, fun a ha b hb => ?_⟩
    · rwa [card_filter_oneBased π (oneBased π) fun _ _ => rfl] at this
    · obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      rw [oneBased_of_mem e ha1 ha2, oneBased_of_mem e hb1 hb2]
      have := he ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
      rw [Fin.lt_def] at this
      omega
    · rw [oneBased_of_mem π ha.1 ha.2, oneBased_of_mem π hb.1 hb.2, oneBased_of_mem e ha.1 ha.2,
        oneBased_of_mem e hb.1 hb.2, oneBased_succ σ (e _).isLt, oneBased_succ σ (e _).isLt]
      simp only [Fin.eta, Nat.add_lt_add_iff_right, Fin.val_fin_lt]
      exact (hei _ _).symm

-- The local condition of `descent_minimal_iff`, read through `oneBased`.
private theorem local_oneBased_iff (σ : Equiv.Perm (Fin n)) :
    (∀ i ∈ Finset.Icc 1 (n - 1), oneBased σ i < oneBased σ (i + 1) →
      2 ≤ i ∧ i ≤ n - 2 ∧
        (oneBased σ i < oneBased σ (i - 1) ∧ oneBased σ (i - 1) < oneBased σ (i + 2) ∧
            oneBased σ (i + 2) < oneBased σ (i + 1) ∨
          oneBased σ i < oneBased σ (i + 2) ∧ oneBased σ (i + 2) < oneBased σ (i - 1) ∧
            oneBased σ (i - 1) < oneBased σ (i + 1))) ↔
      ∀ (i : ℕ) (hi : i + 1 < n), σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ →
        ∃ (h₁ : 1 ≤ i) (h₂ : i + 2 < n),
          (σ ⟨i, by omega⟩ < σ ⟨i - 1, by omega⟩ ∧ σ ⟨i - 1, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧
              σ ⟨i + 2, h₂⟩ < σ ⟨i + 1, hi⟩) ∨
            (σ ⟨i, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧ σ ⟨i + 2, h₂⟩ < σ ⟨i - 1, by omega⟩ ∧
              σ ⟨i - 1, by omega⟩ < σ ⟨i + 1, hi⟩) := by
  constructor
  · intro H i hi hlt
    have hasc : oneBased σ (i + 1) < oneBased σ (i + 1 + 1) := by
      rw [oneBased_succ σ (by omega), oneBased_succ σ hi]
      have := Fin.lt_def.1 hlt
      omega
    obtain ⟨h₁, h₂, H'⟩ := H (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hasc
    refine ⟨by omega, by omega, ?_⟩
    rw [show i + 1 - 1 = i - 1 + 1 by omega, show i + 1 + 2 = (i + 2) + 1 by omega,
      oneBased_succ σ (show i - 1 < n by omega), oneBased_succ σ (show i + 2 < n by omega),
      oneBased_succ σ (show i < n by omega), oneBased_succ σ hi] at H'
    simp only [Nat.add_lt_add_iff_right, Fin.val_fin_lt] at H'
    exact H'
  · intro H i hi hasc
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    rw [oneBased_of_mem σ hi1 (by omega), oneBased_of_mem σ (by omega) (by omega)] at hasc
    simp only [Nat.add_lt_add_iff_right] at hasc
    have e1 : (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1, Fin.val_fin_lt] at hasc
    obtain ⟨h₁, h₂, H'⟩ := H (i - 1) (by omega) hasc
    refine ⟨by omega, by omega, ?_⟩
    rw [oneBased_of_mem σ hi1 (by omega), oneBased_of_mem σ (by omega) (by omega),
      oneBased_of_mem σ (by omega) (by omega), oneBased_of_mem σ (by omega) (by omega)]
    simp only [Nat.add_lt_add_iff_right, Fin.val_fin_lt]
    have f1 : (⟨i - 1 - 1, by omega⟩ : Fin n) = ⟨i - 1 - 1, by omega⟩ := rfl
    have f2 : (⟨i + 2 - 1, by omega⟩ : Fin n) = ⟨i - 1 + 2, h₂⟩ := Fin.ext (by simp; omega)
    have f3 : (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [f2, f3]
    exact H'

-- The local characterization (the source's Theorem 4): for `d ≥ 1`, a permutation `σ` of
-- `Fin n` is minimal with `d` descents if and only if it has exactly `d` descents and every
-- ascent `σ i < σ (i + 1)` has `1 ≤ i`, `i + 2 < n` and `σ (i - 1) σ i σ (i + 1) σ (i + 2)`
-- forming the pattern `2143` or `3142`.
theorem isMinimalWithDescents_iff_ascents {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n)) :
    IsMinimalWithDescents d σ ↔ permDescents σ = d ∧
      ∀ (i : ℕ) (hi : i + 1 < n), σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ →
        ∃ (h₁ : 1 ≤ i) (h₂ : i + 2 < n),
          (σ ⟨i, by omega⟩ < σ ⟨i - 1, by omega⟩ ∧ σ ⟨i - 1, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧
              σ ⟨i + 2, h₂⟩ < σ ⟨i + 1, hi⟩) ∨
            (σ ⟨i, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧ σ ⟨i + 2, h₂⟩ < σ ⟨i - 1, by omega⟩ ∧
              σ ⟨i - 1, by omega⟩ < σ ⟨i + 1, hi⟩) := by
  rw [isMinimalWithDescents_iff_oneBased hd, descent_minimal_iff n d (oneBased σ)
    (bijOn_oneBased σ), card_filter_oneBased σ (oneBased σ) fun _ _ => rfl, local_oneBased_iff]

theorem isMinimalWithDescents_iff_ascentsAreDiamonds {d : ℕ} (hd : 1 ≤ d)
    (σ : Equiv.Perm (Fin n)) :
    IsMinimalWithDescents d σ ↔
      listDescents (List.ofFn σ) = d ∧ AscentsAreDiamonds (List.ofFn σ) := by
  rw [isMinimalWithDescents_iff_ascents hd, ascentsAreDiamonds_ofFn_iff,
    permDescents_eq_listDescents]

/-! ### Sizes of minimal permutations -/

-- If every ascent of a list of distinct entries is preceded and followed by a descent, its length
-- is at most twice its number of descents, with equality only when ascents and descents alternate,
-- starting with a descent.
theorem length_le_two_mul_listDescents (l : List α) (hl : l.Nodup) (h2 : 2 ≤ l.length)
    (hP : ∀ i a b, l[i]? = some a → l[i + 1]? = some b → a < b →
      1 ≤ i ∧ ∃ e, l[i + 2]? = some e ∧ e < b) :
    l.length ≤ 2 * listDescents l ∧ (l.length = 2 * listDescents l →
      ∀ i a b, l[i]? = some a → l[i + 1]? = some b → (b < a ↔ i % 2 = 0)) := by
  induction hN : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
    match l, h2 with
    | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
  have hba : b < a := by
    rcases lt_or_gt_of_ne (ne_of_getElem?_eq_some hl (i := 0) (j := 1) rfl rfl (by omega))
      with h | h
    · exact absurd (hP 0 a b rfl rfl h).1 (by omega)
    · exact h
  rw [listDescents_cons_cons]
  simp only [hba, ↓reduceIte]
  cases t with
  | nil =>
    refine ⟨by simp at hN ⊢; omega, fun _ i x y hx hy => ?_⟩
    have hi : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 hy).1
      simp only [List.length_cons, List.length_nil] at this
      omega
    subst hi
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
    subst hx hy
    simp [hba]
  | cons c t =>
    have hshift : ∀ (m : List α) (x y : α) (i : ℕ), (x :: y :: m)[i + 2]? = m[i]? :=
      fun _ _ _ _ => rfl
    rcases lt_or_gt_of_ne (ne_of_getElem?_eq_some hl (i := 1) (j := 2) rfl rfl (by omega))
      with hbc | hcb
    · -- an ascent at position `1`
      obtain ⟨-, e, he, hec⟩ := hP 1 b c rfl rfl hbc
      cases t with
      | nil => simp at he
      | cons e' t =>
        have he' : e' = e := by simpa using he
        subst e'
        rw [listDescents_cons_cons]
        simp only [not_lt.2 hbc.le, ↓reduceIte, zero_add]
        have hl' : (c :: e :: t).Nodup :=
          hl.sublist ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
        have IH := ih (c :: e :: t).length (by simp at hN ⊢; omega) (c :: e :: t) hl'
          (by simp) ?_ rfl
        · refine ⟨by simp at IH hN ⊢; omega, fun heq i x y hx hy => ?_⟩
          have heq' : (c :: e :: t).length = 2 * listDescents (c :: e :: t) := by
            simp at heq hN ⊢; omega
          match i, hx, hy with
          | 0, hx, hy =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
              at hx hy
            subst hx hy
            simp [hba]
          | 1, hx, hy =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
              at hx hy
            subst hx hy
            simp [not_lt.2 hbc.le]
          | i + 2, hx, hy =>
            rw [hshift] at hx
            rw [show i + 2 + 1 = (i + 1) + 2 by omega, hshift] at hy
            rw [IH.2 heq' i x y hx hy]
            omega
        · intro i x y hx hy hxy
          refine ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos i with rfl | hi
            · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
                at hx hy
              subst hx hy
              exact absurd hxy (not_lt.2 hec.le)
            · exact hi
          · rw [← hshift _ a b] at hx
            rw [show i + 1 = (i + 1) + 2 - 2 by omega, ← hshift _ a b] at hy
            obtain ⟨-, e₂, he₂, he₂y⟩ := hP (i + 2) x y hx (by simpa using hy) hxy
            exact ⟨e₂, by simpa using he₂, he₂y⟩
    · -- a descent at position `1`
      have hl' : (b :: c :: t).Nodup := hl.sublist (List.sublist_cons_self _ _)
      have IH := ih (b :: c :: t).length (by simp at hN ⊢; omega) (b :: c :: t) hl'
        (by simp) ?_ rfl
      · refine ⟨by simp at IH hN ⊢; omega, fun heq => ?_⟩
        exfalso
        simp at IH heq hN
        omega
      · intro i x y hx hy hxy
        refine ⟨?_, ?_⟩
        · rcases Nat.eq_zero_or_pos i with rfl | hi
          · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
              at hx hy
            subst hx hy
            exact absurd hxy (not_lt.2 hcb.le)
          · exact hi
        · obtain ⟨-, e₂, he₂, he₂y⟩ := hP (i + 1) x y (by simpa using hx) (by simpa using hy) hxy
          exact ⟨e₂, by simpa using he₂, he₂y⟩

theorem AscentsAreDiamonds.followed {l : List α} (A : AscentsAreDiamonds l) :
    ∀ i a b, l[i]? = some a → l[i + 1]? = some b → a < b →
      1 ≤ i ∧ ∃ e, l[i + 2]? = some e ∧ e < b := by
  intro i a b ha hb hab
  obtain ⟨h₁, c, e, -, he, H⟩ := A i a b ha hb hab
  refine ⟨h₁, e, he, ?_⟩
  rcases H with H | H
  · exact H.2.2
  · exact H.2.1.trans H.2.2

-- Sizes of minimal permutations (the source's Proposition 2): a minimal permutation with
-- `d ≥ 1` descents has size `n` with `d + 1 ≤ n ≤ 2 d`.
theorem IsMinimalWithDescents.bounds {d : ℕ} (hd : 1 ≤ d) {σ : Equiv.Perm (Fin n)}
    (h : IsMinimalWithDescents d σ) : d + 1 ≤ n ∧ n ≤ 2 * d := by
  rw [isMinimalWithDescents_iff_ascentsAreDiamonds hd] at h
  have h2 := two_le_of_listDescents_ofFn hd h.1
  have hb := listDescents_le_length_sub_one (List.ofFn σ)
  have hb2 := (length_le_two_mul_listDescents (List.ofFn σ) (List.nodup_ofFn.2 σ.injective)
    (by simpa using h2) h.2.followed).1
  simp only [List.length_ofFn, h.1] at hb hb2
  omega

-- Every ascent of a minimal permutation with `d ≥ 1` descents is immediately preceded and followed
-- by a descent.
theorem IsMinimalWithDescents.ascent_surrounded {d : ℕ} (hd : 1 ≤ d) {σ : Equiv.Perm (Fin n)}
    (h : IsMinimalWithDescents d σ) (i : ℕ) (hi : i + 1 < n)
    (hlt : σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩) :
    ∃ (h₁ : 1 ≤ i) (h₂ : i + 2 < n),
      σ ⟨i, by omega⟩ < σ ⟨i - 1, by omega⟩ ∧ σ ⟨i + 2, h₂⟩ < σ ⟨i + 1, hi⟩ := by
  obtain ⟨h₁, h₂, H⟩ := ((isMinimalWithDescents_iff_ascents hd σ).1 h).2 i hi hlt
  refine ⟨h₁, h₂, ?_⟩
  rcases H with H | H
  · exact ⟨H.1, H.2.2⟩
  · exact ⟨H.1.trans H.2.1, H.2.1.trans H.2.2⟩

/-! ### Minimal permutations as a basis -/

-- For `d ≥ 1`, the minimal permutations with `d` descents are the permutations with at least `d`
-- descents all of whose patterns with fewer entries have fewer than `d` descents: the minimal
-- permutations, for the pattern order, outside the class of permutations with fewer than `d`
-- descents.
theorem isMinimalWithDescents_iff_basis {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n)) :
    IsMinimalWithDescents d σ ↔ d ≤ permDescents σ ∧
      ∀ (k : ℕ) (π : Equiv.Perm (Fin k)), k < n → HasPattern σ π → permDescents π < d := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.ge, fun k π hk hπ =>
      lt_of_le_of_ne (h1 ▸ permDescents_le_of_hasPattern hπ) (h2 k π hk hπ)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨le_antisymm ?_ h1, fun k π hk hπ => (h2 k π hk hπ).ne⟩
    by_contra hlt
    have hn : 1 ≤ n := by
      by_contra h0
      have h0 : n = 0 := by omega
      subst h0
      have : permDescents σ = 0 := by rw [permDescents_eq_listDescents]; simp
      omega
    obtain ⟨k, hk, π, hπ, hle⟩ := exists_hasPattern_delete σ hn
    have := h2 k π hk hπ
    omega

-- Every permutation with at least `d ≥ 1` descents contains a minimal permutation with `d`
-- descents.
theorem exists_isMinimalWithDescents_hasPattern {d : ℕ} (hd : 1 ≤ d) :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), d ≤ permDescents σ →
      ∃ (k : ℕ) (β : Equiv.Perm (Fin k)), IsMinimalWithDescents d β ∧ HasPattern σ β := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hσ
    by_cases h : ∃ k < n, ∃ π : Equiv.Perm (Fin k), HasPattern σ π ∧ d ≤ permDescents π
    · obtain ⟨k, hk, π, hπ, hdπ⟩ := h
      obtain ⟨m, β, hβ, hπβ⟩ := ih k hk π hdπ
      exact ⟨m, β, hβ, hasPattern_trans hπ hπβ⟩
    · simp only [not_exists, not_and, not_le] at h
      exact ⟨n, σ, (isMinimalWithDescents_iff_basis hd σ).2
        ⟨hσ, fun k π hk hπ => h k hk π hπ⟩, hasPattern_refl σ⟩

-- For `d ≥ 1` there are finitely many minimal permutations with `d` descents.
theorem finite_isMinimalWithDescents {d : ℕ} (hd : 1 ≤ d) :
    {x : Σ k, Equiv.Perm (Fin k) | IsMinimalWithDescents d x.2}.Finite := by
  refine (Set.Finite.biUnion
    (t := fun k => Set.range fun β : Equiv.Perm (Fin k) => (⟨k, β⟩ : Σ k, Equiv.Perm (Fin k)))
    (Finset.range (2 * d + 1)).finite_toSet fun k _ => Set.finite_range _).subset ?_
  rintro ⟨k, β⟩ hβ
  have hb : IsMinimalWithDescents d β := hβ
  have := (IsMinimalWithDescents.bounds hd hb).2
  simp only [Set.mem_iUnion, Set.mem_range, Finset.coe_range, Set.mem_Iio]
  exact ⟨k, by omega, β, rfl⟩

/-! ### Increasing runs -/

-- An entry related to the head of `l` joins the first group of `l.splitBy r`.
theorem length_splitBy_cons_of_rel {β : Type*} {r : β → β → Bool} (a : β) {l : List β}
    (hl : l ≠ []) (h : r a (l.head hl) = true) :
    ((a :: l).splitBy r).length = (l.splitBy r).length := by
  obtain ⟨g, rest, hgr⟩ : ∃ g rest, l.splitBy r = g :: rest := by
    match hm : l.splitBy r with
    | [] => exact absurd hm (List.splitBy_ne_nil.2 hl)
    | g :: rest => exact ⟨g, rest, rfl⟩
  have hg : g ≠ [] := List.ne_nil_of_mem_splitBy (hgr ▸ List.mem_cons_self)
  have hgh : g.head hg = l.head hl := by
    have := List.head_head_splitBy r hl
    simp only [hgr, List.head_cons] at this
    exact this
  suffices H : (a :: l).splitBy r = (a :: g) :: rest by rw [H, hgr]; rfl
  have hflat := List.flatten_splitBy r l
  have hnil := List.nil_notMem_splitBy r l
  have hch := fun m (hm : m ∈ l.splitBy r) => List.isChain_of_mem_splitBy hm
  have hlink := List.isChain_getLast_head_splitBy r l
  rw [hgr] at hflat hnil hch hlink
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hflat]
    rfl
  · simp only [List.mem_cons, reduceCtorEq, false_or]
    exact fun h' => hnil (List.mem_cons_of_mem _ h')
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨b, g', rfl⟩ := List.exists_cons_of_ne_nil hg
      have hb : b = l.head hl := hgh
      exact List.IsChain.cons_cons (by rw [hb]; exact h) (hch _ List.mem_cons_self)
    · exact hch m (List.mem_cons_of_mem _ hm)
  · cases rest with
    | nil => exact List.isChain_singleton _
    | cons m rest =>
      rw [List.isChain_cons_cons] at hlink ⊢
      refine ⟨?_, hlink.2⟩
      obtain ⟨_, hb, hr⟩ := hlink.1
      refine ⟨List.cons_ne_nil _ _, hb, ?_⟩
      rwa [List.getLast_cons hg]

-- The maximal increasing substrings of a list of distinct entries are one more than its descents.
theorem length_splitBy_lt (l : List α) (hnd : l.Nodup)
    (hl : l ≠ []) : (l.splitBy fun a b => decide (a < b)).length = listDescents l + 1 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      have ih' := ih hnd.of_cons (List.cons_ne_nil _ _)
      rw [listDescents_cons_cons]
      by_cases hba : b < a
      · rw [show a :: b :: t = [a] ++ b :: t from rfl, List.splitBy_append_cons]
        · rw [List.length_append, ih',
            List.splitBy_of_isChain (List.cons_ne_nil _ _) (List.isChain_singleton _)]
          simp only [List.length_singleton, hba, ↓reduceIte]
          omega
        · simpa using (lt_asymm hba)
      · have hab : a < b := lt_of_le_of_ne (not_lt.1 hba) fun h => by
          subst h
          simp at hnd
        rw [length_splitBy_cons_of_rel a (List.cons_ne_nil _ _) (decide_eq_true hab), ih']
        simp [hba]

theorem listDescents_finRange (n : ℕ) : listDescents (List.finRange n) = 0 :=
  (listDescents_eq_zero_iff _).2 ((List.pairwise_lt_finRange n).isChain.imp fun _ _ h => h.le)

end MetaMathlibExt
