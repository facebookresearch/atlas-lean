/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle

/-!
# Shuffle products for Schlesinger–Zudilin q-multiple zeta values

This module defines the SZ-qshuffle product `szShuffle` of words in the letters p and y
(a list of words, counted with multiplicity) and the evaluation `szQMZVWord` of a word,
and proves Singer's formula `szQMZV_mul_eq_sum_szShuffle`: for SZ-admissible indices u, v
(empty or with first entry at least 1), ζ_q^SZ(u)·ζ_q^SZ(v) is the sum of `szQMZVWord`
over the SZ-qshuffle of their words.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
  Article A6, Theorem 3 (Singer).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **SZ-qshuffle product.** The SZ-qshuffle product $\text{ш}$ of two words in the letters $p$
and $y$ is the formal sum of words, counted with multiplicity, defined recursively by
$\mathbf{1} \mathbin{\text{ш}} w = w \mathbin{\text{ш}} \mathbf{1} = w$ for the empty word
$\mathbf{1}$, and, for words $u, v$,
$y u \mathbin{\text{ш}} v = y (u \mathbin{\text{ш}} v)$,
$p u \mathbin{\text{ш}} y v = y (p u \mathbin{\text{ш}} v)$ and
$p u \mathbin{\text{ш}} p v = p (u \mathbin{\text{ш}} p v) + p (p u \mathbin{\text{ш}} v) +
p (u \mathbin{\text{ш}} v)$,
where a letter in front of a formal sum is prepended to each of its words.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the SZ-qshuffle product. -/
public def szShuffle : List Bool → List Bool → List (List Bool)
  | [], v => [v]
  | false :: u, v => (szShuffle u v).map (false :: ·)
  | true :: u, [] => [true :: u]
  | true :: u, false :: v => (szShuffle (true :: u) v).map (false :: ·)
  | true :: u, true :: v =>
      (szShuffle u (true :: v)).map (true :: ·) ++ (szShuffle (true :: u) v).map (true :: ·) ++
        (szShuffle u v).map (true :: ·)
termination_by u v => u.length + v.length

/-- **Schlesinger–Zudilin qMZVs of words.** Write $\zeta_q^{SZ}$ for the Schlesinger–Zudilin qMZV
of an index of natural numbers. For a word $w$ in the letters $p$ and $y$ with $r$ letters $y$,
let $k_j$ be the number of letters $p$ between the $(j-1)$-st and the $j$-th letter $y$ of $w$
(for $j = 1$, before the first $y$); letters $p$ after the last $y$ are ignored. The value of
$\zeta_q^{SZ}$ on $w$ is $\zeta_q^{SZ}(k_1, \dots, k_r)$. In particular the word
$p^{k_1} y \cdots p^{k_r} y$ is sent to $\zeta_q^{SZ}(k_1, \dots, k_r)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the SZ-qshuffle product (ii). -/
public noncomputable def szQMZVWord (w : List Bool) : ℚ⟦X⟧ :=
  szQMZV (szIndexOfWordAux 0 w)

private def risingWord (k : List ℕ) : List Bool :=
  k.flatMap fun n => true :: List.replicate n false

private lemma shuffle_nil_right (u : List Bool) : szShuffle u [] = [u] := by
  induction u with
  | nil => simp [szShuffle]
  | cons b u ih => cases b <;> simp [szShuffle, ih]

private lemma shuffle_false_left (n : ℕ) (u v : List Bool) :
    szShuffle (List.replicate n false ++ u) v =
      (szShuffle u v).map (List.replicate n false ++ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, szShuffle, ih, List.map_map, Function.comp_def]

private lemma shuffle_false_right (n : ℕ) (u v : List Bool)
    (hu : u = [] ∨ ∃ t, u = true :: t) :
    szShuffle u (List.replicate n false ++ v) =
      (szShuffle u v).map (List.replicate n false ++ ·) := by
  rcases hu with rfl | ⟨t, rfl⟩
  · simp [szShuffle]
  · induction n with
    | zero => simp
    | succ n ih =>
      simp [List.replicate_succ, szShuffle, ih, List.map_map, Function.comp_def]

private lemma risingWord_shape (u : List ℕ) :
    risingWord u = [] ∨ ∃ t, risingWord u = true :: t := by
  cases u with
  | nil => exact Or.inl rfl
  | cons a u => exact Or.inr ⟨List.replicate a false ++ risingWord u, rfl⟩

private lemma risingWord_cons (a : ℕ) (u : List ℕ) :
    risingWord (a :: u) = true :: (List.replicate a false ++ risingWord u) := rfl

private lemma shuffle_risingWord (u v : List ℕ) :
    szShuffle (risingWord u) (risingWord v) =
      (quasiShuffle (fun a b => [a + b]) u v).map risingWord := by
  induction u generalizing v with
  | nil => simp [risingWord, szShuffle, quasiShuffle.eq_1]
  | cons a u ihu =>
    induction v with
    | nil => simp [risingWord, shuffle_nil_right, quasiShuffle.eq_2]
    | cons b v ihv =>
      change szShuffle (true :: (List.replicate a false ++ risingWord u))
        (true :: (List.replicate b false ++ risingWord v)) = _
      rw [szShuffle, shuffle_false_left, shuffle_false_right _ _ _ (Or.inr ⟨_, rfl⟩),
        shuffle_false_left, shuffle_false_right _ _ _ (risingWord_shape u)]
      rw [← risingWord_cons b v, ← risingWord_cons a u, ihu, ihv, ihu]
      simp [quasiShuffle.eq_3, risingWord, List.map_map, Function.comp_def,
        List.replicate_add, List.append_assoc, -List.replicate_append_replicate]

private def shuffleMultiset (u v : List ℕ) : Multiset (List ℕ) :=
  (quasiShuffle (fun a b => [a + b]) u v : List (List ℕ))

private lemma shuffleMultiset_nil_left (v : List ℕ) : shuffleMultiset [] v = {v} := by
  simp [shuffleMultiset, quasiShuffle.eq_1]

private lemma shuffleMultiset_nil_right (u : List ℕ) : shuffleMultiset u [] = {u} := by
  cases u <;> simp [shuffleMultiset, quasiShuffle.eq_1, quasiShuffle.eq_2]

private lemma shuffleMultiset_cons (a b : ℕ) (u v : List ℕ) :
    shuffleMultiset (a :: u) (b :: v) =
      (shuffleMultiset u (b :: v)).map (a :: ·) +
      (shuffleMultiset (a :: u) v).map (b :: ·) +
      (shuffleMultiset u v).map ((a + b) :: ·) := by
  simp [shuffleMultiset, quasiShuffle.eq_3]

private lemma shuffleMultiset_snoc (u v : List ℕ) (a b : ℕ) :
    shuffleMultiset (u ++ [a]) (v ++ [b]) =
      (shuffleMultiset u (v ++ [b])).map (· ++ [a]) +
      (shuffleMultiset (u ++ [a]) v).map (· ++ [b]) +
      (shuffleMultiset u v).map (· ++ [a + b]) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [List.nil_append, shuffleMultiset_cons, shuffleMultiset_nil_left,
        shuffleMultiset_nil_right, Multiset.map_singleton]
      simp only [List.cons_append, List.nil_append]
      ac_rfl
    | cons y v ih =>
      simp only [List.nil_append, List.cons_append] at ih ⊢
      rw [shuffleMultiset_cons, ih, shuffleMultiset_cons]
      simp [shuffleMultiset_nil_left, Multiset.map_add, Multiset.map_map]
      simp only [← Multiset.singleton_add]
      ac_rfl
  | cons x u ihu =>
    induction v with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      have h := ihu []
      simp only [List.nil_append] at h
      rw [shuffleMultiset_cons, h, shuffleMultiset_cons]
      simp [shuffleMultiset_nil_right, Multiset.map_add, Multiset.map_map]
      ac_rfl
    | cons y v ihv =>
      simp only [List.cons_append]
      have h := ihu (y :: v)
      simp only [List.cons_append] at h ihv
      rw [shuffleMultiset_cons, h, ihv, ihu v,
        shuffleMultiset_cons, shuffleMultiset_cons, shuffleMultiset_cons]
      simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, List.cons_append]
      ac_rfl

private lemma shuffleMultiset_reverse (u v : List ℕ) :
    shuffleMultiset u.reverse v.reverse = (shuffleMultiset u v).map List.reverse := by
  induction u generalizing v with
  | nil => simp [shuffleMultiset_nil_left]
  | cons a u ihu =>
    induction v with
    | nil => simp [shuffleMultiset_nil_right]
    | cons b v ihv =>
      have h := ihu (b :: v)
      simp only [List.reverse_cons] at h ihv
      rw [List.reverse_cons, List.reverse_cons, shuffleMultiset_snoc, shuffleMultiset_cons,
        h, ihv, ihu v]
      simp [Multiset.map_add, Multiset.map_map]

private noncomputable def szData (k : ℕ) : ℕ × Polynomial ℚ := (k, Polynomial.X ^ k)

private lemma partial_szData (u : List ℕ) (M : ℕ) :
    qMZVPartial (u.map szData) M = szQMZVPartial u M := by
  induction u generalizing M with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons, szData, qMZVPartial_cons, map_pow, Polynomial.aeval_X,
      szQMZVPartial_cons, mul_pow, ih]

private lemma value_szData (u : List ℕ) : qMZV (u.map szData) = szQMZV u := by
  cases u with
  | nil => simp [qMZV, szQMZV_nil]
  | cons a u =>
    ext N
    simp [qMZV, szData, coeff_szQMZV_eq_coeff_partial, szQMZVPartial_cons,
      partial_szData, mul_pow]

private lemma shuffle_szData (u v : List ℕ) :
    quasiShuffle (fun a b => [(a.1 + b.1, a.2 * b.2)]) (u.map szData) (v.map szData) =
      (quasiShuffle (fun a b => [a + b]) u v).map (List.map szData) := by
  induction u generalizing v with
  | nil => simp [quasiShuffle.eq_1]
  | cons a u ihu =>
    induction v with
    | nil => simp [quasiShuffle.eq_2]
    | cons b v ihv =>
      have h := ihu (b :: v)
      simp only [List.map_cons] at h ihv
      simp only [List.map_cons, quasiShuffle.eq_3, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, h, ihv, ihu v, List.map_append, List.map_map, Function.comp_def]
      simp [szData, pow_add]

private lemma shuffle_head (u v w : List ℕ)
    (hu : ∀ a ∈ u.head?, 1 ≤ a) (hv : ∀ a ∈ v.head?, 1 ≤ a)
    (hw : w ∈ quasiShuffle (fun a b => [a + b]) u v) : ∀ a ∈ w.head?, 1 ≤ a := by
  cases u with
  | nil =>
      have h : w = v := by simpa only [quasiShuffle.eq_1, List.mem_singleton] using hw
      exact h ▸ hv
  | cons a u =>
    cases v with
    | nil =>
      have h : w = a :: u := by simpa only [quasiShuffle.eq_2, List.mem_singleton] using hw
      exact h ▸ hu
    | cons b v =>
      have ha := hu a (by simp)
      have hb := hv b (by simp)
      simp only [quasiShuffle.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_map] at hw
      rcases hw with (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩
      · exact hu
      · exact hv
      · simpa using (show 1 ≤ a + b by omega)

private lemma sz_stuffle (u v : List ℕ)
    (hu : ∀ a ∈ u.head?, 1 ≤ a) (hv : ∀ a ∈ v.head?, 1 ≤ a) :
    szQMZV u * szQMZV v =
      ((quasiShuffle (fun a b => [a + b]) u v).map szQMZV).sum := by
  have degree (w : List ℕ) : ∀ p ∈ w.map szData, p.2.natDegree ≤ p.1 := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    simp [szData]
  have head (w : List ℕ) (hw : ∀ a ∈ w.head?, 1 ≤ a) :
      ∀ p ∈ (w.map szData).head?, p.2.coeff 0 = 0 := by
    cases w with
    | nil => simp
    | cons a w =>
      have ha := hw a (by simp)
      simp [szData, Polynomial.coeff_X_pow]
      omega
  have h := qMZV_mul_eq_sum_quasiShuffle (u.map szData) (v.map szData)
    (degree u) (head u hu) (degree v) (head v hv)
  simpa [value_szData, shuffle_szData, List.map_map, Function.comp_def] using h

/-- **Stuffle product formula for Schlesinger–Zudilin qMZVs.** Write $\zeta_q^{SZ}$ for the
Schlesinger–Zudilin qMZV. Let $v$ and $w$ be finite lists of natural numbers that are
SZ-admissible, that is, each is empty or has first entry at least $1$. Then
$$\zeta_q^{SZ}(v)\,\zeta_q^{SZ}(w) = \sum_{u} \zeta_q^{SZ}(u),$$
where $u$ runs, counted with multiplicity, over the terms of the stuffle product $v \ast w$: the
quasi-shuffle product of $v$ and $w$ as words in the alphabet $\mathbb{N}$ with the product of
letters $a \diamond b = a + b$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 2 (`integers-2024-A6-thm-2`). -/
public theorem szQMZV_mul_eq_sum_stuffle (v w : List ℕ)
    (hv : ∀ k₁ ∈ v.head?, 1 ≤ k₁) (hw : ∀ k₁ ∈ w.head?, 1 ≤ k₁) :
    szQMZV v * szQMZV w = ((quasiShuffle (fun a b => [a + b]) v w).map szQMZV).sum :=
  sz_stuffle v w hv hw

private lemma index_blocks (u : List ℕ) :
    ∃ n kd, u = List.replicate n 0 ++ szBlockIndex kd ∧
      ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  induction u with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons a u ih =>
    obtain ⟨n, kd, h, hk⟩ := ih
    cases a with
    | zero => exact ⟨n + 1, kd, by simp [List.replicate_succ, h], hk⟩
    | succ a =>
      refine ⟨0, (a + 1, n + 1) :: kd, ?_, ?_⟩
      · simp [szBlockIndex, h]
      · simpa using And.intro (And.intro (Nat.succ_pos a) (Nat.succ_pos n)) hk

private lemma admissible_blocks (u : List ℕ) (hu : ∀ a ∈ u.head?, 1 ≤ a) :
    ∃ kd, u = szBlockIndex kd ∧ ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  obtain ⟨n, kd, h, hk⟩ := index_blocks u
  cases n with
  | zero => exact ⟨kd, by simpa using h, hk⟩
  | succ n =>
    have hzero : 0 ∈ u.head? := by simp [h, List.replicate_succ]
    have := hu 0 hzero
    omega

private lemma blocks_head (kd : List (ℕ × ℕ))
    (hk : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∀ a ∈ (szBlockIndex kd).head?, 1 ≤ a := by
  cases kd with
  | nil => simp [szBlockIndex]
  | cons p kd => simpa [szBlockIndex] using (hk p List.mem_cons_self).1

private lemma risingWord_nil : risingWord [] = [] := rfl

private lemma risingWord_append (u v : List ℕ) :
    risingWord (u ++ v) = risingWord u ++ risingWord v := by
  simp [risingWord]

private lemma risingWord_zeros (n : ℕ) :
    risingWord (List.replicate n 0) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, risingWord_cons, ih]

private lemma blockIndex_append (kd ld : List (ℕ × ℕ)) :
    szBlockIndex (kd ++ ld) = szBlockIndex kd ++ szBlockIndex ld := by
  simp [szBlockIndex]

private lemma word_append (u v : List ℕ) : szWord (u ++ v) = szWord u ++ szWord v := by
  simp [szWord]

private lemma block_words (kd : List (ℕ × ℕ))
    (hk : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    szWord (szBlockIndex kd) =
      risingWord (szBlockIndex (kd.reverse.map Prod.swap)).reverse := by
  induction kd with
  | nil => simp [szBlockIndex, szWord, risingWord]
  | cons p kd ih =>
    obtain ⟨ha, hb⟩ := hk p List.mem_cons_self
    have ht := fun q hq => hk q (List.mem_cons_of_mem p hq)
    rcases p with ⟨a, b⟩
    change szWord ((a :: List.replicate (b - 1) 0) ++ szBlockIndex kd) = _
    rw [word_append, List.reverse_cons, List.map_append, List.map_singleton,
      blockIndex_append, List.reverse_append, risingWord_append]
    have hx : szWord (a :: List.replicate (b - 1) 0) =
        List.replicate a true ++ List.replicate b false := by
      simp [szWord, ← List.replicate_succ, Nat.sub_add_cancel hb]
    have hy : risingWord (szBlockIndex [(b, a)]).reverse =
        List.replicate a true ++ List.replicate b false := by
      simp only [szBlockIndex, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.reverse_cons, List.reverse_replicate,
        risingWord_append, risingWord_zeros, risingWord_cons, risingWord_nil, List.append_nil]
      change List.replicate (a - 1) true ++ ([true] ++ List.replicate b false) = _
      rw [← List.append_assoc, ← List.replicate_succ', Nat.sub_add_cancel ha]
    simp only [Prod.swap] at *
    rw [hx, hy, ih ht]

private lemma read_word (c : ℕ) (u : List ℕ) :
    szIndexOfWordAux c (szWord u) =
      match u with
      | [] => []
      | a :: t => (c + a) :: t := by
  induction u generalizing c with
  | nil => rfl
  | cons a u ih =>
    have hz : szIndexOfWordAux 0 (szWord u) = u := by
      cases u <;> simpa using ih 0
    simp only [szWord, List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append]
    rw [szIndexOfWordAux_replicate_append]
    simpa only [szWord] using congrArg ((c + a) :: ·) hz

private lemma value_word (u : List ℕ) : szQMZVWord (szWord u) = szQMZV u := by
  cases u <;> simp [szQMZVWord, read_word]

private lemma swapped_blocks_pos (kd : List (ℕ × ℕ))
    (hk : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∀ p ∈ kd.reverse.map Prod.swap, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have h := hk q (List.mem_reverse.mp hq)
  exact ⟨h.2, h.1⟩

private lemma risingWord_value (u : List ℕ) (hu : ∀ a ∈ u.reverse.head?, 1 ≤ a) :
    szQMZVWord (risingWord u) = szQMZV u.reverse := by
  obtain ⟨kd, h, hk⟩ := admissible_blocks u.reverse hu
  have hrev : u = (szBlockIndex kd).reverse := by
    simpa using congrArg List.reverse h
  have hw := block_words (kd.reverse.map Prod.swap) (swapped_blocks_pos kd hk)
  simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    Prod.swap_swap, List.map_id_fun', id_eq] at hw
  rw [hrev, List.reverse_reverse, ← hw, value_word]
  simpa only [List.map_reverse] using (szQMZV_szBlockIndex_dual kd hk).symm

private lemma index_risingWord (u : List ℕ) (hu : ∀ a ∈ u.head?, 1 ≤ a) :
    ∃ k, szWord u = risingWord k ∧ (∀ a ∈ k.reverse.head?, 1 ≤ a) ∧
      szQMZV u = szQMZV k.reverse := by
  obtain ⟨kd, rfl, hk⟩ := admissible_blocks u hu
  refine ⟨(szBlockIndex (kd.reverse.map Prod.swap)).reverse, block_words kd hk, ?_, ?_⟩
  · simpa using blocks_head (kd.reverse.map Prod.swap) (swapped_blocks_pos kd hk)
  · simpa using szQMZV_szBlockIndex_dual kd hk

private lemma risingWord_product (u v : List ℕ)
    (hu : ∀ a ∈ u.reverse.head?, 1 ≤ a) (hv : ∀ a ∈ v.reverse.head?, 1 ≤ a) :
    szQMZV u.reverse * szQMZV v.reverse =
      ((szShuffle (risingWord u) (risingWord v)).map szQMZVWord).sum := by
  have hp : (quasiShuffle (fun a b => [a + b]) u.reverse v.reverse).Perm
      ((quasiShuffle (fun a b => [a + b]) u v).map List.reverse) := by
    apply Multiset.coe_eq_coe.mp
    simpa [shuffleMultiset] using shuffleMultiset_reverse u v
  calc
    _ = ((quasiShuffle (fun a b => [a + b]) u.reverse v.reverse).map szQMZV).sum :=
      sz_stuffle u.reverse v.reverse hu hv
    _ = ((quasiShuffle (fun a b => [a + b]) u v).map (fun w => szQMZV w.reverse)).sum := by
      simpa only [List.map_map, Function.comp_def] using (hp.map szQMZV).sum_eq
    _ = _ := by
      rw [shuffle_risingWord, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w hw
      have hm : w.reverse ∈ quasiShuffle (fun a b => [a + b]) u.reverse v.reverse :=
        hp.mem_iff.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
      exact (risingWord_value w (shuffle_head u.reverse v.reverse w.reverse hu hv hm)).symm

/-- **Shuffle product formula for Schlesinger–Zudilin qMZVs (Singer).** Write $\zeta_q^{SZ}$ for
the Schlesinger–Zudilin qMZV. Let $u$ and $v$ be finite lists of natural numbers that are
SZ-admissible, that is, each is empty or has first entry at least $1$, and let $w_u$ and $w_v$
be their words in the letters $p$ and $y$ (the index $(k_1, \dots, k_r)$ has word
$p^{k_1} y \cdots p^{k_r} y$). Then
$$\zeta_q^{SZ}(u)\,\zeta_q^{SZ}(v) = \sum_{w} \zeta_q^{SZ}(w),$$
where $w$ runs, counted with multiplicity, over the terms of the SZ-qshuffle product
$w_u \mathbin{\text{ш}} w_v$, and $\zeta_q^{SZ}$ of a word is $\zeta_q^{SZ}$ of the index read
off it: the number of letters $p$ before each letter $y$ since the previous $y$, with letters $p$
after the last $y$ dropped.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 3 (Singer) (`integers-2024-A6-thm-3`). -/
public theorem szQMZV_mul_eq_sum_szShuffle (u v : List ℕ)
    (hu : ∀ k₁ ∈ u.head?, 1 ≤ k₁) (hv : ∀ k₁ ∈ v.head?, 1 ≤ k₁) :
    szQMZV u * szQMZV v = ((szShuffle (szWord u) (szWord v)).map szQMZVWord).sum := by
  obtain ⟨k, hk, hka, hku⟩ := index_risingWord u hu
  obtain ⟨l, hl, hla, hlv⟩ := index_risingWord v hv
  rw [hk, hl, hku, hlv]
  exact risingWord_product k l hka hla

end

end MetaMathlibExt
