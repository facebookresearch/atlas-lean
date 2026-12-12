/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.TBZToSZ

/-!
# Duality for Takeyama–Bradley–Zhao q-multiple zeta values

For a TBZ word whose numbered letters are all at least 1 and whose first letter is
not the number 1, TBZ evaluation is invariant under translation to SZ indices, SZ
duality, and translation back to TBZ words. The proof uses the two evaluation identities and
Schlesinger–Zudilin duality for positive block indices.

Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24
(2024), Article A6 (arXiv:2111.00051).
-/

namespace MetaMathlibExt

private lemma split_blocks (v : List ℕ) :
    ∃ n kd, v = List.replicate n 0 ++ szBlockIndex kd ∧
      ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  induction v with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons a v ih =>
    obtain ⟨n, kd, rfl, hkd⟩ := ih
    cases a with
    | zero => exact ⟨n + 1, kd, by simp [List.replicate_succ], hkd⟩
    | succ a =>
      refine ⟨0, (a + 1, n + 1) :: kd, ?_, ?_⟩
      · simp [szBlockIndex]
      · simpa using hkd

private lemma read_false_run (n : ℕ) (v : List Bool) :
    szIndexOfWordAux 0 (List.replicate n false ++ v) =
      List.replicate n 0 ++ szIndexOfWordAux 0 v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, szIndexOfWordAux, ih]

private lemma read_blocks (kd : List (ℕ × ℕ)) (v : List Bool)
    (hd : ∀ p ∈ kd, 1 ≤ p.2) :
    szIndexOfWordAux 0
      (kd.flatMap (fun p => List.replicate p.1 true ++ List.replicate p.2 false) ++ v) =
      szBlockIndex kd ++ szIndexOfWordAux 0 v := by
  induction kd with
  | nil => rfl
  | cons p kd ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by have := hd (a, b) (by simp); omega⟩
    have ht : ∀ p ∈ kd, 1 ≤ p.2 := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    simp only [List.flatMap_cons, List.append_assoc]
    rw [List.replicate_succ, List.cons_append, szIndexOfWordAux_replicate_append,
      Nat.zero_add]
    simp only [List.cons_append, read_false_run, ih ht, szBlockIndex,
      List.map_cons, List.flatten_cons, Nat.add_sub_cancel, List.append_assoc]

private lemma block_dual (kd : List (ℕ × ℕ))
    (hkd : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    szDualIndex (szBlockIndex kd) = szBlockIndex (kd.reverse.map Prod.swap) := by
  have hs (p : ℕ × ℕ) (hp : p ∈ kd) :
      ((p.1 :: List.replicate (p.2 - 1) 0).map
        (fun n => List.replicate n true ++ [false])).flatten =
      List.replicate p.1 true ++ List.replicate p.2 false := by
    have hd := (hkd p hp).2
    simp [List.flatten_replicate_singleton, ← List.replicate_succ, Nat.sub_add_cancel hd]
  have hm := List.map_congr_left hs
  have hd : ∀ p ∈ kd.reverse.map Prod.swap, 1 ≤ p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hkd q (List.mem_reverse.mp hq)).1
  rw [szDualIndex, szWord, szBlockIndex, List.map_flatten]
  simp only [List.map_map, List.flatten_flatten, Function.comp_def]
  rw [hm]
  change szIndexOfWordAux 0
    ((kd.flatMap (fun p => List.replicate p.1 true ++
      List.replicate p.2 false)).reverse.map not) = _
  have hr :
      (kd.flatMap (fun p => List.replicate p.1 true ++ List.replicate p.2 false)).reverse.map not =
      (kd.reverse.map Prod.swap).flatMap
        (fun p => List.replicate p.1 true ++ List.replicate p.2 false) := by
    simp [-List.map_reverse, List.reverse_flatMap, List.map_flatMap,
      List.flatMap_map, Function.comp_def]
  rw [hr]
  simpa [szIndexOfWordAux] using read_blocks (kd.reverse.map Prod.swap) [] hd

private lemma admissible_blocks (v : List ℕ) (hv : ∀ a ∈ v.head?, 1 ≤ a) :
    ∃ kd, v = szBlockIndex kd ∧ (∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) := by
  obtain ⟨n, kd, heq, hkd⟩ := split_blocks v
  cases n with
  | zero => exact ⟨kd, by simpa using heq, hkd⟩
  | succ n =>
    have hzero : 0 ∈ v.head? := by simp [heq, List.replicate_succ]
    have := hv 0 hzero
    omega

private lemma dual_head (kd : List (ℕ × ℕ))
    (hkd : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∀ a ∈ (szBlockIndex (kd.reverse.map Prod.swap)).head?, 1 ≤ a := by
  have hpos : ∀ p ∈ kd.reverse.map Prod.swap, 1 ≤ p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hkd q (List.mem_reverse.mp hq)).2
  generalize kd.reverse.map Prod.swap = bs at hpos ⊢
  cases bs with
  | nil => simp [szBlockIndex]
  | cons p ps => simpa [szBlockIndex] using hpos p (by simp)

private lemma translated_head (w : List (Option ℕ))
    (hw : ∀ j ∈ w, ∀ k ∈ j, 1 ≤ k) (hw₁ : w.head? ≠ some (some 1))
    (v : List ℕ) (hv : v ∈ (tbzToSZ w).support) : ∀ a ∈ v.head?, 1 ≤ a := by
  classical
  cases w with
  | nil =>
      have heq : v = [] := by simpa [tbzToSZ] using hv
      simp [heq]
  | cons j w =>
    cases j with
    | none =>
      change v ∈ ((tbzToSZ w).mapDomain (List.cons 1)).support at hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
      simp
    | some k =>
      have hk := hw (some k) (by simp) k (by simp)
      have hk₁ : k ≠ 1 := by simpa using hw₁
      change v ∈ ((tbzToSZ w).mapDomain (List.cons k) +
        (tbzToSZ w).mapDomain (List.cons (k - 1))).support at hv
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv | hv
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
        simpa using hk
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq]
        intro a ha
        subst a
        omega

/-- **Duality for TBZ-qMZVs.** Let $w$ be a TBZ word: each letter is either $\bar 1$ or a natural
number $k \ge 1$, and the first letter is not the number $1$. Let $U_{TBZ}(w) = \sum_v c_v\, v$ be
the formal $\mathbb{Q}$-linear combination of SZ indices obtained by replacing each letter $\bar 1$
by $1$ and each letter $k$ by $k$ or by $k - 1$, summed over all choices. For an SZ index
$u = (u_1, \dots, u_s)$ of natural numbers, let $V_{TBZ}(u) = \sum_x d_{u,x}\, x$ be the formal
$\mathbb{Q}$-linear combination of TBZ words obtained by replacing each letter $u_i = 0$ by
$z_1 - z_{\bar 1}$ and each letter $u_i \ge 1$ by $\sum_{j=1}^{u_i} (-1)^{u_i - j} z_{j'}$, where
$z_a$ is the one-letter word $a$, $j' = \bar 1$ for $j = 1$ and $j' = j$ otherwise, and
multiplying out by concatenation of words. Then the Takeyama–Bradley–Zhao qMZVs satisfy
$$
\zeta_q^{TBZ}(w) = \sum_v c_v \sum_x d_{v^\dagger, x}\, \zeta_q^{TBZ}(x),
$$
where $v^\dagger$ is the SZ dual index of $v$; that is,
$\zeta_q^{TBZ} = \zeta_q^{TBZ} \circ V_{TBZ} \circ \tilde\tau \circ U_{TBZ}$ on such words, where
$\tilde\tau$ is the dual-index map and $V_{TBZ}$, $\tilde\tau$ and $\zeta_q^{TBZ}$ are extended
$\mathbb{Q}$-linearly.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 8 (after Takeyama) (`integers-2024-A6-prop-8`). -/
public theorem tbzQMZV_eq_sum_tbzQMZV_szToTBZ_szDual (w : List (Option ℕ))
    (hw : ∀ j ∈ w, ∀ k ∈ j, 1 ≤ k) (hw₁ : w.head? ≠ some (some 1)) :
    tbzQMZV w = ((tbzToSZ w).mapDomain szDualIndex).sum fun v c =>
      c • (szToTBZ v).sum fun u d => d • tbzQMZV u := by
  rw [tbzQMZV_eq_sum_szQMZV_tbzToSZ w hw hw₁,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  apply Finsupp.sum_congr
  intro v hv
  obtain ⟨kd, rfl, hkd⟩ := admissible_blocks v (translated_head w hw hw₁ v hv)
  rw [block_dual kd hkd, ← szQMZV_eq_sum_tbzQMZV_szToTBZ _ (dual_head kd hkd),
    szQMZV_szBlockIndex_dual kd hkd]

end MetaMathlibExt
