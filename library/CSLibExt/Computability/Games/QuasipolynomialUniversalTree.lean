/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.UniversalTree
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Forall2

/-!
# Quasipolynomial universal trees

For positive `n` and `h` there is a tree of height `h` that is `(n, h)`-universal and has size
`f(n, h)`, where `f(n, 0) = 1`, `f(0, h) = 0` for `h ≥ 1`, and
`f(n, h) = f(n, h - 1) + f(⌊n/2⌋, h) + f(n - 1 - ⌊n/2⌋, h)` for `n, h ≥ 1`. For positive `n`
and `h`, with `k = ⌊log₂ n⌋`, `f(n, h) ≤ n * C(h - 1 + k, k) ≤ n * h ^ k`, while the complete tree
of `complete_tree_universal` has size `n ^ h`.

## Main results

* `quasipolynomial_universal_tree`: the existence of such a tree, the bound
  `f(n, h) ≤ n * C(h - 1 + k, k)`, and the bounds `n * h ^ k` and `n ^ 2 * 2 ^ (h - 1)` on the
  latter.

For `n ≥ 1`, the tree `quasipolyTree n (h + 1)` has as children those of
`quasipolyTree ⌊n/2⌋ (h + 1)`, then `quasipolyTree n h`, then those of
`quasipolyTree (n - 1 - ⌊n/2⌋) (h + 1)`, where a tree for `0` leaves contributes no children;
`quasipolyTree 0 (h + 1)` is a node with no children. Every tree of height `h` with at most `n`
leaves embeds into `quasipolyTree n h` (`embeds_quasipolyTree_of_size_le`), by induction on `h`
and `n`: if the children of a node have at most `⌊n/2⌋` leaves in all, they embed into the left
part; otherwise the first child at which the running count of leaves exceeds `⌊n/2⌋` embeds into
the middle child, the children before it into the left part, and those after it, which have at
most `n - 1 - ⌊n/2⌋` leaves, into the right part. The bound on `f` is proved by induction on `h`
and `n`, with Pascal's rule.
-/

@[expose] public section

namespace Cslib.UniversalTreeWanted

/-! ### The size recurrence -/

-- The size `f(n, h)` of the quasipolynomial universal tree: `f(n, 0) = 1`, `f(0, h + 1) = 0`, and
-- `f(n + 1, h + 1) = f(n + 1, h) + f(⌊(n + 1)/2⌋, h + 1) + f(n - ⌊(n + 1)/2⌋, h + 1)`. Its value
-- `f(0, 0) = 1` is never used by the recurrence at positive arguments.
def quasipolyTreeSize : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, h + 1 =>
    quasipolyTreeSize (n + 1) h + quasipolyTreeSize ((n + 1) / 2) (h + 1) +
      quasipolyTreeSize (n - (n + 1) / 2) (h + 1)
termination_by n h => (h, n)

theorem quasipolyTreeSize_zero_right (n : ℕ) : quasipolyTreeSize n 0 = 1 := by
  rw [quasipolyTreeSize]

theorem quasipolyTreeSize_zero_succ (h : ℕ) : quasipolyTreeSize 0 (h + 1) = 0 := by
  rw [quasipolyTreeSize]

theorem quasipolyTreeSize_succ_succ (n h : ℕ) :
    quasipolyTreeSize (n + 1) (h + 1) =
      quasipolyTreeSize (n + 1) h + quasipolyTreeSize ((n + 1) / 2) (h + 1) +
        quasipolyTreeSize (n - (n + 1) / 2) (h + 1) := by
  rw [quasipolyTreeSize]

/-! ### The tree -/

-- The children of the root of the quasipolynomial universal tree for `n` leaves, given the trees
-- `T m` one level down: those for `⌊n/2⌋`, then `T n`, then those for `n - 1 - ⌊n/2⌋`; none for
-- `n = 0`.
def quasipolyChildren (T : ℕ → Tree) : ℕ → List Tree
  | 0 => []
  | n + 1 => quasipolyChildren T ((n + 1) / 2) ++ T (n + 1) :: quasipolyChildren T (n - (n + 1) / 2)

-- The quasipolynomial universal tree for `n` leaves and height `h`. For `n = 0` and positive
-- height it is a node with no children, which has no height.
def quasipolyTree : ℕ → ℕ → Tree
  | _, 0 => .leaf
  | n, h + 1 => .node (quasipolyChildren (fun m => quasipolyTree m h) n)

theorem quasipolyChildren_zero (T : ℕ → Tree) : quasipolyChildren T 0 = [] := by
  rw [quasipolyChildren]

theorem quasipolyChildren_succ (T : ℕ → Tree) (n : ℕ) :
    quasipolyChildren T (n + 1) =
      quasipolyChildren T ((n + 1) / 2) ++ T (n + 1) :: quasipolyChildren T (n - (n + 1) / 2) := by
  rw [quasipolyChildren]

theorem quasipolyTree_zero (n : ℕ) : quasipolyTree n 0 = .leaf := rfl

theorem quasipolyTree_succ (n h : ℕ) :
    quasipolyTree n (h + 1) = .node (quasipolyChildren (fun m => quasipolyTree m h) n) := rfl

-- Every child of the root is `T m` for some `0 < m`.
private theorem exists_eq_of_mem_quasipolyChildren {T : ℕ → Tree} :
    ∀ {n : ℕ} {t : Tree}, t ∈ quasipolyChildren T n → ∃ m, 0 < m ∧ t = T m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    cases n with
    | zero => simp [quasipolyChildren_zero] at ht
    | succ n =>
      rw [quasipolyChildren_succ, List.mem_append, List.mem_cons] at ht
      rcases ht with ht | rfl | ht
      · exact ih _ (by omega) ht
      · exact ⟨n + 1, by omega, rfl⟩
      · exact ih _ (by omega) ht

-- For `0 < n` the root has a child.
private theorem quasipolyChildren_ne_nil (T : ℕ → Tree) {n : ℕ} (hn : 0 < n) :
    quasipolyChildren T n ≠ [] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [quasipolyChildren_succ]

-- For `0 < n` the tree has height `h`.
theorem hasHeight_quasipolyTree : ∀ (h : ℕ) {n : ℕ}, 0 < n → HasHeight (quasipolyTree n h) h
  | 0, _, _ => .leaf
  | h + 1, n, hn => by
    rw [quasipolyTree_succ]
    refine .node (quasipolyChildren_ne_nil _ hn) fun t ht => ?_
    obtain ⟨m, hm, rfl⟩ := exists_eq_of_mem_quasipolyChildren ht
    exact hasHeight_quasipolyTree h hm

-- The children of the root have `f(n, h + 1)` leaves in all.
private theorem sum_size_quasipolyChildren (T : ℕ → Tree) (h : ℕ)
    (hT : ∀ m, (T m).size = quasipolyTreeSize m h) :
    ∀ n, ((quasipolyChildren T n).map Tree.size).sum = quasipolyTreeSize n (h + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [quasipolyChildren_zero, quasipolyTreeSize_zero_succ]
    | succ n =>
      rw [quasipolyChildren_succ, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        ih _ (by omega), ih _ (by omega), hT, quasipolyTreeSize_succ_succ]
      omega

-- The tree has `f(n, h)` leaves.
theorem size_quasipolyTree : ∀ (h n : ℕ), (quasipolyTree n h).size = quasipolyTreeSize n h
  | 0, n => by simp [quasipolyTree_zero, Tree.size, quasipolyTreeSize_zero_right]
  | h + 1, n => by
    rw [quasipolyTree_succ, Tree.size]
    exact sum_size_quasipolyChildren _ h (fun m => size_quasipolyTree h m) n

/-! ### Universality -/

-- An embedding of the children of a node into those of another, as a subsequence, is
-- `List.SublistForall₂ Embeds`.
private theorem sublistEmbeds_append_right {ts Ts : List Tree}
    (h : List.SublistForall₂ Embeds ts Ts) (Us : List Tree) :
    List.SublistForall₂ Embeds ts (Ts ++ Us) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons he ih
  | cons_right _ ih => exact .cons_right ih

private theorem sublistEmbeds_append_left (Us : List Tree) {ts Ts : List Tree}
    (h : List.SublistForall₂ Embeds ts Ts) : List.SublistForall₂ Embeds ts (Us ++ Ts) := by
  induction Us with
  | nil => exact h
  | cons U Us ih => exact .cons_right ih

private theorem sublistEmbeds_append {ts Ts us Us : List Tree}
    (h : List.SublistForall₂ Embeds ts Ts) (h' : List.SublistForall₂ Embeds us Us) :
    List.SublistForall₂ Embeds (ts ++ us) (Ts ++ Us) := by
  induction h with
  | nil => exact sublistEmbeds_append_left _ h'
  | cons he _ ih => exact .cons he ih
  | cons_right _ ih => exact .cons_right ih

private theorem embeds_node_of_sublistEmbeds {ts Ts : List Tree}
    (h : List.SublistForall₂ Embeds ts Ts) : Embeds (.node ts) (.node Ts) := by
  induction h with
  | nil => exact .node (fun j => j.elim0) (fun a => a.elim0) (fun j => j.elim0)
  | cons_right _ ih =>
    cases ih with
    | node f hmono hf =>
      refine .node (fun j => (f j).succ) (fun a b hab => Fin.succ_lt_succ_iff.mpr (hmono a b hab))
        fun j => ?_
      simpa [Fin.getElem_fin] using hf j
  | cons he _ ih =>
    cases ih with
    | node f hmono hf =>
      refine .node (Fin.cases 0 fun j => (f j).succ) (fun a b hab => ?_) fun j => ?_
      · cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Fin.lt_irrefl _)
          | succ b => simp
        | succ a =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b => simpa using hmono a b (Fin.succ_lt_succ_iff.mp hab)
      · cases j using Fin.cases with
        | zero => simpa [Fin.getElem_fin] using he
        | succ j => simpa [Fin.getElem_fin] using hf j

-- A list of trees whose sizes add up to more than `a` splits at the first tree at which the running
-- count of leaves exceeds `a`.
private theorem exists_split (ts : List Tree) (a : ℕ) (ha : a < (ts.map Tree.size).sum) :
    ∃ A x B, ts = A ++ x :: B ∧ (A.map Tree.size).sum ≤ a ∧
      a < (A.map Tree.size).sum + x.size := by
  induction ts generalizing a with
  | nil => simp at ha
  | cons y ys ih =>
    by_cases hy : a < y.size
    · exact ⟨[], y, ys, by simp, by simp, by simpa using hy⟩
    · simp only [List.map_cons, List.sum_cons] at ha
      obtain ⟨A, x, B, rfl, hA, hx⟩ := ih (a - y.size) (by omega)
      refine ⟨y :: A, x, B, by simp, ?_, ?_⟩ <;> simp only [List.map_cons, List.sum_cons] <;> omega

-- Every tree of height `h` with at most `n` leaves embeds into the tree for `n` and `h`.
theorem embeds_quasipolyTree_of_size_le :
    ∀ (h : ℕ) {n : ℕ} {t : Tree}, HasHeight t h → t.size ≤ n → Embeds t (quasipolyTree n h)
  | 0, n, t, ht, _ => by
    cases ht
    exact .leaf
  | h + 1, n, t, ht, hsize => by
    cases ht with
    | node hne hall =>
      rename_i ts
      rw [quasipolyTree_succ]
      refine embeds_node_of_sublistEmbeds ?_
      have hsum : (ts.map Tree.size).sum ≤ n := by simpa [Tree.size] using hsize
      -- The children embed, as a subsequence, into those of the root, by induction on `n`.
      clear hne hsize
      induction n using Nat.strong_induction_on generalizing ts with
      | _ n ih =>
        cases ts with
        | nil => exact .nil
        | cons y ys =>
          have hy : 0 < y.size := (hall y (by simp)).size_pos
          have hn : n ≠ 0 := by
            simp only [List.map_cons, List.sum_cons] at hsum
            omega
          obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
          rw [quasipolyChildren_succ]
          set ts := y :: ys with hts_def
          by_cases hleft : (ts.map Tree.size).sum ≤ (n + 1) / 2
          · exact sublistEmbeds_append_right (ih ((n + 1) / 2) (by omega) (ts := ts) hall hleft) _
          · obtain ⟨A, x, B, hsplit, hA, hx⟩ := exists_split ts ((n + 1) / 2) (by omega)
            have hsumAB : (ts.map Tree.size).sum =
                (A.map Tree.size).sum + x.size + (B.map Tree.size).sum := by
              rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              omega
            rw [hsplit]
            have hmem : ∀ t, t ∈ A ∨ t = x ∨ t ∈ B → t ∈ ts := by
              intro t ht
              rw [hsplit]
              simp only [List.mem_append, List.mem_cons]
              tauto
            refine sublistEmbeds_append
              (ih ((n + 1) / 2) (by omega) (ts := A) (fun t ht => hall t (hmem t (.inl ht))) hA)
              (.cons ?_ (ih (n - (n + 1) / 2) (by omega) (ts := B)
                (fun t ht => hall t (hmem t (.inr (.inr ht)))) ?_))
            · exact embeds_quasipolyTree_of_size_le h (hall x (hmem x (.inr (.inl rfl))))
                (by omega)
            · omega

/-! ### The bound -/

-- At height `1` the recurrence gives `f(n, 1) = n`.
theorem quasipolyTreeSize_one (n : ℕ) : quasipolyTreeSize n 1 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact quasipolyTreeSize_zero_succ 0
    | succ n =>
      rw [quasipolyTreeSize_succ_succ, quasipolyTreeSize_zero_right, ih _ (by omega),
        ih _ (by omega)]
      omega

-- `C(c + j, j)` grows with `j`.
private theorem choose_add_self_mono (c : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (c + i).choose i ≤ (c + j).choose j := by
  rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose c (by omega)

-- The bound `f(n, h + 1) ≤ n * C(h + k, k)` with `k = ⌊log₂ n⌋`, for every `n`.
theorem quasipolyTreeSize_le_choose :
    ∀ (h n : ℕ), quasipolyTreeSize n (h + 1) ≤ n * (h + Nat.log 2 n).choose (Nat.log 2 n)
  | 0, n => by simp [quasipolyTreeSize_one]
  | h + 1, n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [quasipolyTreeSize_zero_succ]
      | succ m =>
        rw [quasipolyTreeSize_succ_succ]
        have hmid := quasipolyTreeSize_le_choose h (m + 1)
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · -- `n = 1`: both sides of the root are empty.
          simpa [quasipolyTreeSize_zero_succ] using hmid
        · -- `n ≥ 2`: `k = k' + 1`, and both sides have `⌊log₂⌋` at most `k'`.
          set a := (m + 1) / 2 with ha
          set b := m - (m + 1) / 2 with hb
          obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 (m + 1) = k + 1 :=
            Nat.exists_eq_succ_of_ne_zero (Nat.log_pos (by decide) (by omega)).ne'
          have hka : Nat.log 2 a = k := by
            rw [ha, Nat.log_div_base, hk]
            rfl
          have hkb : Nat.log 2 b ≤ k := hka ▸ Nat.log_mono_right (by omega)
          have hleft := ih a (by omega)
          have hright := ih b (by omega)
          rw [hka] at hleft
          have hright' : quasipolyTreeSize b (h + 1 + 1) ≤ b * (h + 1 + k).choose k :=
            hright.trans (Nat.mul_le_mul_left b (choose_add_self_mono (h + 1) hkb))
          rw [hk] at hmid ⊢
          -- Pascal's rule: `C(h + 1 + (k + 1), k + 1) = C(h + k + 1, k) + C(h + k + 1, k + 1)`.
          have hpascal : (h + 1 + (k + 1)).choose (k + 1) =
              (h + 1 + k).choose k + (h + (k + 1)).choose (k + 1) := by
            rw [show h + 1 + (k + 1) = (h + 1 + k) + 1 by omega, Nat.choose_succ_succ',
              show h + 1 + k = h + (k + 1) by omega]
          rw [hpascal, Nat.mul_add]
          have hab : a + b ≤ m + 1 := by omega
          have : a * (h + 1 + k).choose k + b * (h + 1 + k).choose k ≤
              (m + 1) * (h + 1 + k).choose k := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right _ hab
          omega

/-! ### The theorem -/

/-- **Quasipolynomial universal trees exist.** For all positive integers `n` and `h` there is a
tree of height `h` that is `(n, h)`-universal and has size `f(n, h)`, where `f`
(`quasipolyTreeSize`) satisfies `f(n, 0) = 1` for `n ≥ 1`, `f(0, h) = 0` for `h ≥ 1`, and
`f(n, h) = f(n, h - 1) + f(⌊n/2⌋, h) + f(n - 1 - ⌊n/2⌋, h)` for `n, h ≥ 1`; these determine `f`
everywhere except at `(0, 0)`, which the statement does not use. Moreover, with `k = ⌊log₂ n⌋` and
`C(a, b)` the binomial coefficient, `f(n, h) ≤ n * C(h - 1 + k, k)`; that bound is at most
`n * h ^ k`, which is quasipolynomial in `n` and `h`, and at most `n ^ 2 * 2 ^ (h - 1)`, which is
polynomial in `n` when `h = O(log n)`. The bounds `n * h ^ k` and `n ^ 2 * 2 ^ (h - 1)` are derived
here.

Source's version: Fearnley and Fijalkow bound `n * C(h - 1 + k, k)` by
`n ^ (2.45 + log₂ (1 + (h - 1) / log₂ n))`, which they call quasipolynomial in `n` and `h`, and
polynomial if `h = O(log₂ n)`.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2
(J. Fearnley and N. Fijalkow, "Parity games"), Theorem 2.7 and its proof, pp. 83–84;
M. Jurdziński and R. Lazić, "Succinct progress measures for solving parity games", *Proceedings
of the 32nd IEEE LICS*, 2017, numbering of arXiv:1702.05051v3 (the version read), Lemma 1
(succinct tree coding, Section 2, p. 5) and Lemma 6, item 5 (for `η` leaves and height `O(log η)`,
the number of codes is polynomial in `η`; Section 4.2, p. 12). -/
public theorem quasipolynomial_universal_tree {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    (∃ T : Tree, HasHeight T h ∧ IsUniversal n h T ∧ T.size = quasipolyTreeSize n h) ∧
      quasipolyTreeSize n h ≤ n * (h - 1 + Nat.log 2 n).choose (Nat.log 2 n) ∧
      n * (h - 1 + Nat.log 2 n).choose (Nat.log 2 n) ≤ n * h ^ Nat.log 2 n ∧
      n * (h - 1 + Nat.log 2 n).choose (Nat.log 2 n) ≤ n ^ 2 * 2 ^ (h - 1) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine ⟨⟨quasipolyTree n (h + 1), hasHeight_quasipolyTree _ hn,
      fun t ht hs => embeds_quasipolyTree_of_size_le _ ht hs.le, size_quasipolyTree _ _⟩,
    quasipolyTreeSize_le_choose h n, ?_, ?_⟩
  · exact Nat.mul_le_mul_left n (Nat.choose_add_le_add_one_pow h _)
  · have h2 : 2 ^ (h + Nat.log 2 n) ≤ 2 ^ h * n := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
    calc n * (h + Nat.log 2 n).choose (Nat.log 2 n)
        ≤ n * 2 ^ (h + Nat.log 2 n) := Nat.mul_le_mul_left n (Nat.choose_le_two_pow _ _)
      _ ≤ n * (2 ^ h * n) := Nat.mul_le_mul_left n h2
      _ = n ^ 2 * 2 ^ h := by rw [Nat.mul_comm (2 ^ h) n, ← Nat.mul_assoc, ← Nat.pow_two]

end Cslib.UniversalTreeWanted
