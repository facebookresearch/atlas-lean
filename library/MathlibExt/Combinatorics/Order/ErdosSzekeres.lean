/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Fin.InsertNth

@[expose] public section

namespace MathlibExt.Combinatorics.Order.ErdosSzekeres

/-!
# Erdős–Szekeres monotone subsequence theorem

Every injective real sequence of length `(r - 1) * (s - 1) + 1` contains an
increasing subsequence of length `r` or a decreasing subsequence of length `s`.

Source: P. Erdős and G. Szekeres, “A combinatorial problem in geometry,”
_Compositio Mathematica_ 2 (1935), 463–470; the two-parameter
monotone-subsequence bound is proved on p. 468.
NUMDAM record: https://www.numdam.org/item/CM_1935__2__463_0/.
-/

/-- **A positive natural number exceeds its predecessor.** For every natural number $k > 0$,
$k - 1 < k$. -/
theorem sub_one_lt_of_pos {k : ℕ} (hk : 0 < k) : k - 1 < k := by omega

/-- **Increasing subsequence.** For $f : \{0, \dots, N-1\} \to \mathbb{R}$ and $k \in \mathbb{N}$,
a map $\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ is an increasing subsequence of $f$ of
length $k$ when $\varphi(i) < \varphi(j)$ and $f(\varphi(i)) < f(\varphi(j))$ for all $i < j$. -/
def IsIncrSubseq {N : ℕ} (f : Fin N → ℝ) (k : ℕ) (φ : Fin k → Fin N) : Prop :=
  (∀ i j : Fin k, i < j → φ i < φ j) ∧
  (∀ i j : Fin k, i < j → f (φ i) < f (φ j))

/-- **Decreasing subsequence.** For $f : \{0, \dots, N-1\} \to \mathbb{R}$ and $k \in \mathbb{N}$,
a map $\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ is a decreasing subsequence of $f$ of
length $k$ when $\varphi(i) < \varphi(j)$ and $f(\varphi(j)) < f(\varphi(i))$ for all $i < j$. -/
def IsDecrSubseq {N : ℕ} (f : Fin N → ℝ) (k : ℕ) (φ : Fin k → Fin N) : Prop :=
  (∀ i j : Fin k, i < j → φ i < φ j) ∧
  (∀ i j : Fin k, i < j → f (φ j) < f (φ i))

/-- **Increasing subsequence ending at a position.** For $f : \{0, \dots, N-1\} \to \mathbb{R}$,
a position $p$ and $k \in \mathbb{N}$, this is the statement that $k \ge 1$ and $f$ has an
increasing subsequence $\varphi$ of length $k$ (indices and values strictly increasing) ending at
$p$, that is, with $\varphi(k-1) = p$. -/
def IsIncrEnd {N : ℕ} (f : Fin N → ℝ) (p : Fin N) (k : ℕ) : Prop :=
  ∃ (hk : 0 < k) (φ : Fin k → Fin N),
    IsIncrSubseq f k φ ∧ φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = p

/-- **Decreasing subsequence ending at a position.** For $f : \{0, \dots, N-1\} \to \mathbb{R}$,
a position $p$ and $k \in \mathbb{N}$, this is the statement that $k \ge 1$ and $f$ has a
decreasing subsequence $\varphi$ of length $k$ (indices strictly increasing and values strictly
decreasing) ending at $p$, that is, with $\varphi(k-1) = p$. -/
def IsDecrEnd {N : ℕ} (f : Fin N → ℝ) (p : Fin N) (k : ℕ) : Prop :=
  ∃ (hk : 0 < k) (φ : Fin k → Fin N),
    IsDecrSubseq f k φ ∧ φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = p

/-- Classical decidability for filtering positions by `IsIncrEnd`. -/
noncomputable instance decIncrEnd (N : ℕ) (f : Fin N → ℝ) (p : Fin N) :
    DecidablePred (IsIncrEnd f p) :=
  fun _ => Classical.propDecidable _

/-- Classical decidability for filtering positions by `IsDecrEnd`. -/
noncomputable instance decDecrEnd (N : ℕ) (f : Fin N → ℝ) (p : Fin N) :
    DecidablePred (IsDecrEnd f p) :=
  fun _ => Classical.propDecidable _

/-- **No strict pair in a one-element set.** There are no $i, j \in \{0\}$ with $i < j$. -/
theorem fin1_false {i j : Fin 1} (hij : i < j) : False := by
  have hiv : i.val < j.val := Fin.lt_def.mp hij
  have h1 := i.isLt
  have h2 := j.isLt
  omega

/-- **One-term subsequences are increasing.** For every real sequence $f$ indexed by
$\{0, \dots, N-1\}$ and every position $p$, the subsequence of length $1$ consisting of the term
at position $p$ is a strictly increasing subsequence of $f$. -/
theorem singleton_incr {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    IsIncrSubseq f 1 (fun _ => p) :=
  ⟨fun _ _ hij => False.elim (fin1_false hij),
    fun _ _ hij => False.elim (fin1_false hij)⟩

/-- **One-term subsequences are decreasing.** For every real sequence $f$ indexed by
$\{0, \dots, N-1\}$ and every position $p$, the subsequence of length $1$ consisting of the term
at position $p$ is a strictly decreasing subsequence of $f$. -/
theorem singleton_decr {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    IsDecrSubseq f 1 (fun _ => p) :=
  ⟨fun _ _ hij => False.elim (fin1_false hij),
    fun _ _ hij => False.elim (fin1_false hij)⟩

/-- **Length of the longest increasing subsequence ending at a position.** For
$f : \{0, \dots, N-1\} \to \mathbb{R}$ and a position $p$, this is the largest $k \le N$ such that
$f$ has an increasing subsequence of length $k$ ending at $p$, where indices and values both
increase strictly. -/
noncomputable def incrLen {N : ℕ} (f : Fin N → ℝ) (p : Fin N) : ℕ :=
  ((Finset.range (N + 1)).filter (IsIncrEnd f p)).max'
    ⟨1, by
      have hN : 0 < N := by
        have h := p.isLt
        omega
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, fun _ => p, singleton_incr f p, rfl⟩⟩

/-- **Length of the longest decreasing subsequence ending at a point.** For a real sequence $f$
indexed by $\{0, \dots, N-1\}$ and an index $p$, this is the largest $k$ such that $f$ has a
strictly decreasing subsequence of length $k$ ending at $p$, that is, indices
$i_1 < \dots < i_k = p$ with $f(i_1) > \dots > f(i_k)$. The maximum exists: $k = 1$ qualifies, and
every such $k$ is at most $N$. -/
noncomputable def decrLen {N : ℕ} (f : Fin N → ℝ) (p : Fin N) : ℕ :=
  ((Finset.range (N + 1)).filter (IsDecrEnd f p)).max'
    ⟨1, by
      have hN : 0 < N := by
        have h := p.isLt
        omega
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, fun _ => p, singleton_decr f p, rfl⟩⟩

/-- **Subsequences are no longer than the sequence.** If
$\varphi \colon \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ is strictly increasing, that is
$\varphi(i) < \varphi(j)$ whenever $i < j$, then $k \le N$. -/
theorem subseqLen_le {N k : ℕ} {φ : Fin k → Fin N}
    (hidx : ∀ i j : Fin k, i < j → φ i < φ j) : k ≤ N := by
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy i j with h | h | h
    · exact (ne_of_lt (hidx i j h)) hij
    · exact hne h
    · exact (ne_of_gt (hidx j i h)) hij
  have hcard := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin] at hcard
  exact hcard

/-- **The longest increasing subsequence ending at a position is attained.** For every
$f : \{0, \dots, N-1\} \to \mathbb{R}$ and every position $p$, $f$ has an increasing subsequence
ending at $p$ whose length equals the length of the longest increasing subsequence of $f$ ending
at $p$. -/
theorem incrLen_isEnd {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    IsIncrEnd f p (incrLen f p) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

/-- **The longest decreasing subsequence ending at a point is attained.** For every real sequence
$f$ indexed by $\{0, \dots, N-1\}$ and every index $p$, $f$ has a strictly decreasing subsequence
ending at $p$ whose length equals the length of the longest strictly decreasing subsequence of $f$
ending at $p$. -/
theorem decrLen_isEnd {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    IsDecrEnd f p (decrLen f p) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

/-- **Bound by the longest increasing subsequence ending at a position.** Let $f$ be a real
sequence indexed by $\{0, \dots, N-1\}$ and let $p$ be a position. If $f$ has a strictly
increasing subsequence of length $k$ ending exactly at $p$, then $k$ is at most the length of the
longest strictly increasing subsequence of $f$ ending at $p$. -/
theorem le_incrLen {N : ℕ} (f : Fin N → ℝ) (p : Fin N) (k : ℕ)
    (h : IsIncrEnd f p k) : k ≤ incrLen f p := by
  obtain ⟨hk, φ, hsub, hlast⟩ := h
  have hkN : k ≤ N := subseqLen_le hsub.1
  have hmem : k ∈ (Finset.range (N + 1)).filter (IsIncrEnd f p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, φ, hsub, hlast⟩
  exact Finset.le_max' _ k hmem

/-- **Bound by the longest decreasing subsequence ending at a position.** Let $f$ be a real
sequence indexed by $\{0, \dots, N-1\}$ and let $p$ be a position. If $f$ has a strictly
decreasing subsequence of length $k$ ending exactly at $p$, then $k$ is at most the length of the
longest strictly decreasing subsequence of $f$ ending at $p$. -/
theorem le_decrLen {N : ℕ} (f : Fin N → ℝ) (p : Fin N) (k : ℕ)
    (h : IsDecrEnd f p k) : k ≤ decrLen f p := by
  obtain ⟨hk, φ, hsub, hlast⟩ := h
  have hkN : k ≤ N := subseqLen_le hsub.1
  have hmem : k ∈ (Finset.range (N + 1)).filter (IsDecrEnd f p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, φ, hsub, hlast⟩
  exact Finset.le_max' _ k hmem

/-- **Longest increasing subsequences ending at a position have length at least one.** For every
$f : \{0, \dots, N-1\} \to \mathbb{R}$ and every position $p$, the length of the longest
increasing subsequence of $f$ ending at $p$ is at least $1$. -/
theorem incrLen_ge_one {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    1 ≤ incrLen f p :=
  le_incrLen f p 1 ⟨by omega, fun _ => p, singleton_incr f p, rfl⟩

/-- **The longest decreasing subsequence ending at a point has length at least one.** For every
real sequence $f$ indexed by $\{0, \dots, N-1\}$ and every index $p$, the length of the longest
strictly decreasing subsequence of $f$ ending at $p$ is at least $1$. -/
theorem decrLen_ge_one {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    1 ≤ decrLen f p :=
  le_decrLen f p 1 ⟨by omega, fun _ => p, singleton_decr f p, rfl⟩

/-- **Appending an entry to a map of indices.** Given
$\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ and $p \in \{0, \dots, N-1\}$, the appended map
on $\{0, \dots, k\}$ sends each $i < k$ to $\varphi(i)$ and sends $k$ to $p$. -/
def extendMap {N k : ℕ} (φ : Fin k → Fin N) (p : Fin N) : Fin (k + 1) → Fin N :=
  fun i => if h : i.val < k then φ ⟨i.val, h⟩ else p

/-- **Entries of a strictly increasing index map lie at or below its last entry.** Let $k \ge 1$
and let $\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ be strictly increasing with
$\varphi(k-1) = q$. Then $\varphi(i) \le q$ for every $i < k$. -/
theorem idx_le_last {N k : ℕ} {q : Fin N} {φ : Fin k → Fin N}
    (hk : 0 < k) (hidx : ∀ i j : Fin k, i < j → φ i < φ j)
    (hlast : φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = q)
    {i : Fin (k + 1)} (hik : i.val < k) :
    φ ⟨i.val, hik⟩ ≤ q := by
  rw [← hlast]
  exact StrictMono.monotone (f := φ) hidx (Fin.mk_le_mk.mpr (by omega))

/-- **The last value is the largest along a strictly increasing selection.** Let $f$ be a real
sequence indexed by $\{0, \dots, N-1\}$, let $k \ge 1$, and let $\varphi$ map
$\{0, \dots, k-1\}$ to $\{0, \dots, N-1\}$ so that $f(\varphi(i)) < f(\varphi(j))$ whenever
$i < j < k$. If $\varphi(k-1) = q$, then $f(\varphi(i)) \le f(q)$ for every $i < k$. -/
theorem val_le_last_incr {N k : ℕ} {f : Fin N → ℝ} {q : Fin N}
    {φ : Fin k → Fin N} (hk : 0 < k)
    (hval : ∀ i j : Fin k, i < j → f (φ i) < f (φ j))
    (hlast : φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = q)
    {i : Fin (k + 1)} (hik : i.val < k) :
    f (φ ⟨i.val, hik⟩) ≤ f q := by
  rw [← hlast]
  exact StrictMono.monotone (f := fun m => f (φ m)) hval (Fin.mk_le_mk.mpr (by omega))

/-- **The last value is the smallest along a strictly decreasing selection.** Let $f$ be a real
sequence indexed by $\{0, \dots, N-1\}$, let $k \ge 1$, and let $\varphi$ map
$\{0, \dots, k-1\}$ to $\{0, \dots, N-1\}$ so that $f(\varphi(j)) < f(\varphi(i))$ whenever
$i < j < k$. If $\varphi(k-1) = q$, then $f(q) \le f(\varphi(i))$ for every $i < k$. -/
theorem last_le_val_decr {N k : ℕ} {f : Fin N → ℝ} {q : Fin N}
    {φ : Fin k → Fin N} (hk : 0 < k)
    (hval : ∀ i j : Fin k, i < j → f (φ j) < f (φ i))
    (hlast : φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = q)
    {i : Fin (k + 1)} (hik : i.val < k) :
    f q ≤ f (φ ⟨i.val, hik⟩) := by
  rw [← hlast]
  exact StrictAnti.antitone (f := fun m => f (φ m)) hval (Fin.mk_le_mk.mpr (by omega))

/-- **Appending a larger entry keeps a selection strictly increasing.** Let $\alpha$ be a preorder,
let $g : \{0, \dots, N-1\} \to \alpha$, let $k \ge 1$, and let
$\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ be such that $i \mapsto g(\varphi(i))$ is
strictly increasing. If $g(\varphi(k-1)) < g(p)$, then $i \mapsto g(\psi(i))$ is strictly
increasing on $\{0, \dots, k\}$, where $\psi$ is the map obtained by appending $p$ to
$\varphi$. -/
private theorem strictMono_extendMap {α : Type*} [Preorder α] {N k : ℕ} (g : Fin N → α)
    {φ : Fin k → Fin N} {p : Fin N} (hk : 0 < k) (hφ : StrictMono fun i => g (φ i))
    (hp : g (φ ⟨k - 1, sub_one_lt_of_pos hk⟩) < g p) :
    StrictMono fun i => g (extendMap φ p i) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hsnoc : extendMap φ p = Fin.snoc φ p := by
    funext i
    simp [extendMap, Fin.snoc, Fin.castLT]
  change StrictMono (g ∘ extendMap φ p)
  rw [hsnoc, Fin.comp_snoc, ← Fin.insertNth_last']
  exact Fin.strictMono_insertNth_last hφ (g p) hp

/-- **Appending a later index keeps indices increasing.** Let $k \ge 1$ and let
$\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ be strictly increasing with last value
$\varphi(k-1) = q$. If $p$ is an index with $q < p$, then the map on $\{0, \dots, k\}$ obtained by
appending $p$ to $\varphi$, which sends each $i < k$ to $\varphi(i)$ and sends $k$ to $p$, is
strictly increasing. -/
theorem extend_idx {N k : ℕ} {q p : Fin N} {φ : Fin k → Fin N}
    (hk : 0 < k) (hidx : ∀ i j : Fin k, i < j → φ i < φ j)
    (hlast : φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = q) (hqp : q < p)
    (i j : Fin (k + 1)) (hij : i < j) :
    extendMap φ p i < extendMap φ p j :=
  strictMono_extendMap id hk hidx (hlast ▸ hqp) hij

/-- **The last entry of an appended map.** For every map
$\varphi : \{0, \dots, k-1\} \to \{0, \dots, N-1\}$ and every $p \in \{0, \dots, N-1\}$, the map
obtained by appending $p$ to $\varphi$ takes the value $p$ at its last index $k$. -/
theorem extend_last {N k : ℕ} (φ : Fin k → Fin N) {p : Fin N}
    (hk1 : 0 < k + 1) :
    extendMap φ p ⟨k + 1 - 1, sub_one_lt_of_pos hk1⟩ = p := by
  have hval : (⟨k + 1 - 1, sub_one_lt_of_pos hk1⟩ : Fin (k + 1)).val =
      k + 1 - 1 := rfl
  have hneg : ¬ (⟨k + 1 - 1, sub_one_lt_of_pos hk1⟩ : Fin (k + 1)).val < k := by
    omega
  unfold extendMap
  exact dite_eq_right hneg

/-- **Extending an increasing subsequence.** Let $f : \{0, \dots, N-1\} \to \mathbb{R}$, let
$k \ge 1$, and let $\varphi$ be an increasing subsequence of $f$ of length $k$ (indices and values
strictly increasing) with last index $\varphi(k-1) = q$. If $p \in \{0, \dots, N-1\}$ satisfies
$q < p$ and $f(q) < f(p)$, then $f$ has an increasing subsequence of length $k + 1$ ending at
$p$. -/
theorem incrExtend {N k : ℕ} {f : Fin N → ℝ} {q p : Fin N} {φ : Fin k → Fin N}
    (hk : 0 < k) (hsub : IsIncrSubseq f k φ)
    (hlast : φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = q)
    (hqp : q < p) (hval : f q < f p) : IsIncrEnd f p (k + 1) := by
  refine ⟨by omega, extendMap φ p, ⟨?_, ?_⟩, extend_last φ (by omega)⟩
  · exact extend_idx hk hsub.1 hlast hqp
  · exact strictMono_extendMap f hk hsub.2 (hlast ▸ hval)

/-- **Extending a decreasing subsequence.** Let $f$ be a real sequence indexed by
$\{0, \dots, N-1\}$, let $k \ge 1$, and let $\varphi$ be a decreasing subsequence of $f$ of length
$k$, that is, indices $\varphi(0) < \dots < \varphi(k-1)$ with
$f(\varphi(0)) > \dots > f(\varphi(k-1))$, whose last index is $\varphi(k-1) = q$. If $p$ is an
index with $q < p$ and $f(p) < f(q)$, then $f$ has a decreasing subsequence of length $k + 1$ that
ends at $p$. -/
theorem decrExtend {N k : ℕ} {f : Fin N → ℝ} {q p : Fin N} {φ : Fin k → Fin N}
    (hk : 0 < k) (hsub : IsDecrSubseq f k φ)
    (hlast : φ ⟨k - 1, sub_one_lt_of_pos hk⟩ = q)
    (hqp : q < p) (hval : f p < f q) : IsDecrEnd f p (k + 1) := by
  refine ⟨by omega, extendMap φ p, ⟨?_, ?_⟩, extend_last φ (by omega)⟩
  · exact extend_idx hk hsub.1 hlast hqp
  · exact strictMono_extendMap (α := ℝᵒᵈ) (fun m => OrderDual.toDual (f m)) hk hsub.2
      (hlast ▸ hval)

/-- **Longest increasing subsequence lengths increase strictly along increasing pairs.** Let
$f : \{0, \dots, N-1\} \to \mathbb{R}$ and let $q < p$ be positions with $f(q) < f(p)$. Then the
length of the longest increasing subsequence of $f$ ending at $q$ is strictly less than the
length of the longest increasing subsequence of $f$ ending at $p$. -/
theorem incrMono {N : ℕ} (f : Fin N → ℝ) {q p : Fin N}
    (hqp : q < p) (hval : f q < f p) : incrLen f q < incrLen f p := by
  obtain ⟨hk, φ, hsub, hlast⟩ := incrLen_isEnd f q
  have hle : incrLen f q + 1 ≤ incrLen f p :=
    le_incrLen f p _ (incrExtend hk hsub hlast hqp hval)
  omega

/-- **Longest decreasing subsequence lengths grow along a descent.** Let $f$ be a real sequence
indexed by $\{0, \dots, N-1\}$, and let $q < p$ be indices with $f(p) < f(q)$. Then the length of
the longest strictly decreasing subsequence of $f$ ending at $q$ is strictly less than the length
of the longest strictly decreasing subsequence of $f$ ending at $p$. -/
theorem decrMono {N : ℕ} (f : Fin N → ℝ) {q p : Fin N}
    (hqp : q < p) (hval : f p < f q) : decrLen f q < decrLen f p := by
  obtain ⟨hk, φ, hsub, hlast⟩ := decrLen_isEnd f q
  have hle : decrLen f q + 1 ≤ decrLen f p :=
    le_decrLen f p _ (decrExtend hk hsub hlast hqp hval)
  omega

/-- **Ordered positions of an injective sequence differ in some length.** Let $f$ be an injective
real sequence indexed by $\{0, \dots, N-1\}$ and let $x < y$ be positions. Then the longest
increasing subsequences of $f$ ending at $x$ and at $y$ have different lengths, or the longest
decreasing subsequences of $f$ ending at $x$ and at $y$ have different lengths. -/
private theorem lengths_ne_of_lt {N : ℕ} {f : Fin N → ℝ} (hinj : Function.Injective f)
    {x y : Fin N} (hxy : x < y) :
    ¬ (incrLen f x = incrLen f y ∧ decrLen f x = decrLen f y) := by
  rintro ⟨ha_eq, hb_eq⟩
  rcases lt_trichotomy (f x) (f y) with hltf | heqf | hgtf
  · exact (incrMono f hxy hltf).ne ha_eq
  · exact hxy.ne (hinj heqf)
  · exact (decrMono f hxy hgtf).ne hb_eq

/-- **Increasing subsequences of every smaller length.** Let $f$ be a real sequence indexed by
$\{0, \dots, N-1\}$. If $f$ has a strictly increasing subsequence of length $k$, then for every
$r \le k$ it has a strictly increasing subsequence of length $r$. -/
theorem truncIncr {N k r : ℕ} {f : Fin N → ℝ} {φ : Fin k → Fin N}
    (hsub : IsIncrSubseq f k φ) (hrk : r ≤ k) :
    ∃ φ' : Fin r → Fin N, IsIncrSubseq f r φ' :=
  ⟨fun i => φ (Fin.castLE hrk i), fun _ _ hij => hsub.1 _ _ hij,
    fun _ _ hij => hsub.2 _ _ hij⟩

/-- **Decreasing subsequences of every smaller length.** Let $f$ be a real sequence indexed by
$\{0, \dots, N-1\}$. If $f$ has a strictly decreasing subsequence of length $k$, then for every
$s \le k$ it has a strictly decreasing subsequence of length $s$. -/
theorem truncDecr {N k s : ℕ} {f : Fin N → ℝ} {φ : Fin k → Fin N}
    (hsub : IsDecrSubseq f k φ) (hsk : s ≤ k) :
    ∃ ψ : Fin s → Fin N, IsDecrSubseq f s ψ :=
  ⟨fun i => φ (Fin.castLE hsk i), fun _ _ hij => hsub.1 _ _ hij,
    fun _ _ hij => hsub.2 _ _ hij⟩

/-- **Erdős–Szekeres theorem.** Let $r, s \ge 1$ be natural numbers, let
$N = (r - 1)(s - 1) + 1$, and let $f$ be an injective real sequence indexed by $\{0, \dots, N-1\}$.
Then $f$ has a strictly increasing subsequence of length $r$, that is, indices $i_1 < \dots < i_r$
with $f(i_1) < \dots < f(i_r)$, or a strictly decreasing subsequence of length $s$, that is, indices
$j_1 < \dots < j_s$ with $f(j_1) > \dots > f(j_s)$. -/
public theorem erdos_szekeres {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (f : Fin ((r - 1) * (s - 1) + 1) → ℝ) (hinj : Function.Injective f) :
    (∃ φ : Fin r → Fin ((r - 1) * (s - 1) + 1),
      (∀ i j : Fin r, i < j → φ i < φ j) ∧
      (∀ i j : Fin r, i < j → f (φ i) < f (φ j))) ∨
    (∃ ψ : Fin s → Fin ((r - 1) * (s - 1) + 1),
      (∀ i j : Fin s, i < j → ψ i < ψ j) ∧
      (∀ i j : Fin s, i < j → f (ψ j) < f (ψ i))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_contra h
  have hi (p) : incrLen f p ≤ r := by
    refine le_of_not_gt fun hp => ?_
    obtain ⟨_, φ, hφ, _⟩ := incrLen_isEnd f p
    exact h (.inl (truncIncr hφ hp))
  have hd (p) : decrLen f p ≤ s := by
    refine le_of_not_gt fun hp => ?_
    obtain ⟨_, ψ, hψ, _⟩ := decrLen_isEnd f p
    exact h (.inr (truncDecr hψ hp))
  -- The two lengths start at one, so their predecessors label positions in an r × s grid.
  let label (p : Fin (r * s + 1)) : Fin r × Fin s :=
    (⟨incrLen f p - 1, (sub_one_lt_of_pos (incrLen_ge_one f p)).trans_le (hi p)⟩,
      ⟨decrLen f p - 1, (sub_one_lt_of_pos (decrLen_ge_one f p)).trans_le (hd p)⟩)
  have hne {x y : Fin (r * s + 1)} (hxy : x < y) : label x ≠ label y := by
    intro heq
    apply lengths_ne_of_lt hinj hxy
    simpa only [label, Prod.mk.injEq, Fin.mk.injEq, tsub_left_inj, incrLen_ge_one,
      decrLen_ge_one] using heq
  obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.lt_succ_self])
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hne hlt heq
  · exact hne hgt heq.symm

end MathlibExt.Combinatorics.Order.ErdosSzekeres
