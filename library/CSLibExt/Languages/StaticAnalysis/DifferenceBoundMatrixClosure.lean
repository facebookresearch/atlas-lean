/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic
public import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrix
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# Shortest-path closure of difference-bound matrices

Miné's normal-form theorem for a difference-bound matrix `m` on `Fin n` with entries in
`WithTop ℤ`, `WithTop ℚ` or `WithTop ℝ` whose domain `dbmDomain m` is nonempty: every closed path
along finite entries has nonnegative weight, and the closure of `m`, whose entry at `(i, j)` is
the least weight of a path from `i` to `j` along finite entries (`⊤` when there is none),
satisfies `IsDBMNormalForm`. For integer and rational bounds the closure is the result of the
pivot updates `dbmClosureStep k` for `k = 0, …, n - 1`, in this order. Integer paths and weights
are the Floyd–Warshall development's `IsWeightedPath` and `pathWeight`; rational and real paths
are chains (`List.IsChainFromTo`) weighed by `rationalDBMPathWeight` and `realDBMPathWeight`.

The private helpers work over any additive commutative group with a compatible linear order and
take the result of the pivot updates as the closure. A satisfying assignment bounds the weight of
every path from below by the difference of its values at the endpoints. Each pivot update keeps
every satisfying assignment, keeps each finite entry the weight of a path, keeps the triangle
inequalities through earlier pivots and establishes the one through the new pivot. Saturation and
minimality use the assignment `v ↦ min (c i v) ↑(s v - s i + K)` built from a satisfying
assignment `s`, a source `i` and a constant `K ≥ 0`; minimality also uses that the group has no
greatest element.

## References

- [A. Miné, *The Octagon Abstract Domain* (Section V.B, Theorem 3 and Figure 7)][mine2001octagon]
-/

@[expose] public section

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean.FloydWarshall

/-- Normal-form conditions for an $n \times n$ difference-bound matrix $m$ and a candidate closure
$c$, with entries in $R \cup \{+\infty\}$ for an additive commutative group $R$ with a linear order,
where $D(\cdot)$ is `dbmDomain`:
* $c_{ii} = 0$ for every $i$;
* $m = c$ if and only if $m_{ij} \le m_{ik} + m_{kj}$ for all $i, j, k$ and $m_{ii} = 0$ for all
  $i$;
* whenever $c_{ij} = a$ is finite, some $s \in D(m)$ satisfies $s_j - s_i = a$;
* $D(c) = D(m)$;
* for every matrix $b$ with $D(b) = D(m)$, $c_{ij} \le b_{ij}$ for all $i, j$. -/
public def IsDBMNormalForm {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    (m c : Matrix (Fin n) (Fin n) (WithTop R)) : Prop :=
  (∀ i, c i i = 0) ∧
  (m = c ↔ (∀ i j k, m i j ≤ m i k + m k j) ∧ ∀ i, m i i = 0) ∧
  (∀ i j (a : R), c i j = ↑a → ∃ s ∈ dbmDomain m, s j - s i = a) ∧
  dbmDomain c = dbmDomain m ∧
  (∀ b : Matrix (Fin n) (Fin n) (WithTop R),
    dbmDomain b = dbmDomain m → ∀ i j, c i j ≤ b i j)

/-- For a pivot $k$ and an $n \times n$ matrix $m$ with entries in $R \cup \{+\infty\}$
(`WithTop R`), the pivot update `dbmClosureStep k m` has entry $0$ at $(i, i)$ and
$\min(m_{ij}, m_{ik} + m_{kj})$ at $(i, j)$ for $i \ne j$; addition and minimum are taken in
`WithTop R`, where a summand $+\infty$ makes the sum $+\infty$. -/
public def dbmClosureStep {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (k : Fin n) (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    Matrix (Fin n) (Fin n) (WithTop R) :=
  fun i j => if i = j then 0 else min (m i j) (m i k + m k j)

/-- For an $n \times n$ matrix $m$ with entries in $\mathbb{Q} \cup \{+\infty\}$ (`WithTop ℚ`) and a
list $p = [p_0, \dots, p_r]$ of indices, the weight is the sum $\sum_{t < r} m_{p_t p_{t+1}}$ of the
consecutive entries, namely `(p.zipWith m p.tail).sum`. It is $0$ for empty and singleton lists, and
$+\infty$ if any consecutive entry is $+\infty$. -/
public def rationalDBMPathWeight {n : ℕ}
    (m : Matrix (Fin n) (Fin n) (WithTop ℚ)) (p : List (Fin n)) : WithTop ℚ :=
  (p.zipWith m p.tail).sum

/-- For an $n \times n$ matrix $m$ with entries in $\mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) and a
list $p = [p_0, \dots, p_r]$ of indices, the weight is the sum $\sum_{t < r} m_{p_t p_{t+1}}$ of the
consecutive entries, namely `(p.zipWith m p.tail).sum`. It is $0$ for empty and singleton lists, and
$+\infty$ if any consecutive entry is $+\infty$. -/
public def realDBMPathWeight {n : ℕ}
    (m : Matrix (Fin n) (Fin n) (WithTop ℝ)) (p : List (Fin n)) : WithTop ℝ :=
  (p.zipWith m p.tail).sum

/-! ### Path weights -/

/-- The sum of the entries of `m` at consecutive pairs of `p`. -/
private def chainWeight {n : ℕ} {R : Type*} [AddCommMonoid R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) (p : List (Fin n)) : WithTop R :=
  (p.zipWith m p.tail).sum

private theorem chainWeight_singleton {n : ℕ} {R : Type*} [AddCommMonoid R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) (a : Fin n) : chainWeight m [a] = 0 :=
  rfl

private theorem chainWeight_cons_cons {n : ℕ} {R : Type*} [AddCommMonoid R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) (a b : Fin n) (l : List (Fin n)) :
    chainWeight m (a :: b :: l) = m a b + chainWeight m (b :: l) :=
  rfl

private theorem chainWeight_cons {n : ℕ} {R : Type*} [AddCommMonoid R]
    {m : Matrix (Fin n) (Fin n) (WithTop R)} {r : Fin n → Fin n → Prop} {p : List (Fin n)}
    {b c : Fin n} (hp : p.IsChainFromTo r b c) (a : Fin n) :
    chainWeight m (a :: p) = m a b + chainWeight m p := by
  obtain ⟨-, hne, hhead, -⟩ := hp
  cases p with
  | nil => exact absurd rfl hne
  | cons x l =>
    obtain rfl : x = b := hhead
    exact chainWeight_cons_cons m a x l

private theorem chainWeight_append_tail {n : ℕ} {R : Type*} [AddCommMonoid R]
    {m : Matrix (Fin n) (Fin n) (WithTop R)} {r : Fin n → Fin n → Prop} {p q : List (Fin n)}
    {a b c : Fin n} (hp : p.IsChainFromTo r a b) (hq : q.IsChainFromTo r b c) :
    chainWeight m (p ++ q.tail) = chainWeight m p + chainWeight m q := by
  induction hp using List.IsChainFromTo.head_induction_on with
  | @h_refl a =>
    obtain ⟨-, hne, hhead, -⟩ := hq
    cases q with
    | nil => exact absurd rfl hne
    | cons x l =>
      obtain rfl : x = a := hhead
      simp [chainWeight_singleton]
  | h_head hab hc ih =>
    rw [List.cons_append, chainWeight_cons (hc.append_tail hq), ih hq, chainWeight_cons hc,
      add_assoc]

private theorem chainWeight_ne_top {n : ℕ} {R : Type*} [AddCommMonoid R]
    {m : Matrix (Fin n) (Fin n) (WithTop R)} {p : List (Fin n)} {a b : Fin n}
    (hp : p.IsChainFromTo (fun u v => m u v ≠ ⊤) a b) : chainWeight m p ≠ ⊤ := by
  induction hp using List.IsChainFromTo.head_induction_on with
  | h_refl => simp [chainWeight_singleton]
  | h_head hab hc ih =>
    rw [chainWeight_cons hc]
    exact WithTop.add_ne_top.mpr ⟨hab, ih⟩

private theorem coe_sub_eq_add {R : Type*} [AddCommGroup R] (x y z : R) :
    (↑(z - x) : WithTop R) = ↑(y - x) + ↑(z - y) := by
  rw [← WithTop.coe_add, sub_add_sub_cancel']

/-- A satisfying assignment bounds the weight of every path from below by the difference of its
values at the endpoints. -/
private theorem coe_sub_le_chainWeight {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) {r : Fin n → Fin n → Prop} {p : List (Fin n)} {a b : Fin n}
    (hp : p.IsChainFromTo r a b) : (↑(s b - s a) : WithTop R) ≤ chainWeight m p := by
  induction hp using List.IsChainFromTo.head_induction_on with
  | h_refl => simp [chainWeight_singleton]
  | @h_head a b c chain _ hc ih =>
    calc (↑(s c - s a) : WithTop R) = ↑(s b - s a) + ↑(s c - s b) := coe_sub_eq_add _ _ _
      _ ≤ m a b + chainWeight m chain := add_le_add (mem_dbmDomain.mp hs a b) ih
      _ = chainWeight m (a :: chain) := (chainWeight_cons hc a).symm

private theorem chainWeight_nonneg {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) {r : Fin n → Fin n → Prop} {p : List (Fin n)} {a : Fin n}
    (hp : p.IsChainFromTo r a a) : 0 ≤ chainWeight m p := by
  simpa using coe_sub_le_chainWeight hs hp

/-! ### One pivot update -/

private theorem dbmClosureStep_self {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (k : Fin n) (b : Matrix (Fin n) (Fin n) (WithTop R)) (i : Fin n) :
    dbmClosureStep k b i i = 0 := by
  simp [dbmClosureStep]

private theorem dbmClosureStep_of_ne {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (k : Fin n) (b : Matrix (Fin n) (Fin n) (WithTop R)) {i j : Fin n} (h : i ≠ j) :
    dbmClosureStep k b i j = min (b i j) (b i k + b k j) := by
  simp [dbmClosureStep, h]

private theorem zero_le_of_mem_dbmDomain {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    {b : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R} (hs : s ∈ dbmDomain b) (i : Fin n) :
    0 ≤ b i i := by
  simpa using mem_dbmDomain.mp hs i i

private theorem zero_le_add_of_mem_dbmDomain {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {b : Matrix (Fin n) (Fin n) (WithTop R)}
    {s : Fin n → R} (hs : s ∈ dbmDomain b) (i k : Fin n) : 0 ≤ b i k + b k i := by
  have h := add_le_add (mem_dbmDomain.mp hs i k) (mem_dbmDomain.mp hs k i)
  rwa [← coe_sub_eq_add, sub_self, WithTop.coe_zero] at h

private theorem mem_dbmDomain_dbmClosureStep {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {b : Matrix (Fin n) (Fin n) (WithTop R)}
    {s : Fin n → R} (hs : s ∈ dbmDomain b) (k : Fin n) : s ∈ dbmDomain (dbmClosureStep k b) := by
  rw [mem_dbmDomain] at hs ⊢
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [dbmClosureStep_self]
  · rw [dbmClosureStep_of_ne k b hij]
    exact le_min (hs i j) ((coe_sub_eq_add (s i) (s k) (s j)).trans_le
      (add_le_add (hs i k) (hs k j)))

/-- A pivot update keeps every triangle inequality through an earlier pivot. -/
private theorem dbmClosureStep_triangle_of_triangle {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {b : Matrix (Fin n) (Fin n) (WithTop R)}
    {s : Fin n → R} (hs : s ∈ dbmDomain b) {k : Fin n} (hk : ∀ i j, b i j ≤ b i k + b k j)
    (k' i j : Fin n) :
    dbmClosureStep k' b i j ≤ dbmClosureStep k' b i k + dbmClosureStep k' b k j := by
  by_cases hij : i = j
  · subst hij
    rw [dbmClosureStep_self]
    exact zero_le_add_of_mem_dbmDomain (mem_dbmDomain_dbmClosureStep hs k') i k
  by_cases hik : i = k
  · subst hik
    rw [dbmClosureStep_self, zero_add]
  by_cases hkj : k = j
  · subst hkj
    rw [dbmClosureStep_self, add_zero]
  rw [dbmClosureStep_of_ne k' b hij, dbmClosureStep_of_ne k' b hik,
    dbmClosureStep_of_ne k' b hkj, ← min_add_add_right, ← min_add_add_left,
    ← min_add_add_left]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (min_le_left _ _).trans (hk i j)
  · refine (min_le_right _ _).trans ?_
    calc b i k' + b k' j ≤ b i k + b k k' + b k' j := add_le_add (hk i k') le_rfl
      _ = b i k + (b k k' + b k' j) := add_assoc _ _ _
  · refine (min_le_right _ _).trans ?_
    calc b i k' + b k' j ≤ b i k' + (b k' k + b k j) := add_le_add le_rfl (hk k' j)
      _ = b i k' + b k' k + b k j := (add_assoc _ _ _).symm
  · refine (min_le_right _ _).trans ?_
    calc b i k' + b k' j ≤ b i k' + (b k' k + b k k' + b k' j) :=
          add_le_add le_rfl (le_add_of_nonneg_left (zero_le_add_of_mem_dbmDomain hs k' k))
      _ = b i k' + b k' k + (b k k' + b k' j) := by simp only [add_assoc]

/-- After a pivot update, the triangle inequality through that pivot holds. -/
private theorem dbmClosureStep_triangle_pivot {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {b : Matrix (Fin n) (Fin n) (WithTop R)}
    {s : Fin n → R} (hs : s ∈ dbmDomain b) (k i j : Fin n) :
    dbmClosureStep k b i j ≤ dbmClosureStep k b i k + dbmClosureStep k b k j := by
  by_cases hij : i = j
  · subst hij
    rw [dbmClosureStep_self]
    exact zero_le_add_of_mem_dbmDomain (mem_dbmDomain_dbmClosureStep hs k) i k
  by_cases hik : i = k
  · subst hik
    rw [dbmClosureStep_self, zero_add]
  by_cases hkj : k = j
  · subst hkj
    rw [dbmClosureStep_self, add_zero]
  have hkk := zero_le_of_mem_dbmDomain hs k
  rw [dbmClosureStep_of_ne k b hij, dbmClosureStep_of_ne k b hik, dbmClosureStep_of_ne k b hkj,
    min_eq_left (le_add_of_nonneg_right hkk), min_eq_left (le_add_of_nonneg_left hkk)]
  exact min_le_right _ _

/-! ### All pivot updates -/

private theorem foldl_dbmClosureStep_triangle {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {s : Fin n → R} (k : Fin n) :
    ∀ (ks : List (Fin n)) (b : Matrix (Fin n) (Fin n) (WithTop R)), s ∈ dbmDomain b →
      ((∀ i j, b i j ≤ b i k + b k j) ∨ k ∈ ks) → ∀ i j,
        ks.foldl (fun b k => dbmClosureStep k b) b i j ≤
          ks.foldl (fun b k => dbmClosureStep k b) b i k +
            ks.foldl (fun b k => dbmClosureStep k b) b k j
  | [], _, _, h => by simpa using h
  | k' :: ks, b, hs, h => by
    refine foldl_dbmClosureStep_triangle k ks _ (mem_dbmDomain_dbmClosureStep hs k') ?_
    rcases h with h | h
    · exact Or.inl (dbmClosureStep_triangle_of_triangle hs h k')
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (dbmClosureStep_triangle_pivot hs _)
      · exact Or.inr h

private theorem foldl_dbmClosureStep_diag {n : ℕ} {R : Type*} [AddZeroClass R]
    [LinearOrder R] :
    ∀ (ks : List (Fin n)) (b : Matrix (Fin n) (Fin n) (WithTop R)),
      ((∀ i, b i i = 0) ∨ ks ≠ []) → ∀ i, ks.foldl (fun b k => dbmClosureStep k b) b i i = 0
  | [], _, h => by simpa using h
  | k :: ks, b, _ => foldl_dbmClosureStep_diag ks _ (Or.inl (dbmClosureStep_self k b))

/-- The matrix obtained by applying the pivot update at every index in increasing order. -/
private def dbmClosure {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) : Matrix (Fin n) (Fin n) (WithTop R) :=
  (List.finRange n).foldl (fun b k => dbmClosureStep k b) m

private theorem dbmClosure_diag {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) (i : Fin n) : dbmClosure m i i = 0 :=
  foldl_dbmClosureStep_diag _ m (Or.inr (List.ne_nil_of_mem (List.mem_finRange i))) i

private theorem dbmClosure_triangle {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) (i j k : Fin n) :
    dbmClosure m i j ≤ dbmClosure m i k + dbmClosure m k j :=
  foldl_dbmClosureStep_triangle k _ m hs (Or.inr (List.mem_finRange k)) i j

private theorem mem_dbmDomain_dbmClosure {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) : s ∈ dbmDomain (dbmClosure m) :=
  List.foldlRecOn (motive := fun b => s ∈ dbmDomain b) _ _ hs
    fun _ h k _ => mem_dbmDomain_dbmClosureStep h k

private theorem dbmClosure_le {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R} (hs : s ∈ dbmDomain m)
    (i j : Fin n) : dbmClosure m i j ≤ m i j := by
  refine List.foldlRecOn (motive := fun b : Matrix (Fin n) (Fin n) (WithTop R) =>
    ∀ i j, b i j ≤ m i j) _ _ (fun _ _ => le_rfl) ?_ i j
  intro b hb k _ i j
  by_cases hij : i = j
  · subst hij
    rw [dbmClosureStep_self]
    exact zero_le_of_mem_dbmDomain hs i
  · rw [dbmClosureStep_of_ne k b hij]
    exact (min_le_left _ _).trans (hb i j)

/-- Every finite entry of the closure is the weight of a finite-edge path of `m`. -/
private theorem dbmClosure_attained {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) (i j : Fin n) (h : dbmClosure m i j ≠ ⊤) :
    ∃ p : List (Fin n), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧
      chainWeight m p = dbmClosure m i j := by
  refine List.foldlRecOn (motive := fun b : Matrix (Fin n) (Fin n) (WithTop R) =>
    ∀ i j, b i j ≠ ⊤ → ∃ p : List (Fin n), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧
      chainWeight m p = b i j) _ _ ?_ ?_ i j h
  · intro i j hne
    exact ⟨[i, j], List.isChainFromTo_pair_iff.mpr ⟨hne, rfl, rfl⟩, by
      rw [chainWeight_cons_cons, chainWeight_singleton, add_zero]⟩
  · intro b hb k _ i j hne
    by_cases hij : i = j
    · subst hij
      exact ⟨[i], List.isChainFromTo_singleton, by
        rw [chainWeight_singleton, dbmClosureStep_self]⟩
    · rw [dbmClosureStep_of_ne k b hij] at hne ⊢
      rcases min_choice (b i j) (b i k + b k j) with hmin | hmin <;> rw [hmin] at hne ⊢
      · exact hb i j hne
      · obtain ⟨hik, hkj⟩ := WithTop.add_ne_top.mp hne
        obtain ⟨p, hp, hpw⟩ := hb i k hik
        obtain ⟨q, hq, hqw⟩ := hb k j hkj
        exact ⟨p ++ q.tail, hp.append_tail hq, by rw [chainWeight_append_tail hp hq, hpw, hqw]⟩

/-- The closure is below the weight of every finite-edge path of `m`. -/
private theorem dbmClosure_le_chainWeight {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) {p : List (Fin n)} {i j : Fin n}
    (hp : p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j) : dbmClosure m i j ≤ chainWeight m p := by
  induction hp using List.IsChainFromTo.head_induction_on with
  | @h_refl a => rw [dbmClosure_diag, chainWeight_singleton]
  | @h_head a b c chain _ hc ih =>
    calc dbmClosure m a c ≤ dbmClosure m a b + dbmClosure m b c := dbmClosure_triangle hs a c b
      _ ≤ m a b + chainWeight m chain := add_le_add (dbmClosure_le hs a b) ih
      _ = chainWeight m (a :: chain) := (chainWeight_cons hc a).symm

private theorem dbmClosure_eq_top_iff {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) (i j : Fin n) :
    dbmClosure m i j = ⊤ ↔ ¬∃ p : List (Fin n), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j := by
  constructor
  · rintro htop ⟨p, hp⟩
    have h := dbmClosure_le_chainWeight hs hp
    rw [htop] at h
    exact chainWeight_ne_top hp (top_unique h)
  · intro hno
    by_contra hne
    obtain ⟨p, hp, -⟩ := dbmClosure_attained m i j hne
    exact hno ⟨p, hp⟩

private theorem dbmClosure_isLeast {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ dbmDomain m) (i j : Fin n) (hne : dbmClosure m i j ≠ ⊤) :
    IsLeast {a : WithTop R | ∃ p : List (Fin n),
      p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧ chainWeight m p = a} (dbmClosure m i j) := by
  obtain ⟨p, hp, hpw⟩ := dbmClosure_attained m i j hne
  refine ⟨⟨p, hp, hpw⟩, ?_⟩
  rintro a ⟨q, hq, rfl⟩
  exact dbmClosure_le_chainWeight hs hq

/-! ### Normal form -/

/-- From a matrix `c` with zero diagonal that satisfies every triangle inequality, a source `i`, an
assignment `s ∈ D(c)` and `K ≥ 0`, the assignment `v ↦ min (c i v) ↑(s v - s i + K)` lies in
`D(c)` and vanishes at `i`. -/
private theorem exists_mem_dbmDomain_eq_min {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {c : Matrix (Fin n) (Fin n) (WithTop R)}
    (hdiag : ∀ i, c i i = 0) (htri : ∀ i j k, c i j ≤ c i k + c k j)
    {s : Fin n → R} (hs : s ∈ dbmDomain c) (i : Fin n) {K : R} (hK : 0 ≤ K) :
    ∃ t ∈ dbmDomain c, t i = 0 ∧ ∀ v, (t v : WithTop R) = min (c i v) ↑(s v - s i + K) := by
  obtain ⟨t, htv⟩ : ∃ t : Fin n → R, ∀ v, (t v : WithTop R) = min (c i v) ↑(s v - s i + K) :=
    ⟨fun v => (min (c i v) ↑(s v - s i + K)).untop
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)), fun v => WithTop.coe_untop _ _⟩
  refine ⟨t, mem_dbmDomain_iff.mpr fun u v w huv => ?_, ?_, htv⟩
  · rw [sub_le_iff_le_add', ← WithTop.coe_le_coe, WithTop.coe_add, htv, htv, ← min_add_add_right]
    refine min_le_min ((htri i v u).trans_eq (by rw [huv])) ?_
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    calc s v - s i + K = s u - s i + (s v - s u) + K := by rw [sub_add_sub_cancel']
      _ = s u - s i + K + (s v - s u) := add_right_comm _ _ _
      _ ≤ s u - s i + K + w := add_le_add le_rfl (mem_dbmDomain_iff.mp hs u v w huv)
  · rw [← WithTop.coe_inj, htv, hdiag, sub_self, zero_add, WithTop.coe_zero]
    exact min_eq_left (WithTop.coe_nonneg.mpr hK)

private theorem isDBMNormalForm_dbmClosure {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] [NoMaxOrder R]
    {m : Matrix (Fin n) (Fin n) (WithTop R)} {s : Fin n → R} (hs : s ∈ dbmDomain m) :
    IsDBMNormalForm m (dbmClosure m) := by
  have hdiag := dbmClosure_diag m
  have htri := dbmClosure_triangle hs
  have hdom : dbmDomain (dbmClosure m) = dbmDomain m :=
    (dbmDomain_mono (dbmClosure_le hs)).antisymm fun t ht => mem_dbmDomain_dbmClosure ht
  have hsc := mem_dbmDomain_dbmClosure hs
  have hsat : ∀ i j (a : R), dbmClosure m i j = ↑a → ∃ t ∈ dbmDomain m, t j - t i = a := by
    intro i j a ha
    have hle : s j - s i ≤ a := mem_dbmDomain_iff.mp hsc i j a ha
    obtain ⟨t, ht, hti, htv⟩ := exists_mem_dbmDomain_eq_min hdiag htri hsc i (sub_nonneg.mpr hle)
    have htj := htv j
    rw [ha, add_sub_cancel, min_self, WithTop.coe_inj] at htj
    exact ⟨t, hdom ▸ ht, by rw [htj, hti, sub_zero]⟩
  refine ⟨hdiag, ⟨fun h => ?_, fun h => ?_⟩, hsat, hdom, ?_⟩
  · rw [h]
    exact ⟨htri, hdiag⟩
  · obtain ⟨hmtri, hmdiag⟩ := h
    refine (List.foldl_fixed' (fun k => ?_) _).symm
    funext i j
    show dbmClosureStep k m i j = m i j
    by_cases hij : i = j
    · subst hij
      rw [dbmClosureStep_self, hmdiag]
    · rw [dbmClosureStep_of_ne k m hij, min_eq_left (hmtri i j k)]
  · intro b hb i j
    by_cases hbtop : b i j = ⊤
    · exact hbtop ▸ le_top
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hbtop
    have hbmem : ∀ t ∈ dbmDomain m, t j - t i ≤ β := fun t ht =>
      mem_dbmDomain_iff.mp (hb ▸ ht) i j β hβ.symm
    by_cases hctop : dbmClosure m i j = ⊤
    · obtain ⟨K, hK⟩ := exists_gt (max 0 (β - (s j - s i)))
      obtain ⟨t, ht, hti, htv⟩ :=
        exists_mem_dbmDomain_eq_min hdiag htri hsc i ((le_max_left _ _).trans hK.le)
      have htj := htv j
      rw [hctop, min_top_left, WithTop.coe_inj] at htj
      have h := hbmem t (hdom ▸ ht)
      rw [htj, hti, sub_zero] at h
      exact absurd h (not_le.mpr (sub_lt_iff_lt_add'.mp ((le_max_right _ _).trans_lt hK)))
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hctop
      obtain ⟨t, ht, hta⟩ := hsat i j a ha.symm
      rw [← ha, ← hβ, WithTop.coe_le_coe, ← hta]
      exact hbmem t ht

/-! ### Integer path weights -/

private theorem pathWeight_eq_chainWeight {n : ℕ} (m : Matrix (Fin n) (Fin n) (WithTop ℤ)) :
    ∀ p : List (Fin n), pathWeight m p = chainWeight m p
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    change m a b + pathWeight m (b :: rest) = m a b + chainWeight m (b :: rest)
    rw [pathWeight_eq_chainWeight m (b :: rest)]

/-- **Shortest-path closure is a normal form for difference-bound matrices.** For a finite DBM
with nonempty domain, its potential graph has no negative cycle. Its closure has zero diagonal,
least attained path weights for reachable pairs, and infinity for unreachable pairs. It equals
the original matrix exactly when the diagonal is zero and all triangle inequalities hold;
every finite closed bound is saturated by a satisfying assignment; and it is the pointwise
least matrix with the same domain. These semantic assertions hold over integers, rationals and
reals, including zero variables. The finite index type `Fin n` supplies finiteness, with no
positivity assumption on `n`. Vertex sequences below describe paths in `potentialGraph` via
its finite entries; every closed finite-edge chain has nonnegative weight.

For integer and rational bounds, applying `dbmClosureStep` at every pivot in increasing order
computes this closure (Miné's Figure 7); the real case includes the semantic claims only.

Source: Antoine Miné, *The Octagon Abstract Domain*, WCRE 2001, IEEE, pp. 310–319,
doi:10.1109/WCRE.2001.957836, Section V.B, Theorem 3 and Figure 7;
https://arxiv.org/abs/cs/0703084. -/
public theorem dbm_shortestPathClosure_normalForm (n : ℕ) :
  (∀ m : Matrix (Fin n) (Fin n) (WithTop ℤ), (dbmDomain m).Nonempty →
    NoNegativeCycle m ∧
    (∀ i (p : List (Fin n)), IsWeightedPath m i i p → 0 ≤ pathWeight m p) ∧
    ∃ c : Matrix (Fin n) (Fin n) (WithTop ℤ),
      (∀ i j, IsStageShortestPathWeight m n i j (c i j)) ∧
      (∀ i j, c i j = ⊤ ↔ ¬∃ p, IsWeightedPath m i j p) ∧
      IsDBMNormalForm m c ∧
      (List.finRange n).foldl (fun b k => dbmClosureStep k b) m = c) ∧
  (∀ m : Matrix (Fin n) (Fin n) (WithTop ℚ), (dbmDomain m).Nonempty →
    (∀ i (p : List (Fin n)), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i i →
      0 ≤ rationalDBMPathWeight m p) ∧
    ∃ c : Matrix (Fin n) (Fin n) (WithTop ℚ),
      (∀ i j, c i j ≠ ⊤ →
        IsLeast {a : WithTop ℚ | ∃ p : List (Fin n),
          p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧
          rationalDBMPathWeight m p = a} (c i j)) ∧
      (∀ i j, c i j = ⊤ ↔ ¬∃ p : List (Fin n),
        p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j) ∧
      IsDBMNormalForm m c ∧
      (List.finRange n).foldl (fun b k => dbmClosureStep k b) m = c) ∧
  (∀ m : Matrix (Fin n) (Fin n) (WithTop ℝ), (dbmDomain m).Nonempty →
    (∀ i (p : List (Fin n)), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i i →
      0 ≤ realDBMPathWeight m p) ∧
    ∃ c : Matrix (Fin n) (Fin n) (WithTop ℝ),
      (∀ i j, c i j ≠ ⊤ →
        IsLeast {a : WithTop ℝ | ∃ p : List (Fin n),
          p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧
          realDBMPathWeight m p = a} (c i j)) ∧
      (∀ i j, c i j = ⊤ ↔ ¬∃ p : List (Fin n),
        p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j) ∧
      IsDBMNormalForm m c) := by
  refine ⟨fun m ⟨s, hs⟩ => ?_, fun m ⟨s, hs⟩ => ?_, fun m ⟨s, hs⟩ => ?_⟩
  · have hnonneg : ∀ i (p : List (Fin n)), IsWeightedPath m i i p → 0 ≤ pathWeight m p := by
      intro i p hp
      rw [pathWeight_eq_chainWeight]
      exact chainWeight_nonneg hs (isWeightedPath_iff.mp hp)
    refine ⟨?_, hnonneg, dbmClosure m, fun i j => ?_, dbmClosure_eq_top_iff hs,
      isDBMNormalForm_dbmClosure hs, rfl⟩
    · rintro ⟨p, i, hp, -, -, hneg⟩
      exact (hnonneg i p hp).not_gt hneg
    · refine isStageShortestPathWeight_full_iff.mpr ⟨fun p hp => ?_, ?_⟩
      · rw [pathWeight_eq_chainWeight]
        exact dbmClosure_le_chainWeight hs (isWeightedPath_iff.mp hp)
      · by_cases htop : dbmClosure m i j = ⊤
        · exact Or.inl htop
        · obtain ⟨p, hp, hpw⟩ := dbmClosure_attained m i j htop
          exact Or.inr ⟨p, isWeightedPath_iff.mpr hp, by rw [pathWeight_eq_chainWeight, hpw]⟩
  · exact ⟨fun i p hp => chainWeight_nonneg hs hp, dbmClosure m, dbmClosure_isLeast hs,
      dbmClosure_eq_top_iff hs, isDBMNormalForm_dbmClosure hs, rfl⟩
  · exact ⟨fun i p hp => chainWeight_nonneg hs hp, dbmClosure m, dbmClosure_isLeast hs,
      dbmClosure_eq_top_iff hs, isDBMNormalForm_dbmClosure hs⟩

end Cslib.StaticAnalysis
