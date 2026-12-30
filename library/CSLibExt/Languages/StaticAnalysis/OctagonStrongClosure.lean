/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.OctagonDomain
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong closure of octagonal difference-bound matrices

Miné's strong closure acts on a matrix of bounds indexed by the $2n$ signed forms of $n$
variables, the matrices whose signed concretizations (`octagonDomain`) are the octagons. It runs
$n$ rounds: round $k$ first closes the matrix through both forms of the variable $v_k$, then
tightens every entry by half the sum of two unary bounds. This file defines strongly closed
matrices, the two steps and the strong closure. It proves that both steps keep coherence, that
over an ordered field the strong closure keeps a nonempty octagon, and that an entry-by-entry
computation of the strong closure computes $8n^3$ entries. It also gives three examples:

* without its diagonal clause the closure step would leave the matrix with every entry
  $+\infty$ unchanged, although a smaller matrix has the same octagon;
* a matrix that is closed for shortest paths, so that its shortest-path closure is itself
  (`dbm_shortestPathClosure_normalForm`), can still lack a bound that the tightening step
  derives from two unary bounds;
* over the integers a strongly closed matrix need not be the least one with its octagon.

That the strong closure is a normal form for nonempty octagons over $\mathbb{Q}$ and $\mathbb{R}$
is proved as `octagon_strongClosure_normalForm` in
`CSLibExt.Languages.StaticAnalysis.OctagonNormalForm`.

## Main definitions

* `IsStronglyClosed`: coherent, closed, and tight for pairs of unary bounds.
* `octagonClosureStep`: the closure step through both forms of one variable.
* `octagonTighten`: the tightening step.
* `strongClosure`: $n$ rounds of the closure step followed by the tightening step.
* `strongClosureTimed`: the strong closure computed entry by entry, with its count of entries.

## References

* [A. Miné, *The Octagon Abstract Domain* (§V.C, Definition 1 and Figures 8 and 9, and
  §V.D)][mine2001octagon]
-/

@[expose] public section

namespace Cslib.StaticAnalysis

variable {n : ℕ}

/-- **Strongly closed octagonal difference-bound matrices.** Let $R$ have an addition with a zero
and a linear order, and let $m$ be a matrix with entries in $R \cup \{+\infty\}$ whose rows and
columns are indexed by the $2n$ signed forms of $n$ variables; for an index $i$, let $\bar\imath$
be the opposite form of the same variable. The matrix $m$ is strongly closed when
* it is coherent: $m_{ij} = m_{\bar\jmath \bar\imath}$ for all $i, j$;
* it is closed: $m_{ii} = 0$ for all $i$, and $m_{ij} \le m_{ik} + m_{kj}$ for all $i, j, k$;
* $m_{ij} + m_{ij} \le m_{i \bar\imath} + m_{\bar\jmath j}$ for all $i, j$, that is, over an
  ordered field such as $\mathbb{Q}$ or $\mathbb{R}$,
  $m_{ij} \le (m_{i \bar\imath} + m_{\bar\jmath j}) / 2$ (`isStronglyClosed_iff_le_half`).

A summand $+\infty$ makes a sum $+\infty$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Definition 1)][mine2001octagon], for
bounds in $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{R}$, with the last condition written with the
half. -/
public def IsStronglyClosed {R : Type*} [AddZeroClass R] [LinearOrder R]
    (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) : Prop :=
  IsCoherent m ∧ (∀ i, m i i = 0) ∧ (∀ i j k, m i j ≤ m i k + m k j) ∧
    ∀ i j, m i j + m i j ≤ m i (i.1, !i.2) + m (j.1, !j.2) j

/-- **Strong closedness with halves.** Let $R$ be a field with a compatible linear order, such
as $\mathbb{Q}$ or $\mathbb{R}$. A matrix is strongly closed exactly when it is coherent, closed,
and $m_{ij} \le (m_{i \bar\imath} + m_{\bar\jmath j}) / 2$ for all $i, j$, where half of
$+\infty$ is $+\infty$.

Source: derived here. -/
public theorem isStronglyClosed_iff_le_half {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    IsStronglyClosed m ↔ IsCoherent m ∧ (∀ i, m i i = 0) ∧ (∀ i j k, m i j ≤ m i k + m k j) ∧
      ∀ i j, m i j ≤ (m i (i.1, !i.2) + m (j.1, !j.2) j).map (· / 2) := by
  have key : ∀ x y : WithTop R, x + x ≤ y ↔ x ≤ y.map (· / 2) := by
    intro x y
    cases x with
    | top => cases y <;> simp
    | coe a =>
      cases y with
      | top => simp
      | coe b =>
        rw [← WithTop.coe_add, WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
        constructor <;> intro h <;> linarith
  simp only [IsStronglyClosed, key]

/-- **Closure step through both forms of a variable.** Let $R$ have an addition with a zero and a
linear order, and let $m$ be a matrix with entries in $R \cup \{+\infty\}$ indexed by the $2n$
signed forms of $n$ variables. For a variable $v_k$, write $p$ and $q$ for the indices of its
positive and negative forms. The closure step $C^+_{2k}$ through $v_k$ gives the matrix with
entry $0$ at $(i, i)$ and, for $i \ne j$,

$$\min\bigl(m_{ij},\ m_{ip} + m_{pj},\ m_{iq} + m_{qj},\ m_{ip} + m_{pq} + m_{qj},\
  m_{iq} + m_{qp} + m_{pj}\bigr),$$

where a summand $+\infty$ makes a sum $+\infty$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Figure 8)][mine2001octagon], for bounds
in $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{R}$. -/
public def octagonClosureStep {R : Type*} [AddZeroClass R] [LinearOrder R] (k : Fin n)
    (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R) :=
  fun i j => if i = j then 0 else
    min (m i j) (min (m i (k, false) + m (k, false) j) (min (m i (k, true) + m (k, true) j)
      (min (m i (k, false) + m (k, false) (k, true) + m (k, true) j)
        (m i (k, true) + m (k, true) (k, false) + m (k, false) j))))

/-- **Tightening step for octagonal difference-bound matrices.** Let $R$ be a division ring with
a linear order, and let $m$ be a matrix with entries in $R \cup \{+\infty\}$ indexed by the $2n$
signed forms of $n$ variables, where $\bar\imath$ is the opposite form of an index $i$. The
tightening step $S^+$ gives the matrix with entry
$\min\bigl(m_{ij}, (m_{i \bar\imath} + m_{\bar\jmath j}) / 2\bigr)$ at $(i, j)$, where a summand
$+\infty$ makes a sum $+\infty$ and half of $+\infty$ is $+\infty$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Figure 8)][mine2001octagon], for bounds
in $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{R}$; the halving here needs a division ring, such as
$\mathbb{Q}$ or $\mathbb{R}$. -/
public def octagonTighten {R : Type*} [DivisionRing R] [LinearOrder R]
    (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R) :=
  fun i j => min (m i j) ((m i (i.1, !i.2) + m (j.1, !j.2) j).map (· / 2))

/-- **Strong closure of an octagonal difference-bound matrix.** Let $R$ be a division ring with a
linear order, and let $m$ be a matrix with entries in $R \cup \{+\infty\}$ indexed by the $2n$
signed forms of $n$ variables. Its strong closure $m^\bullet = m_n$ is computed in $n$ rounds,
$m_0 = m$ and $m_{k+1} = S^+(C^+_{2k}(m_k))$ for $0 \le k < n$, where $C^+_{2k}$ is the closure
step through the variable $v_k$ (`octagonClosureStep`) and $S^+$ is the tightening step
(`octagonTighten`).

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Figure 8)][mine2001octagon], for bounds
in $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{R}$; the halving here needs a division ring, such as
$\mathbb{Q}$ or $\mathbb{R}$. -/
public def strongClosure {R : Type*} [DivisionRing R] [LinearOrder R]
    (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R) :=
  (List.finRange n).foldl (fun b k => octagonTighten (octagonClosureStep k b)) m

/-! ### Cost of the strong closure -/

open Cslib.Algorithms.Lean (TimeM)

/-- The index pairs of a matrix on the `2n` signed forms of `n` variables. Mathlib's
`FinEnum.toList` would list them, but Mathlib has no `FinEnum Bool` instance. -/
private def signedPairs (n : ℕ) : List ((Fin n × Bool) × (Fin n × Bool)) :=
  (List.finRange n ×ˢ [false, true]) ×ˢ (List.finRange n ×ˢ [false, true])

-- `FinEnum.mem_toList` would give this, but it needs a `FinEnum Bool` instance.
private theorem mem_signedPairs (p : (Fin n × Bool) × (Fin n × Bool)) : p ∈ signedPairs n := by
  rcases p with ⟨⟨i, a⟩, ⟨j, b⟩⟩
  cases a <;> cases b <;> simp [signedPairs]

-- Without a `FinEnum Bool` instance, `FinEnum.toList` and its length do not apply here.
private theorem length_signedPairs : (signedPairs n).length = (2 * n) ^ 2 := by
  simp only [signedPairs, List.length_product, List.length_finRange, List.length_cons,
    List.length_nil]
  ring

/-- Overwrites the entries of `acc` at the listed index pairs by those of `f`, one unit of time
per entry. -/
private def fillEntries {ι α : Type*} [DecidableEq ι] (f acc : Matrix ι ι α) :
    List (ι × ι) → TimeM ℕ (Matrix ι ι α)
  | [] => pure acc
  | p :: rest => do
    let b ← fillEntries f acc rest
    TimeM.tick 1
    pure (Matrix.of fun i j => if (i, j) = p then f i j else b i j)

private theorem fillEntries_time {ι α : Type*} [DecidableEq ι] (f acc : Matrix ι ι α)
    (l : List (ι × ι)) : (fillEntries f acc l).time = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [fillEntries, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    ring

private theorem fillEntries_ret {ι α : Type*} [DecidableEq ι] (f acc : Matrix ι ι α)
    (l : List (ι × ι)) (i j : ι) :
    (fillEntries f acc l).ret i j = if (i, j) ∈ l then f i j else acc i j := by
  induction l with
  | nil => simp [fillEntries]
  | cons p rest ih =>
    simp only [fillEntries, TimeM.ret_bind, TimeM.ret_pure, Matrix.of_apply, List.mem_cons, ih]
    by_cases h : (i, j) = p <;> simp [h]

private theorem fillEntries_signedPairs {α : Type*}
    (f acc : Matrix (Fin n × Bool) (Fin n × Bool) α) :
    (fillEntries f acc (signedPairs n)).ret = f := by
  funext i j
  rw [fillEntries_ret, ite_eq_left (mem_signedPairs (i, j))]

/-- The rounds of the strong closure for the listed variables, entry by entry, one unit of time
per entry. -/
private def roundsTimed {R : Type*} [DivisionRing R] [LinearOrder R] :
    List (Fin n) → Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R) →
      TimeM ℕ (Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R))
  | [], m => pure m
  | k :: l, m => do
    let c ← fillEntries (octagonClosureStep k m) m (signedPairs n)
    let t ← fillEntries (octagonTighten c) c (signedPairs n)
    roundsTimed l t

private theorem roundsTimed_ret_time {R : Type*} [DivisionRing R] [LinearOrder R]
    (l : List (Fin n)) (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    (roundsTimed l m).ret = l.foldl (fun b k => octagonTighten (octagonClosureStep k b)) m ∧
      (roundsTimed l m).time = l.length * (2 * (2 * n) ^ 2) := by
  induction l generalizing m with
  | nil => exact ⟨rfl, by simp [roundsTimed]⟩
  | cons k l ih =>
    simp only [roundsTimed, TimeM.ret_bind, TimeM.time_bind, fillEntries_signedPairs,
      fillEntries_time, length_signedPairs, List.foldl_cons, List.length_cons]
    refine ⟨(ih _).1, ?_⟩
    rw [(ih _).2]
    ring

/-- **Strong closure with its cost.** Let $R$ be a division ring with a linear order, and let $m$
be a matrix with entries in $R \cup \{+\infty\}$ indexed by the $2n$ signed forms of $n$
variables. This computes the strong closure of $m$ (`strongClosure`) entry by entry: in each of
its $n$ rounds it computes the $(2n)^2$ entries of the closure step and then the $(2n)^2$ entries
of the tightening step, each from at most seven entries of the matrix before that step by sums,
minima and, in the tightening step, one halving, and it counts one unit of time for each entry
computed. -/
@[no_expose]
public def strongClosureTimed {R : Type*} [DivisionRing R] [LinearOrder R]
    (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    TimeM ℕ (Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :=
  roundsTimed (List.finRange n) m

/-- **The strong closure takes cubic time.** For a division ring $R$ with a linear order and a
matrix $m$ with entries in $R \cup \{+\infty\}$ indexed by the $2n$ signed forms of $n$
variables, the entry-by-entry computation `strongClosureTimed` returns the strong closure of $m$
and computes exactly $8 n^3$ entries, so that, counting one unit of time per entry, the strong
closure takes time $O(n^3)$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C)][mine2001octagon], which states the
$O(N^3)$ time for bounds in $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{R}$; the exact count $8n^3$ is
derived here. -/
public theorem strongClosureTimed_ret_time {R : Type*} [DivisionRing R] [LinearOrder R]
    (m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)) :
    (strongClosureTimed m).ret = strongClosure m ∧ (strongClosureTimed m).time = 8 * n ^ 3 := by
  obtain ⟨hret, htime⟩ := roundsTimed_ret_time (List.finRange n) m
  refine ⟨hret, ?_⟩
  rw [strongClosureTimed, htime, List.length_finRange]
  ring

/-! ### Coherence and the octagon are preserved -/

/-- The value of the signed extension of `s` at the index `i`. -/
private def signedValue {R : Type*} [Neg R] (s : Fin n → R) (i : Fin n × Bool) : R :=
  if i.2 then -s i.1 else s i.1

private theorem signedValue_opp {R : Type*} [AddGroup R] (s : Fin n → R) (i : Fin n × Bool) :
    signedValue s (i.1, !i.2) = -signedValue s i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [signedValue]

/-- **The closure step keeps coherence.** If a matrix on the $2n$ signed forms of $n$ variables
is coherent, so is its closure step through any variable. -/
public theorem IsCoherent.octagonClosureStep {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} (hm : IsCoherent m) (k : Fin n) :
    IsCoherent (octagonClosureStep k m) := by
  rw [isCoherent_def] at hm ⊢
  intro i j
  simp only [Cslib.StaticAnalysis.octagonClosureStep]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : ((j.1, !j.2) : Fin n × Bool) ≠ (i.1, !i.2) := fun h =>
      hij ((show Function.Involutive (fun x : Fin n × Bool => (x.1, !x.2)) from
        fun x => by simp).injective h).symm
    simp only [hij, hji, ↓reduceIte]
    have h1 : m (j.1, !j.2) (i.1, !i.2) = m i j := (hm i j).symm
    have h2 : m (j.1, !j.2) (k, false) = m (k, true) j := by simpa using hm (j.1, !j.2) (k, false)
    have h3 : m (j.1, !j.2) (k, true) = m (k, false) j := by simpa using hm (j.1, !j.2) (k, true)
    have h4 : m (k, false) (i.1, !i.2) = m i (k, true) := by simpa using hm (k, false) (i.1, !i.2)
    have h5 : m (k, true) (i.1, !i.2) = m i (k, false) := by simpa using hm (k, true) (i.1, !i.2)
    rw [h1, h2, h3, h4, h5]
    rw [add_comm (m (k, true) j) (m i (k, true)), add_comm (m (k, false) j) (m i (k, false)),
      add_comm (m (k, true) j + _) (m i (k, false)), add_comm (m (k, false) j + _) (m i (k, true)),
      add_comm (m (k, true) j) (m (k, false) (k, true)),
      add_comm (m (k, false) j) (m (k, true) (k, false)), ← add_assoc, ← add_assoc,
      min_left_comm (m i (k, false) + m (k, false) j)]

/-- **The tightening step keeps coherence.** If a matrix on the $2n$ signed forms of $n$ variables
is coherent, so is its tightening step. -/
public theorem IsCoherent.octagonTighten {R : Type*} [DivisionRing R] [LinearOrder R]
    {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} (hm : IsCoherent m) :
    IsCoherent (octagonTighten m) := by
  rw [isCoherent_def] at hm ⊢
  intro i j
  simp only [Cslib.StaticAnalysis.octagonTighten, Bool.not_not]
  rw [← hm i j, add_comm]

/-- **The strong closure keeps coherence.** If a matrix on the $2n$ signed forms of $n$ variables
is coherent, so is its strong closure. -/
public theorem IsCoherent.strongClosure {R : Type*} [DivisionRing R] [LinearOrder R]
    {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} (hm : IsCoherent m) :
    IsCoherent (strongClosure m) := by
  unfold Cslib.StaticAnalysis.strongClosure
  generalize List.finRange n = l
  induction l generalizing m with
  | nil => exact hm
  | cons k l ih => exact ih ((hm.octagonClosureStep k).octagonTighten)

private theorem coe_sub_le_two {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} {v : Fin n × Bool → R}
    (hv : ∀ i j, (↑(v j - v i) : WithTop R) ≤ m i j) (i a j : Fin n × Bool) :
    (↑(v j - v i) : WithTop R) ≤ m i a + m a j := by
  calc (↑(v j - v i) : WithTop R) = ↑(v a - v i) + ↑(v j - v a) := by
        rw [← WithTop.coe_add, sub_add_sub_cancel']
    _ ≤ m i a + m a j := add_le_add (hv i a) (hv a j)

private theorem coe_sub_le_three {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}
    {v : Fin n × Bool → R} (hv : ∀ i j, (↑(v j - v i) : WithTop R) ≤ m i j)
    (i a b j : Fin n × Bool) :
    (↑(v j - v i) : WithTop R) ≤ m i a + m a b + m b j := by
  calc (↑(v j - v i) : WithTop R) = ↑(v b - v i) + ↑(v j - v b) := by
        rw [← WithTop.coe_add, sub_add_sub_cancel']
    _ ≤ m i a + m a b + m b j := add_le_add (coe_sub_le_two hv i a b) (hv b j)

private theorem diag_nonneg_of_mem {R : Type*} [AddCommGroup R] [LinearOrder R]
    {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} {s : Fin n → R}
    (hs : s ∈ octagonDomain m) (i : Fin n × Bool) : 0 ≤ m i i := by
  have h := mem_dbmDomain.mp (mem_octagonDomain.mp hs) i i
  rwa [sub_self, WithTop.coe_zero] at h

private theorem mem_octagonDomain_octagonClosureStep {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}
    {s : Fin n → R} (hs : s ∈ octagonDomain m) (k : Fin n) :
    s ∈ octagonDomain (octagonClosureStep k m) := by
  rw [mem_octagonDomain, mem_dbmDomain] at hs ⊢
  change ∀ i j, (↑(signedValue s j - signedValue s i) : WithTop R) ≤ m i j at hs
  change ∀ i j, (↑(signedValue s j - signedValue s i) : WithTop R) ≤ octagonClosureStep k m i j
  intro i j
  simp only [Cslib.StaticAnalysis.octagonClosureStep]
  split_ifs with hij
  · subst hij
    simp
  · exact le_min (hs i j) (le_min (coe_sub_le_two hs _ _ _) (le_min (coe_sub_le_two hs _ _ _)
      (le_min (coe_sub_le_three hs _ _ _ _) (coe_sub_le_three hs _ _ _ _))))

private theorem octagonClosureStep_le {R : Type*} [AddZeroClass R] [LinearOrder R]
    {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} (hm : ∀ i, 0 ≤ m i i) (k : Fin n)
    (i j : Fin n × Bool) : octagonClosureStep k m i j ≤ m i j := by
  simp only [Cslib.StaticAnalysis.octagonClosureStep]
  split_ifs with hij
  · subst hij
    exact hm i
  · exact min_le_left _ _

private theorem mem_octagonDomain_octagonTighten {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}
    {s : Fin n → R} (hs : s ∈ octagonDomain m) : s ∈ octagonDomain (octagonTighten m) := by
  rw [mem_octagonDomain, mem_dbmDomain] at hs ⊢
  change ∀ i j, (↑(signedValue s j - signedValue s i) : WithTop R) ≤ m i j at hs
  change ∀ i j, (↑(signedValue s j - signedValue s i) : WithTop R) ≤ octagonTighten m i j
  intro i j
  refine le_min (hs i j) ?_
  have hsum : (↑((signedValue s j - signedValue s i) + (signedValue s j - signedValue s i)) :
      WithTop R) ≤ m i (i.1, !i.2) + m (j.1, !j.2) j := by
    have h := add_le_add (hs i (i.1, !i.2)) (hs (j.1, !j.2) j)
    rw [← WithTop.coe_add, signedValue_opp, signedValue_opp] at h
    convert h using 2
    abel
  generalize m i (i.1, !i.2) + m (j.1, !j.2) j = x at hsum ⊢
  cases x with
  | top => exact le_top
  | coe x =>
    rw [WithTop.map_coe, WithTop.coe_le_coe]
    rw [WithTop.coe_le_coe] at hsum
    linarith

/-- **The strong closure keeps a nonempty octagon.** Let $R$ be a field with a linear order
compatible with its operations, such as $\mathbb{Q}$ or $\mathbb{R}$. If a matrix on the $2n$
signed forms of $n$ variables has a nonempty octagon, its strong closure has the same octagon. -/
public theorem octagonDomain_strongClosure {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}
    (hm : (octagonDomain m).Nonempty) : octagonDomain (strongClosure m) = octagonDomain m := by
  unfold Cslib.StaticAnalysis.strongClosure
  generalize List.finRange n = l
  induction l generalizing m with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨s, hs⟩ := hm
    have hround : octagonDomain (octagonTighten (octagonClosureStep k m)) = octagonDomain m := by
      refine Set.Subset.antisymm (fun t ht =>
          mem_octagonDomain.mpr (dbmDomain_mono (fun i j => ?_) (mem_octagonDomain.mp ht)))
        fun t ht => mem_octagonDomain_octagonTighten (mem_octagonDomain_octagonClosureStep ht k)
      exact (min_le_left _ _).trans (octagonClosureStep_le (diag_nonneg_of_mem hs) k i j)
    rw [List.foldl_cons, ih (hround ▸ ⟨s, hs⟩), hround]

/-! ### Examples -/

/-- **The diagonal clause of the closure step is needed.** Let $R$ be a division ring with a
linear order, and consider one variable. Let $\top$ be the matrix with every entry $+\infty$, and
let $z$ be the matrix with zero diagonal and $+\infty$ elsewhere. The five-term minimum of the
closure step, taken without its diagonal clause, and the tightening step both leave $\top$
unchanged, whereas $z$ is coherent, lies strictly below $\top$ for the pointwise order and has the
same octagon. With the diagonal clause, the strong closure of $\top$ is $z$.

Source: derived here. -/
public theorem octagonClosureStep_diagonal_needed {R : Type*} [DivisionRing R] [LinearOrder R] :
    let top : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop R) := fun _ _ => ⊤
    let z : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop R) := fun i j => if i = j then 0 else ⊤
    (∀ k i j, min (top i j) (min (top i (k, false) + top (k, false) j)
      (min (top i (k, true) + top (k, true) j)
        (min (top i (k, false) + top (k, false) (k, true) + top (k, true) j)
          (top i (k, true) + top (k, true) (k, false) + top (k, false) j)))) = top i j) ∧
    octagonTighten top = top ∧ IsCoherent z ∧ (∀ i j, z i j ≤ top i j) ∧ z ≠ top ∧
      octagonDomain z = octagonDomain top ∧ strongClosure top = z := by
  intro top z
  refine ⟨fun k i j => by simp [top], ?_, ?_, fun i j => le_top, ?_, ?_, ?_⟩
  · funext i j
    simp [top, Cslib.StaticAnalysis.octagonTighten]
  · rw [isCoherent_def]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z]
  · intro h
    have := congrFun (congrFun h (0, false)) (0, false)
    simp [z, top] at this
  · ext s
    simp only [mem_octagonDomain, mem_dbmDomain]
    constructor <;> intro _ i j
    · exact le_top
    · by_cases hij : i = j
      · subst hij
        simp [z]
      · simp [z, hij]
  · have h : strongClosure top = octagonTighten (octagonClosureStep 0 top) := rfl
    rw [h]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, top, Cslib.StaticAnalysis.octagonTighten, Cslib.StaticAnalysis.octagonClosureStep]

/-- **Shortest-path closure misses bounds that the tightening step derives.** Let $R$ be a field
with a compatible linear order, and consider two variables $x = v_0$ and $y = v_1$. Let $m$ be the
matrix with zero diagonal, bound $2$ for $v_0^+ - v_0^-$ (that is, $x \le 1$), bound $4$ for
$v_1^+ - v_1^-$ (that is, $y \le 2$), and $+\infty$ elsewhere. Then $m$ is coherent and closed
(zero diagonal and every triangle inequality), and its bound for $v_0^+ - v_1^-$ is $+\infty$.
The strong closure of $m$ has bound $3$ there, that is, $x + y \le 3$, and the same octagon as
$m$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Figure 9)][mine2001octagon], for bounds in
$\mathbb{Q}$ or $\mathbb{R}$. -/
public theorem strongClosure_derives_sum_bound {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let m : Matrix (Fin 2 × Bool) (Fin 2 × Bool) (WithTop R) := fun i j =>
      if i = j then 0 else if i = (0, true) ∧ j = (0, false) then 2
      else if i = (1, true) ∧ j = (1, false) then 4 else ⊤
    IsCoherent m ∧ (∀ i, m i i = 0) ∧ (∀ i j k, m i j ≤ m i k + m k j) ∧
      m (1, true) (0, false) = ⊤ ∧ strongClosure m (1, true) (0, false) = 3 ∧
      octagonDomain (strongClosure m) = octagonDomain m := by
  intro m
  have hnonneg : ∀ i j, 0 ≤ m i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m]
  refine ⟨?_, fun i => by simp [m], ?_, by simp [m], ?_, octagonDomain_strongClosure ⟨0, ?_⟩⟩
  · rw [isCoherent_def]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [m]
  · have h : strongClosure m =
        octagonTighten (octagonClosureStep 1 (octagonTighten (octagonClosureStep 0 m))) := rfl
    rw [h]
    simp [m, Cslib.StaticAnalysis.octagonTighten, Cslib.StaticAnalysis.octagonClosureStep]
    norm_num
  · rw [mem_octagonDomain, mem_dbmDomain]
    intro i j
    simpa using hnonneg i j

/-- **Over the integers a strongly closed matrix need not be the least one.** Consider one integer
variable $x = v_0$ and an integer $c$. Let $m$ be the matrix with entries in
$\mathbb{Z} \cup \{+\infty\}$ with zero diagonal, bound $2c + 1$ for $v_0^+ - v_0^-$ (that is,
$2x \le 2c + 1$) and $+\infty$ elsewhere, and let $m'$ be the same matrix with bound $2c$ (that
is, $2x \le 2c$). Then $m$ is strongly closed, and the strong closure of $m$, computed in
$\mathbb{Q} \cup \{+\infty\}$, is $m$ itself, so it does not derive $2x \le 2c$. Yet $m'$ is
coherent, lies strictly below $m$ for the pointwise order, and has the same integer octagon as
$m$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.D)][mine2001octagon]. -/
public theorem strongClosure_int_not_least (c : ℤ) :
    let m : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℤ) := fun i j =>
      if i = j then 0 else if i = (0, true) ∧ j = (0, false) then ↑(2 * c + 1) else ⊤
    let m' : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℤ) := fun i j =>
      if i = j then 0 else if i = (0, true) ∧ j = (0, false) then ↑(2 * c) else ⊤
    IsStronglyClosed m ∧
      strongClosure (fun i j => (m i j).map (Int.cast : ℤ → ℚ)) =
        (fun i j => (m i j).map (Int.cast : ℤ → ℚ)) ∧
      IsCoherent m' ∧ (∀ i j, m' i j ≤ m i j) ∧ m' ≠ m ∧ octagonDomain m' = octagonDomain m := by
  intro m m'
  refine ⟨⟨?_, fun i => by simp [m], ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCoherent_def]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [m]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [m]
  · have h : strongClosure (fun i j => (m i j).map (Int.cast : ℤ → ℚ)) =
        octagonTighten (octagonClosureStep 0 (fun i j => (m i j).map (Int.cast : ℤ → ℚ))) := rfl
    have hhalf : ∀ x : WithTop ℚ, x ≤ WithTop.map (fun y => y / 2) (x + x) := by
      intro x
      cases x with
      | top => exact le_top
      | coe q =>
        rw [← WithTop.coe_add, WithTop.map_coe, WithTop.coe_le_coe]
        linarith
    rw [h]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [m, Cslib.StaticAnalysis.octagonTighten, Cslib.StaticAnalysis.octagonClosureStep, hhalf]
  · rw [isCoherent_def]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m']
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [m, m']
    norm_cast
    omega
  · intro h
    have := congrFun (congrFun h (0, true)) (0, false)
    simp only [m, m'] at this
    norm_num at this
    rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_inj] at this
    omega
  · have key : ∀ (b : ℤ) (s : Fin 1 → ℤ), (∀ i j, (↑(signedValue s j - signedValue s i) :
        WithTop ℤ) ≤ (if i = j then 0 else if i = (0, true) ∧ j = (0, false) then ↑b else ⊤)) ↔
        s 0 + s 0 ≤ b := by
      intro b s
      constructor
      · intro hs
        have := hs (0, true) (0, false)
        simp only [signedValue, ite_true, Bool.false_eq_true, ite_false, sub_neg_eq_add] at this
        norm_num at this
        exact_mod_cast this
      · intro h i j
        have h' : (s 0 : WithTop ℤ) + s 0 ≤ b := by exact_mod_cast h
        fin_cases i <;> fin_cases j <;> simp [signedValue, h']
    ext s
    rw [mem_octagonDomain, mem_octagonDomain, mem_dbmDomain, mem_dbmDomain]
    change (∀ i j, (↑(signedValue s j - signedValue s i) : WithTop ℤ) ≤ m' i j) ↔
      ∀ i j, (↑(signedValue s j - signedValue s i) : WithTop ℤ) ≤ m i j
    simp only [m, m']
    rw [key, key]
    omega

end Cslib.StaticAnalysis
