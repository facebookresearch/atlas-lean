/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Heights and marked humps of Motzkin paths

## References

* Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*,
  Journal of Integer Sequences 28 (2025), Article 25.8.1, pp. 1–11,
  Section 1 (step and prefix definitions) and Theorem 1 (height distribution).
-/

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

/-- **Height change of a Motzkin step.** The three Motzkin steps are encoded as $0 = D$ (down),
$1 = F$ (flat) and $2 = U$ (up). The height change of the step encoded by $s \in \{0, 1, 2\}$
is the integer $s - 1$; thus $D$ changes the height by $-1$, $F$ by $0$ and $U$ by $+1$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public def motzkinStep (s : Fin 3) : ℤ := (s.val : ℤ) - 1

/-- **Displacement from the step code.** Subtracting one from the integer value of a step code
recovers its vertical displacement. -/
public theorem motzkinStep_eq_sub_one (s : Fin 3) : motzkinStep s = (s.val : ℤ) - 1 := rfl

/-- **Motzkin prefix.** Let $p = p_0 p_1 \cdots p_{n-1}$ be a word of length $n$ in the steps $D$,
$F$, $U$ (encoded as $0$, $1$, $2$), whose vertical displacements are $-1$, $0$ and $+1$, and let
$h \in \mathbb{Z}$. The word $p$ is a Motzkin prefix ending at height $h$ when, for every natural
number $m \le n$, the sum of the displacements of $p_0, \dots, p_{m-1}$ is nonnegative, and the
sum of the displacements of all $n$ steps is $h$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public def IsMotzkinPrefix (n : ℕ) (h : ℤ) (p : Fin n → Fin 3) : Prop :=
  (∀ m : ℕ, m ≤ n → 0 ≤ ∑ i : Fin n, if i.val < m then motzkinStep (p i) else 0) ∧
  ∑ i : Fin n, motzkinStep (p i) = h

/-- **Motzkin hump.** Let $p = p_0 p_1 \cdots p_{n-1}$ be a word of length $n$ in the steps $D$,
$F$, $U$ (encoded as $0$, $1$, $2$), whose vertical displacements are $-1$, $0$ and $+1$. For
$k \in \mathbb{N}$ and positions $i, j \in \{0, \dots, n-1\}$, the pair $(i, j)$ is a hump of
height $k$ in $p$ when $i < j$, $p_i = U$, $p_j = D$, every $p_r$ with $i < r < j$ is $F$, and the
height after step $i$, that is, the sum of the displacements of $p_0, \dots, p_i$, equals $k$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public def IsMotzkinHump (n k : ℕ) (p : Fin n → Fin 3) (i j : Fin n) : Prop :=
  i.val < j.val ∧ motzkinStep (p i) = 1 ∧ motzkinStep (p j) = -1 ∧
  (∀ r : Fin n, i.val < r.val → r.val < j.val → motzkinStep (p r) = 0) ∧
  (∑ r : Fin n, if r.val ≤ i.val then motzkinStep (p r) else 0) = (k : ℤ)

/-- **Unfolding the Motzkin prefix condition.** Let $p = p_0 p_1 \cdots p_{n-1}$ be a word of
length $n$ in the steps $D$, $F$, $U$, whose vertical displacements are $-1$, $0$ and $+1$, and let
$h \in \mathbb{Z}$. Then $p$ is a Motzkin prefix ending at height $h$ if and only if, for every
natural number $m \le n$, the sum of the displacements of $p_0, \dots, p_{m-1}$ is nonnegative,
and the sum of the displacements of all $n$ steps is $h$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public theorem isMotzkinPrefix_iff (n : ℕ) (h : ℤ) (p : Fin n → Fin 3) :
    IsMotzkinPrefix n h p ↔
      (∀ m : ℕ, m ≤ n →
        0 ≤ ∑ i : Fin n, if i.val < m then motzkinStep (p i) else 0) ∧
      ∑ i : Fin n, motzkinStep (p i) = h := by
  rfl

/-- **Bounded Motzkin prefix condition.** Let $p = p_0 p_1 \cdots p_{n-1}$ be a word of length $n$
in the steps $D$, $F$, $U$ (encoded as $0$, $1$, $2$), whose vertical displacements are $-1$, $0$
and $+1$, and let $h \in \mathbb{Z}$. The word $p$ satisfies the bounded Motzkin prefix condition
for $h$ when, for every $m \in \{0, 1, \dots, n\}$, the sum of the displacements of
$p_0, \dots, p_{m-1}$ is nonnegative, and the sum of the displacements of all $n$ steps is $h$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public def IsMotzkinPrefixFinite (n : ℕ) (h : ℤ) (p : Fin n → Fin 3) : Prop :=
  (∀ m : Fin (n + 1),
    0 ≤ ∑ i : Fin n, if i.val < m.val then motzkinStep (p i) else 0) ∧
  ∑ i : Fin n, motzkinStep (p i) = h

/-- **Bounded form of the Motzkin prefix condition.** Let $p$ be a word of length $n$ in the steps
$D$, $F$, $U$ and let $h \in \mathbb{Z}$. Then $p$ satisfies the bounded Motzkin prefix condition
for $h$, in which the prefix length $m$ ranges over $\{0, 1, \dots, n\}$, if and only if $p$ is
a Motzkin prefix ending at height $h$, in which $m$ ranges over all natural numbers with
$m \le n$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public theorem isMotzkinPrefixFinite_iff (n : ℕ) (h : ℤ) (p : Fin n → Fin 3) :
    IsMotzkinPrefixFinite n h p ↔ IsMotzkinPrefix n h p := by
  constructor
  · intro hp
    refine ⟨?_, hp.2⟩
    intro m hm
    exact hp.1 ⟨m, Nat.lt_succ_iff.mpr hm⟩
  · intro hp
    refine ⟨?_, hp.2⟩
    intro m
    exact hp.1 m.val (Nat.lt_succ_iff.mp m.isLt)

/-- Motzkin-prefix membership is decidable via the equivalent bounded prefix condition.
Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public instance instDecidableIsMotzkinPrefix (n : ℕ) (h : ℤ) (p : Fin n → Fin 3) :
    Decidable (IsMotzkinPrefix n h p) := by
  letI : Decidable (IsMotzkinPrefixFinite n h p) := by
    unfold IsMotzkinPrefixFinite
    infer_instance
  exact decidable_of_iff (IsMotzkinPrefixFinite n h p)
    (isMotzkinPrefixFinite_iff n h p)

/-- **Characterization of Motzkin humps.** Write a path of length $n$ as a sequence of steps
$p_0, \dots, p_{n-1}$, and let $s(p_r) \in \{-1, 0, 1\}$ be the vertical displacement of the
step $p_r$ (down, flat or up). For a natural number $k$ and positions $i, j < n$, the pair
$(i, j)$ is a hump of height $k$ if and only if $i < j$, $s(p_i) = 1$, $s(p_j) = -1$,
$s(p_r) = 0$ for every $r$ with $i < r < j$, and $\sum_{r \le i} s(p_r) = k$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public theorem isMotzkinHump_iff (n k : ℕ) (p : Fin n → Fin 3) (i j : Fin n) :
    IsMotzkinHump n k p i j ↔
      i.val < j.val ∧ motzkinStep (p i) = 1 ∧ motzkinStep (p j) = -1 ∧
      (∀ r : Fin n, i.val < r.val → r.val < j.val → motzkinStep (p r) = 0) ∧
      (∑ r : Fin n, if r.val ≤ i.val then motzkinStep (p r) else 0) = (k : ℤ) := by
  rfl

/-- Hump membership is decidable because all marked positions and intervening steps
range over finite types.
Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public instance instDecidableIsMotzkinHump (n k : ℕ) (p : Fin n → Fin 3)
    (i j : Fin n) : Decidable (IsMotzkinHump n k p i j) := by
  unfold IsMotzkinHump
  infer_instance

/-- **Number of humps of a given height in Motzkin paths.** A Motzkin path of length $n$ is a
word of $n$ steps $U = (1,1)$, $F = (1,0)$ and $D = (1,-1)$ that ends at height $0$ and never
goes below height $0$. A hump of height $k$ in such a path is a pair consisting of an up step
and a later down step with only flat steps between them, where the up step ends at height $k$.
For natural numbers $n$ and $k$, $H_{n,k}$ is the number of pairs $(P, h)$ with $P$ a Motzkin
path of length $n$ and $h$ a hump of height $k$ in $P$, that is, the number of Motzkin paths of
length $n$ with one distinguished hump of height $k$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Section 1 (definitions).
-/
public def motzkinHumpCount (n k : ℕ) : ℕ :=
  Fintype.card {q : (Fin n → Fin 3) × Fin n × Fin n //
    IsMotzkinPrefix n 0 q.1 ∧ IsMotzkinHump n k q.1 q.2.1 q.2.2}

private abbrev mhIsMotzkin (n : ℕ) := IsMotzkinPrefix n 0
private abbrev mhIsHump := IsMotzkinHump

/-- Copy of the Wanted `IsPeak` predicate with `motzkinStep`. -/
private def mhIsPeak (n k : ℕ) (p : Fin n → Fin 3) (i j : Fin n) : Prop :=
  mhIsHump n k p i j ∧ j.val = i.val + 1

/-- Number of nonnegative Motzkin prefixes of length `L` ending at height `h`. -/
private def mhCount : ℕ → ℤ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | L + 1, h => if h < 0 then 0 else mhCount L (h - 1) + mhCount L h + mhCount L (h + 1)

/-- Number of nonnegative flat-free (Dyck-like) prefixes of length `d` ending at `h`. -/
private def mhDyckCount : ℕ → ℤ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | d + 1, h => if h < 0 then 0 else mhDyckCount d (h - 1) + mhDyckCount d (h + 1)

/-- Step of `p` at index `r`, or `0` past the end. -/
private def mhStepAt {L : ℕ} (p : Fin L → Fin 3) (r : ℕ) : ℤ :=
  if h : r < L then motzkinStep (p ⟨r, h⟩) else 0

/-- **Height after a Motzkin prefix.** The height after the first `m` steps of a word is the sum
of their vertical displacements, starting from zero. Indices past the end contribute zero. -/
public def motzkinPrefixHeight {L : ℕ} (p : Fin L → Fin 3) (m : ℕ) : ℤ :=
  ∑ r ∈ Finset.range m, if h : r < L then motzkinStep (p ⟨r, h⟩) else 0

private theorem motzkinPrefixHeight_eq_range {L : ℕ} (p : Fin L → Fin 3) (m : ℕ) :
    motzkinPrefixHeight p m = ∑ r ∈ Finset.range m, mhStepAt p r := rfl

/-- **Height of the empty prefix.** Before taking any steps, the height of a Motzkin word
is zero. -/
@[simp] public theorem motzkinPrefixHeight_zero {L : ℕ} (p : Fin L → Fin 3) :
    motzkinPrefixHeight p 0 = 0 := by
  simp [motzkinPrefixHeight]

/-- `p` stays nonnegative and ends at height `h`. -/
private def mhPrefixGood {L : ℕ} (p : Fin L → Fin 3) (h : ℤ) : Prop :=
  (∀ m : ℕ, m ≤ L → 0 ≤ motzkinPrefixHeight p m) ∧ motzkinPrefixHeight p L = h

/-- `p` started at height `h` stays nonnegative and ends at `0`. -/
private def mhSuffixGood {L : ℕ} (p : Fin L → Fin 3) (h : ℤ) : Prop :=
  (∀ m : ℕ, m ≤ L → 0 ≤ h + motzkinPrefixHeight p m) ∧ h + motzkinPrefixHeight p L = 0

-- Basic API for the two counts. -------------------------------------------

private theorem mhCount_zero (h : ℤ) :
    mhCount 0 h = if h = 0 then 1 else 0 := by
  unfold mhCount
  rfl

private theorem mhCount_of_neg {L : ℕ} {h : ℤ} (hh : h < 0) :
    mhCount L h = 0 := by
  cases L with
  | zero => simp only [mhCount, ne_of_lt hh, ite_false]
  | succ L => simp only [mhCount, hh, ite_true]

private theorem mhCount_succ_of_nonneg {L : ℕ} {h : ℤ} (hh : 0 ≤ h) :
    mhCount (L + 1) h = mhCount L (h - 1) + mhCount L h + mhCount L (h + 1) := by
  simp only [mhCount, not_lt.mpr hh, ite_false]

private theorem mhDyckCount_zero (h : ℤ) :
    mhDyckCount 0 h = if h = 0 then 1 else 0 := by
  unfold mhDyckCount
  rfl

private theorem mhDyckCount_of_neg {d : ℕ} {h : ℤ} (hh : h < 0) :
    mhDyckCount d h = 0 := by
  cases d with
  | zero => simp only [mhDyckCount, ne_of_lt hh, ite_false]
  | succ d => simp only [mhDyckCount, hh, ite_true]

private theorem mhDyckCount_succ_of_nonneg {d : ℕ} {h : ℤ} (hh : 0 ≤ h) :
    mhDyckCount (d + 1) h =
      mhDyckCount d (h - 1) + mhDyckCount d (h + 1) := by
  simp only [mhDyckCount, not_lt.mpr hh, ite_false]


private theorem mhStepAt_of_le {L r : ℕ} (p : Fin L → Fin 3) (h : L ≤ r) :
    mhStepAt p r = 0 := by
  unfold mhStepAt
  rw [dite_eq_right (by omega)]

private theorem mhStepAt_val {L : ℕ} (p : Fin L → Fin 3) (i : Fin L) :
    mhStepAt p i.val = motzkinStep (p i) := by
  unfold mhStepAt
  rw [dite_eq_left i.is_lt, Fin.eta]

/-- **Height increment at a step.** The difference between the heights immediately after and
immediately before step `i` equals that step's vertical displacement. -/
public theorem motzkinPrefixHeight_step {L : ℕ} (p : Fin L → Fin 3) (i : Fin L) :
    motzkinPrefixHeight p (i.val + 1) - motzkinPrefixHeight p i.val = motzkinStep (p i) := by
  simp only [motzkinPrefixHeight_eq_range]
  rw [Finset.sum_range_succ, mhStepAt_val, add_sub_cancel_left]

/-- **Height as a sum over the word.** For a prefix of length `m` within the word, summing the
vertical displacements of the steps with indices below `m` gives its height. -/
public theorem motzkinPrefixHeight_prefix_sum {n m : ℕ} (p : Fin n → Fin 3) (hm : m ≤ n) :
    (∑ i : Fin n, if i.val < m then motzkinStep (p i) else 0) = motzkinPrefixHeight p m := by
  have step_eq : ∀ i : Fin n, (if i.val < m then motzkinStep (p i) else 0) =
      (if (i : ℕ) < m then mhStepAt p i else 0) := by
    intro i
    split_ifs with h
    · rw [mhStepAt_val]
    · rfl
  simp only [step_eq]
  have key : (∑ i : Fin n, (if (i : ℕ) < m then mhStepAt p i else 0)) =
      ∑ r ∈ Finset.range n, (if r < m then mhStepAt p r else 0) := by
    have h2 := Fin.sum_univ_eq_sum_range
      (fun r => if r < m then mhStepAt p r else 0) n
    simpa using h2
  rw [key]
  simp only [motzkinPrefixHeight_eq_range]
  have hIco : (∑ r ∈ Finset.Ico m n, (if r < m then mhStepAt p r else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ite_eq_right (by omega)]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun r => if r < m then mhStepAt p r else 0) hm
  rw [hIco, add_zero] at hsplit
  have hhead : (∑ r ∈ Finset.range m, (if r < m then mhStepAt p r else 0)) =
      ∑ r ∈ Finset.range m, mhStepAt p r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    rw [ite_eq_left hr]
  rw [hhead] at hsplit
  exact hsplit.symm

/-- **Total height of a Motzkin word.** The sum of all step displacements equals the height after
reading the whole word. -/
public theorem motzkinPrefixHeight_total {n : ℕ} (p : Fin n → Fin 3) :
    (∑ i : Fin n, motzkinStep (p i)) = motzkinPrefixHeight p n := by
  have h := motzkinPrefixHeight_prefix_sum p (le_refl n)
  simpa using h

/-- **Height just after a marked step.** Summing the vertical displacements through index `i`,
including the step at `i`, gives the height after `i + 1` steps. -/
public theorem motzkinPrefixHeight_inclusive_sum {n : ℕ} (p : Fin n → Fin 3) (i : Fin n) :
    (∑ r : Fin n, if r.val ≤ i.val then motzkinStep (p r) else 0) =
      motzkinPrefixHeight p (i.val + 1) := by
  have heq : ∀ r : Fin n, (if r.val ≤ i.val then motzkinStep (p r) else 0) =
      (if r.val < i.val + 1 then motzkinStep (p r) else 0) := by
    intro r
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  simp only [heq]
  exact motzkinPrefixHeight_prefix_sum p (Nat.succ_le_of_lt i.is_lt)

private theorem mhStepAt_snoc_of_lt {L r : ℕ} (α : Fin L → Fin 3) (x : Fin 3)
    (hr : r < L) : mhStepAt (Fin.snoc α x) r = mhStepAt α r := by
  have h1 : r < L + 1 := by omega
  have e : (⟨r, h1⟩ : Fin (L + 1)) = Fin.castSucc (⟨r, hr⟩ : Fin L) := by
    apply Fin.ext
    rfl
  unfold mhStepAt
  rw [dite_eq_left h1, dite_eq_left hr, e, Fin.snoc_castSucc]

private theorem mhStepAt_snoc_last {L : ℕ} (α : Fin L → Fin 3) (x : Fin 3) :
    mhStepAt (Fin.snoc α x) L = motzkinStep x := by
  have h1 : L < L + 1 := Nat.lt_succ_self L
  have e : (⟨L, h1⟩ : Fin (L + 1)) = Fin.last L := by
    apply Fin.ext
    rfl
  unfold mhStepAt
  rw [dite_eq_left h1, e, Fin.snoc_last]

/-- **Prefix height before an appended step.** Appending a step leaves the height of every prefix
of length at most the original length unchanged. -/
public theorem motzkinPrefixHeight_snoc_of_le {L m : ℕ} (α : Fin L → Fin 3) (x : Fin 3)
    (hm : m ≤ L) : motzkinPrefixHeight (Fin.snoc α x) m = motzkinPrefixHeight α m := by
  simp only [motzkinPrefixHeight_eq_range]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  exact mhStepAt_snoc_of_lt α x (by omega)

/-- **Total height after appending a step.** The total height after appending a step is the
original total height plus the displacement of the appended step. -/
public theorem motzkinPrefixHeight_snoc_succ {L : ℕ} (α : Fin L → Fin 3) (x : Fin 3) :
    motzkinPrefixHeight (Fin.snoc α x) (L + 1) = motzkinPrefixHeight α L + motzkinStep x := by
  simp only [motzkinPrefixHeight_eq_range]
  rw [Finset.sum_range_succ, mhStepAt_snoc_last]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  exact mhStepAt_snoc_of_lt α x hr

private theorem mhStepAt_cons_zero {L : ℕ} (x : Fin 3) (β : Fin L → Fin 3) :
    mhStepAt (Fin.cons x β) 0 = motzkinStep x := by
  have h0 : (0 : ℕ) < L + 1 := Nat.zero_lt_succ L
  unfold mhStepAt
  rw [dite_eq_left h0]
  have e : (⟨0, h0⟩ : Fin (L + 1)) = 0 := by ext; rfl
  rw [e, Fin.cons_zero]

private theorem mhStepAt_cons_succ {L : ℕ} (x : Fin 3) (β : Fin L → Fin 3)
    (r : ℕ) : mhStepAt (Fin.cons x β) (r + 1) = mhStepAt β r := by
  by_cases hr : r < L
  · have h1 : r + 1 < L + 1 := by omega
    have e : (⟨r + 1, h1⟩ : Fin (L + 1)) = (⟨r, hr⟩ : Fin L).succ := by
      apply Fin.ext
      rfl
    unfold mhStepAt
    rw [dite_eq_left h1, dite_eq_left hr, e, Fin.cons_succ]
  · rw [mhStepAt_of_le _ (by omega : L + 1 ≤ r + 1),
      mhStepAt_of_le _ (by omega : L ≤ r)]

/-- **Prefix height after prepending a step.** After prepending a step, the height after `m + 1`
steps is its displacement plus the original height after `m` steps. -/
public theorem motzkinPrefixHeight_cons_succ {L : ℕ} (x : Fin 3) (β : Fin L → Fin 3)
    (m : ℕ) :
    motzkinPrefixHeight (Fin.cons x β) (m + 1) = motzkinStep x + motzkinPrefixHeight β m := by
  have hsum : (∑ k ∈ Finset.range m, mhStepAt (Fin.cons x β) (k + 1)) =
      ∑ r ∈ Finset.range m, mhStepAt β r :=
    Finset.sum_congr rfl (fun r _ => mhStepAt_cons_succ x β r)
  simp only [motzkinPrefixHeight_eq_range]
  rw [Finset.sum_range_succ', mhStepAt_cons_zero, hsum]
  exact add_comm _ _

private theorem mhHeight_add {L a b : ℕ} (p : Fin L → Fin 3) :
    motzkinPrefixHeight p (a + b) =
      motzkinPrefixHeight p a + ∑ r ∈ Finset.range b, mhStepAt p (a + r) := by
  simp only [motzkinPrefixHeight_eq_range]
  rw [Finset.sum_range_add]

-- Prefix count. -----------------------------------------------------------------

/-- **Displacements of Motzkin steps.** The down, flat, and up codes have displacements
`-1`, `0`, and `1`, respectively. -/
public theorem motzkinStep_values : motzkinStep 0 = -1 ∧ motzkinStep 1 = 0 ∧ motzkinStep 2 = 1 := by
  decide

/-- Snoc decomposition of length-`L+1` paths. -/
private def mhSnocEquiv (L : ℕ) :
    (Fin L → Fin 3) × Fin 3 ≃ (Fin (L + 1) → Fin 3) where
  toFun := fun q => Fin.snoc (α := fun _ => Fin 3) q.1 q.2
  invFun := fun p => (Fin.init (α := fun _ => Fin 3) p, p (Fin.last L))
  left_inv := by
    intro q
    obtain ⟨α, x⟩ := q
    apply Prod.ext
    · change Fin.init (α := fun _ => Fin 3)
        (Fin.snoc (α := fun _ => Fin 3) α x) = α
      exact Fin.init_snoc _ _
    · change Fin.snoc (α := fun _ => Fin 3) α x (Fin.last L) = x
      exact Fin.snoc_last _ _
  right_inv := by
    intro p
    change Fin.snoc (α := fun _ => Fin 3)
      (Fin.init (α := fun _ => Fin 3) p) (p (Fin.last L)) = p
    exact Fin.snoc_init_self p

private theorem mhPrefixGood_snoc {L : ℕ} (α : Fin L → Fin 3) (x : Fin 3)
    (h : ℤ) (hh : 0 ≤ h) :
    mhPrefixGood (Fin.snoc α x) h ↔ mhPrefixGood α (h - motzkinStep x) := by
  unfold mhPrefixGood
  constructor
  · rintro ⟨hcuts, htot⟩
    rw [motzkinPrefixHeight_snoc_succ] at htot
    refine ⟨fun m hm => ?_, by linarith⟩
    rw [← motzkinPrefixHeight_snoc_of_le α x hm]
    exact hcuts m (by omega)
  · rintro ⟨hcuts, htot⟩
    refine ⟨?_, ?_⟩
    · intro m hm
      by_cases hmL : m ≤ L
      · rw [motzkinPrefixHeight_snoc_of_le α x hmL]
        exact hcuts m hmL
      · have hmE : m = L + 1 := by omega
        subst hmE
        rw [motzkinPrefixHeight_snoc_succ]
        linarith
    · rw [motzkinPrefixHeight_snoc_succ]
      linarith

/-- **Counting words by a one-step height recursion.** Let `P L p h` be a predicate on words `p`
of length `L` and heights `h`, and for each `L`, let `E L` be a bijection from pairs `(x, β)`
consisting of a step `x : Fin 3` and a word `β` of length `L` to words of length `L + 1`. Let `δ` be either `motzkinStep` or its negation. Suppose that the empty
word satisfies `P` at `h` exactly when `h = 0`, that `P L p h` implies `0 ≤ h`, and that for
every `h ≥ 0`, `P (L + 1) (E L (x, β)) h` holds exactly when `P L β (h + δ x)` holds. Then the
number of words `p` of length `L` with `P L p h` is `mhCount L h`. -/
private theorem mh_card_of_step (P : ∀ L : ℕ, (Fin L → Fin 3) → ℤ → Prop)
    (E : ∀ L : ℕ, Fin 3 × (Fin L → Fin 3) ≃ (Fin (L + 1) → Fin 3)) (δ : Fin 3 → ℤ)
    (hδ : δ = motzkinStep ∨ δ = fun s => -motzkinStep s)
    (hzero : ∀ (p : Fin 0 → Fin 3) (h : ℤ), P 0 p h ↔ h = 0)
    (hnonneg : ∀ (L : ℕ) (p : Fin L → Fin 3) (h : ℤ), P L p h → 0 ≤ h)
    (hstep : ∀ (L : ℕ) (x : Fin 3) (β : Fin L → Fin 3) (h : ℤ), 0 ≤ h →
      (P (L + 1) (E L (x, β)) h ↔ P L β (h + δ x)))
    (L : ℕ) (h : ℤ) :
    Nat.card {p : Fin L → Fin 3 // P L p h} = mhCount L h := by
  induction L generalizing h with
  | zero =>
    rw [mhCount_zero]
    split_ifs with hh
    · subst hh
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun p => (hzero p 0).mpr rfl)),
        Nat.card_eq_fintype_card]
      simp
    · have hempty : IsEmpty {p : Fin 0 → Fin 3 // P 0 p h} :=
        ⟨fun p => hh ((hzero p.1 h).mp p.2)⟩
      exact @Nat.card_of_isEmpty _ hempty
  | succ L ih =>
    by_cases hneg : h < 0
    · rw [mhCount_of_neg hneg]
      have hempty : IsEmpty {p : Fin (L + 1) → Fin 3 // P (L + 1) p h} :=
        ⟨fun p => absurd (hnonneg (L + 1) p.1 h p.2) (not_le.mpr hneg)⟩
      exact @Nat.card_of_isEmpty _ hempty
    · push Not at hneg
      rw [mhCount_succ_of_nonneg hneg]
      have e1 : {q : Fin 3 × (Fin L → Fin 3) // P (L + 1) (E L q) h} ≃
          {p : Fin (L + 1) → Fin 3 // P (L + 1) p h} :=
        Equiv.subtypeEquiv (E L) (fun _ => Iff.rfl)
      have e2 := Equiv.subtypeProdEquivSigmaSubtype
        (fun (x : Fin 3) (β : Fin L → Fin 3) => P (L + 1) (E L (x, β)) h)
      have e3 : (Σ x : Fin 3, {β : Fin L → Fin 3 // P (L + 1) (E L (x, β)) h}) ≃
          Σ x : Fin 3, {β : Fin L → Fin 3 // P L β (h + δ x)} :=
        Equiv.sigmaCongrRight
          (fun x => Equiv.subtypeEquivRight (fun β => hstep L x β h hneg))
      rw [Nat.card_congr (e1.symm.trans (e2.trans e3)),
        Nat.card_sigma, Fin.sum_univ_three]
      simp only [ih]
      obtain ⟨hz, ho, ht⟩ := motzkinStep_values
      rcases hδ with rfl | rfl
      · rw [hz, ho, ht, add_zero, ← sub_eq_add_neg]
      · beta_reduce
        rw [hz, ho, ht, neg_neg, neg_zero, add_zero, ← sub_eq_add_neg]
        ac_rfl

private theorem mh_card_prefixGood (L : ℕ) (h : ℤ) :
    Nat.card {p : Fin L → Fin 3 // mhPrefixGood p h} = mhCount L h := by
  refine mh_card_of_step (fun _ p h => mhPrefixGood p h)
    (fun L => (Equiv.prodComm _ _).trans (mhSnocEquiv L)) (fun s => -motzkinStep s)
    (Or.inr rfl) (fun p h => ?_) (fun L p h hp => ?_) (fun L x α h hh => ?_) L h
  · simp [mhPrefixGood, eq_comm]
  · obtain ⟨hcuts, htot⟩ := hp
    rw [← htot]
    exact hcuts L le_rfl
  · rw [← sub_eq_add_neg]
    exact mhPrefixGood_snoc α x h hh

-- Suffix count. -----------------------------------------------------------------

/-- Cons decomposition of length-`L+1` paths. -/
private def mhConsEquiv (L : ℕ) :
    Fin 3 × (Fin L → Fin 3) ≃ (Fin (L + 1) → Fin 3) :=
  Fin.consEquiv (fun _ => Fin 3)

private theorem mhSuffixGood_cons {L : ℕ} (x : Fin 3) (β : Fin L → Fin 3)
    (h : ℤ) :
    mhSuffixGood (Fin.cons x β) h ↔
      (0 ≤ h ∧ mhSuffixGood β (h + motzkinStep x)) := by
  unfold mhSuffixGood
  constructor
  · rintro ⟨hcuts, htot⟩
    have h0 := hcuts 0 (Nat.zero_le _)
    rw [motzkinPrefixHeight_zero] at h0
    rw [motzkinPrefixHeight_cons_succ] at htot
    refine ⟨by linarith, ?_, ?_⟩
    · intro m hm
      have hm1 := hcuts (m + 1) (by omega)
      rw [motzkinPrefixHeight_cons_succ] at hm1
      linarith
    · linarith
  · rintro ⟨hh, hcuts, htot⟩
    refine ⟨?_, ?_⟩
    · intro m hm
      cases m with
      | zero =>
        rw [motzkinPrefixHeight_zero]
        linarith
      | succ m =>
        rw [motzkinPrefixHeight_cons_succ]
        have hmL := hcuts m (by omega)
        linarith
    · rw [motzkinPrefixHeight_cons_succ]
      linarith

private theorem mh_card_suffixGood (L : ℕ) (h : ℤ) :
    Nat.card {p : Fin L → Fin 3 // mhSuffixGood p h} = mhCount L h := by
  refine mh_card_of_step (fun _ p h => mhSuffixGood p h) mhConsEquiv motzkinStep
    (Or.inl rfl) (fun p h => ?_) (fun L p h hp => ?_) (fun L x β h hh => ?_) L h
  · simp +contextual [mhSuffixGood]
  · simpa using hp.1 0 (Nat.zero_le L)
  · exact (mhSuffixGood_cons x β h).trans (and_iff_right hh)

-- Shape equivalence. -------------------------------------------------------------

/-- **Characterization of up steps.** A step has displacement one exactly when it is an up step
(code two). -/
public theorem motzkinStep_eq_one_iff : ∀ s : Fin 3, motzkinStep s = 1 ↔ s = 2 := by
  decide

/-- **Characterization of flat steps.** A step has displacement zero exactly when it is a flat step
(code one). -/
public theorem motzkinStep_eq_zero_iff : ∀ s : Fin 3, motzkinStep s = 0 ↔ s = 1 := by
  decide

private theorem mhStep_eq_neg_one_iff : ∀ s : Fin 3, motzkinStep s = -1 ↔ s = 0 := by
  decide

/-- The forced shape of a path with a hump at `(i, j)`: up at `i`, flats between,
down at `j`. -/
private def mhIsShape {n : ℕ} (p : Fin n → Fin 3) (i j : Fin n) : Prop :=
  p i = 2 ∧ (∀ r : Fin n, i.val < r.val → r.val < j.val → p r = 1) ∧ p j = 0

/-- Glue a prefix and suffix into a full path with the forced shape. -/
private def mhGlue {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (α : Fin i.val → Fin 3) (β : Fin (n - 1 - j.val) → Fin 3) (r : Fin n) :
    Fin 3 :=
  if h1 : r.val < i.val then α ⟨r.val, h1⟩
  else if _h2 : r.val = i.val then 2
  else if _h3 : r.val < j.val then 1
  else if _h4 : r.val = j.val then 0
  else β ⟨r.val - j.val - 1, by
    have _hr := r.is_lt
    have _hj := j.is_lt
    omega⟩

private theorem mhGlue_of_lt {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (α : Fin i.val → Fin 3) (β : Fin (n - 1 - j.val) → Fin 3)
    {r : Fin n} (hr : r.val < i.val) :
    mhGlue _hij α β r = α ⟨r.val, hr⟩ := by
  unfold mhGlue
  rw [dite_eq_left hr]

private theorem mhGlue_eq_i {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (α : Fin i.val → Fin 3) (β : Fin (n - 1 - j.val) → Fin 3)
    {r : Fin n} (hr : r.val = i.val) :
    mhGlue _hij α β r = 2 := by
  unfold mhGlue
  rw [dite_eq_right (by omega : ¬ r.val < i.val), dite_eq_left hr]

private theorem mhGlue_of_between {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (α : Fin i.val → Fin 3) (β : Fin (n - 1 - j.val) → Fin 3)
    {r : Fin n} (hr1 : i.val < r.val) (hr2 : r.val < j.val) :
    mhGlue _hij α β r = 1 := by
  unfold mhGlue
  rw [dite_eq_right (by omega : ¬ r.val < i.val),
    dite_eq_right (by omega : ¬ r.val = i.val), dite_eq_left hr2]

private theorem mhGlue_eq_j {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (α : Fin i.val → Fin 3) (β : Fin (n - 1 - j.val) → Fin 3)
    {r : Fin n} (hr : r.val = j.val) :
    mhGlue _hij α β r = 0 := by
  unfold mhGlue
  rw [dite_eq_right (by omega : ¬ r.val < i.val),
    dite_eq_right (by omega : ¬ r.val = i.val),
    dite_eq_right (by omega : ¬ r.val < j.val), dite_eq_left hr]

private theorem mhGlue_of_after {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (α : Fin i.val → Fin 3) (β : Fin (n - 1 - j.val) → Fin 3)
    {r : Fin n} (hr : j.val < r.val) :
    mhGlue _hij α β r =
      β ⟨r.val - j.val - 1, by
        have _hrn := r.is_lt
        have _hj := j.is_lt
        omega⟩ := by
  unfold mhGlue
  rw [dite_eq_right (by omega : ¬ r.val < i.val),
    dite_eq_right (by omega : ¬ r.val = i.val),
    dite_eq_right (by omega : ¬ r.val < j.val),
    dite_eq_right (by omega : ¬ r.val = j.val)]

/-- Prefix part of a shaped path. -/
private def mhShapeFst {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (p : Fin n → Fin 3) (r : Fin i.val) : Fin 3 :=
  p ⟨r.val, by
    have _hs := r.is_lt
    have _hi := i.is_lt
    omega⟩

/-- Suffix part of a shaped path. -/
private def mhShapeSnd {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (p : Fin n → Fin 3) (r : Fin (n - 1 - j.val)) : Fin 3 :=
  p ⟨j.val + 1 + r.val, by
    have _hs := r.is_lt
    have _hj := j.is_lt
    omega⟩

private def mhShapeEquiv {n : ℕ} {i j : Fin n} (hij : i.val < j.val) :
    {p : Fin n → Fin 3 // mhIsShape p i j} ≃
      (Fin i.val → Fin 3) × (Fin (n - 1 - j.val) → Fin 3) where
  toFun := fun q => (fun s => mhShapeFst hij q.1 s, fun s => mhShapeSnd hij q.1 s)
  invFun := fun q => ⟨mhGlue hij q.1 q.2,
    mhGlue_eq_i hij q.1 q.2 rfl,
    fun r hr1 hr2 => mhGlue_of_between hij q.1 q.2 hr1 hr2,
    mhGlue_eq_j hij q.1 q.2 rfl⟩
  left_inv := by
    intro pp
    obtain ⟨p, h1, h2, h3⟩ := pp
    apply Subtype.ext
    change mhGlue hij (fun s => mhShapeFst hij p s)
        (fun s => mhShapeSnd hij p s) = p
    apply funext
    intro r
    by_cases hr1 : r.val < i.val
    · rw [mhGlue_of_lt hij _ _ hr1]
      unfold mhShapeFst
      congr 1
    · by_cases hr2 : r.val = i.val
      · have hri : r = i := Fin.ext hr2
        subst hri
        rw [mhGlue_eq_i hij _ _ rfl]
        exact h1.symm
      · by_cases hr3 : r.val < j.val
        · have hbt : i.val < r.val := by omega
          rw [mhGlue_of_between hij _ _ hbt hr3]
          exact (h2 r hbt hr3).symm
        · by_cases hr4 : r.val = j.val
          · have hrj : r = j := Fin.ext hr4
            subst hrj
            rw [mhGlue_eq_j hij _ _ rfl]
            exact h3.symm
          · have hlt : j.val < r.val := by omega
            rw [mhGlue_of_after hij _ _ hlt]
            change mhShapeSnd hij p ⟨r.val - j.val - 1, _⟩ = p r
            unfold mhShapeSnd
            congr 1
            apply Fin.ext
            change j.val + 1 + (r.val - j.val - 1) = r.val
            have _hrn := r.is_lt
            have _hj := j.is_lt
            omega
  right_inv := by
    intro q
    obtain ⟨α, β⟩ := q
    change (fun s => mhShapeFst hij (mhGlue hij α β) s,
      fun s => mhShapeSnd hij (mhGlue hij α β) s) = (α, β)
    apply Prod.ext
    · apply funext
      intro s
      change mhGlue hij α β ⟨s.val, _⟩ = α s
      rw [mhGlue_of_lt hij α β (by have _hs := s.is_lt; omega)]
    · apply funext
      intro s
      change mhGlue hij α β ⟨j.val + 1 + s.val, _⟩ = β s
      have hlt : j.val < j.val + 1 + s.val := by omega
      rw [mhGlue_of_after hij α β hlt]
      congr 1
      apply Fin.ext
      change j.val + 1 + s.val - j.val - 1 = s.val
      have _hs := s.is_lt
      have _hj := j.is_lt
      omega

private theorem mhShapeFst_eq {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    (p : Fin n → Fin 3) (hp : mhIsShape p i j) (s : Fin i.val) :
    ((mhShapeEquiv hij ⟨p, hp⟩).1) s =
      p ⟨s.val, by
        have _hs := s.is_lt
        have _hi := i.is_lt
        omega⟩ := rfl

private theorem mhShapeSnd_eq {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    (p : Fin n → Fin 3) (hp : mhIsShape p i j) (s : Fin (n - 1 - j.val)) :
    ((mhShapeEquiv hij ⟨p, hp⟩).2) s =
      p ⟨j.val + 1 + s.val, by
        have _hs := s.is_lt
        have _hj := j.is_lt
        omega⟩ := rfl

-- Hump iff prefix-suffix. ------------------------------------------------------------

private theorem mh_hump_height_facts {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    (p : Fin n → Fin 3) (hp : mhIsShape p i j) :
    (∀ m : ℕ, m ≤ i.val →
      motzkinPrefixHeight p m = motzkinPrefixHeight ((mhShapeEquiv hij ⟨p, hp⟩).1) m) ∧
    (∀ m : ℕ, i.val < m → m ≤ j.val →
      motzkinPrefixHeight p m = motzkinPrefixHeight ((mhShapeEquiv hij ⟨p, hp⟩).1) i.val + 1) ∧
    (∀ m : ℕ, m ≤ n - 1 - j.val →
      motzkinPrefixHeight p (j.val + 1 + m) =
        motzkinPrefixHeight ((mhShapeEquiv hij ⟨p, hp⟩).1) i.val +
          motzkinPrefixHeight ((mhShapeEquiv hij ⟨p, hp⟩).2) m) := by
  obtain ⟨hz, ho, ht⟩ := motzkinStep_values
  have hH1 : ∀ m : ℕ, m ≤ i.val →
      motzkinPrefixHeight p m = motzkinPrefixHeight ((mhShapeEquiv hij ⟨p, hp⟩).1) m := by
    refine fun m hm => Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [dite_eq_left (by omega : r < n), dite_eq_left (by omega : r < i.val), mhShapeFst_eq]
  have hH2 : ∀ m : ℕ, i.val < m → m ≤ j.val →
      motzkinPrefixHeight p m = motzkinPrefixHeight ((mhShapeEquiv hij ⟨p, hp⟩).1) i.val + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have h := motzkinPrefixHeight_step p i
      rw [hp.1, ht, hH1 i.val le_rfl] at h
      exact sub_eq_iff_eq_add'.mp h
    | succ m hm ih =>
      intro hmj
      have h := motzkinPrefixHeight_step p ⟨m, by omega⟩
      rw [hp.2.1 ⟨m, _⟩ hm hmj, ho, sub_eq_zero] at h
      exact h.trans (ih (by omega))
  refine ⟨hH1, hH2, fun m hm => ?_⟩
  have h := motzkinPrefixHeight_step p j
  rw [hp.2.2, hz, hH2 j.val hij le_rfl] at h
  rw [mhHeight_add, eq_add_of_sub_eq' h, add_neg_cancel_right]
  refine congrArg _ (Finset.sum_congr rfl fun r hr => ?_)
  rw [Finset.mem_range] at hr
  rw [mhStepAt, dite_eq_left (by omega : j.val + 1 + r < n),
    dite_eq_left (by omega : r < n - 1 - j.val), mhShapeSnd_eq]

private theorem mh_hump_iff {n k : ℕ} {i j : Fin n} (hij : i.val < j.val)
    (p : Fin n → Fin 3) (hp : mhIsShape p i j) :
    (mhIsMotzkin n p ∧ mhIsHump n k p i j) ↔
      (mhPrefixGood ((mhShapeEquiv hij ⟨p, hp⟩).1) ((k : ℤ) - 1) ∧
        mhSuffixGood ((mhShapeEquiv hij ⟨p, hp⟩).2) ((k : ℤ) - 1)) := by
  obtain ⟨hH1, hH2, hH3⟩ := mh_hump_height_facts hij p hp
  have eMot : mhIsMotzkin n p ↔ mhPrefixGood p 0 := by
    unfold mhIsMotzkin IsMotzkinPrefix mhPrefixGood
    rw [motzkinPrefixHeight_total]
    exact and_congr_left' (forall₂_congr fun m hm => by rw [motzkinPrefixHeight_prefix_sum p hm])
  have eHump : mhIsHump n k p i j ↔ motzkinPrefixHeight p (i.val + 1) = (k : ℤ) := by
    unfold mhIsHump IsMotzkinHump
    obtain ⟨hz, ho, ht⟩ := motzkinStep_values
    rw [motzkinPrefixHeight_inclusive_sum, hp.1, hp.2.2]
    exact ⟨fun h => h.2.2.2.2,
      fun h => ⟨hij, ht, hz, fun r hr1 hr2 => by rw [hp.2.1 r hr1 hr2, ho], h⟩⟩
  have hend := hH3 (n - 1 - j.val) le_rfl
  rw [show j.val + 1 + (n - 1 - j.val) = n by omega] at hend
  rw [eMot, eHump, hH2 (i.val + 1) (by omega) (by omega)]
  constructor
  · rintro ⟨⟨hcuts, htot⟩, hheight⟩
    have hα := eq_sub_of_add_eq hheight
    refine ⟨⟨fun m hm => ?_, hα⟩, fun m hm => ?_, ?_⟩
    · rw [← hH1 m hm]
      exact hcuts m (by omega)
    · rw [← hα, ← hH3 m hm]
      exact hcuts _ (by omega)
    · rw [← hα, ← hend, htot]
  · rintro ⟨⟨hαcuts, hαtot⟩, hβcuts, hβtot⟩
    rw [hαtot] at hend hH2 hH3
    refine ⟨⟨fun m hm => ?_, hend.trans hβtot⟩, by rw [hαtot, sub_add_cancel]⟩
    rcases le_or_gt m i.val with hmI | hmI
    · rw [hH1 m hmI]
      exact hαcuts m hmI
    rcases le_or_gt m j.val with hmJ | hmJ
    · rw [hH2 m hmI hmJ, sub_add_cancel]
      exact Int.natCast_nonneg k
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmJ)
      rw [hH3 m' (by omega)]
      exact hβcuts m' (by omega)

-- Fixed-position counts. ------------------------------------------------------------

private theorem mhHump_shape {n k : ℕ} {p : Fin n → Fin 3} {i j : Fin n}
    (h : mhIsMotzkin n p ∧ mhIsHump n k p i j) : mhIsShape p i j := by
  obtain ⟨_, _hlt, hs1, hs2, hs3, _⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · exact (motzkinStep_eq_one_iff _).mp hs1
  · intro r hr1 hr2
    exact (motzkinStep_eq_zero_iff _).mp (hs3 r hr1 hr2)
  · exact (mhStep_eq_neg_one_iff _).mp hs2

private theorem mh_card_hump_at (n k : ℕ) (i j : Fin n) :
    Nat.card {p : Fin n → Fin 3 // mhIsMotzkin n p ∧ mhIsHump n k p i j} =
      (if i.val < j.val then
        mhCount i.val ((k : ℤ) - 1) * mhCount (n - 1 - j.val) ((k : ℤ) - 1)
       else 0) := by
  by_cases hij : i.val < j.val
  · rw [ite_eq_left hij]
    have e0 : {p : Fin n → Fin 3 // mhIsMotzkin n p ∧ mhIsHump n k p i j} ≃
        {p : Fin n → Fin 3 // mhIsShape p i j ∧
          (mhIsMotzkin n p ∧ mhIsHump n k p i j)} :=
      Equiv.subtypeEquivRight
        (fun p => ⟨fun h => ⟨mhHump_shape h, h⟩, fun h => h.2⟩)
    have e1 : {p : Fin n → Fin 3 // mhIsShape p i j ∧
          (mhIsMotzkin n p ∧ mhIsHump n k p i j)} ≃
        {q : {p : Fin n → Fin 3 // mhIsShape p i j} //
          mhIsMotzkin n q.1 ∧ mhIsHump n k q.1 i j} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    have e2 : {q : {p : Fin n → Fin 3 // mhIsShape p i j} //
          mhIsMotzkin n q.1 ∧ mhIsHump n k q.1 i j} ≃
        {q : (Fin i.val → Fin 3) × (Fin (n - 1 - j.val) → Fin 3) //
          mhPrefixGood q.1 ((k : ℤ) - 1) ∧ mhSuffixGood q.2 ((k : ℤ) - 1)} :=
      Equiv.subtypeEquiv (mhShapeEquiv hij)
        (fun q => mh_hump_iff hij q.1 q.property)
    have e3 : {q : (Fin i.val → Fin 3) × (Fin (n - 1 - j.val) → Fin 3) //
          mhPrefixGood q.1 ((k : ℤ) - 1) ∧ mhSuffixGood q.2 ((k : ℤ) - 1)} ≃
        {α : Fin i.val → Fin 3 // mhPrefixGood α ((k : ℤ) - 1)} ×
          {β : Fin (n - 1 - j.val) → Fin 3 //
            mhSuffixGood β ((k : ℤ) - 1)} :=
      Equiv.subtypeProdEquivProd
        (p := fun α : Fin i.val → Fin 3 => mhPrefixGood α ((k : ℤ) - 1))
        (q := fun β : Fin (n - 1 - j.val) → Fin 3 =>
          mhSuffixGood β ((k : ℤ) - 1))
    rw [Nat.card_congr (e0.trans (e1.trans (e2.trans e3))), Nat.card_prod,
      mh_card_prefixGood, mh_card_suffixGood]
  · rw [ite_eq_right hij]
    have hempty : IsEmpty {p : Fin n → Fin 3 //
        mhIsMotzkin n p ∧ mhIsHump n k p i j} := ⟨fun p => by
      obtain ⟨_, hlt, _, _, _, _⟩ := p.property
      exact hij hlt⟩
    exact @Nat.card_of_isEmpty _ hempty

private theorem mh_card_peak_at (n k : ℕ) (i j : Fin n) :
    Nat.card {p : Fin n → Fin 3 // mhIsMotzkin n p ∧ mhIsPeak n k p i j} =
      (if j.val = i.val + 1 then
        mhCount i.val ((k : ℤ) - 1) * mhCount (n - 1 - j.val) ((k : ℤ) - 1)
       else 0) := by
  by_cases hj : j.val = i.val + 1
  · rw [ite_eq_left hj]
    have e : ∀ p : Fin n → Fin 3, (mhIsMotzkin n p ∧ mhIsPeak n k p i j) ↔
        (mhIsMotzkin n p ∧ mhIsHump n k p i j) := by
      intro p
      unfold mhIsPeak
      constructor
      · rintro ⟨hm, hh, _⟩
        exact ⟨hm, hh⟩
      · rintro ⟨hm, hh⟩
        exact ⟨hm, hh, hj⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), mh_card_hump_at,
      ite_eq_left (by omega : i.val < j.val)]
  · rw [ite_eq_right hj]
    have hempty : IsEmpty {p : Fin n → Fin 3 //
        mhIsMotzkin n p ∧ mhIsPeak n k p i j} := ⟨fun p => by
      obtain ⟨_, hpk⟩ := p.property
      unfold mhIsPeak at hpk
      obtain ⟨_, hje⟩ := hpk
      exact hj hje⟩
    exact @Nat.card_of_isEmpty _ hempty

-- Triple counts as double sums. -------------------------------------------------------

/-- Convert a `Fin n` sum to a `range n` sum when the summand factors through `val`. -/
private theorem mh_sum_univ_eq_sum_range {n : ℕ} (F : Fin n → ℕ) (f : ℕ → ℕ)
    (hF : ∀ a : Fin n, F a = f a.val) :
    (∑ a : Fin n, F a) = ∑ i ∈ Finset.range n, f i := by
  rw [← Fin.sum_univ_eq_sum_range f n]
  exact Finset.sum_congr rfl (fun a _ => hF a)

/-- **Marked Motzkin paths as a double sum over the marks.** For any relation `R p a b` between a
word `p` of length `n` and two positions `a, b : Fin n`, the number of triples `(p, a, b)` with
`p` a Motzkin path of length `n` and `R p a b` equals the sum over all `a` and `b` of the number
of Motzkin paths `p` of length `n` with `R p a b`. -/
private theorem mh_card_marked_eq_sum (n : ℕ) (R : (Fin n → Fin 3) → Fin n → Fin n → Prop) :
    Nat.card {q : (Fin n → Fin 3) × Fin n × Fin n // mhIsMotzkin n q.1 ∧ R q.1 q.2.1 q.2.2} =
      ∑ a : Fin n, ∑ b : Fin n, Nat.card {p : Fin n → Fin 3 // mhIsMotzkin n p ∧ R p a b} := by
  have eSwap : {q : (Fin n → Fin 3) × Fin n × Fin n //
        mhIsMotzkin n q.1 ∧ R q.1 q.2.1 q.2.2} ≃
      {q : (Fin n × Fin n) × (Fin n → Fin 3) // mhIsMotzkin n q.2 ∧ R q.2 q.1.1 q.1.2} :=
    Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun _ => Iff.rfl)
  have eSig := Equiv.subtypeProdEquivSigmaSubtype
    (fun (ab : Fin n × Fin n) (p : Fin n → Fin 3) => mhIsMotzkin n p ∧ R p ab.1 ab.2)
  rw [Nat.card_congr (eSwap.trans eSig), Nat.card_sigma, Fintype.sum_prod_type]

private theorem mh_card_humps_eq_sum (n k : ℕ) :
    Nat.card {q : (Fin n → Fin 3) × Fin n × Fin n //
      mhIsMotzkin n q.1 ∧ mhIsHump n k q.1 q.2.1 q.2.2} =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if i < j then
        mhCount i ((k : ℤ) - 1) * mhCount (n - 1 - j) ((k : ℤ) - 1)
       else 0) := by
  rw [mh_card_marked_eq_sum n (mhIsHump n k)]
  refine mh_sum_univ_eq_sum_range _ _ (fun a => ?_)
  refine mh_sum_univ_eq_sum_range _ _ (fun b => ?_)
  exact mh_card_hump_at n k a b

private theorem mh_card_peaks_eq_sum (n k : ℕ) :
    Nat.card {q : (Fin n → Fin 3) × Fin n × Fin n //
      mhIsMotzkin n q.1 ∧ mhIsPeak n k q.1 q.2.1 q.2.2} =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if j = i + 1 then
        mhCount i ((k : ℤ) - 1) * mhCount (n - 1 - j) ((k : ℤ) - 1)
       else 0) := by
  rw [mh_card_marked_eq_sum n (mhIsPeak n k)]
  refine mh_sum_univ_eq_sum_range _ _ (fun a => ?_)
  refine mh_sum_univ_eq_sum_range _ _ (fun b => ?_)
  exact mh_card_peak_at n k a b

-- Motzkin prefix convolution. -------------------------------------------------------

private theorem mhCount_convolution {g : ℤ} (hg : 0 ≤ g) (L : ℕ) (t : ℤ)
    (ht : g < t) :
    (∑ a ∈ Finset.range (L + 1), mhCount a g * mhCount (L - a) (t - g - 1)) =
      mhCount (L + 1) t := by
  induction L generalizing t with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
      mhCount_zero g, mhCount_zero (t - g - 1)]
    have hF := mhCount_succ_of_nonneg (L := 0) (show (0 : ℤ) ≤ t by omega)
    rw [hF, mhCount_zero (t - 1), mhCount_zero t, mhCount_zero (t + 1)]
    split_ifs <;> omega
  | succ L ih =>
    have hlast : mhCount (L + 1) g * mhCount (L + 1 - (L + 1)) (t - g - 1) =
        mhCount (L + 1) g * mhCount 0 (t - g - 1) := by
      have h0' : L + 1 - (L + 1) = 0 := by omega
      rw [h0']
    have hterm : ∀ a ∈ Finset.range (L + 1),
        mhCount a g * mhCount (L + 1 - a) (t - g - 1) =
        (mhCount a g * mhCount (L - a) (t - 1 - g - 1) +
         mhCount a g * mhCount (L - a) (t - g - 1) +
         mhCount a g * mhCount (L - a) (t + 1 - g - 1)) := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hidx : L + 1 - a = (L - a) + 1 := by omega
      have hnn : (0 : ℤ) ≤ t - g - 1 := by omega
      have e1 : t - g - 1 - 1 = t - 1 - g - 1 := by ring
      have e2 : t - g - 1 + 1 = t + 1 - g - 1 := by ring
      rw [hidx, mhCount_succ_of_nonneg hnn, mul_add, mul_add, e1, e2]
    have hsum : (∑ a ∈ Finset.range (L + 1),
          mhCount a g * mhCount (L + 1 - a) (t - g - 1)) =
        (∑ a ∈ Finset.range (L + 1),
          mhCount a g * mhCount (L - a) (t - 1 - g - 1)) +
        (∑ a ∈ Finset.range (L + 1),
          mhCount a g * mhCount (L - a) (t - g - 1)) +
        (∑ a ∈ Finset.range (L + 1),
          mhCount a g * mhCount (L - a) (t + 1 - g - 1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a ha => hterm a ha)
    rw [Finset.sum_range_succ, hlast, hsum]
    by_cases htg : t = g + 1
    · have h0 : t - g - 1 = 0 := by omega
      have hzX : (∑ a ∈ Finset.range (L + 1),
            mhCount a g * mhCount (L - a) (t - 1 - g - 1)) = 0 := by
        have e : t - 1 - g - 1 = -1 := by omega
        apply Finset.sum_eq_zero
        intro a _
        rw [e, mhCount_of_neg (by omega : (-1 : ℤ) < 0), mul_zero]
      have ihY := ih t ht
      have ihZ := ih (t + 1) (by omega)
      have hF := mhCount_succ_of_nonneg (L := L + 1) (show (0 : ℤ) ≤ t by omega)
      rw [hzX, ihY, ihZ, h0, mhCount_zero 0, ite_eq_left rfl, hF]
      have eT : t - 1 = g := by omega
      rw [eT]
      ring
    · have hne : t - g - 1 ≠ 0 := by omega
      have ihX := ih (t - 1) (by omega)
      have ihY := ih t ht
      have ihZ := ih (t + 1) (by omega)
      have hF := mhCount_succ_of_nonneg (L := L + 1) (show (0 : ℤ) ≤ t by omega)
      rw [mhCount_zero (t - g - 1), ite_eq_right hne, mul_zero, add_zero,
        ihX, ihY, ihZ, hF]

-- Peak and hump sums. ---------------------------------------------------------------

private theorem mh_peak_sum_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if j = i + 1 then
        mhCount i ((k : ℤ) - 1) * mhCount (n - 1 - j) ((k : ℤ) - 1) else 0)) =
    mhCount (n - 1) (2 * (k : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
    (mhCount_convolution (g := (k : ℤ) - 1) (by omega) m (2 * (k : ℤ) - 1) (by omega))
  rw [Finset.mem_range] at hi
  rw [ite_eq_left (by omega)]
  congr 2 <;> omega

private theorem mh_hump_sum_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if i < j then
        mhCount i ((k : ℤ) - 1) * mhCount (n - 1 - j) ((k : ℤ) - 1) else 0)) =
    ∑ L ∈ Finset.range n, mhCount L (2 * (k : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (m + 1),
        (if i < j then
          mhCount i ((k : ℤ) - 1) * mhCount (m + 1 - 1 - j) ((k : ℤ) - 1) else 0)) =
      ∑ b ∈ Finset.range (m - i), mhCount i ((k : ℤ) - 1) * mhCount b ((k : ℤ) - 1) := by
    intro i _
    rw [← Finset.sum_range_reflect, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [show m + 1 - 1 - (m + 1 - 1 - b) = b by omega]
  rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_zero,
    add_zero, ← Finset.sum_range_diag_flip m
      (fun a b => mhCount a ((k : ℤ) - 1) * mhCount b ((k : ℤ) - 1)),
    Finset.sum_range_succ', mhCount_zero, ite_eq_right (by omega), add_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mhCount_convolution (g := (k : ℤ) - 1) (by omega) s (2 * (k : ℤ) - 1) (by omega),
    show 2 * (k : ℤ) - 1 - ((k : ℤ) - 1) - 1 = (k : ℤ) - 1 by ring]

private theorem mhCount_eq_sum_choose_mul_dyck (L : ℕ) (h : ℤ) :
    mhCount L h =
      ∑ j ∈ Finset.range (L + 1), Nat.choose L j * mhDyckCount (L - j) h := by
  induction L generalizing h with
  | zero => simp [mhCount_zero, mhDyckCount_zero]
  | succ L ih =>
    rcases lt_or_ge h 0 with hneg | hh
    · simp [mhCount_of_neg hneg, mhDyckCount_of_neg hneg]
    have split := Finset.sum_choose_succ_mul (fun _ d => mhDyckCount d h) L
    simp only [Nat.cast_id] at split
    rw [split, mhCount_succ_of_nonneg hh, add_right_comm, ih, ih, ih, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
      mhDyckCount_succ_of_nonneg hh, mul_add]

private theorem mhDyckCount_eq_zero_of {d : ℕ} {h : ℤ} (hne : mhDyckCount d h ≠ 0) :
    0 ≤ h ∧ h ≤ (d : ℤ) ∧ ((d : ℤ) - h) % 2 = 0 := by
  induction d generalizing h with
  | zero =>
    rw [mhDyckCount_zero] at hne
    split_ifs at hne with hh
    · subst hh
      simp
    · exact absurd rfl hne
  | succ d ih =>
    by_cases hneg : h < 0
    · exact absurd (mhDyckCount_of_neg hneg) hne
    · push Not at hneg
      rw [mhDyckCount_succ_of_nonneg hneg] at hne
      have hcast : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
      by_cases h1 : mhDyckCount d (h - 1) = 0
      · have h2 : mhDyckCount d (h + 1) ≠ 0 := by
          intro hc
          apply hne
          omega
        obtain ⟨_, b2, b3⟩ := ih h2
        exact ⟨hneg, by omega, by omega⟩
      · obtain ⟨_, b2, b3⟩ := ih h1
        exact ⟨hneg, by omega, by omega⟩

private theorem mhDyckCount_eq_choose_sub (u v : ℕ) (hle : v ≤ u + 1) :
    ((mhDyckCount (u + v) ((u : ℤ) - (v : ℤ)) : ℕ) : ℤ) =
      (Nat.choose (u + v) u : ℤ) - (Nat.choose (u + v) (u + 1) : ℤ) := by
  induction u generalizing v with
  | zero => interval_cases v <;> simp [mhDyckCount]
  | succ u ihu =>
    induction v with
    | zero =>
      have h0 : mhDyckCount u ((u : ℤ) + 1 + 1) = 0 := by
        by_contra hc
        have := (mhDyckCount_eq_zero_of hc).2.1
        omega
      have h1 := ihu 0 (Nat.zero_le _)
      simp only [add_zero, Nat.cast_zero, sub_zero, Nat.choose_self, Nat.choose_succ_self] at h1 ⊢
      rw [mhDyckCount_succ_of_nonneg (by positivity), Nat.cast_succ, add_sub_cancel_right, h0,
        add_zero, h1]
    | succ v ihv =>
      rcases hle.eq_or_lt with hv | hv
      · obtain rfl : v = u + 1 := by omega
        rw [mhDyckCount_of_neg (by omega), show u + 1 + (u + 1 + 1) = 2 * (u + 1) + 1 by omega,
          Nat.choose_symm_half, sub_self, Nat.cast_zero]
      · have h1 := ihu (v + 1) (by omega)
        have h2 := ihv (by omega)
        rw [show u + 1 + (v + 1) = u + (v + 1) + 1 by omega,
          mhDyckCount_succ_of_nonneg (by omega), Nat.choose_succ_succ', Nat.choose_succ_succ',
          show ((u + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ) - 1 = (u : ℤ) - ((v + 1 : ℕ) : ℤ) by omega,
          show ((u + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ) + 1 = ((u + 1 : ℕ) : ℤ) - (v : ℤ) by omega]
        rw [show u + 1 + v = u + (v + 1) by omega] at h2
        push_cast at h1 h2 ⊢
        linarith

private theorem mh_sum_mhCount_eq_sum_choose (n : ℕ) (h : ℤ) (hne : h ≠ 0) :
    (∑ L ∈ Finset.range n, mhCount L h) =
      ∑ j ∈ Finset.range (n + 1), Nat.choose n j * mhDyckCount (n - 1 - j) h := by
  induction n with
  | zero => simp [mhDyckCount_zero, hne]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, mhCount_eq_sum_choose_mul_dyck, add_comm]
    simpa only [Nat.cast_id, Nat.sub_right_comm _ _ 1, Nat.add_sub_cancel] using
      (Finset.sum_choose_succ_mul (fun _ d => mhDyckCount (d - 1) h) n).symm

private theorem mhDyckCount_odd_eq_wanted_term (n j k : ℕ) (hk : 1 ≤ k) :
    ((mhDyckCount (n - 1 - j) (2 * (k : ℤ) - 1) : ℕ) : ℚ) =
      (if j + 2 * k ≤ n ∧ j % 2 = n % 2 then
        (((4 * k : ℕ) : ℚ) / ((n - j + 2 * k : ℕ) : ℚ)) *
          (Nat.choose (n - j - 1) ((n - j) / 2 + k - 1) : ℚ)
       else 0) := by
  by_cases hcond : j + 2 * k ≤ n ∧ j % 2 = n % 2
  · obtain ⟨t, rfl⟩ : ∃ t, n = j + 2 * (k + t) := ⟨(n - j) / 2 - k, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * k + t := ⟨2 * k + t - 1, by omega⟩
    have hD := mhDyckCount_eq_choose_sub a t (by omega)
    have hC := Nat.choose_succ_right_eq (a + t) a
    rw [Nat.add_sub_cancel_left] at hC
    rw [ite_eq_left hcond, show j + 2 * (k + t) - 1 - j = a + t by omega,
      show j + 2 * (k + t) - j - 1 = a + t by omega,
      show (j + 2 * (k + t) - j) / 2 + k - 1 = a by omega,
      show j + 2 * (k + t) - j + 2 * k = 2 * (a + 1) by omega,
      show 2 * (k : ℤ) - 1 = (a : ℤ) - (t : ℤ) by omega, div_mul_eq_mul_div,
      eq_div_iff (by positivity)]
    qify at hD hC ha
    rw [hD]
    push_cast
    linear_combination (-2) * hC + 2 * ((a + t).choose a : ℚ) * ha
  · rw [ite_eq_right hcond, Nat.cast_eq_zero]
    by_contra hc
    obtain ⟨_, c2, c3⟩ := mhDyckCount_eq_zero_of hc
    exact hcond (by omega)

/--
**Humps and peaks at a given height in Motzkin paths.** Let $n \ge 2$ and $k \ge 1$. A Motzkin
path of length $n$ is a sequence of $n$ steps, each up ($+1$), flat ($0$) or down ($-1$), whose
partial sums are all nonnegative and whose total is $0$. A hump at height $k$ of such a path is
a pair of positions $i < j$ such that step $i$ is up, step $j$ is down, every step strictly
between them is flat, and the sum of the steps up to and including step $i$ equals $k$; a peak
at height $k$ is such a hump with $j = i + 1$. Let $H_{n,k}$ be the number of pairs consisting
of a Motzkin path of length $n$ and a hump at height $k$ of it, and let $P_{n,k}$ be the same
count for peaks. Then, as rational numbers,

$$H_{n,k} = \sum_{j} \frac{4k}{n - j + 2k} \binom{n}{j} \binom{n - j - 1}{(n - j)/2 + k - 1}$$

and

$$P_{n,k} = \sum_{j} \frac{4k}{n - j + 2k} \binom{n - 1}{j} \binom{n - j - 1}{(n - j)/2 + k - 1},$$

where both sums run over the integers $0 \le j \le n - 2k$ with $j \equiv n \pmod 2$.

Proves `Wanted` entry `motzkin_hump_peak_height_distribution`.

Source: Xiaomei Chen, "Humps in Motzkin Paths and Standard Young Tableaux in a $(2,1)$-Hook",
Journal of Integer Sequences 28 (2025), Article 25.8.1, Theorem `thm:22`, lines 147-156,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Chen/chen36.tex>.
-/
public theorem motzkin_hump_peak_height_distribution
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let step : Fin 3 → ℤ := fun s => (s.val : ℤ) - 1
    let IsMotzkin : (Fin n → Fin 3) → Prop := fun p =>
      (∀ m : ℕ, m ≤ n →
        0 ≤ ∑ i : Fin n, if i.val < m then step (p i) else 0) ∧
      ∑ i : Fin n, step (p i) = 0
    let IsHump : (Fin n → Fin 3) → Fin n → Fin n → Prop := fun p i j =>
      i.val < j.val ∧
      step (p i) = 1 ∧
      step (p j) = -1 ∧
      (∀ r : Fin n, i.val < r.val → r.val < j.val → step (p r) = 0) ∧
      (∑ r : Fin n, if r.val ≤ i.val then step (p r) else 0) = (k : ℤ)
    let IsPeak : (Fin n → Fin 3) → Fin n → Fin n → Prop := fun p i j =>
      IsHump p i j ∧ j.val = i.val + 1
    let Hnk := @Fintype.card
      {q : (Fin n → Fin 3) × Fin n × Fin n //
        IsMotzkin q.1 ∧ IsHump q.1 q.2.1 q.2.2}
      (Fintype.ofFinite _)
    let Pnk := @Fintype.card
      {q : (Fin n → Fin 3) × Fin n × Fin n //
        IsMotzkin q.1 ∧ IsPeak q.1 q.2.1 q.2.2}
      (Fintype.ofFinite _)
    (Hnk : ℚ) =
        (∑ j ∈ Finset.range (n + 1),
          if j + 2 * k ≤ n ∧ j % 2 = n % 2 then
            (((4 * k : ℕ) : ℚ) / ((n - j + 2 * k : ℕ) : ℚ)) *
              (Nat.choose n j : ℚ) *
              (Nat.choose (n - j - 1) ((n - j) / 2 + k - 1) : ℚ)
          else 0) ∧
      (Pnk : ℚ) =
        (∑ j ∈ Finset.range (n + 1),
          if j + 2 * k ≤ n ∧ j % 2 = n % 2 then
            (((4 * k : ℕ) : ℚ) / ((n - j + 2 * k : ℕ) : ℚ)) *
              (Nat.choose (n - 1) j : ℚ) *
              (Nat.choose (n - j - 1) ((n - j) / 2 + k - 1) : ℚ)
          else 0) := by
  intro step IsMotzkin IsHump IsPeak Hnk Pnk
  unfold Hnk Pnk
  simp only [Fintype.card_eq_nat_card]
  change (((Nat.card {q : (Fin n → Fin 3) × Fin n × Fin n //
      mhIsMotzkin n q.1 ∧ mhIsHump n k q.1 q.2.1 q.2.2} : ℕ)) : ℚ) = _ ∧
    (((Nat.card {q : (Fin n → Fin 3) × Fin n × Fin n //
      mhIsMotzkin n q.1 ∧ mhIsPeak n k q.1 q.2.1 q.2.2} : ℕ)) : ℚ) = _
  have hterms (N : ℕ) : ((∑ j ∈ Finset.range (n + 1),
        Nat.choose N j * mhDyckCount (n - 1 - j) (2 * (k : ℤ) - 1) : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        if j + 2 * k ≤ n ∧ j % 2 = n % 2 then
          (((4 * k : ℕ) : ℚ) / ((n - j + 2 * k : ℕ) : ℚ)) * (Nat.choose N j : ℚ) *
            (Nat.choose (n - j - 1) ((n - j) / 2 + k - 1) : ℚ)
        else 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, mhDyckCount_odd_eq_wanted_term n j k hk]
    split_ifs <;> ring
  have hpeaks : mhCount (n - 1) (2 * (k : ℤ) - 1) = ∑ j ∈ Finset.range (n + 1),
      Nat.choose (n - 1) j * mhDyckCount (n - 1 - j) (2 * (k : ℤ) - 1) := by
    rw [mhCount_eq_sum_choose_mul_dyck, Nat.sub_add_cancel (by omega), Finset.sum_range_succ _ n,
      Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
  rw [mh_card_humps_eq_sum, mh_card_peaks_eq_sum, mh_hump_sum_eq hn hk, mh_peak_sum_eq hn hk,
    mh_sum_mhCount_eq_sum_choose n _ (by omega), hpeaks]
  exact ⟨hterms n, hterms (n - 1)⟩

namespace sytHookCount_add_eq_humpCount_sub

/-- The number of length-`n` walks between two given nonnegative heights, using Motzkin steps. -/
public def walkCount : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, 0 => walkCount n a 0 + walkCount n a 1
  | n + 1, a, b + 1 => walkCount n a b + walkCount n a (b + 1) + walkCount n a (b + 2)

private theorem walkCount_from_zero (n b : ℕ) : walkCount n 0 b = mhCount n b := by
  induction n generalizing b with
  | zero => simp [walkCount, mhCount, eq_comm]
  | succ n ih =>
    cases b with
    | zero =>
      rw [walkCount, ih, ih, mhCount_succ_of_nonneg (by simp)]
      simp [mhCount_of_neg]
    | succ b =>
      rw [walkCount, ih, ih, ih, mhCount_succ_of_nonneg (by positivity)]
      push_cast
      ring_nf

/-- Increasing the path length by one contributes one marked hump for each nonnegative
prefix ending at height `2 * k - 1`. -/
public theorem humpCount_succ (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    motzkinHumpCount (n + 1) k = motzkinHumpCount n k + walkCount n 0 (2 * k - 1) := by
  have card_humps (m : ℕ) (hm : 2 ≤ m) :
      motzkinHumpCount m k = ∑ l ∈ Finset.range m, mhCount l (2 * (k : ℤ) - 1) := by
    unfold motzkinHumpCount
    rw [Fintype.card_eq_nat_card]
    exact (mh_card_humps_eq_sum m k).trans (mh_hump_sum_eq hm hk)
  rw [card_humps _ (by omega), card_humps _ hn, Finset.sum_range_succ, walkCount_from_zero]
  congr 2
  omega

end sytHookCount_add_eq_humpCount_sub

end MetaMathlibExt
