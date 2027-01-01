/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.Strips.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum

/-!
# The Chinese rings puzzle as a planning task: the lengths of its shortest plans

How long are the plans of a planning task with few operators? The Chinese rings puzzle with $n$
rings is a STRIPS task with $n$ atoms, "ring $k$ is on", and $2n$ operators: a ring that is off can
be put on and a ring that is on can be taken off, ring $0$ at any time, and ring $k \ge 1$ only when
ring $k - 1$ is on and rings $0, \dots, k - 2$ are off. Let the Gray rank of a set $s$ of rings that
are on be $R(s) = \sum_{i < n} 2^i \cdot (|\{j \in s : j \ge i\}| \bmod 2)$. For every $n$ and all
states $s$ and $t$, every plan from $s$ to $t$ has at least $|R(s) - R(t)|$ steps, and some plan has
exactly $|R(s) - R(t)|$ steps; in particular every state is reachable from every state. The rank of
the state with all rings on is $\lfloor 2^{n+1}/3 \rfloor$ and that of the state with all rings off
is $0$, so the shortest plans from all on to all off have $\lfloor 2^{n+1}/3 \rfloor$ steps, which
is $341$ for the $9$ rings of the puzzle.

**Setting.** A plan is a list of operators of the task, executed in turn; every operator must be
applicable when it fires (the strict execution of STRIPS plans). A state is the set of rings that
are on; the initial state has every ring on, and a goal state has every ring off.

* `ringOp`, `chineseRings`: the operators and the task.
* `grayRank`: the Gray rank $R(s)$ of a state.
* `chineseRings_plans`: for every $n$ and all states $s$ and $t$, every plan from $s$ to $t$ has at
  least $|R(s) - R(t)|$ steps, and some plan has exactly $|R(s) - R(t)|$ steps.
* `grayRank_univ`: for every $n$, $R(\text{all on}) = \lfloor 2^{n+1}/3 \rfloor$ and
  $R(\text{all off}) = 0$.
* `chineseRings_all_off`: for every $n$, every plan from the initial state to a goal state has at
  least $\lfloor 2^{n+1}/3 \rfloor$ steps, and some such plan has exactly
  $\lfloor 2^{n+1}/3 \rfloor$ steps.

## References

* L. Gros, *Théorie du baguenodier*, Aimé Vingtrinier, Lyon (1872).
* F. Gray, *Pulse code communication*, US Patent 2,632,058 (1953).
* T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial
  Intelligence 69 (1994).
-/

@[expose] public section

namespace Cslib.Planning.Strips.ChineseRings

/-- **The operator that puts ring $k$ on ($b$ true) or takes it off ($b$ false).** For rings
$0, \dots, n - 1$ and a ring $k$, the STRIPS operator with these preconditions and effects:

* positive preconditions: ring $k - 1$, when $k \ge 1$, and, to take ring $k$ off, ring $k$ itself;
* negative preconditions: rings $0, \dots, k - 2$, when $k \ge 2$, and, to put ring $k$ on, ring $k$
  itself;
* added atoms: ring $k$ to put it on, none to take it off;
* deleted atoms: none to put ring $k$ on, ring $k$ to take it off.

So a ring that is off can be put on and a ring that is on can be taken off, ring $0$ at any time and
ring $k \ge 1$ only when ring $k - 1$ is on and rings $0, \dots, k - 2$ are off.

Source: the moves of the Chinese rings puzzle, the subject of L. Gros, *Théorie du baguenodier*,
Aimé Vingtrinier, Lyon (1872), written here as STRIPS operators in the form of T. Bylander, *The
computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994). -/
def ringOp {n : ℕ} (k : Fin n) (b : Bool) : Operator (Fin n) where
  prePos := (if b then ∅ else {k}) ∪ Finset.univ.filter (fun j : Fin n => j.1 + 1 = k.1)
  preNeg := (if b then {k} else ∅) ∪ Finset.univ.filter (fun j : Fin n => j.1 + 1 < k.1)
  add := if b then {k} else ∅
  del := if b then ∅ else {k}

/-- **The Chinese rings puzzle with $n$ rings as a STRIPS task.** For a natural number $n$, the task
with the atoms $0, \dots, n - 1$, ring $k$ being on when atom $k$ is true, the operators that put
each ring on and take it off (a ring that is off can be put on and a ring that is on can be taken
off, ring $0$ at any time, and ring $k \ge 1$ only when ring $k - 1$ is on and rings
$0, \dots, k - 2$ are off), the initial state with every ring on, and the goal of every ring off.
For $n = 0$ the task has no atom and no operator, and its initial state is a goal state.

Source: the puzzle of L. Gros, *Théorie du baguenodier*, Aimé Vingtrinier, Lyon (1872), written here
as a task in the form of T. Bylander, *The computational complexity of propositional STRIPS
planning*, Artificial Intelligence 69 (1994). -/
def chineseRings (n : ℕ) : Task (Fin n) where
  init := Finset.univ
  goalPos := ∅
  goalNeg := Finset.univ
  ops := (List.finRange n).flatMap fun q => [ringOp q true, ringOp q false]

/-- **The Gray rank of a state.** For a set $s$ of rings among $0, \dots, n - 1$,
$$
R(s) = \sum_{i < n} 2^i \cdot (|\{j \in s : j \ge i\}| \bmod 2),
$$
the number whose binary digit $i$ is the parity of the number of rings of $s$ at index $i$ and
above. It is $0$ for the empty set and for $n = 0$.

Source: the inverse of the reflected binary code of F. Gray, *Pulse code communication*, US Patent
2,632,058 (1953), written here for sets of rings. -/
def grayRank {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ q ∈ Finset.range n, 2 ^ q * ((s.filter fun j : Fin n => q ≤ j.1).card % 2)

/-! ### Suffix counts and toggles -/

variable {n : ℕ}

-- The number of rings of `s` at index `q` and above.
private def cnt (s : Finset (Fin n)) (q : ℕ) : ℕ := (s.filter fun j : Fin n => q ≤ j.1).card

-- The rank written with the counts.
private theorem grayRank_eq (s : Finset (Fin n)) :
    grayRank s = ∑ q ∈ Finset.range n, 2 ^ q * (cnt s q % 2) := rfl

-- Going down one index adds the ring at that index.
private theorem cnt_succ (s : Finset (Fin n)) (q : ℕ) (hi : q < n) :
    cnt s q = cnt s (q + 1) + if (⟨q, hi⟩ : Fin n) ∈ s then 1 else 0 := by
  unfold cnt
  have hsplit : (s.filter fun j : Fin n => q ≤ j.1) =
      (s.filter fun j : Fin n => q + 1 ≤ j.1) ∪ (s.filter fun j : Fin n => j = ⟨q, hi⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff]
    by_cases hj : j ∈ s <;> simp only [hj, true_and, false_and, or_false]
    omega
  have hdisj : Disjoint (s.filter fun j : Fin n => q + 1 ≤ j.1)
      (s.filter fun j : Fin n => j = ⟨q, hi⟩) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h2] at h1
    simp at h1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.filter_eq' s]
  split_ifs <;> simp

-- No ring at index `n` or above.
private theorem cnt_of_le (s : Finset (Fin n)) {q : ℕ} (hi : n ≤ q) : cnt s q = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have := j.2
  omega

-- Toggling ring `m` is the symmetric difference with `{m}`: erase `m` if on, insert it if off.
private theorem symmDiff_singleton (s : Finset (Fin n)) (m : Fin n) :
    symmDiff s {m} = if m ∈ s then s.erase m else insert m s := by
  ext j
  by_cases hm : m ∈ s <;> by_cases hj : j = m <;> simp [Finset.mem_symmDiff, hm, hj]

-- Toggling ring `m` keeps every other ring.
private theorem mem_tog (s : Finset (Fin n)) (m j : Fin n) (hj : j ≠ m) :
    j ∈ symmDiff s {m} ↔ j ∈ s := by
  simp [Finset.mem_symmDiff, hj]

-- Toggling ring `m` flips the parity of the counts at indices up to `m`, and keeps the others.
private theorem cnt_tog (s : Finset (Fin n)) (m : Fin n) (q : ℕ) :
    cnt (symmDiff s {m}) q % 2 = if q ≤ m.1 then 1 - cnt s q % 2 else cnt s q % 2 := by
  unfold cnt
  rw [symmDiff_singleton]
  by_cases hm : m ∈ s
  · rw [ite_eq_left hm, Finset.filter_erase]
    split_ifs with hi
    · have hmem : m ∈ s.filter fun j : Fin n => q ≤ j.1 := Finset.mem_filter.2 ⟨hm, hi⟩
      have hpos := Finset.card_pos.2 ⟨m, hmem⟩
      rw [Finset.card_erase_of_mem hmem]
      omega
    · rw [Finset.erase_eq_of_notMem (by simp [hi])]
  · rw [ite_eq_right hm, Finset.filter_insert]
    split_ifs with hi
    · rw [Finset.card_insert_of_notMem (by simp [hm])]
      omega
    · rfl

/-! ### Legal toggles -/

-- Ring `m` may be toggled: ring `0` always; for `m > 0`, ring `m - 1` is on and all rings below it
-- are off.
private def Legal (s : Finset (Fin n)) (m : Fin n) : Prop :=
  (∀ j : Fin n, j.1 + 1 = m.1 → j ∈ s) ∧ ∀ j : Fin n, j.1 + 1 < m.1 → j ∉ s

-- A legal toggle at `m` stays legal after it, since only ring `m` changes.
private theorem legal_tog {s : Finset (Fin n)} {m : Fin n} (h : Legal s m) :
    Legal (symmDiff s {m}) m := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [mem_tog s m j (fun e => by rw [e] at hj; omega)]
    exact h.1 j hj
  · rw [mem_tog s m j (fun e => by rw [e] at hj; omega)]
    exact h.2 j hj

-- Under a legal toggle at `m`, every count below `m` is the count at `m` plus one.
private theorem cnt_below {s : Finset (Fin n)} {m : Fin n} (h : Legal s m) :
    ∀ k q, q + k + 1 = m.1 → cnt s q = cnt s m.1 + 1 := by
  intro k
  induction k with
  | zero =>
    intro q hi
    have him : q < n := by have := m.2; omega
    rw [cnt_succ s q him, ite_eq_left (h.1 ⟨q, him⟩ (by simp; omega)), show q + 1 = m.1 by omega]
  | succ k ih =>
    intro q hi
    have him : q < n := by have := m.2; omega
    rw [cnt_succ s q him, ite_eq_right (h.2 ⟨q, him⟩ (by simp; omega)), ih (q + 1) (by omega)]

-- `∑_{i < m} 2^i + 1 = 2^m`.
private theorem sum_two_pow (m : ℕ) : ∑ q ∈ Finset.range m, 2 ^ q + 1 = 2 ^ m := by
  simpa using geom_sum_mul_add (1 : ℕ) m

-- A legal toggle at `m` moves the rank by one: down when the parity at `m` is odd, up otherwise.
private theorem grayRank_tog {s : Finset (Fin n)} {m : Fin n} (h : Legal s m) :
    (cnt s m.1 % 2 = 1 → grayRank (symmDiff s {m}) + 1 = grayRank s) ∧
    (cnt s m.1 % 2 = 0 → grayRank (symmDiff s {m}) = grayRank s + 1) := by
  set b := cnt s m.1 % 2 with hb
  have hlow : ∀ q ∈ Finset.range m.1, cnt s q % 2 = 1 - b := fun q hi => by
    rw [Finset.mem_range] at hi
    rw [cnt_below h (m.1 - 1 - q) q (by omega)]
    omega
  have hlow' : ∀ q ∈ Finset.range m.1, cnt (symmDiff s {m}) q % 2 = b := fun q hi => by
    rw [cnt_tog, ite_eq_left (Finset.mem_range.1 hi).le, hlow q hi]
    omega
  have hm' : cnt (symmDiff s {m}) m.1 % 2 = 1 - b := by rw [cnt_tog, ite_eq_left le_rfl]
  have hhigh : ∀ q ∈ Finset.Ico (m.1 + 1) n, cnt (symmDiff s {m}) q % 2 = cnt s q % 2 :=
    fun q hi => by
      rw [cnt_tog, ite_eq_right (by simp at hi; omega)]
  have hsplit : ∀ t : Finset (Fin n), grayRank t = ∑ q ∈ Finset.range m.1, 2 ^ q * (cnt t q % 2) +
      2 ^ m.1 * (cnt t m.1 % 2) + ∑ q ∈ Finset.Ico (m.1 + 1) n, 2 ^ q * (cnt t q % 2) := fun t => by
    rw [grayRank_eq, ← Finset.sum_range_add_sum_Ico _ (show m.1 + 1 ≤ n from m.2),
      Finset.sum_range_succ]
  have hT : ∑ q ∈ Finset.Ico (m.1 + 1) n, 2 ^ q * (cnt (symmDiff s {m}) q % 2) =
      ∑ q ∈ Finset.Ico (m.1 + 1) n, 2 ^ q * (cnt s q % 2) :=
    Finset.sum_congr rfl fun q hi => by rw [hhigh q hi]
  have hA : ∑ q ∈ Finset.range m.1, 2 ^ q * (cnt s q % 2) =
      (∑ q ∈ Finset.range m.1, 2 ^ q) * (1 - b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q hi => by rw [hlow q hi]
  have hA' : ∑ q ∈ Finset.range m.1, 2 ^ q * (cnt (symmDiff s {m}) q % 2) =
      (∑ q ∈ Finset.range m.1, 2 ^ q) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q hi => by rw [hlow' q hi]
  have hgeom := sum_two_pow m.1
  rw [hsplit s, hsplit (symmDiff s {m}), hT, hA, hA', hm', ← hb]
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · rw [h1]
    simp only [Nat.sub_self, mul_zero, zero_add, mul_one]
    omega
  · rw [h0]
    simp only [Nat.sub_zero, mul_zero, zero_add, mul_one, add_zero]
    omega

/-! ### Operators as legal toggles -/

-- Both operators of every ring belong to the task.
private theorem mem_ops (m : Fin n) (b : Bool) : ringOp m b ∈ (chineseRings n).ops := by
  simp only [chineseRings, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨m, by cases b <;> simp⟩

-- A legal toggle is performed by an applicable operator of the task.
private theorem exists_op {s : Finset (Fin n)} {m : Fin n} (h : Legal s m) :
    ∃ op ∈ (chineseRings n).ops, op.applicable s ∧ op.apply s = symmDiff s {m} := by
  by_cases hm : m ∈ s
  · refine ⟨ringOp m false, mem_ops m false, ⟨fun j hj => ?_, ?_⟩, ?_⟩
    · simp only [ringOp, Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with rfl | hj
      · exact hm
      · exact h.1 j hj
    · rw [Finset.disjoint_left]
      intro j hj
      simp only [ringOp, Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      exact h.2 j hj
    · simp only [Operator.apply, ringOp, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
        symmDiff_singleton, hm]
      rw [Finset.sdiff_singleton_eq_erase]
  · refine ⟨ringOp m true, mem_ops m true, ⟨fun j hj => ?_, ?_⟩, ?_⟩
    · simp only [ringOp, ↓reduceIte, Finset.empty_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj
      exact h.1 j hj
    · rw [Finset.disjoint_left]
      intro j hj
      simp only [ringOp, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      rcases hj with rfl | hj
      · exact hm
      · exact h.2 j hj
    · simp only [Operator.apply, ringOp, ↓reduceIte, Finset.sdiff_empty, symmDiff_singleton, hm]
      rw [Finset.union_comm, Finset.insert_eq]

-- Every applicable operator of the task performs a legal toggle.
private theorem legal_of_op {s : Finset (Fin n)} {op : Operator (Fin n)}
    (hop : op ∈ (chineseRings n).ops) (happ : op.applicable s) :
    ∃ m, Legal s m ∧ op.apply s = symmDiff s {m} := by
  simp only [chineseRings, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hop
  obtain ⟨m, rfl | rfl⟩ := hop
  · have hm : m ∉ s := Finset.disjoint_left.1 happ.2 (by simp [ringOp])
    refine ⟨m, ⟨fun j hj => happ.1 (by simp [ringOp, hj]), fun j hj hjs =>
      Finset.disjoint_left.1 happ.2 (by simp [ringOp, hj]) hjs⟩, ?_⟩
    simp only [Operator.apply, ringOp, ↓reduceIte, Finset.sdiff_empty, symmDiff_singleton, hm]
    rw [Finset.union_comm, Finset.insert_eq]
  · have hm : m ∈ s := happ.1 (by simp [ringOp])
    refine ⟨m, ⟨fun j hj => happ.1 (by simp [ringOp, hj]), fun j hj hjs =>
      Finset.disjoint_left.1 happ.2 (by simp [ringOp, hj]) hjs⟩, ?_⟩
    simp only [Operator.apply, ringOp, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
      symmDiff_singleton, hm]
    rw [Finset.sdiff_singleton_eq_erase]

-- Every executable plan moves the rank by at most one per step.
private theorem natAbs_le_length {s t : Finset (Fin n)} {plan : List (Operator (Fin n))}
    (h : (chineseRings n).Executes s plan t) :
    ((grayRank s : ℤ) - grayRank t).natAbs ≤ plan.length := by
  induction h with
  | nil => simp
  | @cons s₀ s' op plan hmem happ _ ih =>
    obtain ⟨m, hl, happly⟩ := legal_of_op hmem happ
    rw [happly] at ih
    obtain ⟨h1, h0⟩ := grayRank_tog hl
    simp only [List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one (cnt s₀ m.1) with hb | hb
    · have := h0 hb
      omega
    · have := h1 hb
      omega

/-! ### Plans of the least length -/

-- A state with a positive rank has a legal toggle that lowers the rank.
private theorem exists_lower {s : Finset (Fin n)} (hs : grayRank s ≠ 0) :
    ∃ m, Legal s m ∧ cnt s m.1 % 2 = 1 := by
  have hex : ∃ q, q < n ∧ cnt s q % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    apply hs
    rw [grayRank_eq]
    refine Finset.sum_eq_zero fun q hi => ?_
    have := hcon q (Finset.mem_range.1 hi)
    have : cnt s q % 2 = 0 := by omega
    rw [this, mul_zero]
  obtain ⟨k, ⟨hkn, hk1⟩, hmin⟩ : ∃ k, (k < n ∧ cnt s k % 2 = 1) ∧ ∀ q < k, cnt s q % 2 = 0 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun q hi => ?_⟩
    have := Nat.find_min hex hi
    push Not at this
    have := this (by have := (Nat.find_spec hex).1; omega)
    omega
  refine ⟨⟨k, hkn⟩, ⟨fun j hj => ?_, fun j hj hjs => ?_⟩, hk1⟩
  · have h1 := cnt_succ s j.1 j.2
    have h2 := hmin j.1 (by simp at hj; omega)
    simp only at hj
    rw [show j.1 + 1 = k by omega] at h1
    by_contra hjs
    rw [ite_eq_right (by simpa using hjs)] at h1
    omega
  · have h1 := cnt_succ s j.1 j.2
    have h2 := hmin j.1 (by simp at hj; omega)
    have h3 := hmin (j.1 + 1) (by simp at hj; omega)
    rw [ite_eq_left (by simpa using hjs)] at h1
    omega

-- A sum of powers of two with digits `d i` is the number with these binary digits.
private theorem sum_eq_ofDigits (d : ℕ → ℕ) :
    ∀ m, ∑ q ∈ Finset.range m, 2 ^ q * d q = Nat.ofDigits 2 ((List.range m).map d) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, Nat.ofDigits_append]
    simp [Nat.ofDigits_singleton]

-- The rank determines the parities of the counts.
private theorem bits_eq_of_sum_eq (m : ℕ) (b c : ℕ → ℕ) (hb : ∀ q, b q < 2) (hc : ∀ q, c q < 2)
    (hsum : ∑ q ∈ Finset.range m, 2 ^ q * b q = ∑ q ∈ Finset.range m, 2 ^ q * c q) :
    ∀ q < m, b q = c q := by
  rw [sum_eq_ofDigits, sum_eq_ofDigits] at hsum
  have h := Nat.ofDigits_inj_of_len_eq Nat.one_lt_two (by simp) (by simpa using fun q _ => hb q)
    (by simpa using fun q _ => hc q) hsum
  intro q hi
  exact List.map_inj_left.1 h q (List.mem_range.2 hi)

-- The rank is injective on states.
private theorem eq_of_grayRank_eq {s t : Finset (Fin n)} (h : grayRank s = grayRank t) :
    s = t := by
  have hbits := bits_eq_of_sum_eq n (fun q => cnt s q % 2) (fun q => cnt t q % 2)
    (fun q => Nat.mod_lt _ Nat.zero_lt_two) (fun q => Nat.mod_lt _ Nat.zero_lt_two) h
  have hall : ∀ q, cnt s q % 2 = cnt t q % 2 := fun q => by
    rcases Nat.lt_or_ge q n with hi | hi
    · exact hbits q hi
    · rw [cnt_of_le s hi, cnt_of_le t hi]
  ext j
  have hs := cnt_succ s j.1 j.2
  have ht := cnt_succ t j.1 j.2
  have h1 := hall j.1
  have h2 := hall (j.1 + 1)
  by_cases hjs : j ∈ s <;> by_cases hjt : j ∈ t
  · simp [hjs, hjt]
  · rw [ite_eq_left (by simpa using hjs)] at hs
    rw [ite_eq_right (by simpa using hjt)] at ht
    omega
  · rw [ite_eq_right (by simpa using hjs)] at hs
    rw [ite_eq_left (by simpa using hjt)] at ht
    omega
  · simp [hjs, hjt]

-- From every state there is a plan of `d` steps to every state of rank `d` less.
private theorem exists_plan_down (t : Finset (Fin n)) :
    ∀ d (s : Finset (Fin n)), grayRank t + d = grayRank s →
      ∃ plan, (chineseRings n).Executes s plan t ∧ plan.length = d := by
  intro d
  induction d with
  | zero =>
    intro s hs
    rw [eq_of_grayRank_eq (show grayRank s = grayRank t by omega)]
    exact ⟨[], Task.Executes.nil, rfl⟩
  | succ d ih =>
    intro s hs
    obtain ⟨m, hl, hb⟩ := exists_lower (s := s) (by omega)
    have hdown := (grayRank_tog hl).1 hb
    obtain ⟨op, hmem, happ, happly⟩ := exists_op hl
    obtain ⟨plan, hplan, hlen⟩ := ih (symmDiff s {m}) (by omega)
    refine ⟨op :: plan, Task.Executes.cons hmem happ (happly ▸ hplan), by simp [hlen]⟩

-- Every executable plan can be undone by a plan of the same length.
private theorem exists_plan_back {s t : Finset (Fin n)} {plan : List (Operator (Fin n))}
    (h : (chineseRings n).Executes s plan t) :
    ∃ plan', (chineseRings n).Executes t plan' s ∧ plan'.length = plan.length := by
  induction h with
  | nil => exact ⟨[], Task.Executes.nil, rfl⟩
  | @cons s₀ s' op plan hmem happ _ ih =>
    obtain ⟨m, hl, happly⟩ := legal_of_op hmem happ
    obtain ⟨plan', hplan', hlen⟩ := ih
    obtain ⟨op', hmem', happ', happly'⟩ := exists_op (legal_tog hl)
    rw [symmDiff_symmDiff_cancel_right] at happly'
    refine ⟨plan' ++ [op'], ?_, by simp [hlen]⟩
    rw [Task.executes_iff_mtr] at hplan' ⊢
    rw [happly] at hplan'
    have hstep : (chineseRings n).toLTS.Tr (symmDiff s₀ {m}) op' s₀ := ⟨hmem', happ', happly'.symm⟩
    exact LTS.MTr.comp _ hplan' (LTS.MTr.single _ hstep)

/-- **In the Chinese rings task with $n$ rings, where a ring that is off can be put on and a ring
that is on can be taken off, ring $0$ at any time, and ring $k \ge 1$ only when ring $k - 1$ is on
and rings $0, \dots, k - 2$ are off, every plan from a state $s$ to a state $t$ has at least
$|R(s) - R(t)|$ steps, and some plan has exactly $|R(s) - R(t)|$ steps.** For every natural number
$n$ and all sets $s$ and $t$ of rings that are on, where
$R(s) = \sum_{i < n} 2^i \cdot (|\{j \in s : j \ge i\}| \bmod 2)$ is the Gray rank:

1. every list of operators of the task that can be executed from $s$, each operator applicable when
   it fires, and ends at $t$ has at least $|R(s) - R(t)|$ operators;
2. some such list ends at $t$ and has exactly $|R(s) - R(t)|$ operators.

Source: the numbering of the positions of the puzzle that the Gray rank gives is in L. Gros,
*Théorie du baguenodier*, Aimé Vingtrinier, Lyon (1872); the Gray rank is the inverse of the code of
F. Gray, *Pulse code communication*, US Patent 2,632,058 (1953). Derived here: this statement for
the STRIPS task, with its proof. -/
theorem chineseRings_plans (n : ℕ) (s t : Finset (Fin n)) :
    (∀ plan, (chineseRings n).Executes s plan t →
      ((grayRank s : ℤ) - grayRank t).natAbs ≤ plan.length) ∧
    ∃ plan, (chineseRings n).Executes s plan t ∧
      plan.length = ((grayRank s : ℤ) - grayRank t).natAbs := by
  refine ⟨fun plan h => natAbs_le_length h, ?_⟩
  rcases le_total (grayRank t) (grayRank s) with h | h
  · obtain ⟨plan, hp, hl⟩ := exists_plan_down t (grayRank s - grayRank t) s (by omega)
    exact ⟨plan, hp, by rw [hl]; omega⟩
  · obtain ⟨plan, hp, hl⟩ := exists_plan_down s (grayRank t - grayRank s) t (by omega)
    obtain ⟨plan', hp', hl'⟩ := exists_plan_back hp
    exact ⟨plan', hp', by rw [hl', hl]; omega⟩

-- The full state has `n - q` rings at index `q` and above.
private theorem cnt_univ : ∀ k q, q + k = n → cnt (Finset.univ : Finset (Fin n)) q = k := by
  intro k
  induction k with
  | zero => intro q hi; exact cnt_of_le _ (by omega)
  | succ k ih =>
    intro q hi
    rw [cnt_succ _ q (by omega), ih (q + 1) (by omega), ite_eq_left (Finset.mem_univ _)]

-- `∑_{i<n} 2^i ((n - i) mod 2) = ⌊2^{n+1}/3⌋`.
private theorem sum_alternate (n : ℕ) :
    3 * ∑ q ∈ Finset.range n, 2 ^ q * ((n - q) % 2) + (if n % 2 = 0 then 2 else 1) =
      2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ q ∈ Finset.range n, 2 ^ (q + 1) * ((n + 1 - (q + 1)) % 2) =
        2 * ∑ q ∈ Finset.range n, 2 ^ q * ((n - q) % 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [Nat.add_sub_add_right, pow_succ]; ring
    rw [hshift, pow_succ, ← ih]
    split_ifs <;> omega

/-- **For every $n$, the Gray rank of the state with all $n$ rings on is
$\lfloor 2^{n+1}/3 \rfloor$, and that of the state with all rings off is $0$.** For every natural
number $n$, $\sum_{i < n} 2^i \cdot ((n - i) \bmod 2) = \lfloor 2^{n+1}/3 \rfloor$, which is $0$ for
$n = 0$, and the Gray rank of the empty set of rings is $0$.

Source: in substance, the number of moves to take off $n$ rings is in L. Gros, *Théorie du
baguenodier*, Aimé Vingtrinier, Lyon (1872). Derived here: this statement, with its proof. -/
theorem grayRank_univ (n : ℕ) :
    grayRank (Finset.univ : Finset (Fin n)) = 2 ^ (n + 1) / 3 ∧
      grayRank (∅ : Finset (Fin n)) = 0 := by
  refine ⟨?_, by simp [grayRank]⟩
  have h : grayRank (Finset.univ : Finset (Fin n)) = ∑ q ∈ Finset.range n, 2 ^ q * ((n - q) % 2) :=
    Finset.sum_congr rfl fun q hi => by
      rw [show (Finset.univ.filter fun j : Fin n => q ≤ j.1).card = cnt Finset.univ q from rfl,
        cnt_univ (n - q) q (by simp at hi; omega)]
  have h3 := sum_alternate n
  rw [h]
  split_ifs at h3 <;> omega

/-- **In the Chinese rings task with $n$ rings, where a ring that is off can be put on and a ring
that is on can be taken off, ring $0$ at any time, and ring $k \ge 1$ only when ring $k - 1$ is on
and rings $0, \dots, k - 2$ are off, the shortest plans from all rings on to all rings off have
$\lfloor 2^{n+1}/3 \rfloor$ steps.** For every natural number $n$:

1. every list of operators of the task that can be executed from the initial state, with every ring
   on, and ends at a goal state, with every ring off, has at least $\lfloor 2^{n+1}/3 \rfloor$
   operators;
2. some such list has exactly $\lfloor 2^{n+1}/3 \rfloor$ operators.

For $n = 0$ this number is $0$.

Source: in substance, the number of moves of the puzzle is in L. Gros, *Théorie du baguenodier*,
Aimé Vingtrinier, Lyon (1872). Derived here: this statement for the STRIPS task, with its proof. -/
theorem chineseRings_all_off (n : ℕ) :
    (∀ plan t, (chineseRings n).IsGoalState t →
      (chineseRings n).Executes (chineseRings n).init plan t → 2 ^ (n + 1) / 3 ≤ plan.length) ∧
    ∃ plan t, (chineseRings n).IsGoalState t ∧
      (chineseRings n).Executes (chineseRings n).init plan t ∧ plan.length = 2 ^ (n + 1) / 3 := by
  have hgoal : ∀ t : Finset (Fin n), (chineseRings n).IsGoalState t ↔ t = ∅ := fun t => by
    simp only [Task.IsGoalState, chineseRings, Finset.empty_subset, true_and]
    exact ⟨fun h => Finset.disjoint_self_iff_empty t |>.1 (h.mono_left (Finset.subset_univ t)),
      fun h => h ▸ Finset.disjoint_empty_right _⟩
  obtain ⟨hu, he⟩ := grayRank_univ n
  have hinit : (chineseRings n).init = Finset.univ := rfl
  refine ⟨fun plan t ht h => ?_, ?_⟩
  · rw [(hgoal t).1 ht] at h
    have := (chineseRings_plans n _ _).1 plan h
    rw [hinit, hu, he] at this
    omega
  · obtain ⟨plan, hp, hl⟩ := (chineseRings_plans n Finset.univ ∅).2
    refine ⟨plan, ∅, (hgoal ∅).2 rfl, hp, ?_⟩
    rw [hl, hu, he]
    omega

end Cslib.Planning.Strips.ChineseRings
