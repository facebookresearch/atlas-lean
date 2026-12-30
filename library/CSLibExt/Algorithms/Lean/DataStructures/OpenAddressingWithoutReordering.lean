/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Probability.ProductMeasure

/-!
# Open-addressing insertion without reordering

Keys `x₁, …, xₘ` are inserted one after another into an array of `n` slots, where `m = n - δn`
for a parameter `0 < δ < 1` such that `δn` is a positive integer. Each key `x` carries a probe
sequence `h₁(x), h₂(x), …` of slots, and the probe sequences of distinct keys are independent
draws from a distribution `P`. An insertion algorithm `𝒜` places each key into one of its probe
slots and never moves a key; the pair `(P, 𝒜)` is an open-addressed hash table without reordering
when, for every sequence of distinct keys, almost surely `𝒜` places each key into a slot that is
empty at that moment. The probe complexity of a key is the least `j` such that `hⱼ(x)` is its
slot, and its insertion time is the number of slot inspections `𝒜` makes while inserting it.

## Main definitions

* `Parameters` and `Parameters.numKeys`: the number `n` of slots, the parameter `δ` with `δn` a
  positive integer, and the number `m = n - δn` of keys.
* `probeLaw`: the product law `⊗_{x ∈ K} P` of the probe sequences of all keys.
* `SlotQuery` and `inspectionOracle`: inspecting a slot of an `OpenAddressing` table.
* `InsertionAlgorithm`: an online algorithm with a memory that inserts each key by an adaptive
  slot-inspection program (a `Cslib.FreeM` program) returning the index of the probe that
  receives the key.
* `InsertionAlgorithm.tableAfter` and `InsertionAlgorithm.slotOf`: the tables during the
  insertions and the slot that each key receives.
* `InsertionAlgorithm.PlacesInFreeSlots`: every key goes into a slot that is empty at that moment.
* `HashTable`: the pair `(P, 𝒜)` with an almost-sure placement guarantee.
* `FallibleHashTable`: insertion with a failure signal and a separate `FailureAtMost` bound.
* `InsertionAlgorithm.probeComplexity` and `InsertionAlgorithm.insertionTime`.

## Main results

* `Parameters.one_div_le_δ`: `1 / n ≤ δ`.
* `InsertionAlgorithm.placesInFreeSlots_iff_injective`: the keys go into slots that are empty at
  that moment if and only if they go into distinct slots.
* `InsertionAlgorithm.card_empty_tableAfter` and
  `InsertionAlgorithm.card_empty_tableAfter_numKeys`: when the keys go into empty slots, `n - k`
  slots are empty after `k ≤ m` insertions, so exactly `δn` are empty after the `m` insertions.
* `InsertionAlgorithm.tableAfter_get_probeComplexity`: when the keys go into empty slots, a key of
  probe complexity `j` stays in the slot `hⱼ(x)`, which its first `j` probes reach.

## Implementation notes

Slots are `Fin n = {0, …, n - 1}`, standing for `[n]`, and probe sequences are indexed from `0`,
as in `OpenAddressing`: `h x j` is `h_{j+1}(x)`. The key `x i`, for `i : Fin m`, is `x_{i+1}`.
Probe complexities are counted from `1`. Keys live in `Type`: an inspection answers with a key, and
`Cslib.FreeM.eval` takes answers in the universe of the program's result.

The source does not say what `𝒜` knows. Here `𝒜` is deterministic and online: when it inserts a
key, it knows that key, the key's probe sequence and its own memory, of any type, which it updates
after each insertion. It sees no probe sequence of a key it has not been given, and it learns the
content of the table only by inspecting slots; the insertion time counts these inspections
(`Cslib.FreeM.countQueries`). The memory is unrestricted, so `𝒜` may record its earlier
placements and then need no inspection at all: the insertion time measures the program, not the
placement rule.

An insertion writes only the slot it selects, overwriting its content, so no key is ever moved.
That this slot be empty cannot be required for every outcome of the probe sequences: if two keys
both probe one slot forever, the second of them has no empty probe slot. `HashTable` requires it
for almost every outcome, for every sequence of distinct keys fixed in advance.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open
Addressing Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1) for the
model, and §2 (p. 6) for the probes an insertion makes.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace Cslib.Algorithms.Lean.OpenAddressing.WithoutReordering

/-- **Parameters of open addressing without reordering.** A number $n \in \mathbb{N}$ of slots and
a real parameter $\delta$ with $0 < \delta < 1$ such that $\delta n$ is a positive integer, that is,
$\delta n = f$ for a natural number $f \ge 1$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1), which inserts
$(1 - \delta) n$ keys into $n$ slots, and Theorem 1 (p. 2), which takes $0 < \delta < 1$. Requiring
$\delta n$ to be a positive integer is a convention chosen here. -/
structure Parameters where
  /-- The number $n$ of slots. -/
  n : ℕ
  /-- The parameter $\delta$. -/
  δ : ℝ
  /-- The positive integer $\delta n$. -/
  freeSlots : ℕ
  /-- $0 < \delta$. -/
  δ_pos : 0 < δ
  /-- $\delta < 1$. -/
  δ_lt_one : δ < 1
  /-- $\delta n$ is the natural number `freeSlots`. -/
  δ_mul_n : δ * n = freeSlots
  /-- $\delta n$ is positive. -/
  freeSlots_pos : 0 < freeSlots

namespace Parameters

/-- **Number of inserted keys.** For parameters $(n, \delta)$, the number $m = n - \delta n$ of
keys, the difference in $\mathbb{N}$ of $n$ and the natural number $\delta n$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1), which inserts
$(1 - \delta) n$ keys. -/
def numKeys (p : Parameters) : ℕ :=
  p.n - p.freeSlots

private theorem n_pos (p : Parameters) : (0 : ℝ) < p.n := by
  rcases (Nat.cast_nonneg p.n : (0 : ℝ) ≤ p.n).lt_or_eq with positive | zero
  · exact positive
  · have product := p.δ_mul_n
    have free : (0 : ℝ) < p.freeSlots := by exact_mod_cast p.freeSlots_pos
    rw [← zero, mul_zero] at product
    linarith

theorem freeSlots_lt_n (p : Parameters) : p.freeSlots < p.n := by
  have product := p.δ_mul_n
  have below := p.δ_lt_one
  have positive := p.n_pos
  have strict : (p.freeSlots : ℝ) < p.n := by nlinarith
  exact_mod_cast strict

theorem numKeys_add_freeSlots (p : Parameters) : p.numKeys + p.freeSlots = p.n := by
  have := p.freeSlots_lt_n
  unfold numKeys
  omega

/-- **$\delta$ is at least $1/n$.** For parameters $(n, \delta)$, that is, $n$ slots and
$0 < \delta < 1$ such that $\delta n$ is a positive integer, $1/n \le \delta$.

Source: derived here from the definition of the parameters. -/
theorem one_div_le_δ (p : Parameters) : 1 / (p.n : ℝ) ≤ p.δ := by
  have free : (1 : ℝ) ≤ p.freeSlots := by exact_mod_cast p.freeSlots_pos
  rw [div_le_iff₀ p.n_pos, p.δ_mul_n]
  exact free

end Parameters

/-- **Law of the probe sequences.** For a type $K$ of keys and a measure $P$ on probe sequences
$p \in [n]^{\mathbb{N}}$, indexed from $0$ ($p(j)$ is the probe $h_{j+1}$), the product measure
$\bigotimes_{x \in K} P$ on probe functions $h : K \to [n]^{\mathbb{N}}$, under which the probe
sequences of the keys are independent, each with law $P$. It is the zero measure when $K$ is
nonempty and $P$ is not a probability measure.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1), where each key's
probe sequence is drawn independently from a distribution $P$; the product over a type of keys is
the form chosen here. -/
noncomputable def probeLaw (K : Type) {n : ℕ} (P : Measure (ℕ → Fin n)) :
    Measure (K → ℕ → Fin n) :=
  Measure.infinitePi fun _ : K => P

/-- **Slot inspection.** The queries of an insertion algorithm on a table with $n$ slots holding
keys of type $K$: one query for each slot $s \in [n]$, asking for its content, whose answer is the
key held in $s$, or nothing when $s$ is empty. The source does not fix how slots are inspected;
this query model is chosen here.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1) and §2 (p. 6), which
counts the probes an insertion makes. -/
inductive SlotQuery (K : Type) (n : ℕ) : Type → Type where
  /-- Inspect the slot `s`; the answer is the key held in `s`, if any. -/
  | inspect (s : Fin n) : SlotQuery K n (Option K)

/-- **Answers to slot inspections.** For an open-addressing table $T$ with $n$ slots and probe
function $h$, whose slots hold keys of type $K$ paired with the trivial value, the answer to the
query that inspects a slot $s$ is the key $x$ when the slot $s$ of $T$ holds $x$, and nothing when
the slot $s$ is empty.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1) and §2 (p. 6), which
counts the probes an insertion makes; the query model is chosen here. -/
def inspectionOracle {K : Type} {n : ℕ} {h : K → ℕ → Fin n} (T : OpenAddressing K Unit n h) :
    {ι : Type} → SlotQuery K n ι → ι
  | _, .inspect s => (T.slots.get s).map Prod.fst

/-- **Insertion algorithm.** An insertion algorithm $\mathcal{A}$ for $n$ slots and keys of type
$K$ consists of a type $M$ of memories, an initial memory $\mu_0 \in M$ and, for every memory
$\mu \in M$, key $x \in K$ and probe sequence $p \in [n]^{\mathbb{N}}$ of $x$ (indexed from $0$,
$p(j) = h_{j+1}(x)$), a slot-inspection program: a program that inspects slots one at a time, each
choice of slot depending on the answers received so far, and ends with a pair $(j, \mu')$ of an
index $j \in \mathbb{N}$ and a memory $\mu'$. The key $x$ then goes into the slot $p(j)$, and
$\mathcal{A}$ continues with the memory $\mu'$. Apart from $\mu$, $x$ and $p$, the program learns
about the table only through its inspections; the memory is unrestricted and may, for instance,
record the earlier placements. The source does not fix what $\mathcal{A}$ knows; this model is
chosen here.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
structure InsertionAlgorithm (K : Type) (n : ℕ) where
  /-- The type of the memory kept between insertions. -/
  Memory : Type
  /-- The memory before the first insertion. -/
  initial : Memory
  /-- The inspection program that inserts the key `x`, whose probe sequence is `p`, with memory
  `μ`; its result `(j, μ')` selects the slot `p j` and gives the memory after the insertion. -/
  program : Memory → K → (ℕ → Fin n) → FreeM (SlotQuery K n) (ℕ × Memory)

namespace InsertionAlgorithm

/-- **One insertion.** For an insertion algorithm $\mathcal{A}$, an open-addressing table $T$ with
$n$ slots and probe function $h$, a memory $\mu$ and a key $x$: let $(j, \mu')$ be the result of
the program of $\mathcal{A}$ for $\mu$, $x$ and the probe sequence $h(x)$ when every inspection is
answered from $T$. The result is the table whose slot $h(x)(j)$ holds $x$, paired with the trivial
value, and whose every other slot holds what it holds in $T$, together with the memory $\mu'$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
def insertKey {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) {h : K → ℕ → Fin n}
    (T : OpenAddressing K Unit n h) (μ : 𝒜.Memory) (x : K) :
    OpenAddressing K Unit n h × 𝒜.Memory :=
  let result := FreeM.eval (inspectionOracle T) (𝒜.program μ x (h x))
  (⟨T.slots.set (h x result.1) (some (x, ())) (h x result.1).isLt⟩, result.2)

/-- **States during the insertions.** For an insertion algorithm $\mathcal{A}$, a probe function $h$
and keys $x_1, \dots, x_m$, the pairs $(T_i, \mu_i)$ of a table and a memory: $(T_0, \mu_0)$ is the
empty table and the initial memory; for $i < m$, $(T_{i+1}, \mu_{i+1})$ is the result of one
insertion of $x_{i+1}$ into $T_i$ with memory $\mu_i$, as defined above; and
$(T_{i+1}, \mu_{i+1}) = (T_i, \mu_i)$ for $i \ge m$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
def stateAfter {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n) {m : ℕ}
    (x : Fin m → K) : ℕ → OpenAddressing K Unit n h × 𝒜.Memory
  | 0 => (OpenAddressing.empty, 𝒜.initial)
  | i + 1 =>
      if hi : i < m then
        𝒜.insertKey (stateAfter 𝒜 h x i).1 (stateAfter 𝒜 h x i).2 (x ⟨i, hi⟩)
      else stateAfter 𝒜 h x i

/-- **Tables during the insertions.** The table $T_i$ of the states during the insertions: for
$i \le m$, the table into which the keys $x_1, \dots, x_i$ have been inserted one after another,
starting from the empty table; and $T_i = T_m$ for $i \ge m$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
def tableAfter {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n) {m : ℕ}
    (x : Fin m → K) (i : ℕ) : OpenAddressing K Unit n h :=
  (𝒜.stateAfter h x i).1

/-- **Memories during the insertions.** The memory $\mu_i$ of the states during the insertions:
for $i \le m$, the memory of $\mathcal{A}$ after it has inserted $x_1, \dots, x_i$; and
$\mu_i = \mu_m$ for $i \ge m$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
def memoryAfter {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n) {m : ℕ}
    (x : Fin m → K) (i : ℕ) : 𝒜.Memory :=
  (𝒜.stateAfter h x i).2

/-- **Slot of a key.** For $i < m$, the slot $h(x_{i+1})(j) = h_{j+1}(x_{i+1})$ into which
$\mathcal{A}$ places the key $x_{i+1}$, where $(j, \mu')$ is the result of the program of
$\mathcal{A}$ for the memory $\mu_i$ after the first $i$ insertions, the key $x_{i+1}$ and its probe
sequence $h(x_{i+1})$ when every inspection is answered from the table $T_i$ into which
$x_1, \dots, x_i$ have been inserted.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
def slotOf {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n) {m : ℕ}
    (x : Fin m → K) (i : Fin m) : Fin n :=
  h (x i) (FreeM.eval (inspectionOracle (𝒜.tableAfter h x i))
    (𝒜.program (𝒜.memoryAfter h x i) (x i) (h (x i)))).1

/-- **Placement into empty slots.** The insertion algorithm $\mathcal{A}$, with probe function $h$
and keys $x_1, \dots, x_m$, places every key $x_{i+1}$, $i < m$, into a slot that is empty at that
moment: the slot of $x_{i+1}$ is empty in the table $T_i$ into which $x_1, \dots, x_i$ have been
inserted.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). -/
def PlacesInFreeSlots {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n)
    {m : ℕ} (x : Fin m → K) : Prop :=
  ∀ i : Fin m, (𝒜.tableAfter h x i).slots.get (𝒜.slotOf h x i) = none

theorem exists_probe_eq_slotOf {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n)
    (h : K → ℕ → Fin n) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    ∃ j : ℕ, h (x i) j = 𝒜.slotOf h x i :=
  ⟨_, rfl⟩

/-- **Probe complexity.** For $i < m$, the probe complexity of the key $x_{i+1}$ is the least
$j \ge 1$ with $h_j(x_{i+1}) = s$, where $s$ is the slot into which $\mathcal{A}$ places $x_{i+1}$.
With probe sequences indexed from $0$, it is $1 + \min \{ j \in \mathbb{N} : h(x_{i+1})(j) = s \}$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). Taking the least
index when several probes name the slot is the choice made here. -/
def probeComplexity {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n)
    {m : ℕ} (x : Fin m → K) (i : Fin m) : ℕ :=
  Nat.find (𝒜.exists_probe_eq_slotOf h x i) + 1

/-- **Insertion time.** For $i < m$, the insertion time of the key $x_{i+1}$ is the number of slot
inspections that the program of $\mathcal{A}$ makes for the memory $\mu_i$ after the first $i$
insertions, the key $x_{i+1}$ and its probe sequence $h(x_{i+1})$ when every inspection is
answered from the table $T_i$ into which $x_1, \dots, x_i$ have been inserted. A slot inspected
twice counts twice.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §2 (p. 6), which counts the probes an
insertion makes; counting slot inspections is the form chosen here. -/
def insertionTime {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n)
    {m : ℕ} (x : Fin m → K) (i : Fin m) : ℕ :=
  FreeM.countQueries (inspectionOracle (𝒜.tableAfter h x i))
    (𝒜.program (𝒜.memoryAfter h x i) (x i) (h (x i)))

section Run

variable {K : Type} {n : ℕ} (𝒜 : InsertionAlgorithm K n) (h : K → ℕ → Fin n) {m : ℕ}
  (x : Fin m → K)

private theorem get_set {α : Type} (v : Vector α n) (s t : Fin n) (a : α) :
    (v.set s a s.isLt).get t = if s = t then a else v.get t := by
  change (v.set s.val a s.isLt)[t.val] = if s = t then a else v[t.val]
  rw [Vector.getElem_set]
  simp only [Fin.ext_iff]

@[simp]
theorem tableAfter_zero : 𝒜.tableAfter h x 0 = OpenAddressing.empty :=
  rfl

theorem tableAfter_succ_of_lt {i : ℕ} (hi : i < m) :
    (𝒜.tableAfter h x (i + 1)).slots =
      (𝒜.tableAfter h x i).slots.set (𝒜.slotOf h x ⟨i, hi⟩) (some (x ⟨i, hi⟩, ()))
        (𝒜.slotOf h x ⟨i, hi⟩).isLt := by
  simp [tableAfter, stateAfter, hi, insertKey, slotOf, memoryAfter]

theorem memoryAfter_succ_of_lt {i : ℕ} (hi : i < m) :
    𝒜.memoryAfter h x (i + 1) =
      (FreeM.eval (inspectionOracle (𝒜.tableAfter h x i))
        (𝒜.program (𝒜.memoryAfter h x i) (x ⟨i, hi⟩) (h (x ⟨i, hi⟩)))).2 := by
  simp [memoryAfter, stateAfter, hi, insertKey, tableAfter]

theorem stateAfter_succ_of_le {i : ℕ} (hi : m ≤ i) :
    𝒜.stateAfter h x (i + 1) = 𝒜.stateAfter h x i := by
  simp [stateAfter, Nat.not_lt.mpr hi]

/-- **Empty slots during the insertions.** For every $k \in \mathbb{N}$ and slot $s$, the slot $s$
of the table $T_k$ is empty if and only if no key $x_{j+1}$ with $j < \min(k, m)$ was placed into
$s$, that is, $s$ differs from the slot of every such key. This holds whether or not the slots were
empty when the keys were placed.

Source: derived here, for the insertion model of Martín Farach-Colton, Andrew Krapivin, William
Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305v2,
§1 ("Background", p. 1). -/
theorem tableAfter_get_eq_none_iff (k : ℕ) (s : Fin n) :
    (𝒜.tableAfter h x k).slots.get s = none ↔ ∀ j : Fin m, (j : ℕ) < k → 𝒜.slotOf h x j ≠ s := by
  induction k with
  | zero =>
      have empty : (𝒜.tableAfter h x 0).slots.get s = none := by
        change (Vector.replicate n (none : Option (K × Unit)))[s.val] = none
        simp
      simp only [empty, true_iff]
      intro j below
      exact absurd below (Nat.not_lt_zero _)
  | succ k inductionHypothesis =>
      by_cases hk : k < m
      · rw [tableAfter_succ_of_lt 𝒜 h x hk, get_set]
        split_ifs with same
        · simp only [false_iff, not_forall, not_not]
          exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, same⟩
        · rw [inductionHypothesis]
          constructor
          · intro earlier j below
            rcases Nat.lt_succ_iff_lt_or_eq.mp below with below | rfl
            · exact earlier j below
            · exact same
          · intro earlier j below
            exact earlier j (Nat.lt_succ_of_lt below)
      · have frozen : 𝒜.tableAfter h x (k + 1) = 𝒜.tableAfter h x k := by
          simp only [tableAfter, stateAfter_succ_of_le 𝒜 h x (Nat.not_lt.mp hk)]
        rw [frozen, inductionHypothesis]
        constructor
        · intro earlier j _
          exact earlier j (by omega)
        · intro earlier j _
          exact earlier j (by omega)

/-- **Empty slots exactly when the slots are distinct.** The insertion algorithm $\mathcal{A}$,
with probe function $h$ and keys $x_1, \dots, x_m$, places every key into a slot that is empty at
that moment if and only if the slots into which it places $x_1, \dots, x_m$ are pairwise distinct.

Source: derived here, for the insertion model of Martín Farach-Colton, Andrew Krapivin, William
Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305v2,
§1 ("Background", p. 1). -/
theorem placesInFreeSlots_iff_injective :
    𝒜.PlacesInFreeSlots h x ↔ Function.Injective (𝒜.slotOf h x) := by
  simp only [PlacesInFreeSlots, tableAfter_get_eq_none_iff]
  constructor
  · intro free i j same
    by_contra different
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne different) with before | after
    · exact free j i before same
    · exact free i j after same.symm
  · intro injective i j before same
    exact (Fin.ne_of_lt before) (injective same)

private theorem get_slotOf_of_free_before (i : Fin m) {k : ℕ} (later : (i : ℕ) < k)
    (free : ∀ j : Fin m, (j : ℕ) < k → (𝒜.tableAfter h x j).slots.get (𝒜.slotOf h x j) = none) :
    (𝒜.tableAfter h x k).slots.get (𝒜.slotOf h x i) = some (x i, ()) := by
  induction k, later using Nat.le_induction with
  | base =>
      rw [tableAfter_succ_of_lt 𝒜 h x i.isLt, get_set]
      simp
  | succ k later ih =>
      have previous := ih fun j hj => free j (Nat.lt_succ_of_lt hj)
      by_cases hk : k < m
      · have empty := free ⟨k, hk⟩ (Nat.lt_succ_self k)
        have different : 𝒜.slotOf h x ⟨k, hk⟩ ≠ 𝒜.slotOf h x i :=
          ((𝒜.tableAfter_get_eq_none_iff h x k _).mp empty i later).symm
        rw [tableAfter_succ_of_lt 𝒜 h x hk, get_set, ite_eq_right different]
        exact previous
      · simpa only [tableAfter, stateAfter_succ_of_le 𝒜 h x (Nat.not_lt.mp hk)] using previous

/-- **A placed key stays in its slot.** If the insertion algorithm $\mathcal{A}$, with probe
function $h$ and keys $x_1, \dots, x_m$, places every key into a slot that is empty at that moment,
then for $i < m$ and every $k > i$ the slot into which it places $x_{i+1}$ holds $x_{i+1}$, paired
with the trivial value, in the table $T_k$.

Source: derived here, for the insertion model of Martín Farach-Colton, Andrew Krapivin, William
Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305v2,
§1 ("Background", p. 1). -/
theorem tableAfter_get_slotOf (free : 𝒜.PlacesInFreeSlots h x) (i : Fin m) {k : ℕ}
    (later : (i : ℕ) < k) :
    (𝒜.tableAfter h x k).slots.get (𝒜.slotOf h x i) = some (x i, ()) := by
  exact 𝒜.get_slotOf_of_free_before h x i later fun j _ => free j

private theorem probeComplexity_spec (i : Fin m) :
    h (x i) (𝒜.probeComplexity h x i - 1) = 𝒜.slotOf h x i := by
  rw [probeComplexity, Nat.add_sub_cancel]
  exact Nat.find_spec (𝒜.exists_probe_eq_slotOf h x i)

/-- **A key of probe complexity $j$ is found by its first $j$ probes.** Let $\mathcal{A}$ be an
insertion algorithm for $n$ slots and keys of type $K$, $h$ a probe function and
$x_1, \dots, x_m$ keys, and suppose that $\mathcal{A}$ places every key into a slot that is empty
at that moment. Let $i < m$ and let $j$ be the probe complexity of $x_{i+1}$. Then for every
$k > i$ the slot $h_j(x_{i+1})$ holds $x_{i+1}$, paired with the trivial value, in the table
$T_k$, which holds $x_1, \dots, x_k$ for $k \le m$ and equals $T_m$ for $k \ge m$. So probing
$h_1(x_{i+1}), \dots, h_j(x_{i+1})$ reaches the slot holding $x_{i+1}$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1), which notes that a
query finds a key of probe complexity $j$ with $j$ probes; the statement for this model is derived
here. -/
theorem tableAfter_get_probeComplexity (free : 𝒜.PlacesInFreeSlots h x) (i : Fin m) {k : ℕ}
    (later : (i : ℕ) < k) :
    (𝒜.tableAfter h x k).slots.get (h (x i) (𝒜.probeComplexity h x i - 1)) = some (x i, ()) := by
  rw [𝒜.probeComplexity_spec h x i]
  exact 𝒜.tableAfter_get_slotOf h x free i later

/-- **$n - k$ slots are empty after $k$ insertions.** If the insertion algorithm $\mathcal{A}$, with
probe function $h$ and keys $x_1, \dots, x_m$, places every key into a slot that is empty at that
moment, then for every $k \le m$ exactly $n - k$ of the $n$ slots of the table $T_k$ holding
$x_1, \dots, x_k$ are empty.

Source: derived here, for the insertion model of Martín Farach-Colton, Andrew Krapivin, William
Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305v2,
§1 ("Background", p. 1). -/
theorem card_empty_tableAfter (free : 𝒜.PlacesInFreeSlots h x) {k : ℕ} (hk : k ≤ m) :
    Nat.card {s : Fin n // (𝒜.tableAfter h x k).slots.get s = none} = n - k := by
  have injective := (𝒜.placesInFreeSlots_iff_injective h x).mp free
  have empty : ∀ s : Fin n, (𝒜.tableAfter h x k).slots.get s = none ↔
      s ∉ Set.range (𝒜.slotOf h x ∘ Fin.castLE hk) := by
    intro s
    rw [tableAfter_get_eq_none_iff]
    simp only [Set.mem_range, Function.comp_apply, not_exists]
    constructor
    · intro earlier j
      exact earlier (Fin.castLE hk j) j.isLt
    · intro earlier j below
      exact earlier ⟨j, below⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight empty), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,
    Set.card_range_of_injective (injective.comp (Fin.castLE_injective hk)), Fintype.card_fin,
    Fintype.card_fin]

end Run

/-- **$\delta n$ slots are left empty.** Let $(n, \delta)$ be parameters, $m = n - \delta n$,
$\mathcal{A}$ an insertion algorithm for $n$ slots and keys of type $K$, $h$ a probe function and
$x_1, \dots, x_m$ keys. If $\mathcal{A}$ places every key into a slot that is empty at that
moment, then exactly $\delta n$ slots of the table $T_m$ holding $x_1, \dots, x_m$ are empty.

Source: derived here, for the insertion model of Martín Farach-Colton, Andrew Krapivin, William
Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305v2,
§1 ("Background", p. 1), where $(1 - \delta) n$ keys go into $n$ slots. -/
theorem card_empty_tableAfter_numKeys (p : Parameters) {K : Type}
    (𝒜 : InsertionAlgorithm K p.n) (h : K → ℕ → Fin p.n) (x : Fin p.numKeys → K)
    (free : 𝒜.PlacesInFreeSlots h x) :
    Nat.card {s : Fin p.n // (𝒜.tableAfter h x p.numKeys).slots.get s = none} = p.freeSlots := by
  rw [𝒜.card_empty_tableAfter h x free le_rfl]
  have := p.numKeys_add_freeSlots
  omega

end InsertionAlgorithm

/-- **Open-addressed hash table without reordering.** For parameters $(n, \delta)$, with
$m = n - \delta n$, and a type $K$ of keys: a pair $(P, \mathcal{A})$ of a probability measure $P$
on probe sequences in $[n]^{\mathbb{N}}$ and an insertion algorithm $\mathcal{A}$ for $n$ slots
and keys of type $K$ such that, for every sequence $x_1, \dots, x_m$ of distinct keys, for almost
every probe function $h$ under $\bigotimes_{x \in K} P$, $\mathcal{A}$ places every key into a slot
that is empty at that moment. When $K$ has fewer than $m$ elements there is no such sequence, and
the last condition holds for every $\mathcal{A}$.

Source: Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing
Without Reordering", FOCS (2024), arXiv:2501.02305v2, §1 ("Background", p. 1). Requiring empty slots
almost surely, for distinct keys fixed in advance, is the form chosen here. -/
structure HashTable (p : Parameters) (K : Type) where
  /-- The distribution $P$ of a probe sequence. -/
  P : Measure (ℕ → Fin p.n)
  /-- $P$ is a probability measure. -/
  [isProbabilityMeasure : IsProbabilityMeasure P]
  /-- The insertion algorithm $\mathcal{A}$. -/
  algorithm : InsertionAlgorithm K p.n
  /-- For distinct keys $x_1, \dots, x_m$, almost surely every key goes into a slot that is empty
  at that moment. -/
  placesInFreeSlots : ∀ x : Fin p.numKeys → K, Function.Injective x →
    ∀ᵐ h ∂(probeLaw K P), algorithm.PlacesInFreeSlots h x

attribute [instance] HashTable.isProbabilityMeasure

/-! ## Insertion with possible failure

Use the same inspection programs, reserving some output memories for failure. For example, a
program can return memory of type `Option M`, with `none` signalling failure and a dummy probe
index in that case. Only the prefix before the first failure is committed. This lets us use
`InsertionAlgorithm.insertionTime` for each attempted insertion (even the failing one), and
`InsertionAlgorithm.probeComplexity` for each committed key, without assigning a query cost to
an absent key. The total run of `InsertionAlgorithm` from the failed write onwards is ignored.
-/

/-- **Open addressing without reordering, allowing failure.** For parameters $(n, \delta)$ and
keys of type $K$, a probability law $P$ on infinite probe sequences and an online insertion
algorithm equipped with a failure signal on its output memory. A reported failure or an occupied
proposed slot ends insertion without committing that write. The success guarantee for distinct
keys fixed before the independent draws from $P$ is separate (`FailureAtMost`).

Source: ATLAS's open-addressing model cites [M. Farach-Colton, A. Krapivin and W. Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*
(§3, p. 12)][farachColton2024openAddressing] (not read; unverified). -/
structure FallibleHashTable (p : Parameters) (K : Type) where
  /-- Common distribution of the independent probe sequences. -/
  P : Measure (ℕ → Fin p.n)
  /-- The probe law for one key has mass one. -/
  [isProbabilityMeasure : IsProbabilityMeasure P]
  /-- The inspection program, including its memory and initial state. -/
  algorithm : InsertionAlgorithm K p.n
  /-- Read the failure signal from the memory returned by an attempted insertion. -/
  failed : algorithm.Memory → Bool

attribute [instance] FallibleHashTable.isProbabilityMeasure

namespace FallibleHashTable

open scoped ENNReal

variable {p : Parameters} {K : Type} (T : FallibleHashTable p K)

/-- **Successful prefix.** Each of the first $\min(k,m)$ attempts returns without signalling
failure and selects a slot vacant just before the attempt, where $m = n - \delta n$. -/
def SucceedsThrough (h : K → ℕ → Fin p.n) (x : Fin p.numKeys → K) (k : ℕ) : Prop :=
  ∀ i : Fin p.numKeys, (i : ℕ) < k →
    T.failed (T.algorithm.memoryAfter h x (i.val + 1)) = false ∧
    (T.algorithm.tableAfter h x i).slots.get (T.algorithm.slotOf h x i) = none

open Classical in
/-- The table after $\min(k,m)$ insertions, or `none` if any of them failed. In particular,
the write proposed by a failing attempt is never visible. -/
noncomputable def tableAfter? (h : K → ℕ → Fin p.n) (x : Fin p.numKeys → K) (k : ℕ) :
    Option (OpenAddressing K Unit p.n h) :=
  if T.SucceedsThrough h x k then some (T.algorithm.tableAfter h x k) else none

/-- A failed prefix precludes a table at every later step, even if the failure signal clears. -/
theorem tableAfter?_eq_none_of_failure {h : K → ℕ → Fin p.n} {x : Fin p.numKeys → K} {k l : ℕ}
    (failure : ¬ T.SucceedsThrough h x k) (later : k ≤ l) : T.tableAfter? h x l = none := by
  have failed : ¬ T.SucceedsThrough h x l := fun success =>
    failure fun i hi => success i (lt_of_lt_of_le hi later)
  simp [tableAfter?, failed]

/-- **Lookup before failure.** After a successful prefix of length $\min(k,m)$, each key in
that prefix is still in the slot named by its probe of index equal to its one-based probe
complexity. No condition is imposed on subsequent insertions. -/
theorem tableAfter?_get_probeComplexity {h : K → ℕ → Fin p.n} {x : Fin p.numKeys → K} {k : ℕ}
    (success : T.SucceedsThrough h x k) (i : Fin p.numKeys) (later : (i : ℕ) < k) :
    (T.tableAfter? h x k).bind (fun t => t.slots.get
      (h (x i) (T.algorithm.probeComplexity h x i - 1))) = some (x i, ()) := by
  rw [tableAfter?, ite_eq_left success, T.algorithm.probeComplexity_spec h x i]
  exact T.algorithm.get_slotOf_of_free_before h x i later fun j hj => (success j hj).2

/-- **Failure bound.** For every fixed list of $m = n - \delta n$ distinct keys, the outer
measure of runs that fail to place all $m$ keys under the independent probe law is at most
$\varepsilon$. This is a probability bound when the failure event is measurable; no
measurability of arbitrary inspection programs is assumed. -/
def FailureAtMost (ε : ℝ≥0∞) : Prop :=
  ∀ x : Fin p.numKeys → K, Function.Injective x →
    probeLaw K T.P {h | ¬ T.SucceedsThrough h x p.numKeys} ≤ ε

/-- A zero failure bound means that for each fixed list of distinct keys, almost surely all
insertions succeed. -/
theorem failureAtMost_zero_iff : T.FailureAtMost 0 ↔
    ∀ x : Fin p.numKeys → K, Function.Injective x →
      ∀ᵐ h ∂(probeLaw K T.P), T.SucceedsThrough h x p.numKeys := by
  simp only [FailureAtMost, ae_iff, nonpos_iff_eq_zero]

end FallibleHashTable

/-- View an almost-sure table as a fallible one with no explicit failure signal. -/
def HashTable.toFallible {p : Parameters} {K : Type} (T : HashTable p K) :
    FallibleHashTable p K where
  P := T.P
  algorithm := T.algorithm
  failed _ := false

/-- An almost-sure table with no explicit failure signal has zero failure bound. -/
theorem HashTable.toFallible_failureAtMost_zero {p : Parameters} {K : Type} (T : HashTable p K) :
    T.toFallible.FailureAtMost 0 := by
  rw [FallibleHashTable.failureAtMost_zero_iff]
  intro x hx
  exact (T.placesInFreeSlots x hx).mono fun _ free i _ => ⟨rfl, free i⟩

end Cslib.Algorithms.Lean.OpenAddressing.WithoutReordering
