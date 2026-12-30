/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Basic
public import CSLibExt.Foundations.Semantics.WeakMemory.X86TSOAbstractMachine
import Batteries.Data.List.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Order.RelClasses

/-!
# Memory order from x86-TSO store propagation

For a finite `abstractMachine` run with finitely many threads, decidable thread and address
identity, specified initial memory, empty initial buffers and a free initial lock, using only
loads, stores, MFENCE and internal flushes, `run_to_memory_order` gives a flush-only completion.
For each completion, order loads and fences by execution and stores by propagation, matching
the nth store of each thread with its nth flush. The resulting strict total order on operation
occurrences preserves program order except possibly for store–load pairs. A load sees the last
same-address store in memory order among those earlier in either order, or the initial value at
that address if there is none.

The proof tracks each pending store's index in its thread's sequence of writes. The indices in
the buffer start at the number of flushes so far. Thus a forwarded write follows every already
propagated write in memory order, even if a different thread just wrote to the same address.
-/

@[expose] public section

namespace Cslib.Semantics.WeakMemory.X86TSO.MemoryOrder

variable {T A V : Type*}

/-- Position `i` in the label list `xs` is a load, store or MFENCE of thread `p`.
Identical labels at distinct positions represent different occurrences. -/
def Executes (xs : List (Label T A V)) (p : T) (i : ℕ) : Prop :=
  (∃ a v, xs[i]? = some (.read p a v)) ∨ (∃ a v, xs[i]? = some (.write p a v)) ∨
    xs[i]? = some (.mfence p)

variable [dT : DecidableEq T]

/-- Test for a store by `p` using decidable thread equality. -/
def writes (p : T) : Label T A V → Bool
  | .write q _ _ => decide (q = p)
  | _ => false

/-- Test for a propagation by `p` using decidable thread equality. -/
def flushes (p : T) : Label T A V → Bool
  | .flush q => decide (q = p)
  | _ => false

/-- With decidable thread equality, timestamp the nth store of a thread by the position of that
thread's nth flush (zero-based, defaulting to the list length if absent). Return `i` at all
other positions, including loads and fences. -/
def time (xs : List (Label T A V)) (i : ℕ) : ℕ :=
  match xs[i]? with
  | some (.write p _ _) => xs.findIdxNth (flushes p) (xs.countPBefore (writes p) i)
  | _ => i

/-- For labels `xs` with decidable thread equality, `v` is the initial value `initial` if no
store to `a` qualifies under `eligible` (on index and thread), or is written by a qualifying
store to `a` whose timestamp is greatest among such stores. -/
def Latest (xs : List (Label T A V)) (a : A) (initial v : V) (eligible : ℕ → T → Prop) : Prop :=
  (v = initial ∧ ∀ i p w, xs[i]? = some (.write p a w) → ¬ eligible i p) ∨
    ∃ i p, xs[i]? = some (.write p a v) ∧ eligible i p ∧
      ∀ j q w, xs[j]? = some (.write q a w) → eligible j q → time xs j ≤ time xs i

/-- Memory-order conditions on `xs` for initial memory `mem` and decidable thread equality.
Each store maps to a later flush of its thread. Timestamps give a strict total order on
operations and respect increasing indices within each thread except possibly from store to load.
A load sees the last store to its address among stores earlier by timestamp or earlier in its
thread, defaulting to the initial value. -/
structure IsMemoryOrder (mem : A → V) (xs : List (Label T A V)) : Prop where
  /-- For a store at `i` in `xs`, the timestamp computed with decidable thread equality
  must be the index of a later flush of that thread. -/
  propagated : ∀ {i p a v}, xs[i]? = some (.write p a v) →
    i < time xs i ∧ xs[time xs i]? = some (.flush p)
  /-- Timestamps computed with decidable thread equality must give a strict total order
  on the load, store and MFENCE positions of `xs`. -/
  total : IsStrictTotalOrder {i // ∃ p, Executes xs p i} (fun i j => time xs i < time xs j)
  /-- For operations of one thread at `i < j` in `xs`, timestamps computed with decidable
  thread equality must increase unless the first operation stores and the second loads. -/
  preserves : ∀ {i j p}, i < j → Executes xs p i → Executes xs p j →
    time xs i < time xs j ∨ ∃ a v b w, xs[i]? = some (.write p a v) ∧ xs[j]? = some (.read p b w)
  /-- For a load in `xs` with decidable thread equality, take the stores to its address
  earlier by timestamp or earlier in its thread. The load must read one of greatest
  timestamp, or read `mem` at that address if there is none. -/
  loads : ∀ {i p a v}, xs[i]? = some (.read p a v) →
    Latest xs a (mem a) v (fun j q => time xs j < time xs i ∨ q = p ∧ j < i)

variable [dA : DecidableEq A]

/-- With decidable thread and address equality, `ds` is a trace of the abstract machine from
`s` consisting only of flushes and ending with every buffer empty. -/
def Drains (s : State T A V) (ds : List (Label T A V)) : Prop :=
  (∀ e ∈ ds, ∃ p, e = .flush p) ∧
    ∃ t, (abstractMachine T A V).MTr s ds t ∧ ∀ p, t.buffers p = []

variable {xs : List (Label T A V)} {i j n : ℕ} {p q : T} {a b : A} {v w : V}
  {s t : State T A V} {mem : A → V}

private theorem free_lock (run : (abstractMachine T A V).MTr s xs t)
    (free : s.lockOwner = none) (allowed : ∀ p, .acquire p ∉ xs ∧ .release p ∉ xs) :
    t.lockOwner = none := by
  induction run with
  | refl => exact free
  | @stepL s e u es t step _ ih =>
    simp only [List.mem_cons, not_or] at allowed
    have ok := fun p => (allowed p).1.1
    apply ih _ (fun p => ⟨(allowed p).1.2, (allowed p).2.2⟩)
    change Step s e u at step
    cases step with
    | acquire => exact (ok _ rfl).elim
    | release => rfl
    | _ => exact free

private theorem drain (ps : List T) (free : s.lockOwner = none)
    (outside : ∀ q, q ∉ ps → s.buffers q = []) : ∃ ds, Drains s ds := by
  induction ps generalizing s with
  | nil => exact ⟨[], by simp, s, .refl, fun q => outside q (by simp)⟩
  | cons p ps ih =>
    generalize hb : s.buffers p = buf
    induction buf generalizing s with
    | nil =>
      apply ih free
      intro q hq
      by_cases eq : q = p
      · exact eq.symm ▸ hb
      · exact outside q (by simp [eq, hq])
    | cons x buf rest =>
      obtain ⟨a, v⟩ := x
      let u := { s with
        memory := Function.update s.memory a v
        buffers := Function.update s.buffers p buf }
      have step : Step s (.flush p) u := .flush (.inl free) hb
      have other : ∀ q, q ∉ p :: ps → u.buffers q = [] := by
        intro q hq
        have ne : q ≠ p := fun eq => hq (List.mem_cons.mpr (.inl eq))
        simpa [u, ne] using outside q hq
      obtain ⟨ds, onlyFlush, t, run, empty⟩ := rest (s := u) free other (by simp [u])
      refine ⟨.flush p :: ds, ?_, t, .stepL step run, empty⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact ⟨p, rfl⟩
      · exact onlyFlush e h

-- Induct along a prefix while retaining the entire trace for timestamp calculations.
private theorem prefix_induction (P : ℕ → State T A V → Prop) (base : P 0 s)
    (next : ∀ {n e u z}, xs[n]? = some e → (abstractMachine T A V).MTr s (xs.take n) u →
      Step u e z → P n u → P (n + 1) z)
    (hn : n ≤ xs.length) (run : (abstractMachine T A V).MTr s (xs.take n) t) : P n t := by
  induction n generalizing t with
  | zero => simpa using (LTS.MTr.nil_eq _ run) ▸ base
  | succ n ih =>
    have he := List.getElem?_eq_getElem (l := xs) (i := n) (by omega)
    rw [List.take_add_one, he, Option.toList_some] at run
    obtain ⟨u, pre, last⟩ := run.split
    exact next he pre (LTS.MTr.single_invert _ _ _ _ last) (ih (by omega) pre)

private theorem step_at {e : Label T A V} (run : (abstractMachine T A V).MTr s xs t)
    (he : xs[n]? = some e) : ∃ u z, (abstractMachine T A V).MTr s (xs.take n) u ∧ Step u e z := by
  have split : xs.take (n + 1) ++ xs.drop (n + 1) = xs := List.take_append_drop _ _
  rw [← split] at run
  obtain ⟨z, pre, _⟩ := run.split
  rw [List.take_add_one, he, Option.toList_some] at pre
  obtain ⟨u, pre, last⟩ := pre.split
  exact ⟨u, z, pre, LTS.MTr.single_invert _ _ _ _ last⟩

-- Buffer slot k is write number (number of flushes + k), even for repeated payloads.
private def QueueAt (xs : List (Label T A V)) (n : ℕ) (s : State T A V) : Prop :=
  ∀ p, xs.countPBefore (writes p) n = xs.countPBefore (flushes p) n + (s.buffers p).length ∧
    ∀ k a v, (s.buffers p)[k]? = some (a, v) → ∃ i < n, xs[i]? = some (.write p a v) ∧
      xs.countPBefore (writes p) i = xs.countPBefore (flushes p) n + k

omit dT dA in
private theorem count_next {e : Label T A V} (he : xs[n]? = some e) (f : Label T A V → Bool) :
    xs.countPBefore f (n + 1) = xs.countPBefore f n + if f e then 1 else 0 := by
  simp only [List.countPBefore_eq_countP_take, List.take_add_one, he, Option.toList_some,
    List.countP_append, List.countP_singleton]

private theorem queue (hn : n ≤ xs.length)
    (run : (abstractMachine T A V).MTr ⟨mem, fun _ => [], none⟩ (xs.take n) s) :
    QueueAt xs n s := by
  refine prefix_induction (QueueAt xs) (by simp [QueueAt]) ?_ hn run
  intro n e u z he _ step ih p
  obtain ⟨bal, slots⟩ := ih p
  rw [count_next he, count_next he]
  by_cases unchanged : z.buffers p = u.buffers p ∧ writes p e = false ∧ flushes p e = false
  · obtain ⟨same, hw, hf⟩ := unchanged
    simp only [same, hw, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bal, true_and]
    intro k a v hk
    obtain ⟨i, hi, rest⟩ := slots k a v hk
    exact ⟨i, by omega, rest⟩
  cases step with
  | write q a v =>
    by_cases eq : q = p
    · subst q
      simp only [writes, flushes, decide_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Function.update_self, List.length_append, List.length_singleton]
      refine ⟨by omega, ?_⟩
      intro k b w hk
      by_cases lt : k < (u.buffers p).length
      · rw [List.getElem?_append_left lt] at hk
        obtain ⟨i, hi, rest⟩ := slots k b w hk
        exact ⟨i, by omega, rest⟩
      · have bound := (List.getElem?_eq_some_iff.mp hk).choose
        simp only [List.length_append, List.length_singleton] at bound
        have eqk : k = (u.buffers p).length := by omega
        rw [List.getElem?_append_right (by omega), eqk, Nat.sub_self] at hk
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨n, by omega, he, by rw [eqk, bal]⟩
    · exact (unchanged ⟨Function.update_of_ne (Ne.symm eq) _ _, by simp [writes, eq], rfl⟩).elim
  | @flush q a v tail _ oldest =>
    by_cases eq : q = p
    · subst q
      simp only [writes, flushes, decide_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Function.update_self]
      rw [oldest, List.length_cons] at bal
      refine ⟨by omega, ?_⟩
      intro k b w hk
      obtain ⟨i, hi, hw, hr⟩ := slots (k + 1) b w (by rw [oldest]; exact hk)
      exact ⟨i, by omega, hw, by omega⟩
    · exact (unchanged ⟨Function.update_of_ne (Ne.symm eq) _ _, rfl, by simp [flushes, eq]⟩).elim
  | _ => exact (unchanged ⟨rfl, rfl, rfl⟩).elim

omit dT dA in
private theorem rank_lt_iff {e : Label T A V} {f : Label T A V → Bool}
    (he : xs[i]? = some e) (hit : f e) :
    xs.countPBefore f i < xs.countPBefore f j ↔ i < j := by
  constructor
  · exact fun h => lt_of_not_ge (fun le => h.not_ge (List.countPBefore_mono le))
  · intro lt
    have inc : xs.countPBefore f i < xs.countPBefore f (i + 1) := by
      simp [count_next he, hit]
    exact inc.trans_le (List.countPBefore_mono lt)

omit dA in
private theorem write_unique (hi : xs[i]? = some (.write p a v))
    (hj : xs[j]? = some (.write p b w))
    (eq : xs.countPBefore (writes p) i = xs.countPBefore (writes p) j) : i = j := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact ((rank_lt_iff (f := writes p) hi (by simp [writes]) |>.mpr lt).ne eq).elim
  · rfl
  · exact ((rank_lt_iff (f := writes p) hj (by simp [writes]) |>.mpr gt).ne eq.symm).elim

-- Conversely, each as-yet unpropagated local write is at its prescribed slot.
omit dA in
private theorem pending (h : QueueAt xs n s) (hi : xs[i]? = some (.write p a v)) (lt : i < n)
    (le : xs.countPBefore (flushes p) n ≤ xs.countPBefore (writes p) i) :
    ∃ k, (s.buffers p)[k]? = some (a, v) ∧
      xs.countPBefore (writes p) i = xs.countPBefore (flushes p) n + k := by
  obtain ⟨bal, slots⟩ := h p
  have bound := (rank_lt_iff (f := writes p) hi (by simp [writes])).mpr lt
  let k := xs.countPBefore (writes p) i - xs.countPBefore (flushes p) n
  have hk : k < (s.buffers p).length := by omega
  obtain ⟨⟨b, w⟩, hw⟩ := show ∃ x, (s.buffers p)[k]? = some x from
    ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨j, _, hj, rank⟩ := slots k b w hw
  have eq := write_unique hi hj (by omega)
  subst j
  rw [hi] at hj
  cases hj
  exact ⟨k, hw, rank⟩

private def Balanced (xs : List (Label T A V)) : Prop :=
  ∀ p, xs.countP (writes p) = xs.countP (flushes p)

omit dA in
private theorem stamp (h : Balanced xs) (hi : xs[i]? = some (.write p a v)) :
    xs[time xs i]? = some (.flush p) ∧
      xs.countPBefore (flushes p) (time xs i) = xs.countPBefore (writes p) i := by
  obtain ⟨lt, hw⟩ := List.getElem?_eq_some_iff.mp hi
  have bound : xs.countPBefore (writes p) i < xs.countP (flushes p) := by
    rw [← h p]
    exact List.countPBefore_lt_countP_of_lt_length_of_pos (h := lt) (by simp [hw, writes])
  simp only [time, hi]
  refine ⟨?_, List.countPBefore_findIdxNth_of_lt_countP bound⟩
  have hf := List.findIdxNth_lt_length_iff.mpr bound
  have pos := List.pos_findIdxNth_getElem (h := hf)
  rw [List.getElem?_eq_getElem hf]
  cases he : xs[xs.findIdxNth (flushes p) (xs.countPBefore (writes p) i)] <;>
    simp only [he, flushes, Bool.false_eq_true, decide_eq_true_eq] at pos
  rw [pos]

omit dA in
private theorem earlier (h : Balanced xs) (hi : xs[i]? = some (.write p a v)) :
    time xs i < n ↔ xs.countPBefore (writes p) i < xs.countPBefore (flushes p) n := by
  obtain ⟨hf, eq⟩ := stamp h hi
  rw [← eq, rank_lt_iff hf (by simp [flushes])]

omit dA in
private theorem same_time (h : Balanced xs) (hi : xs[i]? = some (.write p a v))
    (hj : xs[j]? = some (.write q b w)) (eq : time xs i = time xs j) : i = j := by
  obtain ⟨fi, ri⟩ := stamp h hi
  obtain ⟨fj, rj⟩ := stamp h hj
  rw [eq, fj] at fi
  cases fi
  exact write_unique hi hj (by rw [← ri, ← rj, eq])

omit dA in
private theorem total_order (h : Balanced xs) :
    IsStrictTotalOrder {i // ∃ p, Executes xs p i} (fun i j => time xs i < time xs j) := by
  have classify {i : ℕ} {p : T} (op : Executes xs p i) :
      (time xs i = i ∧ ∀ q, xs[i]? ≠ some (.flush q)) ∨ ∃ a v, xs[i]? = some (.write p a v) := by
    rcases op with ⟨a, v, hr⟩ | hw | hf
    · left; simp [time, hr]
    · exact .inr hw
    · left; simp [time, hf]
  refine InvImage.isStrictTotalOrder (r := fun i j : ℕ => i < j)
    (f := fun i : {i // ∃ p, Executes xs p i} => time xs i.val) ?_
  rintro ⟨i, p, hi⟩ ⟨j, q, hj⟩ eq
  change time xs i = time xs j at eq
  apply Subtype.ext
  change i = j
  rcases classify hi with ⟨ti, ni⟩ | ⟨a, v, wi⟩ <;>
    rcases classify hj with ⟨tj, nj⟩ | ⟨b, w, wj⟩
  · exact ti.symm.trans (eq.trans tj)
  · exact (ni q (by rw [← ti, eq]; exact (stamp h wj).1)).elim
  · exact (nj p (by rw [← tj, ← eq]; exact (stamp h wi).1)).elim
  · exact same_time h wi wj eq

private theorem propagated (run : (abstractMachine T A V).MTr ⟨mem, fun _ => [], none⟩ xs t)
    (h : Balanced xs) (hi : xs[i]? = some (.write p a v)) :
    i < time xs i ∧ xs[time xs i]? = some (.flush p) := by
  obtain ⟨u, _, pre, _⟩ := step_at run hi
  have bal := (queue (List.getElem?_eq_some_iff.mp hi).choose.le pre p).1
  have hf := (stamp h hi).1
  refine ⟨lt_of_le_of_ne (not_lt.mp ?_) ?_, hf⟩
  · rw [earlier h hi]; omega
  · intro eq
    rw [← eq, hi] at hf
    cases hf

private theorem preserves (run : (abstractMachine T A V).MTr ⟨mem, fun _ => [], none⟩ xs t)
    (h : Balanced xs) (lt : i < j) (hi : Executes xs p i) (hj : Executes xs p j) :
    time xs i < time xs j ∨
      ∃ a v b w, xs[i]? = some (.write p a v) ∧ xs[j]? = some (.read p b w) := by
  have le : j ≤ time xs j := by
    rcases hj with ⟨b, w, hr⟩ | ⟨b, w, hw⟩ | hf
    · simp [time, hr]
    · exact (propagated run h hw).1.le
    · simp [time, hf]
  rcases hi with ⟨a, v, hr⟩ | ⟨a, v, hw⟩ | hf
  · left; simpa [time, hr] using lt.trans_le le
  · rcases hj with ⟨b, w, hr⟩ | ⟨b, w, hw'⟩ | hf
    · exact .inr ⟨a, v, b, w, hw, hr⟩
    · left
      rw [earlier h hw, (stamp h hw').2]
      exact (rank_lt_iff hw (by simp [writes])).mpr lt
    · obtain ⟨u, z, pre, step⟩ := step_at run hf
      have bal := (queue (List.getElem?_eq_some_iff.mp hf).choose.le pre p).1
      have empty : u.buffers p = [] := by cases step; assumption
      left
      rw [show time xs j = j by simp [time, hf], earlier h hw]
      rw [empty, List.length_nil, Nat.add_zero] at bal
      rw [← bal]
      exact (rank_lt_iff hw (by simp [writes])).mpr lt
  · left; simpa [time, hf] using lt.trans_le le

omit dA in
private theorem Latest.transfer {P Q : ℕ → T → Prop} {initial : V}
    (h : Latest xs a initial v P) (iff : ∀ i p w, xs[i]? = some (.write p a w) → (P i p ↔ Q i p)) :
    Latest xs a initial v Q := by
  rcases h with ⟨rfl, none⟩ | ⟨i, p, hi, ok, last⟩
  · exact .inl ⟨rfl, fun j q w hj hq => none j q w hj ((iff j q w hj).mpr hq)⟩
  · exact .inr ⟨i, p, hi, (iff i p v hi).mp ok,
      fun j q w hj hq => last j q w hj ((iff j q w hj).mpr hq)⟩

-- A step either propagates a specific store to a or leaves both the cell and its set of
-- propagated stores unchanged. In particular, the FIFO head has the current flush's rank.
private theorem memory_step {e : Label T A V} (a : A) (h : Balanced xs) (he : xs[n]? = some e)
    (step : Step s e t) (buf : QueueAt xs n s) :
    (∃ i p, xs[i]? = some (.write p a (t.memory a)) ∧ time xs i = n) ∨
    (t.memory a = s.memory a ∧ ∀ j q w, xs[j]? = some (.write q a w) → time xs j ≠ n) := by
  by_cases hf : ∃ p, e = .flush p
  · obtain ⟨p, rfl⟩ := hf
    cases step with
    | @flush _ b w tail _ oldest =>
      obtain ⟨i, _, hw, rank⟩ := (buf p).2 0 b w (by rw [oldest]; rfl)
      have eq : time xs i = n := by
        simp only [time, hw, rank, Nat.add_zero]
        obtain ⟨lt, hit⟩ := List.getElem?_eq_some_iff.mp he
        exact List.findIdxNth_countPBefore_of_lt_length_of_pos (h := lt) (by simp [hit, flushes])
      by_cases ha : a = b
      · subst b
        left
        exact ⟨i, p, by simpa only [Function.update_self] using hw, eq⟩
      · right
        refine ⟨Function.update_of_ne ha _ _, ?_⟩
        intro j q v hj tj
        have hij := same_time h hw hj (eq.trans tj.symm)
        rw [hij, hj] at hw
        cases hw
        exact ha rfl
  · right
    refine ⟨?_, ?_⟩
    · cases step with
      | flush => exact (hf ⟨_, rfl⟩).elim
      | _ => rfl
    · intro j q w hj eq
      have hit := (stamp h hj).1
      rw [eq, he] at hit
      exact hf ⟨q, Option.some.inj hit⟩

private theorem memory (h : Balanced xs) (a : A) (hn : n ≤ xs.length)
    (pre : (abstractMachine T A V).MTr ⟨mem, fun _ => [], none⟩ (xs.take n) s) :
    Latest xs a (mem a) (s.memory a) (fun i _ => time xs i < n) := by
  refine prefix_induction (fun n u => Latest xs a (mem a) (u.memory a) (fun i _ => time xs i < n))
    (.inl ⟨rfl, by simp⟩) ?_ hn pre
  intro n e u z he run step ih
  have lt := (List.getElem?_eq_some_iff.mp he).choose
  rcases memory_step a h he step (queue lt.le run) with ⟨i, p, hi, eq⟩ | ⟨same, miss⟩
  · right
    refine ⟨i, p, hi, by omega, ?_⟩
    intro j q w hj hjt
    omega
  · rw [same]
    apply ih.transfer
    intro j q w hj
    have ne := miss j q w hj
    omega

-- `latestWrite` searches from the newest end. Translate its first match back to FIFO indices.
omit dT in
private theorem newest (fw : s.latestWrite p a = some v) :
    ∃ k : ℕ, (s.buffers p)[k]? = some (a, v) ∧
      ∀ (j : ℕ) (w : V), (s.buffers p)[j]? = some (a, w) → j ≤ k := by
  obtain ⟨⟨b, w⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp fw
  obtain ⟨eq, i, hi, at_i, first⟩ := List.find?_eq_some_iff_getElem.mp hit
  have e : b = a := of_decide_eq_true eq
  subst b
  have lt : i < (s.buffers p).length := by simpa using hi
  refine ⟨(s.buffers p).length - 1 - i, ?_, ?_⟩
  · rw [← List.getElem?_reverse' (i := i) (by omega), List.getElem?_eq_getElem hi, at_i]
  · intro j v hj
    have bound := (List.getElem?_eq_some_iff.mp hj).choose
    by_contra! gt
    let r := (s.buffers p).length - 1 - j
    have hr : r < i := by omega
    have rev : (s.buffers p).reverse[r]? = some (a, v) := by
      rw [List.getElem?_reverse' (j := j) (by omega), hj]
    have first' := first r hr
    rw [List.getElem?_eq_getElem (hr.trans hi)] at rev
    simp [Option.some.inj rev] at first'

private theorem load_value (run : (abstractMachine T A V).MTr ⟨mem, fun _ => [], none⟩ xs t)
    (h : Balanced xs) (hr : xs[n]? = some (.read p a v)) :
    Latest xs a (mem a) v (fun i q => time xs i < time xs n ∨ q = p ∧ i < n) := by
  obtain ⟨s, z, pre, step⟩ := step_at run hr
  have hn := (List.getElem?_eq_some_iff.mp hr).choose.le
  have buf := queue hn pre
  rw [show time xs n = n by simp [time, hr]]
  cases step with
  | readMemory _ noWrite =>
    apply (memory h a hn pre).transfer
    intro i q w hw
    refine ⟨Or.inl, ?_⟩
    rintro (lt | ⟨rfl, hi⟩)
    · exact lt
    rw [earlier h hw]
    by_contra! le
    obtain ⟨k, hk, _⟩ := pending buf hw hi le
    simp only [State.latestWrite, Option.map_eq_none_iff, List.find?_eq_none] at noWrite
    exact noWrite (a, w) (List.mem_reverse.mpr (List.mem_of_getElem? hk)) (by simp)
  | readBuffer _ fw =>
    obtain ⟨k, hk, last⟩ := newest fw
    obtain ⟨i, hi, hw, ri⟩ := (buf p).2 k a v hk
    have after : n ≤ time xs i := by
      rw [← not_lt, earlier h hw]
      omega
    right
    refine ⟨i, p, hw, .inr ⟨rfl, hi⟩, ?_⟩
    rintro j q w hj (lt | ⟨rfl, lt⟩)
    · exact lt.le.trans after
    by_cases before : time xs j < n
    · exact before.le.trans after
    rw [earlier h hj] at before
    obtain ⟨l, hl, rj⟩ := pending buf hj lt (not_lt.mp before)
    have le := last l w hl
    simp only [time, hj, hw]
    exact List.findIdxNth_mono (by omega)

/-- **Store propagation gives a memory order for x86-TSO runs.** For finitely many threads,
decidable thread and address equality, any initial memory `mem`, empty initial buffers and a free
initial lock, take any finite abstract-machine run with no acquisitions or releases (only loads,
stores, MFENCE and flushes). It can be completed by flushes alone. In every such completion,
each store's timestamp is its thread's corresponding FIFO flush position, and loads and fences
keep their execution positions. The timestamps give a strict total order on occurrences that
preserves within-thread execution order except possibly from a store to a load. A load returns
the value of the greatest store in this order to its address among those preceding it in memory
or program order, or the initial value if there is no such store. The equality procedures are
parameters of `abstractMachine` and can be supplied classically. The proof is derived here from
`Step` for the ATLAS page *Store propagation gives a memory order for x86-TSO runs*.

Source: P. Sewell, S. Sarkar, S. Owens, F. Zappa Nardelli and M. O. Myreen, *x86-TSO: A Rigorous
and Usable Programmer's Model for x86 Multiprocessors*, Communications of the ACM 53(7), 2010,
§3.1, rules 1–5 (not read; unverified).

Source: A. Linden and P. Wolper, *A Verification-Based Approach to Memory Fence Insertion in
Relaxed Memory Systems*, SPIN 2011, §2, TSO constraints 1–4, Table 2 and the operational rules,
and §4, proof of Lemma 1 (not read; unverified). -/
theorem run_to_memory_order [finiteThreads : Finite T]
    (run : (abstractMachine T A V).MTr ⟨mem, fun _ => [], none⟩ xs s)
    (allowed : ∀ p, .acquire p ∉ xs ∧ .release p ∉ xs) :
    (∃ ds, Drains s ds) ∧ ∀ ds, Drains s ds → IsMemoryOrder mem (xs ++ ds) := by
  constructor
  · obtain ⟨ps, _, all⟩ := Finite.exists_univ_list T
    exact drain ps (free_lock run rfl allowed) (fun p hp => (hp (all p)).elim)
  · rintro ds ⟨_, t, tail, empty⟩
    have full := LTS.MTr.comp _ run tail
    have buf := queue (xs := xs ++ ds) (mem := mem) (s := t) le_rfl
      (by rw [List.take_length]; exact full)
    have h : Balanced (xs ++ ds) := by
      intro p
      simpa only [List.countPBefore_length, empty, List.length_nil, Nat.add_zero] using (buf p).1
    exact ⟨fun hw => propagated full h hw, total_order h, fun lt hi hj => preserves full h lt hi hj,
      fun hr => load_value full h hr⟩

end Cslib.Semantics.WeakMemory.X86TSO.MemoryOrder
