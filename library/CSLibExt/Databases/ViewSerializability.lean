/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Serializability
public import Mathlib.Tactic.DeriveFintype

/-!
# Reads-from relation, final writes and view serializability

Schedules are lists of read and write operations `Op n X` of the transactions `0, …, n - 1` on
data items of type `X`, as in `CSLibExt.Databases.Serializability`. A schedule `s` is augmented to
`T_init · s · T_∞`: an initial transaction `T_init` writes every data item before `s`, and a final
transaction `T_∞` reads every data item after `s` (`AugmentedTxn`).

* `ReadsFrom s a x b`: in the augmented schedule, the transaction `b` reads the item `x` from the
  transaction `a`: some write of `x` by `a` precedes some read of `x` by `b`, with no other write
  of `x` between them, and `a ≠ b`.
* `FinalWrite s i x`: the transaction `i` performs the final write of `x` in `s`, that is,
  `T_∞` reads `x` from `i`.
* `ViewEquiv s s'`: `s'` is a permutation of `s` with the same reads-from triples.
* `ViewSerializable s`: some serial schedule (`IsSerial`) is view equivalent to `s`.

## References

* [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates* (§2) (not read;
  unverified)][papadimitriou1979serializability]
* G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the
  Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002, §3.7.1 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Databases

/-- **Transaction of an augmented schedule.** For a schedule of the transactions
$0, \dots, n - 1$, the transactions of its augmented schedule are an initial transaction
$T_{\mathrm{init}}$, which writes every data item before the schedule, the transactions
$0, \dots, n - 1$, and a final transaction $T_\infty$, which reads every data item after the
schedule.

Source: [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates*, J. ACM 26(4),
1979, pp. 631–653 (§2) (not read; unverified)][papadimitriou1979serializability]; G. Weikum and
G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency
Control and Recovery*, Morgan Kaufmann, 2002 (§3.7.1) (not read; unverified), for the augmented
schedule; the type of its transactions is this definition's convention. -/
inductive AugmentedTxn (n : ℕ)
  /-- The initial transaction, which writes every data item before the schedule. -/
  | initial
  /-- The transaction `i` of the schedule. -/
  | txn (i : Fin n)
  /-- The final transaction, which reads every data item after the schedule. -/
  | final
deriving DecidableEq, Fintype

variable {n : ℕ} {X : Type*}

/-- **Reads-from relation.** Let $s$ be a schedule: a list of read and write operations of the
transactions $0, \dots, n - 1$ on data items of a type $X$. Augment it with an initial transaction
$T_{\mathrm{init}}$ that writes every item before $s$ and a final transaction $T_\infty$ that
reads every item after $s$. For transactions $a$ and $b$ of the augmented schedule and an item
$x$, the transaction $b$ reads $x$ from $a$ in $s$, written $(a, x, b) \in \mathrm{RF}(s)$, when
$a \ne b$ and a write of $x$ by $a$ precedes a read of $x$ by $b$ in the augmented schedule with
no other write of $x$ strictly between them. Case by case:

- for transactions $i \ne j$ of $s$: some write of $x$ by $i$ occurs in $s$ before some read of
  $x$ by $j$, and no write of $x$ occurs in $s$ after that write and before that read;
- for $a = T_{\mathrm{init}}$ and a transaction $j$ of $s$: some read of $x$ by $j$ occurs in $s$
  and no write of $x$ occurs in $s$ before it;
- for a transaction $i$ of $s$ and $b = T_\infty$: some write of $x$ by $i$ occurs in $s$ and no
  write of $x$ occurs in $s$ after it;
- for $a = T_{\mathrm{init}}$ and $b = T_\infty$: no write of $x$ occurs in $s$;
- in no other case: $T_\infty$ writes nothing, $T_{\mathrm{init}}$ reads nothing, and
  $(i, x, i) \notin \mathrm{RF}(s)$.

An operation $c$ occurs before an operation $d$ in $s$ when an occurrence of $c$ comes before an
occurrence of $d$ in the list $s$.

Source: [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates*, J. ACM 26(4),
1979, pp. 631–653 (§2) (not read; unverified)][papadimitriou1979serializability]; G. Weikum and
G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency
Control and Recovery*, Morgan Kaufmann, 2002 (§3.7.1) (not read; unverified). The case-by-case
form over lists of operations is this definition's convention. -/
def ReadsFrom (s : List (Op n X)) : AugmentedTxn n → X → AugmentedTxn n → Prop
  | .txn i, x, .txn j => i ≠ j ∧ ∃ p q : Fin s.length, p < q ∧
      s[p].txn = i ∧ s[p].access = .write ∧ s[p].item = x ∧
      s[q].txn = j ∧ s[q].access = .read ∧ s[q].item = x ∧
      ∀ k : Fin s.length, p < k → k < q → s[k].access = .write → s[k].item ≠ x
  | .initial, x, .txn j => ∃ q : Fin s.length,
      s[q].txn = j ∧ s[q].access = .read ∧ s[q].item = x ∧
      ∀ k : Fin s.length, k < q → s[k].access = .write → s[k].item ≠ x
  | .txn i, x, .final => ∃ p : Fin s.length,
      s[p].txn = i ∧ s[p].access = .write ∧ s[p].item = x ∧
      ∀ k : Fin s.length, p < k → s[k].access = .write → s[k].item ≠ x
  | .initial, x, .final => ∀ w ∈ s, w.access = .write → w.item ≠ x
  | .initial, _, .initial => False
  | .txn _, _, .initial => False
  | .final, _, .initial => False
  | .final, _, .txn _ => False
  | .final, _, .final => False

instance instDecidableReadsFrom [DecidableEq X] (s : List (Op n X)) (a : AugmentedTxn n) (x : X)
    (b : AugmentedTxn n) : Decidable (ReadsFrom s a x b) := by
  cases a <;> cases b <;> dsimp only [ReadsFrom] <;> infer_instance

/-- **Final write.** In a schedule $s$, a transaction $i$ of $s$ performs the final write of a data
item $x$ when $(i, x, T_\infty) \in \mathrm{RF}(s)$, where $T_\infty$ is the final transaction of
the augmented schedule, which reads every item after $s$: some write of $x$ by $i$ occurs in $s$
and no write of $x$ occurs in $s$ after it, so that it is the last write of $x$ in the augmented
schedule.

Source: [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates*, J. ACM 26(4),
1979, pp. 631–653 (§2) (not read; unverified)][papadimitriou1979serializability]; G. Weikum and
G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency
Control and Recovery*, Morgan Kaufmann, 2002 (§3.7.1) (not read; unverified). -/
def FinalWrite (s : List (Op n X)) (i : Fin n) (x : X) : Prop :=
  ReadsFrom s (.txn i) x .final

instance instDecidableFinalWrite [DecidableEq X] (s : List (Op n X)) (i : Fin n) (x : X) :
    Decidable (FinalWrite s i x) :=
  inferInstanceAs (Decidable (ReadsFrom s (.txn i) x .final))

/-- **View equivalence.** Schedules $s$ and $s'$ are view equivalent when $s'$ is a permutation of
$s$ (the same operations, each as often) and $\mathrm{RF}(s) = \mathrm{RF}(s')$: for all
transactions $a$ and $b$ of the augmented schedules and every data item $x$,
$(a, x, b) \in \mathrm{RF}(s)$ if and only if $(a, x, b) \in \mathrm{RF}(s')$. Here
$(a, x, b) \in \mathrm{RF}(s)$ means that $b$ reads $x$ from $a$ in $s$: $a \ne b$ and a write of
$x$ by $a$ precedes a read of $x$ by $b$ in $T_{\mathrm{init}} \cdot s \cdot T_\infty$, with no
other write of $x$ strictly between them, where an initial transaction $T_{\mathrm{init}}$ writes
every item before $s$ and a final transaction $T_\infty$ reads every item after $s$. Thus for
each item the two schedules agree on which transactions read its initial value, which read
from each other transaction and who writes it last. The triples do not distinguish repeated reads
of an item by one transaction. The permutation need not keep the order of a transaction's own
operations.

Source: [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates*, J. ACM 26(4),
1979, pp. 631–653 (§2) (not read; unverified)][papadimitriou1979serializability]; G. Weikum and
G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency
Control and Recovery*, Morgan Kaufmann, 2002 (§3.7.1) (not read; unverified). -/
def ViewEquiv (s s' : List (Op n X)) : Prop :=
  s.Perm s' ∧ ∀ a x b, ReadsFrom s a x b ↔ ReadsFrom s' a x b

instance instDecidableViewEquiv [DecidableEq X] [Fintype X] (s s' : List (Op n X)) :
    Decidable (ViewEquiv s s') := by
  unfold ViewEquiv
  infer_instance

/-- **Reads-from relation, final writes, and view equivalence of schedules.** Let $s$ be a
schedule: a list of read operations $r_t[x]$ and write operations $w_t[x]$ of transactions
$t \in \{0, \dots, n - 1\}$ on data items $x$ of a type $X$. Augment $s$ to
$T_{\mathrm{init}} \cdot s \cdot T_\infty$, where an initial transaction $T_{\mathrm{init}}$
writes every item before $s$ and a final transaction $T_\infty$ reads every item after $s$.

- **Reads-from relation.** For transactions $a \ne b$ of the augmented schedule and an item $x$,
  the transaction $b$ reads $x$ from $a$ in $s$, written $(a, x, b) \in \mathrm{RF}(s)$, if a
  write of $x$ by $a$ precedes a read of $x$ by $b$ in $T_{\mathrm{init}} \cdot s \cdot T_\infty$
  and no other write of $x$ occurs strictly between them. So $T_{\mathrm{init}}$ is the source of
  a read in $s$ that no write of its item in $s$ precedes, and
  $(T_{\mathrm{init}}, x, T_\infty) \in \mathrm{RF}(s)$ exactly when $s$ has no write of $x$.
- **Final writes.** A transaction $i$ of $s$ performs the final write of $x$ in $s$ if
  $(i, x, T_\infty) \in \mathrm{RF}(s)$, that is, some write of $x$ by $i$ is the last write of
  $x$ in $s$.
- **View equivalence and view serializability.** Schedules $s$ and $s'$ are view equivalent if
  $s'$ is a permutation of $s$ (the same operations, each as often) and
  $\mathrm{RF}(s) = \mathrm{RF}(s')$. For each item this preserves the transactions reading its
  initial value, the reads-from pairs between transactions and the final writer. The triples do
  not distinguish repeated reads of an item by one transaction. The permutation need not keep
  the order of a transaction's own operations. The schedule $s$ is view serializable if it is
  view equivalent to some serial schedule, one in which, for any two distinct transactions,
  every operation of one occurs before every operation of the other.

An operation occurs before another in a schedule when an occurrence of the first comes before an
occurrence of the second in the list. In the standard read/write model, a schedule is a finite
schedule of committed transactions in which each transaction reads and writes each item at most
once and reads no item after writing it; the definitions here apply to every schedule. Compare the
decision problem View Serializability Feasible
(`MetaMathlibExt.Complexity.NPComplete.ViewSerializability.ViewSerializabilityFeasible`), stated
there with symbolic values: some serial schedule agrees with the given one on the final value of
every variable and on the value of every read.

Source: [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates*, J. ACM 26(4),
1979, pp. 631–653 (§2) (not read; unverified)][papadimitriou1979serializability]; G. Weikum and
G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency
Control and Recovery*, Morgan Kaufmann, 2002 (§3.7.1) (not read; unverified). -/
def ViewSerializable (s : List (Op n X)) : Prop := ∃ s', IsSerial s' ∧ ViewEquiv s s'

/-- **Standard schedule.** In a finite schedule of committed transactions, each transaction
reads each item at most once and writes it at most once, reading it first if it does both.
Equivalently, any two accesses to the same item by the same transaction must be a read followed
by a write. Commit events are implicit in the read/write model.

Source: G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and
the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002,
§3.8 (not read; unverified). -/
def IsStandardSchedule (s : List (Op n X)) : Prop :=
  s.Pairwise fun a b => a.txn = b.txn → a.item = b.item → a.access = .read ∧ b.access = .write

/-- If no operation occurs twice in a finite schedule $s$ and $t$ is conflict equivalent to $s$,
then $s$ and $t$ are view equivalent. This form, derived here, allows repeated accesses with
separate occurrence identifiers. -/
private theorem viewEquiv_of_conflictEquiv {s t : List (Op n X)} (hs : s.Nodup)
    (h : ConflictEquiv s t) : ViewEquiv s t := by
  classical
  have ht := h.1.nodup_iff.mp hs
  -- With distinct occurrences the sublist order is the order of the indices.
  have pair {l : List (Op n X)} (hl : l.Nodup) (p q : Fin l.length) :
      [l[p], l[q]].Sublist l ↔ p < q := by
    constructor
    · have hi : l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
        apply List.pairwise_iff_get.mpr
        intro i j hij
        rw [List.get_idxOf hl, List.get_idxOf hl]
        exact hij
      intro hsub
      have hlt : l.idxOf (l.get p) < l.idxOf (l.get q) :=
        List.pairwise_iff_forall_sublist.mp hi hsub
      rwa [List.get_idxOf hl, List.get_idxOf hl] at hlt
    · have hp : l.Pairwise (fun a b => [a, b].Sublist l) :=
        List.pairwise_of_forall_sublist fun hsub => hsub
      exact List.pairwise_iff_get.mp hp p q
  -- Match each position with the unique position of its operation in the other schedule.
  let e : Fin s.length ≃ Fin t.length := ((hs.getEquiv s).trans
    (Equiv.subtypeEquivRight fun _ => h.1.mem_iff)).trans (ht.getEquiv t).symm
  have get (p : Fin s.length) : t[e p] = s[p] :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (h.1.subset (s.get_mem p)))
  have ord (p q : Fin s.length) (hitem : s[p].item = s[q].item)
      (hw : s[p].access = .write ∨ s[q].access = .write) : e p < e q ↔ p < q := by
    have hm : s[p].OrderMatters s[q] :=
      (eq_or_ne s[p].txn s[q].txn).imp_right fun hne => ⟨hne, hitem, hw⟩
    rw [← pair ht, ← pair hs, get, get, h.2 _ _ hm]
  -- Reindex the reads and writes. The order test above also covers every intervening write.
  refine ⟨h.1, fun a x b => ?_⟩
  cases a <;> cases b <;>
    simp only [ReadsFrom, e.symm.exists_congr_left, e.symm.forall_congr_left, Equiv.symm_symm,
      get, h.1.mem_iff]
  · refine exists_congr fun q => ?_
    grind only
  · refine and_congr Iff.rfl (exists_congr fun p => exists_congr fun q => ?_)
    grind only
  · refine exists_congr fun p => ?_
    grind only

/-- **Conflict serializability strictly implies view serializability.** Let $s$ be a finite
schedule of committed transactions. Suppose each transaction performs at most one read and one
write per item and never reads an item after writing it. Every schedule conflict equivalent to
$s$ is view equivalent to $s$. Hence if $s$ is conflict serializable, it is view serializable.

For strictness, number three transactions from zero and take a single item $x$. The standard
schedule $r_0[x] w_1[x] w_0[x] w_2[x]$, with blind writes by transactions $1$ and $2$, is view
equivalent to the standard serial schedule $r_0[x] w_0[x] w_1[x] w_2[x]$ and is therefore view
serializable. Its precedence edges $0 \to 1$ and $1 \to 0$ form a cycle, and it is not conflict
serializable.

Source: G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and
the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002,
§3.8 (not read; unverified). -/
theorem conflictSerializability_strictly_implies_viewSerializability :
    (∀ {n : ℕ} {X : Type*} (s : List (Op n X)), IsStandardSchedule s →
      (∀ t, ConflictEquiv s t → ViewEquiv s t) ∧ (ConflictSerializable s → ViewSerializable s)) ∧
    (let r₀ : Op 3 Unit := ⟨0, 0, .read, ()⟩
     let w₀ : Op 3 Unit := ⟨0, 1, .write, ()⟩
     let w₁ : Op 3 Unit := ⟨1, 0, .write, ()⟩
     let w₂ : Op 3 Unit := ⟨2, 0, .write, ()⟩
     let s := [r₀, w₁, w₀, w₂]
     let t := [r₀, w₀, w₁, w₂]
     IsStandardSchedule s ∧ IsStandardSchedule t ∧ IsSerial t ∧ ViewEquiv s t ∧
       ViewSerializable s ∧ PrecedenceEdge s 0 1 ∧ PrecedenceEdge s 1 0 ∧
       ¬ ConflictSerializable s) := by
  constructor
  · intro n X s hs
    have hnd : s.Nodup := by
      apply List.Pairwise.imp _ hs
      rintro a b h rfl
      obtain ⟨hr, hw⟩ := h rfl rfl
      cases hr.symm.trans hw
    refine ⟨fun _ => viewEquiv_of_conflictEquiv hnd, ?_⟩
    rintro ⟨t, ht, h⟩
    exact ⟨t, ht, viewEquiv_of_conflictEquiv hnd h⟩
  · intro r₀ w₀ w₁ w₂ s t
    obtain ⟨hs, ht, hser, hv, h₀₁, h₁₀, hnd⟩ : IsStandardSchedule s ∧ IsStandardSchedule t ∧
        IsSerial t ∧ ViewEquiv s t ∧ PrecedenceEdge s 0 1 ∧ PrecedenceEdge s 1 0 ∧ s.Nodup := by
      unfold IsStandardSchedule
      decide +revert
    refine ⟨hs, ht, hser, hv, ⟨t, hser, hv⟩, h₀₁, h₁₀, fun hc => ?_⟩
    exact hc.isAcyclic hnd ⟨[0, 1], by decide, by decide,
      List.isChain_pair.mpr (edge_precedenceGraph.mpr h₀₁), edge_precedenceGraph.mpr h₁₀,
      fun i _ => List.mem_finRange i⟩

end Cslib.Databases
