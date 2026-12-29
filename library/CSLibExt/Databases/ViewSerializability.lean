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

end Cslib.Databases
