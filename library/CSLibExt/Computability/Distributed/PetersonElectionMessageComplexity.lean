/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.ChangRoberts
public import Mathlib.Data.Nat.Log
import CSLibExt.Computability.Distributed.ChangRobertsMessageComplexity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Message complexity of Peterson's ring election

Peterson's algorithm elects a leader on an asynchronous unidirectional ring of `N` processes in
phases. In each phase every candidate sends its current value and then a second message, and it
decides from the values of three candidates of the phase whether to go on to the next phase; the
other processes relay messages. Of the current values of two adjacent candidates at most one
survives a phase, so at least half of the candidates drop out in each phase, a sole survivor
remains after `⌈log₂ N⌉` phases, and `O(N log N)` messages are sent in every execution
([J. Aspnes, *Notes on Theory of Distributed Systems* (§5.2.3)][aspnes2026distributed],
presenting [G. L. Peterson, *An O(n log n) unidirectional algorithm for the circular extrema
problem*][peterson1982unidirectional]).

The model here follows `ChangRoberts`: processes `0, …, n`, each sending to its successor, a FIFO
channel into each process, and one labelled transition for each delivery; it counts every message
sent, the `n + 1` initial ones included. Its details are its own, as `Mode` and `deliver` set
out. A candidate's second message is the larger of its temporary value and the first value it
received. It stays a candidate, takes the first value as its new temporary value and starts the
next phase when the first value is at least its temporary value and the second value; otherwise
it becomes a relay, which forwards every value it receives. A process that receives its own
initial value is elected and stops. In the notes above, the second message forwards the first
value received instead, and the leader is the candidate whose first value received in a phase is
its own current value.

## Main definitions

* `Mode`, `State`: the modes of a process, and the states of the ring, which also count the
  phases each process has started and the messages sent.
* `deliver`, `lts`: one delivery at a process, and the labelled transition system of the
  deliveries.
* `initial`, `Reachable`: the initial state, in which every process has sent its initial value,
  and the states reachable from it.

## Main results

* `peterson_message_complexity`: for distinct initial values and `N = n + 1`, in every reachable
  state only a process with the largest initial value is elected, some process is elected once
  no delivery is possible, the processes that have started phase `p + 1` are at most half of
  those that have started phase `p ≥ 1`, every process has started at most `⌊log₂ N⌋ + 1`
  phases, and at most `2N⌊log₂ N⌋ + N` messages have been sent; every execution has at most
  `2N⌊log₂ N⌋ + N` deliveries.

## Implementation notes

The proof is an invariant of the reachable states with ghost data: the temporary value `T k q`
of each process `k` in each phase `q` it has started, the first value `F k q` it received in
that phase, and the number `c k` of deliveries at `k`. The `i`-th message that a process
receives, counting from `0` the delivered messages and then those in its channel, belongs to
phase `i / 2 + 1`: it is the first (`i` even) or the second (`i` odd) message of that phase of
the nearest process upstream that has started the phase, and every process in between is frozen
before that phase: it has not started the phase and never will. The invariant also records how
each process survived each phase it left and why each relay failed, and, for each temporary
value, the process whose initial value it is, with every process from that one to the holder
frozen.

The six statements follow:

* A process that has started phase `p + 1` has, as nearest upstream process that has started
  phase `p`, one that has not started phase `p + 1`, and distinct processes have distinct such
  neighbours: this is the halving. Iterated, `2 ^ (q - 1)` times the number of processes that
  have started phase `q` is at most `N`, which bounds the phases.
* If some process has started phase `q` and every process that has not is frozen, some process
  that has started it holds the largest initial value as its temporary value in phase `q`. When
  a process receives its own initial value, the path of that message and the arc of that value
  leave unfrozen only the processes that sent it, so that value is the largest one.
* With no delivery possible and nobody elected, every channel is empty; counting the messages
  each process received and sent makes every process a relay, and the relay downstream of the
  largest temporary value of the last phase contradicts the record of why it failed.
* A second message of phase `q` exists only once two processes have started phase `q`; with the
  halving, each process has received at most `2⌊log₂ N⌋ + 1` messages. The messages sent are
  the messages received, and each delivery receives one of them.

## References

* [G. L. Peterson, *An O(n log n) unidirectional algorithm for the circular extrema
  problem*][peterson1982unidirectional]
* [J. Aspnes, *Notes on Theory of Distributed Systems* (§5.2.3)][aspnes2026distributed]
-/

@[expose] public section

namespace Cslib.Distributed.PetersonElection

open ChangRoberts (succ pred)

/-- **Modes of a process in Peterson's ring election.** A process in mode `waitFirst tid` waits
for the first value of a phase and stores its temporary value `tid`. A process in mode
`waitSecond tid ntid` waits for the second value and stores both `tid` and the first value
received, `ntid`. The other two modes are `relay` and `elected`.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. There a process that receives its own initial value considers itself elected, and
how the election ends is left to the standard assumptions of Chang and Roberts; that an elected
process stops is introduced here. -/
inductive Mode where
  | waitFirst (tid : ℕ)
  | waitSecond (tid ntid : ℕ)
  | relay
  | elected
  deriving DecidableEq

/-- **States of Peterson's ring election.** The ring has processes $0, \dots, n$, and each sends
to its successor, as in the Chang–Roberts model. A state records, for each process, the FIFO
channel of the values sent to it and not yet received, oldest first, its mode, and the number of
the last phase it has started; it also records the number of messages sent so far.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring; the phase numbers and the messages sent are what its analysis in Section 3
counts. -/
structure State (n : ℕ) where
  chan : Fin (n + 1) → List ℕ
  mode : Fin (n + 1) → Mode
  phase : Fin (n + 1) → ℕ
  sent : ℕ

/-- **A delivery in Peterson's ring election.** Let $v$ assign a natural-number initial value to
each process $0, \dots, n$. Delivering at a process $k$ that is not elected removes the oldest
value $x$ from the channel into $k$, if there is one, and $k$ acts as in Peterson's basic
algorithm:

* if $x = v(k)$, process $k$ is elected, whatever its mode, and sends nothing;
* if $x \ne v(k)$ and $k$ is in mode `waitFirst tid`, it sends $\max(\mathrm{tid}, x)$ and
  waits for a second value, keeping $x$ as `ntid`;
* if $x \ne v(k)$ and $k$ is in mode `waitSecond tid ntid`, it survives the phase when
  $\max(\mathrm{tid}, x) \le \mathrm{ntid}$: it takes `ntid` as its new `tid`, starts the next
  phase and sends the new `tid`; otherwise it becomes a relay;
* if $x \ne v(k)$ and $k$ is a relay, it forwards $x$ to its successor.

Each sending appends a value to the channel into the successor of $k$ and adds one to the number
of messages sent.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. -/
def deliver {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) (k : Fin (n + 1)) : Option (State n) :=
  match s.chan k, s.mode k with
  | [], _ => none
  | _, .elected => none
  | x :: rest, md =>
      let c := Function.update s.chan k rest
      let send := fun y : ℕ => Function.update c (succ k) (c (succ k) ++ [y])
      if x = v k then some { s with chan := c, mode := Function.update s.mode k .elected }
      else
        match md with
        | .waitFirst tid =>
            some
              { s with
                chan := send (max tid x)
                mode := Function.update s.mode k (.waitSecond tid x)
                sent := s.sent + 1 }
        | .waitSecond tid ntid =>
            if max tid x ≤ ntid then
              some
                { chan := send ntid
                  mode := Function.update s.mode k (.waitFirst ntid)
                  phase := Function.update s.phase k (s.phase k + 1)
                  sent := s.sent + 1 }
            else some { s with chan := c, mode := Function.update s.mode k .relay }
        | .relay => some { s with chan := send x, sent := s.sent + 1 }
        | .elected => none

/-- **Peterson's ring election as a labelled transition system.** For initial values $v$, the
transitions labelled by a process $k$ are the deliveries at $k$.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. -/
def lts {n : ℕ} (v : Fin (n + 1) → ℕ) : LTS (State n) (Fin (n + 1)) where
  Tr s k t := deliver v s k = some t

/-- **Initial state of Peterson's ring election.** Every process is active in its first phase,
with its initial value as `tid`, and has sent that value to its successor: the channel into each
process $k$ holds the initial value of the predecessor of $k$, and $n + 1$ messages have been
sent.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, in which all processes are initially active and each starts by
sending its initial value. -/
def initial {n : ℕ} (v : Fin (n + 1) → ℕ) : State n :=
  ⟨fun k => [v (pred k)], fun k => .waitFirst (v k), fun _ => 1, n + 1⟩

/-- **Reachable states of Peterson's ring election.** A state is reachable for initial values $v$
when some finite sequence of deliveries leads to it from the initial state.

Source: introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional
algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems
4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an
asynchronous ring. -/
def Reachable {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) : Prop :=
  (lts v).CanReach (initial v) s

end Cslib.Distributed.PetersonElection

end

namespace Cslib.Distributed.PetersonElection

open ChangRoberts (succ pred gap travelled)

variable {n : ℕ} {v : Fin (n + 1) → ℕ} {s s' t : State n} {T T' F F' : Fin (n + 1) → ℕ → ℕ}
  {c c' : Fin (n + 1) → ℕ} {P : Fin (n + 1) → Prop} {u k m : Fin (n + 1)} {x : ℕ}
  {rest ys : List ℕ}

/-! ### Ring arithmetic -/

private theorem gap_add (a b c : Fin (n + 1)) :
    gap a b + gap b c = gap a c ∨ gap a b + gap b c = gap a c + (n + 1) := by
  grind [gap]

-- `m` lies strictly after `j` and strictly before `k` on the way from `j` to `k`.
private def Between {n : ℕ} (j k m : Fin (n + 1)) : Prop := m ≠ j ∧ gap j m < travelled j k

private theorem between_succ (hk : k ≠ u) : Between u (succ k) m ↔ Between u k m ∨ m = k := by
  unfold Between
  rw [ChangRoberts.travelled_succ hk, ChangRoberts.travelled_of_ne hk]
  grind [ChangRoberts.eq_of_gap_eq]

private theorem not_between_pred : ¬ Between (pred k) k m := by
  rintro ⟨hm, hlt⟩
  rw [ChangRoberts.travelled_pred] at hlt
  exact hm (ChangRoberts.eq_of_gap_eq_zero (Nat.lt_one_iff.mp hlt))

private theorem not_between_succ : ¬ Between k (succ k) m := by
  simpa only [ChangRoberts.pred_succ] using not_between_pred (k := succ k) (m := m)

private theorem between_self : Between k k m ↔ m ≠ k := by
  unfold Between
  rw [ChangRoberts.travelled_self]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.lt_succ_of_le (ChangRoberts.gap_le k m)⟩⟩

-- Two nearest upstream witnesses of the same property coincide.
private theorem upstream_unique {k j j' : Fin (n + 1)} (hj : P j) (hj' : P j')
    (h : ∀ m, Between j k m → ¬ P m) (h' : ∀ m, Between j' k m → ¬ P m) : j = j' := by
  by_contra hne
  have key : Between j k j' ∨ Between j' k j := by
    unfold Between
    grind [travelled, gap_add, ChangRoberts.gap_le, ChangRoberts.gap_pos]
  grind

-- Two processes with the same nearest upstream witness coincide.
private theorem upstream_inj {k k' j : Fin (n + 1)} (hk : P k) (hk' : P k')
    (h : ∀ m, Between j k m → ¬ P m) (h' : ∀ m, Between j k' m → ¬ P m) : k = k' := by
  by_contra hne
  have key : Between j k k' ∨ Between j k' k := by
    unfold Between
    grind [gap, travelled]
  grind

-- The nearest process downstream of `a` with a property.
private theorem exists_next {a j : Fin (n + 1)} (hj : P j) (hja : j ≠ a) :
    ∃ b, b ≠ a ∧ P b ∧ ∀ m, Between a b m → ¬ P m := by
  classical
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun m => m ≠ a ∧ P m)
    (gap a) ⟨j, by simp [hja, hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hmin
  refine ⟨b, hb.1, hb.2, fun m hm hPm => ?_⟩
  have := hmin m ⟨hm.1, hPm⟩
  have h2 := hm.2
  rw [ChangRoberts.travelled_of_ne hb.1] at h2
  omega

/-! ### The invariant -/

-- A mode from which a process never starts another phase.
private def Frozen (md : Mode) : Prop :=
  md = .relay ∨ md = .elected ∨ ∃ t x, md = .waitSecond t x ∧ x < t

-- `m` is frozen before phase `q`.
private def FrozenBefore {n : ℕ} (s : State n) (q : ℕ) (m : Fin (n + 1)) : Prop :=
  Frozen (s.mode m) ∧ s.phase m < q

-- `j` has started phase `q`, and every process after `j` and before `k` is frozen before it.
private def Upstream {n : ℕ} (s : State n) (q : ℕ) (k j : Fin (n + 1)) : Prop :=
  q ≤ s.phase j ∧ ∀ m, Between j k m → FrozenBefore s q m

-- The messages received by `m`, delivered or in its channel, given the deliveries `c`.
private def inCount {n : ℕ} (s : State n) (c : Fin (n + 1) → ℕ) (m : Fin (n + 1)) : ℕ :=
  c m + (s.chan m).length

-- The messages sent by `m`.
private def outCount {n : ℕ} (s : State n) (c : Fin (n + 1) → ℕ) (m : Fin (n + 1)) : ℕ :=
  inCount s c (succ m)

-- `k` has sent its second message of phase `r`.
private def SentSecond {n : ℕ} (s : State n) (c : Fin (n + 1) → ℕ) (k : Fin (n + 1)) (r : ℕ) :
    Prop :=
  r ≤ s.phase k ∧ 2 * r ≤ outCount s c k

-- The mode of `k` agrees with the ghost data and the counts: waiting for the first value of its
-- phase `p`, it has had `2p - 2` deliveries and sent `2p - 1` messages; waiting for the second,
-- `2p - 1` and `2p`; a relay has sent as many messages as it had deliveries, at least `2p`; an
-- elected process has sent at least `2p - 1`.
private def ModeOK {n : ℕ} (s : State n) (T F : Fin (n + 1) → ℕ → ℕ) (c : Fin (n + 1) → ℕ)
    (k : Fin (n + 1)) : Prop :=
  match s.mode k with
  | .waitFirst t => t = T k (s.phase k) ∧ c k + 2 = 2 * s.phase k ∧
      outCount s c k + 1 = 2 * s.phase k
  | .waitSecond t x => t = T k (s.phase k) ∧ x = F k (s.phase k) ∧ c k + 1 = 2 * s.phase k ∧
      outCount s c k = 2 * s.phase k
  | .relay => 2 * s.phase k ≤ c k ∧ outCount s c k = c k
  | .elected => 2 * s.phase k ≤ outCount s c k + 1

-- The message `y` received by `k` at position `idx`: phase `idx / 2 + 1`, first or second.
private def MsgOK {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) (T F : Fin (n + 1) → ℕ → ℕ)
    (c : Fin (n + 1) → ℕ) (k : Fin (n + 1)) (idx y : ℕ) : Prop :=
  ∃ j, Upstream s (idx / 2 + 1) k j ∧ (∀ m, Between j k m → v m ≠ y) ∧
    (idx % 2 = 0 → y = T j (idx / 2 + 1)) ∧
    (idx % 2 = 1 → y = max (T j (idx / 2 + 1)) (F j (idx / 2 + 1)) ∧ SentSecond s c j (idx / 2 + 1))

-- The first value `k` received in phase `r` is the temporary value in phase `r` of its nearest
-- upstream process `j ≠ k` that has started phase `r`, and is not the initial value of `k`.
private def FirstOK {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) (T F : Fin (n + 1) → ℕ → ℕ)
    (k : Fin (n + 1)) (r : ℕ) : Prop :=
  ∃ j, j ≠ k ∧ Upstream s r k j ∧ F k r = T j r ∧ F k r ≠ v k

-- `k` survived phase `r`: its nearest upstream process `j` that has started phase `r` has sent
-- its second message of the phase, the first value `j` received is at most its temporary value,
-- the first value `k` received is at least its own, and it is the temporary value of `k` in
-- phase `r + 1`.
private def SurvOK {n : ℕ} (s : State n) (T F : Fin (n + 1) → ℕ → ℕ) (c : Fin (n + 1) → ℕ)
    (k : Fin (n + 1)) (r : ℕ) : Prop :=
  ∃ j, Upstream s r k j ∧ SentSecond s c j r ∧ F j r ≤ T j r ∧ T k r ≤ F k r ∧ T k (r + 1) = F k r

-- `k` became a relay in its phase `p`: the first value it received is less than its temporary
-- value or than the second value, the one sent by its nearest upstream process `j` in phase `p`.
private def RelayOK {n : ℕ} (s : State n) (T F : Fin (n + 1) → ℕ → ℕ) (c : Fin (n + 1) → ℕ)
    (k : Fin (n + 1)) : Prop :=
  ∃ j, Upstream s (s.phase k) k j ∧ SentSecond s c j (s.phase k) ∧
    F k (s.phase k) < max (T k (s.phase k)) (max (T j (s.phase k)) (F j (s.phase k)))

-- The temporary value of `j` in phase `q` is the initial value of some `o`, and every process
-- from `o` to `j`, `o` included and `j` excluded, is frozen before phase `q`.
private def ArcOK {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) (T : Fin (n + 1) → ℕ → ℕ)
    (j : Fin (n + 1)) (q : ℕ) : Prop :=
  ∃ o, v o = T j q ∧ ∀ m, gap o m < gap o j → FrozenBefore s q m

-- The invariant of the reachable states, with the ghost data `T`, `F` and `c`.
private structure Inv {n : ℕ} (v : Fin (n + 1) → ℕ) (s : State n) (T F : Fin (n + 1) → ℕ → ℕ)
    (c : Fin (n + 1) → ℕ) : Prop where
  -- The messages sent are the messages received, delivered or waiting.
  sent : s.sent = ∑ m, inCount s c m
  -- Every process has started phase `1`.
  phase_pos : ∀ m, 1 ≤ s.phase m
  -- Each mode agrees with the ghost data and the counts.
  mode : ∀ m, ModeOK s T F c m
  -- The temporary value in phase `1` is the initial value.
  tid_one : ∀ m, T m 1 = v m
  -- Distinct processes that have started a phase have distinct temporary values in it.
  tid_inj : ∀ q j j', j ≠ j' → q ≤ s.phase j → q ≤ s.phase j' → T j q ≠ T j' q
  -- The phase, sender and value of every message received.
  msg : ∀ m i y, (s.chan m)[i]? = some y → MsgOK v s T F c m (c m + i) y
  -- The first value received in each phase whose second message was sent.
  first : ∀ m r, 1 ≤ r → SentSecond s c m r → FirstOK v s T F m r
  -- How each process survived each phase it left.
  surv : ∀ m r, 1 ≤ r → r < s.phase m → SurvOK s T F c m r
  -- Why each relay failed.
  relay : ∀ m, s.mode m = .relay → RelayOK s T F c m
  -- The process whose initial value each temporary value is.
  arc : ∀ j q, 1 ≤ q → q ≤ s.phase j → ArcOK v s T j q
  -- An elected process has the largest initial value.
  elected : ∀ m, s.mode m = .elected → ∀ m', v m' ≤ v m
  -- Once a process has received the second message of phase `q`, two processes have
  -- started phase `q`.
  two : ∀ m q, 1 ≤ q → 2 * q ≤ inCount s c m → ∃ i j, i ≠ j ∧ q ≤ s.phase i ∧ q ≤ s.phase j

/-! ### Consequences of the invariant -/

private theorem upstream_unique' {q : ℕ} {k j j' : Fin (n + 1)} (hj : q ≤ s.phase j)
    (h : ∀ m, Between j k m → s.phase m < q) (h' : Upstream s q k j') : j = j' :=
  upstream_unique (P := fun m => q ≤ s.phase m) hj h'.1 (fun m hm => not_le.mpr (h m hm))
    (fun m hm => not_le.mpr (h'.2 m hm).2)

private theorem upstream_unique'' {q : ℕ} {k j j' : Fin (n + 1)} (h : Upstream s q k j)
    (h' : Upstream s q k j') : j = j' :=
  upstream_unique' h.1 (fun m hm => (h.2 m hm).2) h'

private theorem outCount_ge (hI : Inv v s T F c) (k : Fin (n + 1)) :
    2 * s.phase k ≤ outCount s c k + 1 := by
  have h := hI.mode k
  unfold ModeOK at h
  split at h <;> omega

private theorem sentSecond_of_lt (hI : Inv v s T F c) {r : ℕ} (h : r < s.phase k) :
    SentSecond s c k r :=
  ⟨h.le, by have := outCount_ge hI k; omega⟩

private theorem sentSecond_of_waitSecond (hI : Inv v s T F c) {t x : ℕ}
    (h : s.mode k = .waitSecond t x) : SentSecond s c k (s.phase k) := by
  have hm := hI.mode k
  unfold ModeOK at hm
  rw [h] at hm
  exact ⟨le_rfl, hm.2.2.2.ge⟩

private theorem sentSecond_of_relay (hI : Inv v s T F c) (h : s.mode k = .relay) :
    SentSecond s c k (s.phase k) := by
  have hm := hI.mode k
  unfold ModeOK at hm
  rw [h] at hm
  exact ⟨le_rfl, by omega⟩

private theorem tid_le (hI : Inv v s T F c) {M q : ℕ} (hM : ∀ m, v m ≤ M) (hq : 1 ≤ q)
    {j : Fin (n + 1)} (hj : q ≤ s.phase j) : T j q ≤ M := by
  obtain ⟨o, ho, -⟩ := hI.arc j q hq hj
  rw [← ho]; exact hM o

private theorem fst_le (hI : Inv v s T F c) {M q : ℕ} (hM : ∀ m, v m ≤ M) (hq : 1 ≤ q)
    {j : Fin (n + 1)} (hj : SentSecond s c j q) : F j q ≤ M := by
  obtain ⟨i, -, hup, he, -⟩ := hI.first j q hq hj
  rw [he]; exact tid_le hI hM hq hup.1

-- If every process that has not started phase `q` is frozen, some process that has started it
-- holds the largest initial value as its temporary value in phase `q`.
private theorem exists_max_tid (hv : Function.Injective v) (hI : Inv v s T F c) (q : ℕ) (hq : 1 ≤ q)
    (hex : ∃ j, q ≤ s.phase j) (hfr : ∀ m, s.phase m < q → Frozen (s.mode m)) :
    ∃ h, q ≤ s.phase h ∧ ∀ m, v m ≤ T h q := by
  induction q, hq using Nat.le_induction with
  | base =>
    obtain ⟨h, -, hmax⟩ := Finset.exists_max_image Finset.univ v ⟨0, Finset.mem_univ _⟩
    exact ⟨h, hI.phase_pos h, fun m => by rw [hI.tid_one]; exact hmax m (Finset.mem_univ _)⟩
  | succ q hq ih =>
    obtain ⟨j, hj⟩ := hex
    obtain ⟨h, hh, hmax⟩ := ih ⟨j, by omega⟩ (fun m hm => hfr m (by omega))
    have hother : ∃ j', j' ≠ h ∧ q ≤ s.phase j' := by
      by_cases hjh : j = h
      · subst hjh
        obtain ⟨j', hj'h, hup, -⟩ := hI.first j q hq (sentSecond_of_lt hI (by omega))
        exact ⟨j', hj'h, hup.1⟩
      · exact ⟨j, hjh, by omega⟩
    obtain ⟨j', hj'h, hj'⟩ := hother
    obtain ⟨g, hgh, hg, hbtw⟩ := exists_next (P := fun m => q ≤ s.phase m) hj' hj'h
    have hbtw' : ∀ m, Between h g m → s.phase m < q := fun m hm => not_le.mp (hbtw m hm)
    by_cases hgq : q + 1 ≤ s.phase g
    · obtain ⟨jg, -, hupg, hFg, -⟩ := hI.first g q hq (sentSecond_of_lt hI (by omega))
      obtain ⟨-, -, -, -, -, hTg⟩ := hI.surv g q hq (by omega)
      grind [upstream_unique']
    · exfalso
      have hpg : s.phase g = q := by omega
      have hgfr := hfr g (by omega)
      rcases hgfr with hrel | hel | ⟨t, x, hws, hxt⟩
      · obtain ⟨j'', hup'', hpf'', hlt⟩ := hI.relay g hrel
        rw [hpg] at hup'' hpf'' hlt
        have e1 : h = j'' := upstream_unique' hh hbtw' hup''
        have hpfg := sentSecond_of_relay hI hrel
        rw [hpg] at hpfg
        obtain ⟨j3, -, hup3, hF3, -⟩ := hI.first g q hq hpfg
        have e3 : h = j3 := upstream_unique' hh hbtw' hup3
        rw [← e1] at hpf'' hlt
        rw [hF3, ← e3] at hlt
        have h1 := tid_le hI hmax hq hg
        have h2 := fst_le hI hmax hq hpf''
        omega
      · have hvg := hI.elected g hel
        obtain ⟨o, ho, harc⟩ := hI.arc h q hq hh
        have hog : o = g := hv (le_antisymm (hvg o) (by rw [ho]; exact hmax g))
        subst hog
        have hpos : gap o o < gap o h := by
          rw [ChangRoberts.gap_self]; exact ChangRoberts.gap_pos (Ne.symm hgh)
        have := (harc o hpos).2
        omega
      · have hm := hI.mode g
        unfold ModeOK at hm
        rw [hws] at hm
        obtain ⟨ht, hx, -, -⟩ := hm
        have hpfg := sentSecond_of_waitSecond hI hws
        rw [hpg] at hpfg
        obtain ⟨j3, -, hup3, hF3, -⟩ := hI.first g q hq hpfg
        have e3 : h = j3 := upstream_unique' hh hbtw' hup3
        rw [hpg] at ht hx
        rw [hx, hF3, ← e3, ht] at hxt
        have := tid_le hI hmax hq hg
        omega

/-! ### Ring arithmetic for paths -/

private theorem gap_lt_of_not_between (hmu : m ≠ u) (h : ¬ Between u k m) : gap k m < gap k u := by
  unfold Between at h
  grind [travelled, gap_add, ChangRoberts.gap_le, ChangRoberts.gap_pos]

private theorem gap_lt_of_not_between_two {i u k m : Fin (n + 1)} (hiu : i ≠ u) (hmi : m ≠ i)
    (hmu : m ≠ u) (h1 : ¬ Between i u m) (h2 : ¬ Between u k m) : gap k m < gap k i := by
  unfold Between at h1 h2
  grind [travelled, gap_add, ChangRoberts.gap_le, ChangRoberts.gap_pos]

private theorem lt_or_eq_or_between {o : Fin (n + 1)} (h : gap o m < gap o k) :
    gap o m < gap o u ∨ m = u ∨ Between u k m := by
  unfold Between
  grind [gap, travelled]

/-! ### A process that receives its own initial value -/

-- A process that receives its own initial value has the largest one.
private theorem max_of_receive_own (hv : Function.Injective v) (hI : Inv v s T F c)
    (hchan : s.chan k = x :: rest) (hx : x = v k) : ∀ m, v m ≤ v k := by
  obtain ⟨u, hup, -, heven, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  set q := (c k + 0) / 2 + 1 with hqdef
  have hq : 1 ≤ q := by omega
  -- the value is the temporary value of `u`, or the one `u` received first
  have hcases : x = T u q ∨ (x = F u q ∧ T u q ≤ x ∧ SentSecond s c u q) := by
    grind
  rcases hcases with hxT | ⟨hxF, hTx, hpf⟩
  · obtain ⟨o, ho, harc⟩ := hI.arc u q hq hup.1
    have hok : o = k := hv (by rw [ho, ← hxT, hx])
    subst hok
    have hall : ∀ m, m ≠ u → FrozenBefore s q m := by
      intro m hmu
      by_cases hb : Between u o m
      · exact hup.2 m hb
      · exact harc m (gap_lt_of_not_between hmu hb)
    obtain ⟨h, hh, hmax⟩ := exists_max_tid hv hI q hq ⟨u, hup.1⟩ (fun m hm => by
      by_cases hmu : m = u
      · subst hmu; have := hup.1; omega
      · exact (hall m hmu).1)
    have hhu : h = u := by
      by_contra hne; have := (hall h hne).2; omega
    subst hhu
    intro m; rw [← hx, hxT]; exact hmax m
  · obtain ⟨i, hiu, hupi, hFi, -⟩ := hI.first u q hq hpf
    obtain ⟨o, ho, harc⟩ := hI.arc i q hq hupi.1
    have hok : o = k := hv (by rw [ho, ← hFi, ← hxF, hx])
    subst hok
    have hall : ∀ m, m ≠ i → m ≠ u → FrozenBefore s q m := by
      intro m hmi hmu
      by_cases hb1 : Between i u m
      · exact hupi.2 m hb1
      by_cases hb2 : Between u o m
      · exact hup.2 m hb2
      · exact harc m (gap_lt_of_not_between_two hiu hmi hmu hb1 hb2)
    obtain ⟨h, hh, hmax⟩ := exists_max_tid hv hI q hq ⟨u, hup.1⟩ (fun m hm => by
      by_cases hmi : m = i
      · subst hmi; have := hupi.1; omega
      by_cases hmu : m = u
      · subst hmu; have := hup.1; omega
      · exact (hall m hmi hmu).1)
    have hhx : T h q ≤ x := by
      by_cases hhi : h = i
      · subst hhi; rw [hxF, hFi]
      by_cases hhu : h = u
      · subst hhu; exact hTx
      · have := (hall h hhi hhu).2; omega
    intro m; rw [← hx]; exact (hmax m).trans hhx

-- The first message of a phase never comes back to its own sender.
private theorem first_ne_self (hv : Function.Injective v) (hI : Inv v s T F c) (hx : x ≠ v k)
    {r : ℕ} (hr : 1 ≤ r) (hup : Upstream s r k k) (hval : x = T k r)
    (hpath : ∀ m, Between k k m → v m ≠ x) : False := by
  have hall : ∀ m, m ≠ k → FrozenBefore s r m := fun m hm => hup.2 m (between_self.mpr hm)
  obtain ⟨h, hh, hmax⟩ := exists_max_tid hv hI r hr ⟨k, hup.1⟩ (fun m hm => by
    by_cases hmk : m = k
    · subst hmk; have := hup.1; omega
    · exact (hall m hmk).1)
  have hhk : h = k := by
    by_contra hne; have := (hall h hne).2; omega
  subst hhk
  obtain ⟨jm, -, hjm⟩ := Finset.exists_max_image Finset.univ v ⟨h, Finset.mem_univ _⟩
  obtain ⟨o, ho, -⟩ := hI.arc h r hr hup.1
  have h1 : v jm ≤ x := by rw [hval]; exact hmax jm
  have h2 : x ≤ v jm := by rw [hval, ← ho]; exact hjm o (Finset.mem_univ _)
  by_cases hjk : jm = h
  · subst hjk; exact hx (le_antisymm h2 h1)
  · exact hpath jm (between_self.mpr hjk) (le_antisymm h1 h2)

/-! ### Transfer along a step -/

private theorem succ_inj {a b : Fin (n + 1)} : succ a = succ b ↔ a = b :=
  ⟨fun h => by simpa [ChangRoberts.pred_succ] using congrArg pred h, fun h => h ▸ rfl⟩

-- What a step keeps of the old state and ghost data.
private structure Mono {n : ℕ} (s s' : State n) (T T' F F' : Fin (n + 1) → ℕ → ℕ)
    (c c' : Fin (n + 1) → ℕ) : Prop where
  phase_le : ∀ m, s.phase m ≤ s'.phase m
  frozen : ∀ q m, FrozenBefore s q m → FrozenBefore s' q m
  sentSecond : ∀ j r, SentSecond s c j r → SentSecond s' c' j r
  tid : ∀ j q, q ≤ s.phase j → T' j q = T j q
  fst : ∀ j q, SentSecond s c j q → F' j q = F j q

private theorem Mono.upstream (M : Mono s s' T T' F F' c c') {q : ℕ} {k j : Fin (n + 1)}
    (h : Upstream s q k j) : Upstream s' q k j :=
  ⟨h.1.trans (M.phase_le j), fun m hm => M.frozen q m (h.2 m hm)⟩

private theorem Mono.msg (M : Mono s s' T T' F F' c c') {idx y : ℕ} (h : MsgOK v s T F c k idx y) :
    MsgOK v s' T' F' c' k idx y := by
  obtain ⟨j, hup, hpath, he, ho⟩ := h
  refine ⟨j, M.upstream hup, hpath, fun h0 => ?_, fun h1 => ?_⟩
  · rw [M.tid j _ hup.1]; exact he h0
  · obtain ⟨hy, hpf⟩ := ho h1
    rw [M.tid j _ hup.1, M.fst j _ hpf]; exact ⟨hy, M.sentSecond j _ hpf⟩

private theorem Mono.first (M : Mono s s' T T' F F' c c') {r : ℕ} (hpf : SentSecond s c k r)
    (h : FirstOK v s T F k r) : FirstOK v s' T' F' k r := by
  obtain ⟨j, hjk, hup, he, hne⟩ := h
  refine ⟨j, hjk, M.upstream hup, ?_, ?_⟩
  · rw [M.fst k r hpf, M.tid j r hup.1]; exact he
  · rw [M.fst k r hpf]; exact hne

private theorem Mono.surv (M : Mono s s' T T' F F' c c') {r : ℕ} (hr : r < s.phase k)
    (hpf : SentSecond s c k r) (h : SurvOK s T F c k r) : SurvOK s' T' F' c' k r := by
  obtain ⟨j, hup, hpfj, h1, h2, h3⟩ := h
  refine ⟨j, M.upstream hup, M.sentSecond j r hpfj, ?_, ?_, ?_⟩
  · rw [M.fst j r hpfj, M.tid j r hup.1]; exact h1
  · rw [M.tid k r hr.le, M.fst k r hpf]; exact h2
  · rw [M.tid k (r + 1) hr, M.fst k r hpf]; exact h3

private theorem Mono.relay (M : Mono s s' T T' F F' c c') (hph : s'.phase k = s.phase k)
    (hpf : SentSecond s c k (s.phase k)) (h : RelayOK s T F c k) : RelayOK s' T' F' c' k := by
  obtain ⟨j, hup, hpfj, hlt⟩ := h
  unfold RelayOK
  rw [hph]
  refine ⟨j, M.upstream hup, M.sentSecond j _ hpfj, ?_⟩
  rw [M.fst k _ hpf, M.tid k _ le_rfl, M.tid j _ hup.1, M.fst j _ hpfj]; exact hlt

private theorem Mono.arc (M : Mono s s' T T' F F' c c') {j : Fin (n + 1)} {q : ℕ}
    (hq : q ≤ s.phase j) (h : ArcOK v s T j q) : ArcOK v s' T' j q := by
  obtain ⟨o, ho, harc⟩ := h
  exact ⟨o, by rw [M.tid j q hq]; exact ho, fun m hm => M.frozen q m (harc m hm)⟩

-- A step from `s` to `s'` at `k`: `k` receives the head `x` of its channel, with `rest` left, and
-- appends `ys` to the channel into its successor; the other modes and phases do not change.
private structure Step {n : ℕ} (s s' : State n) (k : Fin (n + 1)) (x : ℕ) (rest ys : List ℕ) :
    Prop where
  head : s.chan k = x :: rest
  succ_ne : ys ≠ [] → succ k ≠ k := by simp
  length_le : ys.length ≤ 1 := by simp
  chan : s'.chan = Function.update (Function.update s.chan k rest) (succ k)
    (Function.update s.chan k rest (succ k) ++ ys) := by simp
  sent : s'.sent = s.sent + ys.length := by simp
  mode : ∀ m, m ≠ k → s'.mode m = s.mode m := by simp +contextual
  phase : ∀ m, m ≠ k → s'.phase m = s.phase m := by simp +contextual
  phase_le : s.phase k ≤ s'.phase k := by simp
  frozen : Frozen (s.mode k) → Frozen (s'.mode k) ∧ s'.phase k = s.phase k := by simp [Frozen]

private theorem Step.chan_eq (S : Step s s' k x rest ys) (m : Fin (n + 1)) :
    s'.chan m = if m = k then rest else s.chan m ++ if m = succ k then ys else [] := by
  rw [S.chan]
  grind [S.succ_ne]

private theorem Step.inCount (S : Step s s' k x rest ys) (m : Fin (n + 1)) :
    inCount s' (Function.update c k (c k + 1)) m =
      inCount s c m + if m = succ k then ys.length else 0 := by
  have := S.succ_ne
  unfold PetersonElection.inCount; rw [S.chan_eq]; grind [S.head]

private theorem Step.outCount (S : Step s s' k x rest ys) (m : Fin (n + 1)) :
    outCount s' (Function.update c k (c k + 1)) m =
      outCount s c m + if m = k then ys.length else 0 := by
  unfold PetersonElection.outCount; rw [S.inCount]; simp only [succ_inj]

private theorem Step.mono (S : Step s s' k x rest ys)
    (hT : ∀ j q, q ≤ s.phase j → T' j q = T j q) (hF : ∀ j q, SentSecond s c j q → F' j q = F j q) :
    Mono s s' T T' F F' c (Function.update c k (c k + 1)) := by
  have hph : ∀ m, s.phase m ≤ s'.phase m := by grind [S.phase, S.phase_le]
  refine ⟨hph, fun q m h => ?_, fun j r h => ⟨h.1.trans (hph j), h.2.trans ?_⟩, hT, hF⟩
  · grind [S.mode, S.phase, S.frozen, FrozenBefore]
  · rw [S.outCount]; omega

-- What a step at `k` that sends `ys` has to establish about `k` and about the new messages.
private structure StepOK {n : ℕ} (v : Fin (n + 1) → ℕ) (s s' : State n)
    (T' F' : Fin (n + 1) → ℕ → ℕ) (c c' : Fin (n + 1) → ℕ) (k : Fin (n + 1)) (ys : List ℕ) :
    Prop where
  mode : ModeOK s' T' F' c' k
  msg : ∀ y ∈ ys, MsgOK v s' T' F' c' (succ k) (outCount s c k) y := by simp
  first : ∀ r, 1 ≤ r → SentSecond s' c' k r → ¬ SentSecond s c k r → FirstOK v s' T' F' k r
  surv : ∀ r, 1 ≤ r → r < s'.phase k → ¬ r < s.phase k → SurvOK s' T' F' c' k r := by
    exact fun _ _ h1 h2 => absurd h1 h2
  relay : s'.mode k = .relay → s.mode k ≠ .relay → RelayOK s' T' F' c' k := by simp
  arc : ∀ q, 1 ≤ q → q ≤ s'.phase k → ¬ q ≤ s.phase k → ArcOK v s' T' k q := by
    exact fun _ _ h1 h2 => absurd h1 h2
  elected : s'.mode k = .elected → ∀ m, v m ≤ v k := by simp
  tid_inj : ∀ q j, j ≠ k → q ≤ s'.phase k → ¬ q ≤ s.phase k → q ≤ s'.phase j →
      T' k q ≠ T' j q := by
    exact fun _ _ _ h1 h2 => absurd h1 h2
  two : ys ≠ [] → ∀ q, 1 ≤ q → 2 * q = outCount s c k + 1 →
    ∃ i j, i ≠ j ∧ q ≤ s'.phase i ∧ q ≤ s'.phase j := by simp

-- A step at `k`: everything carries over, given the facts about `k` and its new message.
private theorem inv_frame (hI : Inv v s T F c) (S : Step s s' k x rest ys)
    (hT : ∀ j q, q ≤ s.phase j → T' j q = T j q) (hF : ∀ j q, SentSecond s c j q → F' j q = F j q)
    (H : Mono s s' T T' F F' c (Function.update c k (c k + 1)) →
      outCount s' (Function.update c k (c k + 1)) k = outCount s c k + ys.length →
      StepOK v s s' T' F' c (Function.update c k (c k + 1)) k ys) :
    Inv v s' T' F' (Function.update c k (c k + 1)) := by
  have M : Mono s s' T T' F F' c (Function.update c k (c k + 1)) := S.mono hT hF
  have hlen := S.inCount (c := c)
  have houtc := S.outCount (c := c)
  replace H := H M (by simp [houtc])
  have hmode := S.mode
  have hphase := S.phase
  have hchan := S.chan_eq
  have hpf_ne : ∀ j r, j ≠ k → SentSecond s' (Function.update c k (c k + 1)) j r →
      SentSecond s c j r := by grind [SentSecond]
  constructor
  case sent =>
    rw [S.sent, hI.sent, Finset.sum_congr rfl (fun m _ => hlen m), Finset.sum_add_distrib]
    simp
  case phase_pos => exact fun m => (hI.phase_pos m).trans (M.phase_le m)
  case mode =>
    intro m
    by_cases hmk : m = k
    · exact hmk ▸ H.mode
    · have hm := hI.mode m
      unfold ModeOK at hm ⊢
      rw [hmode m hmk, hphase m hmk, Function.update_of_ne hmk, houtc, ite_eq_right hmk,
        Nat.add_zero, hT m _ le_rfl]
      cases hmd : s.mode m <;> rw [hmd] at hm <;> try exact hm
      rw [hF m _ (sentSecond_of_waitSecond hI hmd)]
      exact hm
  case tid_one => exact fun m => (hT m 1 (hI.phase_pos m)).trans (hI.tid_one m)
  case tid_inj => grind [hI.tid_inj, H.tid_inj]
  case msg =>
    intro m i y hy
    rw [hchan] at hy
    by_cases hmk : m = k
    · subst hmk
      have := M.msg (hI.msg m (i + 1) y (by grind [S.head]))
      grind
    · rw [Function.update_of_ne hmk]
      by_cases hi : i < (s.chan m).length
      · exact M.msg (hI.msg m i y (by grind))
      · have := H.msg y
        have := S.length_le
        grind [outCount, inCount]
  case first =>
    intro m r hr h
    by_cases h0 : SentSecond s c m r
    · exact M.first h0 (hI.first m r hr h0)
    · obtain rfl : m = k := by grind
      exact H.first r hr h h0
  case surv =>
    intro m r hr h
    by_cases h0 : r < s.phase m
    · exact M.surv h0 (sentSecond_of_lt hI h0) (hI.surv m r hr h0)
    · obtain rfl : m = k := by grind
      exact H.surv r hr h h0
  case relay =>
    intro m h
    by_cases h0 : s.mode m = .relay
    · refine M.relay ?_ (sentSecond_of_relay hI h0) (hI.relay m h0)
      by_cases hmk : m = k
      · subst m; exact (S.frozen (Or.inl h0)).2
      · exact S.phase m hmk
    · obtain rfl : m = k := by grind
      exact H.relay h h0
  case arc =>
    intro j q hq h
    by_cases h0 : q ≤ s.phase j
    · exact M.arc h0 (hI.arc j q hq h0)
    · obtain rfl : j = k := by grind
      exact H.arc q hq h h0
  case elected =>
    intro m h
    by_cases hmk : m = k
    · subst m; exact H.elected h
    · exact hI.elected m ((hmode m hmk).symm.trans h)
  case two =>
    intro m q hq h2
    by_cases h0 : 2 * q ≤ inCount s c m
    · obtain ⟨i, j, hij, hi, hj⟩ := hI.two m q hq h0
      exact ⟨i, j, hij, hi.trans (M.phase_le i), hj.trans (M.phase_le j)⟩
    · have := S.length_le
      exact H.two (by grind) q hq (by grind [outCount])

/-! ### The five kinds of delivery -/

private theorem eq_of_succ_self (h : succ k = k) (m : Fin (n + 1)) : m = k := by
  by_contra hm
  exact not_between_succ (k := k) (m := m) (by rw [h, between_self]; exact hm)

-- A delivery that sends something has a successor different from the receiver.
private theorem succ_ne_of_send (hI : Inv v s T F c) (hchan : s.chan k = x :: rest) (hx : x ≠ v k) :
    succ k ≠ k := by
  intro hs
  have hall := eq_of_succ_self hs
  obtain ⟨u, hup, -, heven, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  have hq : 1 ≤ (c k + 0) / 2 + 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one (c k + 0) with h0 | h1
  · obtain ⟨o, ho, -⟩ := hI.arc u _ hq hup.1
    rw [hall o, hall u] at ho
    exact hx ((heven h0).trans (by rw [hall u]; exact ho.symm))
  · obtain ⟨-, hpf⟩ := hodd h1
    obtain ⟨i, hiu, -⟩ := hI.first u _ hq hpf
    exact hiu ((hall i).trans (hall u).symm)

private theorem modeOK_waitFirst (hI : Inv v s T F c) {t : ℕ} (h : s.mode k = .waitFirst t) :
    t = T k (s.phase k) ∧ c k + 2 = 2 * s.phase k ∧ outCount s c k + 1 = 2 * s.phase k := by
  have hm := hI.mode k; unfold ModeOK at hm; rw [h] at hm; exact hm

private theorem modeOK_waitSecond (hI : Inv v s T F c) {t x : ℕ} (h : s.mode k = .waitSecond t x) :
    t = T k (s.phase k) ∧ x = F k (s.phase k) ∧ c k + 1 = 2 * s.phase k ∧
      outCount s c k = 2 * s.phase k := by
  have hm := hI.mode k; unfold ModeOK at hm; rw [h] at hm; exact hm

private theorem modeOK_relay (hI : Inv v s T F c) (h : s.mode k = .relay) :
    2 * s.phase k ≤ c k ∧ outCount s c k = c k := by
  have hm := hI.mode k; unfold ModeOK at hm; rw [h] at hm; exact hm

private theorem FrozenBefore.mono {q q' : ℕ} {m : Fin (n + 1)} (h : FrozenBefore s q m)
    (hq : q ≤ q') : FrozenBefore s q' m :=
  ⟨h.1, lt_of_lt_of_le h.2 hq⟩

private theorem step_elect (hv : Function.Injective v) (hI : Inv v s T F c)
    (hchan : s.chan k = x :: rest) (hx : x = v k) (h : deliver v s k = some t) :
    Inv v t T F (Function.update c k (c k + 1)) := by
  have hmax := max_of_receive_own hv hI hchan hx
  have hout := outCount_ge hI k
  unfold deliver at h
  rw [hchan, hx] at h
  cases hmd : s.mode k <;> rw [hmd] at h <;>
    simp only [ite_true, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals
    exact inv_frame hI (ys := []) { head := hchan } (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      fun _ ho => {
        mode := by simpa [ModeOK, ho] using hout
        first := fun r _ h h0 => absurd ⟨h.1, by simpa [ho] using h.2⟩ h0
        elected := fun _ => hmax }

private theorem step_waitFirst (hv : Function.Injective v) (hI : Inv v s T F c) {tid : ℕ}
    (hchan : s.chan k = x :: rest) (hx : x ≠ v k) (hmd : s.mode k = .waitFirst tid)
    (h : deliver v s k = some t) :
    Inv v t T (Function.update F k (Function.update (F k) (s.phase k) x))
      (Function.update c k (c k + 1)) := by
  obtain ⟨htid, hck, hok⟩ := modeOK_waitFirst hI hmd
  have hr1 := hI.phase_pos k
  obtain ⟨u, hup, hpath, heven, -⟩ := hI.msg k 0 x (by simp [hchan])
  rw [show (c k + 0) / 2 + 1 = s.phase k by omega] at hup heven
  have hxu := heven (by omega)
  have huk : u ≠ k := by
    rintro rfl
    exact first_ne_self hv hI hx hr1 hup hxu hpath
  have hsk := succ_ne_of_send hI hchan hx
  unfold deliver at h
  rw [hchan, hmd] at h
  simp only [hx, ite_false, Option.some.injEq] at h
  subst h
  refine inv_frame hI (ys := [max tid x])
    { head := hchan, succ_ne := fun _ => hsk, frozen := by simp [hmd, Frozen] }
    (fun _ _ _ => rfl) (fun j q h => ?_) fun M ho => ?_
  · have := h.2
    by_cases hjk : j = k
    · subst hjk; simp [show q ≠ s.phase j by omega]
    · simp [hjk]
  have h1 : outCount s c k / 2 + 1 = s.phase k := by omega
  simp only [List.length_singleton] at ho
  exact {
    mode := by simp [ModeOK, ho]; omega
    msg := by
      -- its second message of the phase
      simp only [List.mem_singleton, forall_eq]
      refine ⟨k, ⟨h1.le, fun m hm => absurd hm not_between_succ⟩,
        fun m hm => absurd hm not_between_succ, fun h => by omega, fun _ => ?_⟩
      rw [h1]
      exact ⟨by simp [htid], le_rfl, by omega⟩
    first := fun r _ h h0 => by
      obtain rfl : r = s.phase k := by
        have h1 := h.1; have h2 := h.2
        by_contra hne; exact h0 ⟨h1, by omega⟩
      exact ⟨u, huk, M.upstream hup, by simp [hxu], by simp [hx]⟩
    two := fun _ q _ hq => by
      obtain rfl : q = s.phase k := by omega
      exact ⟨k, u, huk.symm, le_rfl, hup.1⟩ }

private theorem step_survive (hI : Inv v s T F c) {tid ntid : ℕ} (hchan : s.chan k = x :: rest)
    (hx : x ≠ v k) (hmd : s.mode k = .waitSecond tid ntid) (hle : max tid x ≤ ntid)
    (h : deliver v s k = some t) :
    Inv v t (Function.update T k (Function.update (T k) (s.phase k + 1) ntid)) F
      (Function.update c k (c k + 1)) := by
  obtain ⟨htid, hntid, hck, hok⟩ := modeOK_waitSecond hI hmd
  have hr1 := hI.phase_pos k
  obtain ⟨j, hjk, hupj, hFj, -⟩ := hI.first k (s.phase k) hr1 (sentSecond_of_waitSecond hI hmd)
  obtain ⟨u, hup, -, -, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  rw [show (c k + 0) / 2 + 1 = s.phase k by omega] at hup hodd
  obtain ⟨hxu, hpfu⟩ := hodd (by omega)
  obtain rfl : j = u := upstream_unique'' hupj hup
  have hnt : ntid = T j (s.phase k) := hntid.trans hFj
  obtain ⟨i, hij, hupi, hFi, -⟩ := hI.first j (s.phase k) hr1 hpfu
  have hFlt : F j (s.phase k) < T j (s.phase k) := by
    have := hI.tid_inj _ i j hij hupi.1 hup.1
    omega
  have hphj : s.phase j = s.phase k := by
    by_contra hne
    obtain ⟨-, -, -, -, h2, -⟩ := hI.surv j (s.phase k) hr1 (lt_of_le_of_ne hup.1 (Ne.symm hne))
    omega
  have hfrj : Frozen (s.mode j) := by
    have hm := hI.mode j
    have := hpfu.2
    unfold ModeOK at hm
    unfold Frozen
    split at hm <;> grind
  have hsk := succ_ne_of_send hI hchan hx
  unfold deliver at h
  rw [hchan, hmd] at h
  simp only [hx, hle, ite_true, ite_false, Option.some.injEq] at h
  subst h
  have hT' : ∀ m q, q ≤ s.phase m →
      Function.update T k (Function.update (T k) (s.phase k + 1) ntid) m q = T m q := by
    intro m q hq
    by_cases hmk : m = k
    · subst hmk; simp [show q ≠ s.phase m + 1 by omega]
    · simp [hmk]
  refine inv_frame hI (ys := [ntid]) { head := hchan, succ_ne := fun _ => hsk, frozen := ?_ } hT'
    (fun _ _ _ => rfl) fun M ho => ?_
  · rw [hmd]; rintro (h | h | ⟨t, y, h, hyt⟩) <;> cases h
    omega
  have h1 : outCount s c k / 2 + 1 = s.phase k + 1 := by omega
  simp only [List.length_singleton] at ho
  exact {
    mode := by simp [ModeOK, ho]; omega
    msg := by
      -- the first message of its new phase
      simp only [List.mem_singleton, forall_eq]
      exact ⟨k, ⟨by simp [h1], fun m hm => absurd hm not_between_succ⟩,
        fun m hm => absurd hm not_between_succ, fun _ => by simp [h1],
        fun h => by omega⟩
    first := fun r _ h h0 => by
      have h1 := h.1; have h2 := h.2
      simp only [Function.update_self] at h1
      exact absurd ⟨by omega, by omega⟩ h0
    surv := fun r _ h1 h2 => by
      simp only [Function.update_self] at h1
      obtain rfl : r = s.phase k := by omega
      refine ⟨j, M.upstream hup, M.sentSecond j _ hpfu, ?_, ?_, by simp [hntid]⟩ <;> grind
    arc := fun q _ h1 h2 => by
      simp only [Function.update_self] at h1
      obtain rfl : q = s.phase k + 1 := by omega
      obtain ⟨o, ho, harcj⟩ := hI.arc j (s.phase k) hr1 hup.1
      refine ⟨o, by simp [ho, hnt], fun m hm => ?_⟩
      rcases lt_or_eq_or_between (u := j) hm with hlt | rfl | hb
      · exact FrozenBefore.mono (M.frozen _ m (harcj m hlt)) (Nat.le_succ _)
      · simp only [FrozenBefore, Function.update_of_ne hjk]
        exact ⟨hfrj, by omega⟩
      · exact FrozenBefore.mono (M.frozen _ m (hup.2 m hb)) (Nat.le_succ _)
    tid_inj := fun q j' hj'k h1 h2 h3 => by
      simp only [Function.update_self, Function.update_of_ne hj'k] at h1 h3 ⊢
      obtain rfl : q = s.phase k + 1 := by omega
      obtain ⟨-, -, -, -, -, hT3⟩ := hI.surv j' (s.phase k) hr1 h3
      obtain ⟨i', hi'j', hupi', hFi', -⟩ := hI.first j' (s.phase k) hr1 (sentSecond_of_lt hI h3)
      have hi'j : i' ≠ j := by
        rintro rfl
        exact hj'k (upstream_inj (P := fun m => s.phase k ≤ s.phase m) (by omega) le_rfl
          (fun m hm => not_le.mpr (hupi'.2 m hm).2) (fun m hm => not_le.mpr (hup.2 m hm).2))
      rw [Function.update_self, hT3, hFi', hnt]
      exact hI.tid_inj _ j i' hi'j.symm hup.1 hupi'.1
    two := fun _ q _ hq => by omega }

private theorem step_toRelay (hI : Inv v s T F c) {tid ntid : ℕ} (hchan : s.chan k = x :: rest)
    (hx : x ≠ v k) (hmd : s.mode k = .waitSecond tid ntid) (hle : ¬ max tid x ≤ ntid)
    (h : deliver v s k = some t) : Inv v t T F (Function.update c k (c k + 1)) := by
  obtain ⟨htid, hntid, hck, hok⟩ := modeOK_waitSecond hI hmd
  obtain ⟨u, hup, -, -, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  rw [show (c k + 0) / 2 + 1 = s.phase k by omega] at hup hodd
  obtain ⟨hxu, hpfu⟩ := hodd (by omega)
  unfold deliver at h
  rw [hchan, hmd] at h
  simp only [hx, hle, ite_false, Option.some.injEq] at h
  subst h
  exact inv_frame hI (ys := []) { head := hchan } (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun M ho => {
      mode := by simp [ModeOK, ho]; omega
      first := fun r _ h h0 => absurd ⟨h.1, by simpa [ho] using h.2⟩ h0
      relay := fun _ _ => ⟨u, M.upstream hup, M.sentSecond u _ hpfu, by
        rw [← hntid, ← htid, ← hxu]; exact not_le.mp hle⟩ }

private theorem step_relay (hI : Inv v s T F c) (hchan : s.chan k = x :: rest) (hx : x ≠ v k)
    (hmd : s.mode k = .relay) (h : deliver v s k = some t) :
    Inv v t T F (Function.update c k (c k + 1)) := by
  obtain ⟨hck, hok⟩ := modeOK_relay hI hmd
  obtain ⟨u, hup, hpath, heven, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  simp only [Nat.add_zero] at hup heven hodd
  have huk : k ≠ u := by
    rintro rfl; have := hup.1; omega
  have hsk := succ_ne_of_send hI hchan hx
  unfold deliver at h
  rw [hchan, hmd] at h
  simp only [hx, ite_false, Option.some.injEq] at h
  subst h
  refine inv_frame hI (ys := [x]) { head := hchan, succ_ne := fun _ => hsk }
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun M ho => ?_
  simp only [List.length_singleton] at ho
  exact {
    mode := by simp [ModeOK, ho, hmd]; omega
    msg := by
      -- the forwarded message
      simp only [List.mem_singleton, forall_eq, hok]
      refine ⟨u, ⟨(M.upstream hup).1, fun m hm => ?_⟩, fun m hm => ?_, heven,
        fun h1 => ⟨(hodd h1).1, M.sentSecond u _ (hodd h1).2⟩⟩
      · rcases (between_succ huk).mp hm with hb | rfl
        · exact M.frozen _ m (hup.2 m hb)
        · exact ⟨Or.inl hmd, by dsimp only; omega⟩
      grind [between_succ]
    first := fun r _ h h0 => absurd ⟨h.1, by have := h.1; have := h.2; dsimp only at *; omega⟩ h0
    relay := fun _ h => absurd hmd h
    elected := by simp [hmd]
    two := fun _ q hq h2q => by
      obtain ⟨-, hpf⟩ := hodd (by omega)
      rw [show c k / 2 + 1 = q by omega] at hpf hup
      obtain ⟨i, hiu, hupi, -⟩ := hI.first u q hq hpf
      exact ⟨u, i, Ne.symm hiu, hup.1, hupi.1⟩ }

/-! ### Reachable states -/

private theorem inv_initial (hv : Function.Injective v) :
    Inv v (initial v) (fun k _ => v k) (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨?_, fun _ => le_rfl, fun m => ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initial, inCount]
  · simp [ModeOK, initial, outCount, inCount]
  · intro q j j' hjj' _ _; exact fun h => hjj' (hv h)
  · intro m i y hy
    simp only [initial] at hy
    have hi : i = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hy; cases hy
    subst hi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    exact ⟨pred m, ⟨le_rfl, fun _ hm => absurd hm not_between_pred⟩,
      fun _ hm => absurd hm not_between_pred, fun _ => rfl, fun h => by simp at h⟩
  · intro m r hr hpf
    have := hpf.2
    simp [outCount, inCount, initial] at this
    omega
  · grind [initial]
  · intro m hm; simp [initial] at hm
  · intro j q hq hj
    simp only [initial] at hj
    have hq1 : q = 1 := by omega
    subst hq1
    exact ⟨j, rfl, fun m hm => by rw [ChangRoberts.gap_self] at hm; omega⟩
  · intro m hm; simp [initial] at hm
  · intro m q hq h2
    simp [inCount, initial] at h2
    omega

private theorem inv_step (hv : Function.Injective v) (hI : Inv v s T F c)
    (h : deliver v s k = some t) : ∃ T' F', Inv v t T' F' (Function.update c k (c k + 1)) := by
  cases hchan : s.chan k with
  | nil => unfold deliver at h; rw [hchan] at h; cases h
  | cons x rest =>
    by_cases hx : x = v k
    · exact ⟨T, F, step_elect hv hI hchan hx h⟩
    cases hmd : s.mode k with
    | waitFirst tid => exact ⟨_, _, step_waitFirst hv hI hchan hx hmd h⟩
    | waitSecond tid ntid =>
      by_cases hle : max tid x ≤ ntid
      · exact ⟨_, _, step_survive hI hchan hx hmd hle h⟩
      · exact ⟨T, F, step_toRelay hI hchan hx hmd hle h⟩
    | relay => exact ⟨T, F, step_relay hI hchan hx hmd h⟩
    | elected => unfold deliver at h; rw [hchan, hmd] at h; cases h

private theorem sum_update_succ (c : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    ∑ m, Function.update c k (c k + 1) m = ∑ m, c m + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ k), ← Finset.add_sum_erase _ _
    (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
  omega

private theorem inv_mtr (hv : Function.Injective v) {ks : List (Fin (n + 1))}
    (hm : (lts v).MTr s ks t) :
    ∀ {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ}, Inv v s T F c →
      ∃ T' F' c', Inv v t T' F' c' ∧ ∑ m, c' m = ∑ m, c m + ks.length := by
  induction hm with
  | refl => exact fun hI => ⟨_, _, _, hI, by simp⟩
  | @stepL s1 k s2 ks s3 htr _ ih =>
    intro T F c hI
    obtain ⟨T', F', hI'⟩ := inv_step hv hI htr
    obtain ⟨T'', F'', c'', hI'', hsum⟩ := ih hI'
    refine ⟨T'', F'', c'', hI'', ?_⟩
    rw [hsum, sum_update_succ, List.length_cons]
    omega

/-! ### The six claims -/

private theorem inv_reachable (hv : Function.Injective v) (h : Reachable v s) :
    ∃ T F c, Inv v s T F c := by
  obtain ⟨ks, hm⟩ := h
  obtain ⟨T, F, c, hI, -⟩ := inv_mtr hv hm (inv_initial hv)
  exact ⟨T, F, c, hI⟩

private theorem chan_eq_nil (h : deliver v s k = none) (hk : s.mode k ≠ .elected) :
    s.chan k = [] := by
  unfold deliver at h
  split at h
  · assumption
  · contradiction
  · simp only at h
    split_ifs at h
    split at h <;> first | contradiction | split_ifs at h

private def succEquiv {n : ℕ} : Fin (n + 1) ≃ Fin (n + 1) :=
  ⟨succ, pred, ChangRoberts.pred_succ, ChangRoberts.succ_pred⟩

-- If no delivery is possible, some process is elected.
private theorem exists_elected (hI : Inv v s T F c) (h : ∀ k, deliver v s k = none) :
    ∃ k, s.mode k = .elected := by
  by_contra hne
  simp only [not_exists] at hne
  have hempty : ∀ k, s.chan k = [] := fun k => chan_eq_nil (h k) (hne k)
  -- the channels are empty, so every process has sent as many messages as it received
  have hrel : ∀ k, s.mode k = .relay := by
    have hout : ∀ k, outCount s c k = c (succ k) := fun k => by simp [outCount, inCount, hempty]
    have hsum : ∑ k, outCount s c k = ∑ k, c k := by
      simp only [hout]
      exact Equiv.sum_comp succEquiv c
    have hge : ∀ k, c k ≤ outCount s c k := fun k => by
      have hm := hI.mode k
      unfold ModeOK at hm
      have := hne k
      split at hm <;> first | omega | contradiction
    by_contra hnot
    simp only [not_forall] at hnot
    obtain ⟨k, hk⟩ := hnot
    have hlt : c k < outCount s c k := by
      have hm := hI.mode k
      unfold ModeOK at hm
      have := hne k
      split at hm <;> first | omega | contradiction
    have := Finset.sum_lt_sum (fun i _ => hge i) ⟨k, Finset.mem_univ _, hlt⟩
    omega
  -- the relays of the last phase: the one after the largest temporary value survives
  obtain ⟨a, -, hamax⟩ := Finset.exists_max_image Finset.univ s.phase ⟨0, Finset.mem_univ _⟩
  have hP1 := hI.phase_pos a
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun m => s.phase a ≤ s.phase m) (fun m => T m (s.phase a))
    ⟨a, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hbmax
  have hbP : s.phase b = s.phase a := le_antisymm (hamax b (Finset.mem_univ _)) hb
  have hpfb : SentSecond s c b (s.phase a) := by rw [← hbP]; exact sentSecond_of_relay hI (hrel b)
  obtain ⟨j, hjb, hupj, hFj, -⟩ := hI.first b (s.phase a) hP1 hpfb
  obtain ⟨g, hgb, hg, hbtw⟩ := exists_next (P := fun m => s.phase a ≤ s.phase m) hupj.1 hjb
  have hgP : s.phase g = s.phase a := le_antisymm (hamax g (Finset.mem_univ _)) hg
  obtain ⟨j', hupj', -, hlt⟩ := hI.relay g (hrel g)
  rw [hgP] at hupj' hlt
  have hbtw' : ∀ m, Between b g m → s.phase m < s.phase a := fun m hm => not_le.mp (hbtw m hm)
  have e1 : b = j' := upstream_unique' hb hbtw' hupj'
  have hpfg : SentSecond s c g (s.phase a) := by rw [← hgP]; exact sentSecond_of_relay hI (hrel g)
  obtain ⟨j3, -, hup3, hF3, -⟩ := hI.first g (s.phase a) hP1 hpfg
  have e3 : b = j3 := upstream_unique' hb hbtw' hup3
  rw [← e1, hF3, ← e3] at hlt
  have h1 : T g (s.phase a) ≤ T b (s.phase a) := hbmax g hg
  have h2 : F b (s.phase a) ≤ T b (s.phase a) := by rw [hFj]; exact hbmax j hupj.1
  omega

-- The processes that have started phase `p + 1` are at most half of those that have started `p`.
private theorem halving (hI : Inv v s T F c) (p : ℕ) (hp : 1 ≤ p) :
    2 * (Finset.univ.filter fun k => p + 1 ≤ s.phase k).card ≤
      (Finset.univ.filter fun k => p ≤ s.phase k).card := by
  classical
  set A := Finset.univ.filter fun k => p ≤ s.phase k with hA
  set B := Finset.univ.filter fun k => p + 1 ≤ s.phase k with hB
  have hBA : B ⊆ A := fun k hk => by
    simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
  have key : ∀ k ∈ B, ∃ j, Upstream s p k j ∧ j ∈ A \ B := by
    intro k hk
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨j, hup, hpf, hle, -⟩ := hI.surv k p hp (by omega)
    refine ⟨j, hup, ?_⟩
    simp only [hA, hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hup.1, fun hj => ?_⟩
    obtain ⟨-, -, -, -, h2, -⟩ := hI.surv j p hp (by omega)
    obtain ⟨i, hij, hupi, hFi, -⟩ := hI.first j p hp hpf
    exact hI.tid_inj p i j hij hupi.1 hup.1 (by omega)
  choose! f hf using key
  have hinj : Set.InjOn f B := by
    intro k hk k' hk' he
    have hk1 : p ≤ s.phase k := by
      have := Finset.mem_coe.mp hk
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    have hk2 : p ≤ s.phase k' := by
      have := Finset.mem_coe.mp hk'
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    have h1 := (hf k hk).1
    have h2 := (hf k' hk').1
    rw [he] at h1
    exact upstream_inj (P := fun m => p ≤ s.phase m) hk1 hk2 (fun m hm => not_le.mpr (h1.2 m hm).2)
      (fun m hm => not_le.mpr (h2.2 m hm).2)
  have h1 := Finset.card_le_card_of_injOn f (fun k hk => (hf k hk).2) hinj
  have h2 := Finset.card_sdiff_add_card_eq_card hBA
  omega

private theorem card_phase_le (hI : Inv v s T F c) (q : ℕ) (hq : 1 ≤ q) :
    2 ^ (q - 1) * (Finset.univ.filter fun k => q ≤ s.phase k).card ≤ n + 1 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) (fun k => 1 ≤ s.phase k)
    simpa using this
  | succ q hq ih =>
    have h := halving hI q hq
    have e : 2 ^ (q + 1 - 1) = 2 ^ (q - 1) * 2 := by
      rw [show q + 1 - 1 = q - 1 + 1 by omega, pow_succ]
    rw [e, mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ h) ih

private theorem phase_le_log (hI : Inv v s T F c) (k : Fin (n + 1)) :
    s.phase k ≤ Nat.log 2 (n + 1) + 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have h := card_phase_le hI (Nat.log 2 (n + 1) + 2) (by omega)
  have hpos : 1 ≤ (Finset.univ.filter fun m => Nat.log 2 (n + 1) + 2 ≤ s.phase m).card :=
    Finset.card_pos.mpr ⟨k, by simp; omega⟩
  have hlog := Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)
  simp only [Nat.succ_eq_add_one, show Nat.log 2 (n + 1) + 2 - 1 = Nat.log 2 (n + 1) + 1 by omega]
    at h hlog
  have := Nat.mul_le_mul_left (2 ^ (Nat.log 2 (n + 1) + 1)) hpos
  omega

private theorem sent_le_bound (hI : Inv v s T F c) :
    s.sent ≤ 2 * (n + 1) * Nat.log 2 (n + 1) + (n + 1) := by
  classical
  have hlog := Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)
  rw [Nat.succ_eq_add_one] at hlog
  have hm : ∀ m, inCount s c m ≤ 2 * Nat.log 2 (n + 1) + 1 := by
    intro m
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨i, j, hij, hi, hj⟩ := hI.two m (Nat.log 2 (n + 1) + 1) (by omega) (by omega)
    have h := card_phase_le hI (Nat.log 2 (n + 1) + 1) (by omega)
    have h2 : 2 ≤ (Finset.univ.filter fun k => Nat.log 2 (n + 1) + 1 ≤ s.phase k).card := by
      have hsub : ({i, j} : Finset (Fin (n + 1))) ⊆
          Finset.univ.filter fun k => Nat.log 2 (n + 1) + 1 ≤ s.phase k := by
        grind
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hij] at this
    simp only [Nat.add_sub_cancel] at h
    have := Nat.mul_le_mul_left (2 ^ Nat.log 2 (n + 1)) h2
    rw [pow_succ] at hlog
    omega
  rw [hI.sent]
  have := Finset.sum_le_card_nsmul Finset.univ (inCount s c) _ (fun m _ => hm m)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  exact this.trans_eq (by ring)

/-- **Message complexity of Peterson's ring election.** Let $v$ assign distinct natural-number
initial values to the processes $0, \dots, n$ of Peterson's ring, and let $N = n + 1$. In every
reachable state of Peterson's basic algorithm:

1. every elected process has the largest initial value;
2. if no delivery is possible, some process is elected;
3. for every phase $p \ge 1$, the processes that have started phase $p + 1$ are at most half of
   those that have started phase $p$;
4. every process has started at most $\lfloor \log_2 N \rfloor + 1$ phases;
5. at most $2N \lfloor \log_2 N \rfloor + N$ messages have been sent.

Moreover:

6. every execution, a sequence of deliveries from the initial state, has at most
   $2N \lfloor \log_2 N \rfloor + N$ deliveries.

Source's version: Peterson argues phase by phase. An active process survives a phase only if the
active process to its left does not, so at most $\lfloor m/2 \rfloor$ of $m > 1$ active
processes survive a phase, and one active process remains after at most $\lfloor \log n \rfloor$
phases. During each of these phases every process sends two messages, and in the last phase the
one active process sends one message, which is relayed around to the maximum: at most
$2n \lfloor \log n \rfloor + n$ messages in all. No process except the maximum sees its own
initial value. Stated here for every reachable state of the asynchronous ring, with the
processes that have started each phase in place of the active processes of that phase. Added
here: the bound 6 on the deliveries of an execution, each of which receives a message sent before
it.

Source: G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema
problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762: the basic
algorithm of Section 2 and its analysis in Section 3. -/
public theorem peterson_message_complexity {n : ℕ} {v : Fin (n + 1) → ℕ}
    (hv : Function.Injective v) :
    (∀ s, Reachable v s → ∀ k, s.mode k = .elected → ∀ m, v m ≤ v k) ∧
    (∀ s, Reachable v s → (∀ k, deliver v s k = none) → ∃ k, s.mode k = .elected) ∧
    (∀ s, Reachable v s → ∀ p, 1 ≤ p →
      2 * (Finset.univ.filter fun k => p + 1 ≤ s.phase k).card ≤
        (Finset.univ.filter fun k => p ≤ s.phase k).card) ∧
    (∀ s, Reachable v s → ∀ k, s.phase k ≤ Nat.log 2 (n + 1) + 1) ∧
    (∀ s, Reachable v s → s.sent ≤ 2 * (n + 1) * Nat.log 2 (n + 1) + (n + 1)) ∧
    (∀ ks t, (lts v).MTr (initial v) ks t →
      ks.length ≤ 2 * (n + 1) * Nat.log 2 (n + 1) + (n + 1)) := by
  refine ⟨fun s hs k hk => ?_, fun s hs h => ?_, fun s hs p hp => ?_, fun s hs k => ?_,
    fun s hs => ?_, fun ks t hm => ?_⟩
  · obtain ⟨T, F, c, hI⟩ := inv_reachable hv hs
    exact hI.elected k hk
  · obtain ⟨T, F, c, hI⟩ := inv_reachable hv hs
    exact exists_elected hI h
  · obtain ⟨T, F, c, hI⟩ := inv_reachable hv hs
    exact halving hI p hp
  · obtain ⟨T, F, c, hI⟩ := inv_reachable hv hs
    exact phase_le_log hI k
  · obtain ⟨T, F, c, hI⟩ := inv_reachable hv hs
    exact sent_le_bound hI
  · obtain ⟨T, F, c, hI, hsum⟩ := inv_mtr hv hm (inv_initial hv)
    simp only [Finset.sum_const_zero, zero_add] at hsum
    have h1 := sent_le_bound hI
    have h2 : ∑ m, c m ≤ t.sent := by
      rw [hI.sent]
      exact Finset.sum_le_sum fun m _ => Nat.le_add_right _ _
    omega

end Cslib.Distributed.PetersonElection
