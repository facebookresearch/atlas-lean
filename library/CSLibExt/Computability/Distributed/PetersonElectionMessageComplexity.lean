/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.ChangRoberts
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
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

/-! ### Ring arithmetic -/

private theorem gap_lt {n : ℕ} (a b : Fin (n + 1)) : gap a b < n + 1 :=
  Nat.lt_succ_of_le (ChangRoberts.gap_le a b)

private theorem gap_add {n : ℕ} (a b c : Fin (n + 1)) :
    gap a b + gap b c = gap a c ∨ gap a b + gap b c = gap a c + (n + 1) := by
  have := a.isLt; have := b.isLt; have := c.isLt
  unfold gap; split_ifs <;> omega

private theorem gap_eq_zero_iff {n : ℕ} {a b : Fin (n + 1)} : gap a b = 0 ↔ b = a :=
  ⟨ChangRoberts.eq_of_gap_eq_zero, fun h => h ▸ ChangRoberts.gap_self a⟩

private theorem gap_ne_zero {n : ℕ} {a b : Fin (n + 1)} (h : b ≠ a) : gap a b ≠ 0 :=
  fun h0 => h (gap_eq_zero_iff.mp h0)

private theorem gap_inj_left {n : ℕ} {a a' b : Fin (n + 1)} (h : gap a b = gap a' b) :
    a = a' := by
  have := a.isLt; have := a'.isLt; have := b.isLt
  unfold gap at h; apply Fin.ext; split_ifs at h <;> omega

private theorem travelled_eq {n : ℕ} (j k : Fin (n + 1)) :
    travelled j k = if k = j then n + 1 else gap j k := rfl

private theorem gap_succ_self {n : ℕ} {k : Fin (n + 1)} (h : succ k ≠ k) : gap k (succ k) = 1 := by
  have hk := k.isLt
  have hv : (succ k).val ≠ k.val := fun e => h (Fin.ext e)
  unfold gap
  rw [ChangRoberts.succ_val] at hv ⊢
  split_ifs at hv ⊢ <;> omega

-- `m` lies strictly after `j` and strictly before `k` on the way from `j` to `k`.
private def Between {n : ℕ} (j k m : Fin (n + 1)) : Prop := m ≠ j ∧ gap j m < travelled j k

private theorem between_succ {n : ℕ} {u k m : Fin (n + 1)} (hk : k ≠ u) :
    Between u (succ k) m ↔ Between u k m ∨ m = k := by
  unfold Between
  rw [ChangRoberts.travelled_succ hk, ChangRoberts.travelled_of_ne hk]
  constructor
  · rintro ⟨hm, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · exact Or.inl ⟨hm, hlt⟩
    · exact Or.inr (ChangRoberts.eq_of_gap_eq heq)
  · rintro (⟨hm, hlt⟩ | rfl)
    · exact ⟨hm, Nat.lt_succ_of_lt hlt⟩
    · exact ⟨hk, Nat.lt_succ_self _⟩

private theorem not_between_succ_self {n : ℕ} {k m : Fin (n + 1)} (h : succ k ≠ k) :
    ¬ Between k (succ k) m := by
  rintro ⟨hm, hlt⟩
  rw [ChangRoberts.travelled_of_ne h, gap_succ_self h] at hlt
  exact hm (gap_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt))

private theorem between_self {n : ℕ} {k m : Fin (n + 1)} : Between k k m ↔ m ≠ k := by
  unfold Between
  rw [ChangRoberts.travelled_self]
  exact ⟨fun h => h.1, fun h => ⟨h, gap_lt k m⟩⟩

-- Two nearest upstream witnesses of the same property coincide.
private theorem upstream_unique {n : ℕ} {P : Fin (n + 1) → Prop} {k j j' : Fin (n + 1)}
    (hj : P j) (hj' : P j') (h : ∀ m, Between j k m → ¬ P m) (h' : ∀ m, Between j' k m → ¬ P m) :
    j = j' := by
  by_contra hne
  have key : Between j k j' ∨ Between j' k j := by
    unfold Between
    rw [travelled_eq, travelled_eq]
    have h1 := gap_add j j' k
    have h2 := gap_add j' j k
    have h3 := gap_lt j j'; have h4 := gap_lt j' j
    have h5 := gap_lt j k; have h6 := gap_lt j' k
    have h7 := gap_ne_zero (Ne.symm hne); have h8 := gap_ne_zero hne
    by_cases hkj : k = j
    · subst hkj; left; simp only [ite_true]; exact ⟨Ne.symm hne, h3⟩
    by_cases hkj' : k = j'
    · subst hkj'; right; simp only [ite_true]; exact ⟨hne, h4⟩
    simp only [hkj, hkj', ite_false]
    have h9 := gap_ne_zero hkj; have h10 := gap_ne_zero hkj'
    have h11 : gap j k ≠ gap j' k := fun e => hne (gap_inj_left e)
    omega
  rcases key with hb | hb
  · exact h j' hb hj'
  · exact h' j hb hj

-- Two processes with the same nearest upstream witness coincide.
private theorem upstream_inj {n : ℕ} {P : Fin (n + 1) → Prop} {k k' j : Fin (n + 1)}
    (hk : P k) (hk' : P k') (h : ∀ m, Between j k m → ¬ P m) (h' : ∀ m, Between j k' m → ¬ P m) :
    k = k' := by
  by_contra hne
  have key : Between j k k' ∨ Between j k' k := by
    unfold Between
    rw [travelled_eq, travelled_eq]
    have h3 := gap_lt j k; have h4 := gap_lt j k'
    have h11 : gap j k ≠ gap j k' := fun e => hne (ChangRoberts.eq_of_gap_eq e)
    by_cases hkj : k = j
    · subst hkj; left; simp only [ite_true]; exact ⟨Ne.symm hne, h4⟩
    by_cases hkj' : k' = j
    · subst hkj'; right; simp only [ite_true]; exact ⟨hne, h3⟩
    simp only [hkj, hkj', ite_false]
    omega
  rcases key with hb | hb
  · exact h k' hb hk'
  · exact h' k hb hk

-- The nearest process downstream of `a` with a property.
private theorem exists_next {n : ℕ} {P : Fin (n + 1) → Prop} {a j : Fin (n + 1)}
    (hj : P j) (hja : j ≠ a) : ∃ b, b ≠ a ∧ P b ∧ ∀ m, Between a b m → ¬ P m := by
  classical
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun m => m ≠ a ∧ P m)
    (gap a) ⟨j, by simp [hja, hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hmin
  refine ⟨b, hb.1, hb.2, fun m hm hPm => ?_⟩
  have := hmin m ⟨hm.1, hPm⟩
  have h2 := hm.2
  rw [ChangRoberts.travelled_of_ne hb.1] at h2
  omega

/-! ### The delivery cases -/

private theorem deliver_some {n : ℕ} {v : Fin (n + 1) → ℕ} {s t : State n} {k : Fin (n + 1)}
    (h : deliver v s k = some t) :
    ∃ x rest, s.chan k = x :: rest ∧ s.mode k ≠ .elected ∧
      ((x = v k ∧ t = { s with
          chan := Function.update s.chan k rest
          mode := Function.update s.mode k .elected }) ∨
       (x ≠ v k ∧ ∃ tid, s.mode k = .waitFirst tid ∧ t = { s with
          chan := Function.update (Function.update s.chan k rest) (succ k)
            (Function.update s.chan k rest (succ k) ++ [max tid x])
          mode := Function.update s.mode k (.waitSecond tid x)
          sent := s.sent + 1 }) ∨
       (x ≠ v k ∧ ∃ tid ntid, s.mode k = .waitSecond tid ntid ∧ max tid x ≤ ntid ∧ t =
          { chan := Function.update (Function.update s.chan k rest) (succ k)
              (Function.update s.chan k rest (succ k) ++ [ntid])
            mode := Function.update s.mode k (.waitFirst ntid)
            phase := Function.update s.phase k (s.phase k + 1)
            sent := s.sent + 1 }) ∨
       (x ≠ v k ∧ ∃ tid ntid, s.mode k = .waitSecond tid ntid ∧ ¬ max tid x ≤ ntid ∧
          t = { s with
            chan := Function.update s.chan k rest
            mode := Function.update s.mode k .relay }) ∨
       (x ≠ v k ∧ s.mode k = .relay ∧ t = { s with
          chan := Function.update (Function.update s.chan k rest) (succ k)
            (Function.update s.chan k rest (succ k) ++ [x])
          sent := s.sent + 1 })) := by
  unfold deliver at h
  split at h
  · simp at h
  · simp at h
  · rename_i _ _ x rest hm hne
    refine ⟨x, rest, hm, hne, ?_⟩
    simp only at h
    split_ifs at h with hx
    · exact Or.inl ⟨hx, (Option.some.inj h).symm⟩
    · right
      split at h
      · rename_i tid hmd
        exact Or.inl ⟨hx, tid, hmd, (Option.some.inj h).symm⟩
      · rename_i tid ntid hmd
        split_ifs at h with hle
        · exact Or.inr (Or.inl ⟨hx, tid, ntid, hmd, hle, (Option.some.inj h).symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hx, tid, ntid, hmd, hle, (Option.some.inj h).symm⟩))
      · rename_i hmd
        exact Or.inr (Or.inr (Or.inr ⟨hx, hmd, (Option.some.inj h).symm⟩))
      · simp at h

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

private theorem upstream_unique' {n : ℕ} {s : State n} {q : ℕ} {k j j' : Fin (n + 1)}
    (hj : q ≤ s.phase j) (h : ∀ m, Between j k m → s.phase m < q) (h' : Upstream s q k j') :
    j = j' :=
  upstream_unique (P := fun m => q ≤ s.phase m) hj h'.1 (fun m hm => not_le.mpr (h m hm))
    (fun m hm => not_le.mpr (h'.2 m hm).2)

private theorem upstream_unique'' {n : ℕ} {s : State n} {q : ℕ} {k j j' : Fin (n + 1)}
    (h : Upstream s q k j) (h' : Upstream s q k j') : j = j' :=
  upstream_unique' h.1 (fun m hm => (h.2 m hm).2) h'

private theorem outCount_ge {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n} {T F : Fin (n + 1) → ℕ → ℕ}
    {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) (k : Fin (n + 1)) :
    2 * s.phase k ≤ outCount s c k + 1 := by
  have h := hI.mode k
  unfold ModeOK at h
  split at h <;> omega

private theorem sentSecond_of_lt {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    {r : ℕ} (h : r < s.phase k) : SentSecond s c k r :=
  ⟨h.le, by have := outCount_ge hI k; omega⟩

private theorem sentSecond_of_waitSecond {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    {t x : ℕ} (h : s.mode k = .waitSecond t x) : SentSecond s c k (s.phase k) := by
  have hm := hI.mode k
  unfold ModeOK at hm
  rw [h] at hm
  exact ⟨le_rfl, hm.2.2.2.ge⟩

private theorem sentSecond_of_relay {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    (h : s.mode k = .relay) : SentSecond s c k (s.phase k) := by
  have hm := hI.mode k
  unfold ModeOK at hm
  rw [h] at hm
  exact ⟨le_rfl, by omega⟩

private theorem tid_le {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n} {T F : Fin (n + 1) → ℕ → ℕ}
    {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {M q : ℕ} (hM : ∀ m, v m ≤ M) (hq : 1 ≤ q)
    {j : Fin (n + 1)} (hj : q ≤ s.phase j) : T j q ≤ M := by
  obtain ⟨o, ho, -⟩ := hI.arc j q hq hj
  rw [← ho]; exact hM o

private theorem fst_le {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n} {T F : Fin (n + 1) → ℕ → ℕ}
    {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {M q : ℕ} (hM : ∀ m, v m ≤ M) (hq : 1 ≤ q)
    {j : Fin (n + 1)} (hj : SentSecond s c j q) : F j q ≤ M := by
  obtain ⟨i, -, hup, he, -⟩ := hI.first j q hq hj
  rw [he]; exact tid_le hI hM hq hup.1

-- If every process that has not started phase `q` is frozen, some process that has started it
-- holds the largest initial value as its temporary value in phase `q`.
private theorem exists_max_tid {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    (hI : Inv v s T F c) (q : ℕ) (hq : 1 ≤ q) (hex : ∃ j, q ≤ s.phase j)
    (hfr : ∀ m, s.phase m < q → Frozen (s.mode m)) :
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
      have e : h = jg := upstream_unique' hh hbtw' hupg
      refine ⟨g, hgq, fun m => ?_⟩
      rw [hTg, hFg, ← e]; exact hmax m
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
          rw [ChangRoberts.gap_self]; exact Nat.pos_of_ne_zero (gap_ne_zero (Ne.symm hgh))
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

private theorem gap_lt_of_not_between {n : ℕ} {u k m : Fin (n + 1)} (hmu : m ≠ u)
    (h : ¬ Between u k m) : gap k m < gap k u := by
  unfold Between at h
  rw [travelled_eq] at h
  have h1 := gap_add u k m
  have h2 := gap_add k u k
  rw [ChangRoberts.gap_self] at h2
  have := gap_lt u m; have := gap_lt k m; have := gap_lt u k; have := gap_lt k u
  by_cases hku : k = u
  · subst hku; simp only [ite_true] at h; exact absurd ⟨hmu, gap_lt k m⟩ h
  · simp only [hku, ite_false] at h
    have := gap_ne_zero hku
    have := gap_ne_zero (Ne.symm hku)
    have hg : gap u k ≤ gap u m := by
      by_contra hc; exact h ⟨hmu, by omega⟩
    omega

private theorem gap_lt_of_not_between_two {n : ℕ} {i u k m : Fin (n + 1)} (hiu : i ≠ u)
    (hmi : m ≠ i) (hmu : m ≠ u) (h1 : ¬ Between i u m) (h2 : ¬ Between u k m) :
    gap k m < gap k i := by
  unfold Between at h1 h2
  rw [travelled_eq] at h1 h2
  have hui : u ≠ i := Ne.symm hiu
  simp only [hui, ite_false] at h1
  have g1 : gap i u ≤ gap i m := by by_contra hc; exact h1 ⟨hmi, by omega⟩
  have g2 : gap i m ≠ gap i u := fun e => hmu (ChangRoberts.eq_of_gap_eq e)
  by_cases hku : k = u
  · subst hku; simp only [ite_true] at h2; exact absurd ⟨hmu, gap_lt k m⟩ h2
  simp only [hku, ite_false] at h2
  have g3 : gap u k ≤ gap u m := by by_contra hc; exact h2 ⟨hmu, by omega⟩
  have a1 := gap_add i u m
  have a2 := gap_add i u k
  have a3 := gap_add i k m
  have a4 := gap_add k i k
  rw [ChangRoberts.gap_self] at a4
  have := gap_lt i m; have := gap_lt u m; have := gap_lt i u; have := gap_lt u k
  have := gap_lt i k; have := gap_lt k m; have := gap_lt k i
  have := gap_ne_zero hui
  by_cases hki : k = i
  · subst hki
    rw [ChangRoberts.gap_self] at a2
    omega
  · have := gap_ne_zero hki
    have := gap_ne_zero (Ne.symm hki)
    omega

private theorem lt_or_eq_or_between {n : ℕ} {o u k m : Fin (n + 1)} (huk : u ≠ k)
    (h : gap o m < gap o k) : gap o m < gap o u ∨ m = u ∨ Between u k m := by
  have e1 : gap o u ≠ gap o k := fun e => huk (ChangRoberts.eq_of_gap_eq e)
  rcases lt_trichotomy (gap o m) (gap o u) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (ChangRoberts.eq_of_gap_eq heq))
  · right; right
    have hmu : m ≠ u := fun e => by rw [e] at hgt; exact lt_irrefl _ hgt
    refine ⟨hmu, ?_⟩
    rw [ChangRoberts.travelled_of_ne (Ne.symm huk)]
    have a1 := gap_add o u m
    have a2 := gap_add o u k
    have := gap_lt o m; have := gap_lt u m; have := gap_lt o u; have := gap_lt u k
    have := gap_lt o k
    omega

/-! ### A process that receives its own initial value -/

-- A process that receives its own initial value has the largest one.
private theorem max_of_receive_own {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x : ℕ} {rest : List ℕ}
    (hchan : s.chan k = x :: rest) (hx : x = v k) : ∀ m, v m ≤ v k := by
  obtain ⟨u, hup, -, heven, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  set q := (c k + 0) / 2 + 1 with hqdef
  have hq : 1 ≤ q := by omega
  -- the value is the temporary value of `u`, or the one `u` received first
  have hcases : x = T u q ∨ (x = F u q ∧ T u q ≤ x ∧ SentSecond s c u q) := by
    rcases Nat.mod_two_eq_zero_or_one (c k + 0) with h0 | h1
    · exact Or.inl (heven h0)
    · obtain ⟨hxv, hpf⟩ := hodd h1
      rcases max_choice (T u q) (F u q) with hm | hm
      · exact Or.inl (hxv.trans hm)
      · exact Or.inr ⟨hxv.trans hm, hxv ▸ le_max_left _ _, hpf⟩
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
private theorem first_ne_self {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x : ℕ} (hx : x ≠ v k) {r : ℕ} (hr : 1 ≤ r)
    (hup : Upstream s r k k) (hval : x = T k r) (hpath : ∀ m, Between k k m → v m ≠ x) : False := by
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

private theorem succ_inj {n : ℕ} {a b : Fin (n + 1)} : succ a = succ b ↔ a = b :=
  ⟨fun h => by simpa [ChangRoberts.pred_succ] using congrArg pred h, fun h => h ▸ rfl⟩

-- What a step keeps of the old state and ghost data.
private structure Mono {n : ℕ} (s s' : State n) (T T' F F' : Fin (n + 1) → ℕ → ℕ)
    (c c' : Fin (n + 1) → ℕ) : Prop where
  phase_le : ∀ m, s.phase m ≤ s'.phase m
  frozen : ∀ q m, FrozenBefore s q m → FrozenBefore s' q m
  sentSecond : ∀ j r, SentSecond s c j r → SentSecond s' c' j r
  tid : ∀ j q, q ≤ s.phase j → T' j q = T j q
  fst : ∀ j q, SentSecond s c j q → F' j q = F j q

private theorem Mono.upstream {n : ℕ} {s s' : State n} {T T' F F' : Fin (n + 1) → ℕ → ℕ}
    {c c' : Fin (n + 1) → ℕ} (M : Mono s s' T T' F F' c c') {q : ℕ} {k j : Fin (n + 1)}
    (h : Upstream s q k j) : Upstream s' q k j :=
  ⟨h.1.trans (M.phase_le j), fun m hm => M.frozen q m (h.2 m hm)⟩

private theorem Mono.msg {n : ℕ} {v : Fin (n + 1) → ℕ} {s s' : State n}
    {T T' F F' : Fin (n + 1) → ℕ → ℕ} {c c' : Fin (n + 1) → ℕ} (M : Mono s s' T T' F F' c c')
    {k : Fin (n + 1)} {idx y : ℕ} (h : MsgOK v s T F c k idx y) : MsgOK v s' T' F' c' k idx y := by
  obtain ⟨j, hup, hpath, he, ho⟩ := h
  refine ⟨j, M.upstream hup, hpath, fun h0 => ?_, fun h1 => ?_⟩
  · rw [M.tid j _ hup.1]; exact he h0
  · obtain ⟨hy, hpf⟩ := ho h1
    rw [M.tid j _ hup.1, M.fst j _ hpf]; exact ⟨hy, M.sentSecond j _ hpf⟩

private theorem Mono.first {n : ℕ} {v : Fin (n + 1) → ℕ} {s s' : State n}
    {T T' F F' : Fin (n + 1) → ℕ → ℕ} {c c' : Fin (n + 1) → ℕ} (M : Mono s s' T T' F F' c c')
    {k : Fin (n + 1)} {r : ℕ} (hpf : SentSecond s c k r) (h : FirstOK v s T F k r) :
    FirstOK v s' T' F' k r := by
  obtain ⟨j, hjk, hup, he, hne⟩ := h
  refine ⟨j, hjk, M.upstream hup, ?_, ?_⟩
  · rw [M.fst k r hpf, M.tid j r hup.1]; exact he
  · rw [M.fst k r hpf]; exact hne

private theorem Mono.surv {n : ℕ} {s s' : State n} {T T' F F' : Fin (n + 1) → ℕ → ℕ}
    {c c' : Fin (n + 1) → ℕ} (M : Mono s s' T T' F F' c c') {k : Fin (n + 1)} {r : ℕ}
    (hr : r < s.phase k) (hpf : SentSecond s c k r) (h : SurvOK s T F c k r) :
    SurvOK s' T' F' c' k r := by
  obtain ⟨j, hup, hpfj, h1, h2, h3⟩ := h
  refine ⟨j, M.upstream hup, M.sentSecond j r hpfj, ?_, ?_, ?_⟩
  · rw [M.fst j r hpfj, M.tid j r hup.1]; exact h1
  · rw [M.tid k r hr.le, M.fst k r hpf]; exact h2
  · rw [M.tid k (r + 1) hr, M.fst k r hpf]; exact h3

private theorem Mono.relay {n : ℕ} {s s' : State n} {T T' F F' : Fin (n + 1) → ℕ → ℕ}
    {c c' : Fin (n + 1) → ℕ} (M : Mono s s' T T' F F' c c') {k : Fin (n + 1)}
    (hph : s'.phase k = s.phase k) (hpf : SentSecond s c k (s.phase k)) (h : RelayOK s T F c k) :
    RelayOK s' T' F' c' k := by
  obtain ⟨j, hup, hpfj, hlt⟩ := h
  unfold RelayOK
  rw [hph]
  refine ⟨j, M.upstream hup, M.sentSecond j _ hpfj, ?_⟩
  rw [M.fst k _ hpf, M.tid k _ le_rfl, M.tid j _ hup.1, M.fst j _ hpfj]; exact hlt

private theorem Mono.arc {n : ℕ} {v : Fin (n + 1) → ℕ} {s s' : State n}
    {T T' F F' : Fin (n + 1) → ℕ → ℕ} {c c' : Fin (n + 1) → ℕ} (M : Mono s s' T T' F F' c c')
    {j : Fin (n + 1)} {q : ℕ} (hq : q ≤ s.phase j) (h : ArcOK v s T j q) : ArcOK v s' T' j q := by
  obtain ⟨o, ho, harc⟩ := h
  exact ⟨o, by rw [M.tid j q hq]; exact ho, fun m hm => M.frozen q m (harc m hm)⟩

-- The channels after a step at `k` that removes the head of the channel into `k` and appends
-- `ys` to the channel into its successor.
private theorem chan_step {n : ℕ} {s s' : State n} {k : Fin (n + 1)} {rest ys : List ℕ}
    (hsk : ys ≠ [] → succ k ≠ k)
    (hchan' : s'.chan = Function.update (Function.update s.chan k rest) (succ k)
      (Function.update s.chan k rest (succ k) ++ ys)) :
    s'.chan k = rest ∧ (ys ≠ [] → s'.chan (succ k) = s.chan (succ k) ++ ys) ∧
      (∀ m, m ≠ k → m ≠ succ k → s'.chan m = s.chan m) ∧
      (ys = [] → s'.chan (succ k) = Function.update s.chan k rest (succ k)) := by
  refine ⟨?_, fun hys0 => ?_, fun m h1 h2 => ?_, fun hys0 => ?_⟩
  · rw [hchan']
    by_cases hys0 : ys = []
    · subst hys0; simp
    · rw [Function.update_of_ne (Ne.symm (hsk hys0)), Function.update_self]
  · rw [hchan', Function.update_self, Function.update_of_ne (hsk hys0)]
  · rw [hchan', Function.update_of_ne h2, Function.update_of_ne h1]
  · subst hys0; rw [hchan']; simp

private theorem inCount_step {n : ℕ} {s s' : State n} {c : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    {x : ℕ} {rest ys : List ℕ} (hchan : s.chan k = x :: rest) (hsk : ys ≠ [] → succ k ≠ k)
    (hchan' : s'.chan = Function.update (Function.update s.chan k rest) (succ k)
      (Function.update s.chan k rest (succ k) ++ ys)) (m : Fin (n + 1)) :
    inCount s' (Function.update c k (c k + 1)) m =
      inCount s c m + if m = succ k then ys.length else 0 := by
  obtain ⟨hchk, hchs, hcho, hchs0⟩ := chan_step hsk hchan'
  unfold inCount
  by_cases hmk : m = k
  · subst hmk
    rw [hchk, Function.update_self, hchan]
    by_cases hs : m = succ m
    · have hys0 : ys = [] := by
        by_contra hne; exact hsk hne hs.symm
      subst hys0; simp; omega
    · simp [hs]; omega
  · rw [Function.update_of_ne hmk]
    by_cases hms : m = succ k
    · subst hms
      by_cases hys0 : ys = []
      · subst hys0; rw [hchs0 rfl, Function.update_of_ne hmk]; simp
      · rw [hchs hys0]; simp; omega
    · rw [hcho m hmk hms]; simp [hms]

private theorem outCount_step {n : ℕ} {s s' : State n} {c : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    {x : ℕ} {rest ys : List ℕ} (hchan : s.chan k = x :: rest) (hsk : ys ≠ [] → succ k ≠ k)
    (hchan' : s'.chan = Function.update (Function.update s.chan k rest) (succ k)
      (Function.update s.chan k rest (succ k) ++ ys)) (m : Fin (n + 1)) :
    outCount s' (Function.update c k (c k + 1)) m =
      outCount s c m + if m = k then ys.length else 0 := by
  unfold outCount; rw [inCount_step hchan hsk hchan']; simp only [succ_inj]

private theorem mono_step {n : ℕ} {s s' : State n}
    {T F T' F' : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} {k : Fin (n + 1)} {x : ℕ}
    {rest ys : List ℕ} (hchan : s.chan k = x :: rest) (hsk : ys ≠ [] → succ k ≠ k)
    (hchan' : s'.chan = Function.update (Function.update s.chan k rest) (succ k)
      (Function.update s.chan k rest (succ k) ++ ys))
    (hmode : ∀ m, m ≠ k → s'.mode m = s.mode m)
    (hphase : ∀ m, m ≠ k → s'.phase m = s.phase m)
    (hphk : s.phase k ≤ s'.phase k)
    (hfrz : Frozen (s.mode k) → Frozen (s'.mode k) ∧ s'.phase k = s.phase k)
    (hT : ∀ j q, q ≤ s.phase j → T' j q = T j q)
    (hF : ∀ j q, SentSecond s c j q → F' j q = F j q) :
    Mono s s' T T' F F' c (Function.update c k (c k + 1)) := by
  have hph : ∀ m, s.phase m ≤ s'.phase m := fun m => by
    by_cases hm : m = k
    · subst hm; exact hphk
    · rw [hphase m hm]
  refine ⟨hph, fun q m h => ?_, fun j r h => ⟨h.1.trans (hph j), h.2.trans ?_⟩, hT, hF⟩
  · by_cases hm : m = k
    · subst hm; obtain ⟨h1, h2⟩ := hfrz h.1; exact ⟨h1, by rw [h2]; exact h.2⟩
    · unfold FrozenBefore; rw [hmode m hm, hphase m hm]; exact h
  · rw [outCount_step hchan hsk hchan']; omega

-- A step at `k`: everything carries over, given the facts about `k` and its new message.
private theorem inv_frame {n : ℕ} {v : Fin (n + 1) → ℕ} {s s' : State n}
    {T F T' F' : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} {k : Fin (n + 1)} {x : ℕ}
    {rest ys : List ℕ}
    (hI : Inv v s T F c) (hchan : s.chan k = x :: rest)
    (hys : ys.length ≤ 1) (hsk : ys ≠ [] → succ k ≠ k)
    (hchan' : s'.chan = Function.update (Function.update s.chan k rest) (succ k)
      (Function.update s.chan k rest (succ k) ++ ys))
    (hsent' : s'.sent = s.sent + ys.length)
    (hmode : ∀ m, m ≠ k → s'.mode m = s.mode m)
    (hphase : ∀ m, m ≠ k → s'.phase m = s.phase m)
    (hphk : s.phase k ≤ s'.phase k)
    (hfrz : Frozen (s.mode k) → Frozen (s'.mode k) ∧ s'.phase k = s.phase k)
    (hT : ∀ j q, q ≤ s.phase j → T' j q = T j q)
    (hF : ∀ j q, SentSecond s c j q → F' j q = F j q)
    (hmodeK : ModeOK s' T' F' (Function.update c k (c k + 1)) k)
    (hnew : ∀ y ∈ ys,
      MsgOK v s' T' F' (Function.update c k (c k + 1)) (succ k) (outCount s c k) y)
    (hfirst : ∀ r, 1 ≤ r → SentSecond s' (Function.update c k (c k + 1)) k r →
      ¬ SentSecond s c k r → FirstOK v s' T' F' k r)
    (hsurv : ∀ r, 1 ≤ r → r < s'.phase k → ¬ r < s.phase k →
      SurvOK s' T' F' (Function.update c k (c k + 1)) k r)
    (hrelay : s'.mode k = .relay → s.mode k ≠ .relay →
      RelayOK s' T' F' (Function.update c k (c k + 1)) k)
    (harc : ∀ q, 1 ≤ q → q ≤ s'.phase k → ¬ q ≤ s.phase k → ArcOK v s' T' k q)
    (helect : s'.mode k = .elected → ∀ m, v m ≤ v k)
    (hdist : ∀ q j, j ≠ k → q ≤ s'.phase k → ¬ q ≤ s.phase k → q ≤ s'.phase j →
      T' k q ≠ T' j q)
    (htwo : ys ≠ [] → ∀ q, 1 ≤ q → 2 * q = outCount s c k + 1 →
      ∃ i j, i ≠ j ∧ q ≤ s'.phase i ∧ q ≤ s'.phase j) :
    Inv v s' T' F' (Function.update c k (c k + 1)) := by
  set c' := Function.update c k (c k + 1) with hc'
  have M : Mono s s' T T' F F' c c' :=
    mono_step hchan hsk hchan' hmode hphase hphk hfrz hT hF
  have hph := M.phase_le
  have hck : c' k = c k + 1 := by simp [hc']
  have hcm : ∀ m, m ≠ k → c' m = c m := fun m hm => by simp [hc', hm]
  obtain ⟨hchk, hchs, hcho, hchs0⟩ := chan_step hsk hchan'
  have hlen := inCount_step (c := c) hchan hsk hchan'
  have houtc := outCount_step (c := c) hchan hsk hchan'
  have hpf_ne : ∀ j r, j ≠ k → SentSecond s' c' j r → SentSecond s c j r := fun j r hj h => by
    refine ⟨?_, ?_⟩
    · have := h.1; rw [hphase j hj] at this; exact this
    · have := h.2; rw [houtc] at this; simpa [hj] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sent
    rw [hsent', hI.sent, Finset.sum_congr rfl (fun m _ => hlen m), Finset.sum_add_distrib]
    simp
  · exact fun m => (hI.phase_pos m).trans (hph m)
  · -- modes
    intro m
    by_cases hmk : m = k
    · subst hmk; exact hmodeK
    · have hm' := hI.mode m
      have ho : outCount s' c' m = outCount s c m := by rw [houtc]; simp [hmk]
      have hTm : T' m (s.phase m) = T m (s.phase m) := hT m _ le_rfl
      unfold ModeOK at hm' ⊢
      rw [hmode m hmk, hphase m hmk, hcm m hmk, ho, hTm]
      cases hmd : s.mode m with
      | waitFirst t => rw [hmd] at hm'; exact hm'
      | waitSecond t y =>
        rw [hmd] at hm'
        rw [hF m _ (sentSecond_of_waitSecond hI hmd)]; exact hm'
      | relay => rw [hmd] at hm'; exact hm'
      | elected => rw [hmd] at hm'; exact hm'
  · exact fun m => by rw [hT m 1 (hI.phase_pos m)]; exact hI.tid_one m
  · -- distinct temporary values
    intro q j j' hjj' hj hj'
    by_cases h1 : q ≤ s.phase j
    · by_cases h2 : q ≤ s.phase j'
      · rw [hT j q h1, hT j' q h2]; exact hI.tid_inj q j j' hjj' h1 h2
      · have hj'k : j' = k := by
          by_contra hne; rw [hphase j' hne] at hj'; exact h2 hj'
        subst hj'k
        exact fun e => hdist q j hjj' hj' h2 hj e.symm
    · have hjk : j = k := by
        by_contra hne; rw [hphase j hne] at hj; exact h1 hj
      subst hjk
      exact hdist q j' (Ne.symm hjj') hj h1 hj'
  · -- messages
    intro m i y hy
    by_cases hmk : m = k
    · subst hmk
      rw [hchk] at hy
      have hy' : (s.chan m)[i + 1]? = some y := by rw [hchan]; simpa using hy
      have := M.msg (hI.msg m (i + 1) y hy')
      rw [hck]
      rwa [show c m + 1 + i = c m + (i + 1) by omega]
    · rw [hcm m hmk]
      by_cases hms : m = succ k
      · subst hms
        by_cases hys0 : ys = []
        · rw [hchs0 hys0, Function.update_of_ne hmk] at hy
          exact M.msg (hI.msg _ i y hy)
        · rw [hchs hys0] at hy
          by_cases hi : i < (s.chan (succ k)).length
          · rw [List.getElem?_append_left hi] at hy
            exact M.msg (hI.msg _ i y hy)
          · rw [List.getElem?_append_right (not_lt.mp hi)] at hy
            have hmem : y ∈ ys := List.mem_of_getElem? hy
            have hlt : i - (s.chan (succ k)).length < ys.length := by
              by_contra hc
              rw [List.getElem?_eq_none (not_lt.mp hc)] at hy
              exact absurd hy (by simp)
            have hidx : c (succ k) + i = outCount s c k := by unfold outCount inCount; omega
            rw [hidx]; exact hnew y hmem
      · rw [hcho m hmk hms] at hy
        exact M.msg (hI.msg m i y hy)
  · -- first values received
    intro m r hr hpf'
    by_cases hpf0 : SentSecond s c m r
    · exact M.first hpf0 (hI.first m r hr hpf0)
    · have hmk : m = k := by
        by_contra hne; exact hpf0 (hpf_ne m r hne hpf')
      subst hmk; exact hfirst r hr hpf' hpf0
  · -- survivals
    intro m r hr hlt
    by_cases hlt0 : r < s.phase m
    · exact M.surv hlt0 (sentSecond_of_lt hI hlt0) (hI.surv m r hr hlt0)
    · have hmk : m = k := by
        by_contra hne; rw [hphase m hne] at hlt; exact hlt0 hlt
      subst hmk; exact hsurv r hr hlt hlt0
  · -- relays
    intro m hrel'
    by_cases hmk : m = k
    · subst hmk
      by_cases hrel : s.mode m = .relay
      · obtain ⟨-, hph'⟩ := hfrz (Or.inl hrel)
        exact M.relay hph' (sentSecond_of_relay hI hrel) (hI.relay m hrel)
      · exact hrelay hrel' hrel
    · have hrel : s.mode m = .relay := by rw [← hmode m hmk]; exact hrel'
      exact M.relay (hphase m hmk) (sentSecond_of_relay hI hrel) (hI.relay m hrel)
  · -- arcs
    intro j q hq hj'
    by_cases hj : q ≤ s.phase j
    · exact M.arc hj (hI.arc j q hq hj)
    · have hjk : j = k := by
        by_contra hne; rw [hphase j hne] at hj'; exact hj hj'
      subst hjk; exact harc q hq hj' hj
  · -- elected processes
    intro m hel'
    by_cases hmk : m = k
    · subst hmk; exact helect hel'
    · rw [hmode m hmk] at hel'; exact hI.elected m hel'
  · -- two processes in each phase with a second message
    intro m q hq h2
    by_cases h0 : 2 * q ≤ inCount s c m
    · obtain ⟨i, j, hij, hi, hj⟩ := hI.two m q hq h0
      exact ⟨i, j, hij, hi.trans (hph i), hj.trans (hph j)⟩
    · rw [hlen] at h2
      by_cases hms : m = succ k
      · subst hms
        simp only [ite_true] at h2
        have hys0 : ys ≠ [] := by
          intro h; rw [h] at h2; simp at h2; omega
        exact htwo hys0 q hq (by unfold outCount; omega)
      · simp [hms] at h2; omega

/-! ### The five kinds of delivery -/

private theorem eq_of_succ_self {n : ℕ} {k : Fin (n + 1)} (h : succ k = k) (m : Fin (n + 1)) :
    m = k := by
  have hk := k.isLt; have hm := m.isLt
  have hv := congrArg Fin.val h
  rw [ChangRoberts.succ_val] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

-- A delivery that sends something has a successor different from the receiver.
private theorem succ_ne_of_send {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    {x : ℕ} {rest : List ℕ} (hchan : s.chan k = x :: rest) (hx : x ≠ v k) : succ k ≠ k := by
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

private theorem modeOK_waitFirst {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    {t : ℕ} (h : s.mode k = .waitFirst t) :
    t = T k (s.phase k) ∧ c k + 2 = 2 * s.phase k ∧ outCount s c k + 1 = 2 * s.phase k := by
  have hm := hI.mode k; unfold ModeOK at hm; rw [h] at hm; exact hm

private theorem modeOK_waitSecond {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    {t x : ℕ} (h : s.mode k = .waitSecond t x) :
    t = T k (s.phase k) ∧ x = F k (s.phase k) ∧ c k + 1 = 2 * s.phase k ∧
      outCount s c k = 2 * s.phase k := by
  have hm := hI.mode k; unfold ModeOK at hm; rw [h] at hm; exact hm

private theorem modeOK_relay {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) {k : Fin (n + 1)}
    (h : s.mode k = .relay) : 2 * s.phase k ≤ c k ∧ outCount s c k = c k := by
  have hm := hI.mode k; unfold ModeOK at hm; rw [h] at hm; exact hm

private theorem FrozenBefore.mono {n : ℕ} {s : State n} {q q' : ℕ} {m : Fin (n + 1)}
    (h : FrozenBefore s q m) (hq : q ≤ q') : FrozenBefore s q' m :=
  ⟨h.1, lt_of_lt_of_le h.2 hq⟩

private theorem step_elect {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x : ℕ} {rest : List ℕ}
    (hchan : s.chan k = x :: rest) (hx : x = v k) :
    Inv v { s with
      chan := Function.update s.chan k rest
      mode := Function.update s.mode k .elected } T F (Function.update c k (c k + 1)) := by
  have hmax := max_of_receive_own hv hI hchan hx
  have hsk : ([] : List ℕ) ≠ [] → succ k ≠ k := fun h => absurd rfl h
  have hchan' : ({ s with
      chan := Function.update s.chan k rest
      mode := Function.update s.mode k .elected } : State n).chan =
      Function.update (Function.update s.chan k rest) (succ k)
        (Function.update s.chan k rest (succ k) ++ []) := by simp
  have houtc := outCount_step (c := c) hchan hsk hchan'
  refine inv_frame hI hchan (by simp) hsk hchan' (by simp)
    (fun m hm => Function.update_of_ne hm _ _) (fun _ _ => rfl) le_rfl
    (fun _ => ⟨by simp [Frozen], rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
    (by simp) ?_ ?_ ?_ ?_ (fun _ => hmax) ?_ (by simp)
  · unfold ModeOK
    simp only [Function.update_self]
    rw [houtc]
    simpa using outCount_ge hI k
  · intro r _ hpf' hpf
    exact absurd ⟨hpf'.1, by have := hpf'.2; rw [houtc] at this; simpa using this⟩ hpf
  · intro r _ h1 h2; exact absurd h1 h2
  · intro h; simp at h
  · intro q _ h1 h2; exact absurd h1 h2
  · intro q j _ h1 h2; exact absurd h1 h2

private theorem step_waitFirst {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x tid : ℕ} {rest : List ℕ}
    (hchan : s.chan k = x :: rest) (hx : x ≠ v k) (hmd : s.mode k = .waitFirst tid) :
    Inv v { s with
      chan := Function.update (Function.update s.chan k rest) (succ k)
        (Function.update s.chan k rest (succ k) ++ [max tid x])
      mode := Function.update s.mode k (.waitSecond tid x)
      sent := s.sent + 1 } T (Function.update F k (Function.update (F k) (s.phase k) x))
      (Function.update c k (c k + 1)) := by
  obtain ⟨htid, hck, hok⟩ := modeOK_waitFirst hI hmd
  have hr1 := hI.phase_pos k
  obtain ⟨u, hup, hpath, heven, -⟩ := hI.msg k 0 x (by simp [hchan])
  have hidx : (c k + 0) / 2 + 1 = s.phase k := by omega
  have hpar : (c k + 0) % 2 = 0 := by omega
  rw [hidx] at hup heven
  have hxu : x = T u (s.phase k) := heven hpar
  have huk : u ≠ k := by
    rintro rfl
    exact first_ne_self hv hI hx hr1 hup hxu hpath
  have hsk := succ_ne_of_send hI hchan hx
  have hsk' : [max tid x] ≠ [] → succ k ≠ k := fun _ => hsk
  have hF' : ∀ j q, SentSecond s c j q →
      Function.update F k (Function.update (F k) (s.phase k) x) j q = F j q := by
    intro j q hpf
    by_cases hjk : j = k
    · subst hjk
      have hqr : q ≠ s.phase j := by
        rintro rfl; have := hpf.2; omega
      simp [hqr]
    · simp [hjk]
  have hfrz : Frozen (s.mode k) → False := by
    rw [hmd]; rintro (h | h | ⟨t, y, h, -⟩) <;> cases h
  have hchan' : ({ s with
      chan := Function.update (Function.update s.chan k rest) (succ k)
        (Function.update s.chan k rest (succ k) ++ [max tid x])
      mode := Function.update s.mode k (.waitSecond tid x)
      sent := s.sent + 1 } : State n).chan = Function.update (Function.update s.chan k rest)
        (succ k) (Function.update s.chan k rest (succ k) ++ [max tid x]) := rfl
  have houtc := outCount_step (c := c) hchan hsk' hchan'
  have M := mono_step (T := T) (T' := T) hchan hsk' hchan'
    (fun m hm => Function.update_of_ne hm _ _) (fun _ _ => rfl) le_rfl
    (fun h => absurd h hfrz) (fun _ _ _ => rfl) hF'
  refine inv_frame hI hchan (by simp) hsk' hchan' (by simp)
    (fun m hm => Function.update_of_ne hm _ _) (fun _ _ => rfl) le_rfl
    (fun h => absurd h hfrz) (fun _ _ _ => rfl) hF' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the mode of `k`
    unfold ModeOK
    simp only [Function.update_self]
    rw [houtc]
    simp only [ite_true, List.length_singleton]
    exact ⟨htid, by simp, by omega, by omega⟩
  · -- its second message of the phase
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    have h1 : outCount s c k / 2 + 1 = s.phase k := by omega
    have h2 : outCount s c k % 2 = 1 := by omega
    refine ⟨k, ⟨by rw [h1], fun m hm => absurd hm (not_between_succ_self hsk)⟩,
      fun m hm => absurd hm (not_between_succ_self hsk), fun h => by omega, fun _ => ?_⟩
    rw [h1]
    refine ⟨by simp [htid], le_rfl, ?_⟩
    rw [houtc]; simp only [ite_true, List.length_singleton]; omega
  · -- its first value received in the phase
    intro r _ hpf' hpf
    have hrr : r = s.phase k := by
      have h1 := hpf'.1; have h2 := hpf'.2
      rw [houtc] at h2; simp only [ite_true, List.length_singleton] at h2
      by_contra hne; exact hpf ⟨h1, by omega⟩
    subst hrr
    exact ⟨u, huk, M.upstream hup, by simp [hxu], by simp [hx]⟩
  · intro r _ h1 h2; exact absurd h1 h2
  · intro h; simp at h
  · intro q _ h1 h2; exact absurd h1 h2
  · intro h; simp at h
  · intro q j _ h1 h2; exact absurd h1 h2
  · intro _ q _ hq
    have hqr : q = s.phase k := by omega
    subst hqr
    exact ⟨k, u, Ne.symm huk, le_rfl, hup.1⟩

private theorem step_survive {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ}
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x tid ntid : ℕ} {rest : List ℕ}
    (hchan : s.chan k = x :: rest) (hx : x ≠ v k) (hmd : s.mode k = .waitSecond tid ntid)
    (hle : max tid x ≤ ntid) :
    Inv v { chan := Function.update (Function.update s.chan k rest) (succ k)
              (Function.update s.chan k rest (succ k) ++ [ntid])
            mode := Function.update s.mode k (.waitFirst ntid)
            phase := Function.update s.phase k (s.phase k + 1)
            sent := s.sent + 1 }
      (Function.update T k (Function.update (T k) (s.phase k + 1) ntid)) F
      (Function.update c k (c k + 1)) := by
  obtain ⟨htid, hntid, hck, hok⟩ := modeOK_waitSecond hI hmd
  have hr1 := hI.phase_pos k
  have hpfk := sentSecond_of_waitSecond hI hmd
  obtain ⟨j, hjk, hupj, hFj, -⟩ := hI.first k (s.phase k) hr1 hpfk
  obtain ⟨u, hup, -, -, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  have hidx : (c k + 0) / 2 + 1 = s.phase k := by omega
  have hpar : (c k + 0) % 2 = 1 := by omega
  rw [hidx] at hup hodd
  obtain ⟨hxu, hpfu⟩ := hodd hpar
  have hju : j = u := upstream_unique'' hupj hup
  subst hju
  have hnt : ntid = T j (s.phase k) := hntid.trans hFj
  have hFjle : F j (s.phase k) ≤ T j (s.phase k) := by
    have h1 : x ≤ ntid := le_trans (le_max_right _ _) hle
    rw [hxu, hnt] at h1; exact le_trans (le_max_right _ _) h1
  have htle : tid ≤ ntid := le_trans (le_max_left _ _) hle
  obtain ⟨i, hij, hupi, hFi, -⟩ := hI.first j (s.phase k) hr1 hpfu
  have hFlt : F j (s.phase k) < T j (s.phase k) := by
    refine lt_of_le_of_ne hFjle ?_
    rw [hFi]; exact hI.tid_inj _ i j hij hupi.1 hup.1
  have hphj : s.phase j = s.phase k := by
    by_contra hne
    have hlt : s.phase k < s.phase j := lt_of_le_of_ne hup.1 (Ne.symm hne)
    obtain ⟨-, -, -, -, h2, -⟩ := hI.surv j (s.phase k) hr1 hlt
    omega
  have hfrj : Frozen (s.mode j) := by
    have hm := hI.mode j
    unfold ModeOK at hm
    cases hmj : s.mode j with
    | waitFirst t =>
      rw [hmj] at hm; obtain ⟨-, -, h3⟩ := hm; have := hpfu.2; omega
    | waitSecond t y =>
      rw [hmj] at hm; obtain ⟨ht, hy, -, -⟩ := hm
      exact Or.inr (Or.inr ⟨t, y, rfl, by rw [ht, hy, hphj]; exact hFlt⟩)
    | relay => exact Or.inl rfl
    | elected => exact Or.inr (Or.inl rfl)
  have hsk := succ_ne_of_send hI hchan hx
  have hsk' : [ntid] ≠ [] → succ k ≠ k := fun _ => hsk
  have hfrz : Frozen (s.mode k) → False := by
    rw [hmd]; rintro (h | h | ⟨t, y, h, hyt⟩)
    · cases h
    · cases h
    · cases h; omega
  have hT' : ∀ m q, q ≤ s.phase m →
      Function.update T k (Function.update (T k) (s.phase k + 1) ntid) m q = T m q := by
    intro m q hq
    by_cases hmk : m = k
    · subst hmk
      have : q ≠ s.phase m + 1 := by omega
      simp [this]
    · simp [hmk]
  have hchan' : ({
        chan := Function.update (Function.update s.chan k rest) (succ k)
          (Function.update s.chan k rest (succ k) ++ [ntid])
        mode := Function.update s.mode k (.waitFirst ntid)
        phase := Function.update s.phase k (s.phase k + 1)
        sent := s.sent + 1 } : State n).chan = Function.update (Function.update s.chan k rest)
        (succ k) (Function.update s.chan k rest (succ k) ++ [ntid]) := rfl
  have houtc := outCount_step (c := c) hchan hsk' hchan'
  have M := mono_step (c := c) (F := F) (F' := F) hchan hsk' hchan'
    (fun m hm => Function.update_of_ne hm _ _) (fun m hm => Function.update_of_ne hm _ _)
    (by simp) (fun h => absurd h hfrz) hT' (fun _ _ _ => rfl)
  refine inv_frame hI hchan (by simp) hsk' hchan' (by simp)
    (fun m hm => Function.update_of_ne hm _ _) (fun m hm => Function.update_of_ne hm _ _)
    (by simp) (fun h => absurd h hfrz) hT' (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the mode of `k`
    unfold ModeOK
    simp only [Function.update_self]
    rw [houtc]
    simp only [ite_true, List.length_singleton]
    exact ⟨by simp, by omega, by omega⟩
  · -- the first message of its new phase
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    have h1 : outCount s c k / 2 + 1 = s.phase k + 1 := by omega
    have h2 : outCount s c k % 2 = 0 := by omega
    refine ⟨k, ⟨by rw [h1]; simp, fun m hm => absurd hm (not_between_succ_self hsk)⟩,
      fun m hm => absurd hm (not_between_succ_self hsk), fun _ => by rw [h1]; simp,
      fun h => by omega⟩
  · intro r _ hpf' hpf
    exfalso; apply hpf
    have h1 := hpf'.1; have h2 := hpf'.2
    simp only [Function.update_self] at h1
    rw [houtc] at h2; simp only [ite_true, List.length_singleton] at h2
    exact ⟨by omega, by omega⟩
  · -- the survival of `k`
    intro r _ h1 h2
    simp only [Function.update_self] at h1
    have hrr : r = s.phase k := by omega
    subst hrr
    refine ⟨j, M.upstream hup, M.sentSecond j _ hpfu, ?_, ?_, ?_⟩
    · rw [hT' j _ hup.1]; exact hFjle
    · rw [hT' k _ le_rfl, ← htid, ← hntid]; exact htle
    · simp [hntid]
  · intro h; simp at h
  · -- the arc of its new temporary value
    intro q _ h1 h2
    simp only [Function.update_self] at h1
    have hqr : q = s.phase k + 1 := by omega
    subst hqr
    obtain ⟨o, ho, harcj⟩ := hI.arc j (s.phase k) hr1 hup.1
    refine ⟨o, by simp [ho, hnt], fun m hm => ?_⟩
    rcases lt_or_eq_or_between hjk hm with hlt | rfl | hb
    · exact FrozenBefore.mono (M.frozen _ m (harcj m hlt)) (Nat.le_succ _)
    · refine ⟨?_, ?_⟩
      · simp only [Function.update_of_ne hjk]; exact hfrj
      · simp only [Function.update_of_ne hjk]; omega
    · exact FrozenBefore.mono (M.frozen _ m (hup.2 m hb)) (Nat.le_succ _)
  · intro h; simp at h
  · -- distinct temporary values in the new phase
    intro q j' hj'k h1 h2 h3
    simp only [Function.update_self] at h1
    have hqr : q = s.phase k + 1 := by omega
    subst hqr
    have h3' : s.phase k + 1 ≤ s.phase j' := by
      have := h3; simp only [Function.update_of_ne hj'k] at this; exact this
    obtain ⟨-, -, -, -, -, hT3⟩ := hI.surv j' (s.phase k) hr1 h3'
    obtain ⟨i', hi'j', hupi', hFi', -⟩ := hI.first j' (s.phase k) hr1 (sentSecond_of_lt hI h3')
    have hi'j : i' ≠ j := by
      rintro rfl
      exact hj'k (upstream_inj (P := fun m => s.phase k ≤ s.phase m) (by omega) le_rfl
        (fun m hm => not_le.mpr (hupi'.2 m hm).2) (fun m hm => not_le.mpr (hup.2 m hm).2))
    simp only [Function.update_self, Function.update_of_ne hj'k]
    rw [hT3, hFi', ← hnt.symm.trans rfl]
    exact hI.tid_inj _ j i' (Ne.symm hi'j) hup.1 hupi'.1
  · intro _ q _ hq; omega

private theorem step_toRelay {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ}
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x tid ntid : ℕ} {rest : List ℕ}
    (hchan : s.chan k = x :: rest) (hmd : s.mode k = .waitSecond tid ntid)
    (hle : ¬ max tid x ≤ ntid) :
    Inv v { s with
      chan := Function.update s.chan k rest
      mode := Function.update s.mode k .relay } T F (Function.update c k (c k + 1)) := by
  obtain ⟨htid, hntid, hck, hok⟩ := modeOK_waitSecond hI hmd
  have hr1 := hI.phase_pos k
  obtain ⟨u, hup, -, -, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  have hidx : (c k + 0) / 2 + 1 = s.phase k := by omega
  have hpar : (c k + 0) % 2 = 1 := by omega
  rw [hidx] at hup hodd
  obtain ⟨hxu, hpfu⟩ := hodd hpar
  have hsk : ([] : List ℕ) ≠ [] → succ k ≠ k := fun h => absurd rfl h
  have hchan' : ({ s with
      chan := Function.update s.chan k rest
      mode := Function.update s.mode k .relay } : State n).chan =
      Function.update (Function.update s.chan k rest) (succ k)
        (Function.update s.chan k rest (succ k) ++ []) := by simp
  have houtc := outCount_step (c := c) hchan hsk hchan'
  have hfrz : Frozen (s.mode k) → Frozen (Function.update s.mode k Mode.relay k) ∧
      s.phase k = s.phase k := fun _ => ⟨by simp [Frozen], rfl⟩
  have M := mono_step (c := c) (T := T) (T' := T) (F := F) (F' := F) hchan hsk hchan'
    (fun m hm => Function.update_of_ne hm _ _) (fun _ _ => rfl) le_rfl hfrz
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine inv_frame hI hchan (by simp) hsk hchan' (by simp)
    (fun m hm => Function.update_of_ne hm _ _) (fun _ _ => rfl) le_rfl hfrz
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
  · unfold ModeOK
    simp only [Function.update_self]
    rw [houtc]
    simp only [ite_true, List.length_nil, add_zero]
    exact ⟨by omega, by omega⟩
  · intro r _ hpf' hpf
    exact absurd ⟨hpf'.1, by have := hpf'.2; rw [houtc] at this; simpa using this⟩ hpf
  · intro r _ h1 h2; exact absurd h1 h2
  · -- the record of the relay
    intro _ _
    refine ⟨u, M.upstream hup, M.sentSecond u _ hpfu, ?_⟩
    rw [← hntid, ← htid, ← hxu]
    exact not_le.mp hle
  · intro q _ h1 h2; exact absurd h1 h2
  · intro h; simp at h
  · intro q j _ h1 h2; exact absurd h1 h2

private theorem step_relay {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ}
    (hI : Inv v s T F c) {k : Fin (n + 1)} {x : ℕ} {rest : List ℕ}
    (hchan : s.chan k = x :: rest) (hx : x ≠ v k) (hmd : s.mode k = .relay) :
    Inv v { s with
      chan := Function.update (Function.update s.chan k rest) (succ k)
        (Function.update s.chan k rest (succ k) ++ [x])
      sent := s.sent + 1 } T F (Function.update c k (c k + 1)) := by
  obtain ⟨hck, hok⟩ := modeOK_relay hI hmd
  obtain ⟨u, hup, hpath, heven, hodd⟩ := hI.msg k 0 x (by simp [hchan])
  simp only [Nat.add_zero] at hup heven hodd
  have huk : k ≠ u := by
    rintro rfl; have := hup.1; omega
  have hsk := succ_ne_of_send hI hchan hx
  have hsk' : [x] ≠ [] → succ k ≠ k := fun _ => hsk
  have hfrz : Frozen (s.mode k) → Frozen (s.mode k) ∧ s.phase k = s.phase k :=
    fun h => ⟨h, rfl⟩
  have hchan' : ({ s with
      chan := Function.update (Function.update s.chan k rest) (succ k)
        (Function.update s.chan k rest (succ k) ++ [x])
      sent := s.sent + 1 } : State n).chan = Function.update (Function.update s.chan k rest)
        (succ k) (Function.update s.chan k rest (succ k) ++ [x]) := rfl
  have houtc := outCount_step (c := c) hchan hsk' hchan'
  have M := mono_step (c := c) (T := T) (T' := T) (F := F) (F' := F) hchan hsk' hchan'
    (fun _ _ => rfl) (fun _ _ => rfl) le_rfl hfrz (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine inv_frame hI hchan (by simp) hsk' hchan' (by simp) (fun _ _ => rfl) (fun _ _ => rfl)
    le_rfl hfrz (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ (fun _ h => absurd hmd h) ?_
    ?_ ?_ ?_
  · show ModeOK _ _ _ _ k
    unfold ModeOK
    simp only [hmd]
    rw [houtc]
    simp only [ite_true, List.length_singleton, Function.update_self]
    exact ⟨by omega, by omega⟩
  · -- the forwarded message
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    rw [hok]
    refine ⟨u, ⟨(M.upstream hup).1, fun m hm => ?_⟩, fun m hm => ?_, fun h0 => heven h0,
      fun h1 => ⟨(hodd h1).1, M.sentSecond u _ (hodd h1).2⟩⟩
    · rcases (between_succ huk).mp hm with hb | rfl
      · exact M.frozen _ m (hup.2 m hb)
      · exact ⟨Or.inl hmd, by dsimp only; omega⟩
    · rcases (between_succ huk).mp hm with hb | rfl
      · exact hpath m hb
      · exact Ne.symm hx
  · intro r _ hpf' hpf
    exfalso; apply hpf
    have h1 := hpf'.1; have h2 := hpf'.2
    rw [houtc] at h2; simp only [ite_true, List.length_singleton] at h2
    have h1' : r ≤ s.phase k := h1
    exact ⟨h1', by omega⟩
  · intro r _ h1 h2; exact absurd h1 h2
  · intro q _ h1 h2; exact absurd h1 h2
  · intro h; rw [hmd] at h; cases h
  · intro q j _ h1 h2; exact absurd h1 h2
  · intro _ q hq h2q
    have hpar : c k % 2 = 1 := by omega
    have hqq : c k / 2 + 1 = q := by omega
    obtain ⟨-, hpf⟩ := hodd hpar
    rw [hqq] at hpf hup
    obtain ⟨i, hiu, hupi, -⟩ := hI.first u q hq hpf
    exact ⟨u, i, Ne.symm hiu, hup.1, hupi.1⟩

/-! ### Reachable states -/

private theorem inv_initial {n : ℕ} {v : Fin (n + 1) → ℕ} (hv : Function.Injective v) :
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
    have hb : ∀ m', ¬ Between (pred m) m m' := by
      rintro m' ⟨hm', hlt⟩
      rw [ChangRoberts.travelled_pred] at hlt
      exact hm' (gap_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt))
    exact ⟨pred m, ⟨le_rfl, fun m' hm' => absurd hm' (hb m')⟩, fun m' hm' => absurd hm' (hb m'),
      fun _ => rfl, fun h => by simp at h⟩
  · intro m r hr hpf
    have := hpf.2
    simp [outCount, inCount, initial] at this
    omega
  · intro m r hr hlt
    simp [initial] at hlt
    omega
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

private theorem inv_step {n : ℕ} {v : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    {s t : State n} {k : Fin (n + 1)} {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ}
    (hI : Inv v s T F c) (h : deliver v s k = some t) :
    ∃ T' F', Inv v t T' F' (Function.update c k (c k + 1)) := by
  obtain ⟨x, rest, hchan, -, hcase⟩ := deliver_some h
  rcases hcase with ⟨hx, rfl⟩ | ⟨hx, tid, hmd, rfl⟩ | ⟨hx, tid, ntid, hmd, hle, rfl⟩ |
      ⟨-, tid, ntid, hmd, hle, rfl⟩ | ⟨hx, hmd, rfl⟩
  · exact ⟨T, F, step_elect hv hI hchan hx⟩
  · exact ⟨_, _, step_waitFirst hv hI hchan hx hmd⟩
  · exact ⟨_, _, step_survive hI hchan hx hmd hle⟩
  · exact ⟨T, F, step_toRelay hI hchan hmd hle⟩
  · exact ⟨T, F, step_relay hI hchan hx hmd⟩

private theorem sum_update_succ {n : ℕ} (c : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    ∑ m, Function.update c k (c k + 1) m = ∑ m, c m + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ k), ← Finset.add_sum_erase _ _
    (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
  omega

private theorem inv_mtr {n : ℕ} {v : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    {s t : State n} {ks : List (Fin (n + 1))} (hm : (lts v).MTr s ks t) :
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

private theorem inv_reachable {n : ℕ} {v : Fin (n + 1) → ℕ} (hv : Function.Injective v)
    {s : State n} (h : Reachable v s) : ∃ T F c, Inv v s T F c := by
  obtain ⟨ks, hm⟩ := h
  obtain ⟨T, F, c, hI, -⟩ := inv_mtr hv hm (inv_initial hv)
  exact ⟨T, F, c, hI⟩

private theorem chan_eq_nil {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n} {k : Fin (n + 1)}
    (h : deliver v s k = none) (hk : s.mode k ≠ .elected) : s.chan k = [] := by
  unfold deliver at h
  split at h
  · assumption
  · contradiction
  · rename_i _ _ x rest hm hne
    simp only at h
    split_ifs at h with hx
    split at h
    · simp at h
    · split_ifs at h
    · simp at h
    · contradiction

private def succEquiv {n : ℕ} : Fin (n + 1) ≃ Fin (n + 1) :=
  ⟨succ, pred, ChangRoberts.pred_succ, ChangRoberts.succ_pred⟩

-- If no delivery is possible, some process is elected.
private theorem exists_elected {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c)
    (h : ∀ k, deliver v s k = none) : ∃ k, s.mode k = .elected := by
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
private theorem halving {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) (p : ℕ)
    (hp : 1 ≤ p) :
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

private theorem card_phase_le {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) (q : ℕ)
    (hq : 1 ≤ q) : 2 ^ (q - 1) * (Finset.univ.filter fun k => q ≤ s.phase k).card ≤ n + 1 := by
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

private theorem phase_le_log {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) (k : Fin (n + 1)) :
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

private theorem sent_le_bound {n : ℕ} {v : Fin (n + 1) → ℕ} {s : State n}
    {T F : Fin (n + 1) → ℕ → ℕ} {c : Fin (n + 1) → ℕ} (hI : Inv v s T F c) :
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
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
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
