/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.ChangRoberts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Message complexity of Chang–Roberts leader election

On the ring of `n + 1` processes of `ChangRoberts`, with identifiers `id`, every process sends
its identifier to its successor, and a process receiving the identifier of process `j` forwards
it if `id j` is larger than its own, declares itself leader if `j` is itself, and discards it
otherwise. The message of `j` therefore travels until it reaches the first process `k` after `j`
with `id j ≤ id k`, or `j` itself: `hops id j` links, each a message pass in the sense of Chang
and Roberts, a sending of a message.

## Main definitions

* `hops id j`: the number of links travelled by the message of process `j`.
* `sent id s ks`: the number of messages forwarded along a delivery schedule `ks` from `s`.

## Main results

* `changRoberts_message_complexity`: every execution from the initial state has at most
  `∑ j, hops id j` deliveries; every reachable state can be completed to one with every channel
  empty; an execution ends with every channel empty exactly when it has `∑ j, hops id j`
  deliveries, and then `∑ j, hops id j` messages have been sent; with distinct identifiers it
  has then elected exactly the process with the largest identifier; `∑ j, hops id j` is at most
  `(n + 1)(n + 2)/2`, the value for decreasing identifiers; with distinct identifiers its average
  over the arrangements of the identifiers is `(n + 1) H_{n + 1}`; it does not change when the
  identifiers are rotated around the ring; and, with distinct identifiers, its average over the
  `n!` arrangements that put the identifier of process `0` at process `0`, one for each cyclic
  arrangement, is also `(n + 1) H_{n + 1}`.

## Implementation notes

The message of `j`, waiting at `k`, has travelled `travelled j k` links. Its remaining
deliveries are `hops id j + 1 - travelled j k`, and their sum over the messages in the channels
is a potential that every delivery lowers by exactly one. The average counts, for each `d`, the
arrangements in which the identifier of `j` is the largest of the `d + 1` processes within `d`
links after `j`: one in `d + 1` of them, by a transposition.

## References

* E. Chang and R. Roberts, "An improved algorithm for decentralized extrema-finding in circular
  configurations of processes", Communications of the ACM 22(5) (1979), 281–283.
-/

@[expose] public section

open Finset

namespace Cslib.Distributed.ChangRoberts

variable {n : ℕ}

/-! ### Ring arithmetic -/

-- The value of the successor: one more, or `0` after `n`.
theorem succ_val (k : Fin (n + 1)) :
    (succ k).val = if k.val + 1 < n + 1 then k.val + 1 else 0 := by
  unfold succ; split_ifs <;> rfl

-- The value of the predecessor: one less, or `n` before `0`.
theorem pred_val (k : Fin (n + 1)) : (pred k).val = if k.val = 0 then n else k.val - 1 := by
  unfold pred; split_ifs <;> rfl

-- The successor and the predecessor are inverse to each other.
theorem succ_pred (k : Fin (n + 1)) : succ (pred k) = k := by
  have := k.isLt
  apply Fin.ext
  rw [succ_val, pred_val]
  by_cases h : k.val = 0
  · simp only [h, ↓reduceIte, Nat.lt_irrefl]
  · simp only [h, ↓reduceIte, show k.val - 1 + 1 < n + 1 by omega]
    omega

-- The predecessor undoes the successor.
theorem pred_succ (k : Fin (n + 1)) : pred (succ k) = k := by
  have := k.isLt
  apply Fin.ext
  rw [pred_val, succ_val]
  by_cases h : k.val + 1 < n + 1
  · simp only [h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    omega
  · simp only [h, ↓reduceIte]
    omega

-- The successor as a permutation of the ring.
private def succEquiv : Fin (n + 1) ≃ Fin (n + 1) := ⟨succ, pred, pred_succ, succ_pred⟩

-- A process is at distance `0` from itself.
theorem gap_self (j : Fin (n + 1)) : gap j j = 0 := by simp [gap]

-- Another process is at a positive distance.
theorem gap_pos {j k : Fin (n + 1)} (hk : k ≠ j) : 0 < gap j k :=
  Nat.pos_of_ne_zero fun h => hk (eq_of_gap_eq_zero h)

-- A message back at its origin has travelled the whole ring.
theorem travelled_self (j : Fin (n + 1)) : travelled j j = n + 1 := by simp [travelled]

-- Away from its origin, a message has travelled the forward distance.
theorem travelled_of_ne {j k : Fin (n + 1)} (hk : k ≠ j) : travelled j k = gap j k := by
  simp [travelled, hk]

-- No message has travelled more than the whole ring.
theorem travelled_le (j k : Fin (n + 1)) : travelled j k ≤ n + 1 := by
  unfold travelled
  split
  · exact le_rfl
  · exact (gap_le j k).trans (Nat.le_succ n)

-- Every message waiting in a channel has travelled at least one link.
theorem travelled_pos (j k : Fin (n + 1)) : 0 < travelled j k := by
  by_cases hk : k = j
  · subst hk; simp [travelled_self]
  · rw [travelled_of_ne hk]; exact gap_pos hk

-- Distances do not change when both processes move one place forward.
theorem gap_succ_succ (j k : Fin (n + 1)) : gap (succ j) (succ k) = gap j k := by
  have := j.isLt; have := k.isLt
  unfold gap
  rw [succ_val, succ_val]
  split_ifs <;> omega

-- Nor do the distances travelled.
theorem travelled_succ_succ (j k : Fin (n + 1)) :
    travelled (succ j) (succ k) = travelled j k := by
  by_cases hk : k = j
  · subst hk; simp [travelled_self]
  · have : succ k ≠ succ j := fun h => hk (by simpa [pred_succ] using congrArg pred h)
    rw [travelled_of_ne hk, travelled_of_ne this, gap_succ_succ]

-- A process that is its own successor is the only process of the ring.
private theorem eq_of_succ_eq_self {k : Fin (n + 1)} (h : succ k = k) (m : Fin (n + 1)) :
    m = k := by
  have hk := k.isLt; have hm := m.isLt
  have hv := congrArg Fin.val h
  rw [succ_val] at hv
  have hn : n = 0 := by split_ifs at hv <;> omega
  apply Fin.ext; omega

-- `gap j` takes every value `0, …, n` exactly once.
private theorem gap_bijective (j : Fin (n + 1)) :
    Function.Bijective fun m : Fin (n + 1) => (⟨gap j m, Nat.lt_succ_of_le (gap_le j m)⟩ :
      Fin (n + 1)) :=
  (Finite.injective_iff_bijective).mp fun m m' h => eq_of_gap_eq (by simpa using congrArg Fin.val h)

-- The processes `m` with `gap j m < h` number `h`, for `h ≤ n + 1`.
private theorem card_gap_lt (j : Fin (n + 1)) {h : ℕ} (hh : h ≤ n + 1) :
    #(univ.filter fun m : Fin (n + 1) => gap j m < h) = h := by
  let e := Equiv.ofBijective _ (gap_bijective j)
  have hc : #(univ.filter fun m : Fin (n + 1) => gap j m < h) =
      #(univ.filter fun x : Fin (n + 1) => x.val < h) := by
    refine Finset.card_bij (fun m _ => e m) (fun m hm => ?_) (fun m _ m' _ h => e.injective h)
      (fun x hx => ⟨e.symm x, ?_, by simp⟩)
    · simpa [e] using hm
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have : (e (e.symm x)).val = gap j (e.symm x) := rfl
      rw [Equiv.apply_symm_apply] at this
      omega
  rw [hc, ← card_map Fin.valEmbedding]
  have : (univ.filter fun x : Fin (n + 1) => x.val < h).map Fin.valEmbedding = range h := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [this, card_range]

/-! ### Hops of a message -/

/-- **Hops of a Chang–Roberts message.** Let $\mathrm{id}$ assign a natural-number identifier to
each process $0, \dots, n$ of the Chang–Roberts ring. The hops of process $j$ are the least
distance forward from $j$ to a process $k$ with $\mathrm{id}(j) \le \mathrm{id}(k)$, where the
distance from $j$ to itself is $n + 1$, the whole ring.

Source: introduced here, for the number of passes of message $i$ in E. Chang and R. Roberts, "An
improved algorithm for decentralized extrema-finding in circular configurations of processes",
Communications of the ACM 22(5) (1979), 281–283, Performance Analysis, which counts them there for
the distinct numbers $1, \dots, n$ on a circle. -/
def hops (id : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : ℕ :=
  (univ.filter fun k => ¬ id k < id j).inf' ⟨j, by simp⟩ (travelled j)

-- The hops are at most the distance to any process that stops the message.
theorem hops_le_travelled {id : Fin (n + 1) → ℕ} {j k : Fin (n + 1)} (hk : ¬ id k < id j) :
    hops id j ≤ travelled j k :=
  Finset.inf'_le _ (by simp only [mem_filter, mem_univ, true_and]; exact hk)

-- Some process that stops the message is at distance exactly the hops.
theorem exists_hops_eq (id : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    ∃ k, ¬ id k < id j ∧ travelled j k = hops id j := by
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' (s := univ.filter fun k => ¬ id k < id j)
    ⟨j, by simp⟩ (travelled j)
  exact ⟨k, by simpa using hk, heq.symm⟩

-- A message makes at most `n + 1` hops.
theorem hops_le (id : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : hops id j ≤ n + 1 :=
  (hops_le_travelled (lt_irrefl _)).trans (travelled_le j j)

-- A message makes at least one hop.
theorem one_le_hops (id : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : 1 ≤ hops id j := by
  obtain ⟨k, -, heq⟩ := exists_hops_eq id j
  rw [← heq]; exact travelled_pos j k

-- Every process passed by the message of `j` before its last hop has a smaller identifier.
theorem lt_of_gap_lt_hops {id : Fin (n + 1) → ℕ} {j m : Fin (n + 1)} (hm : m ≠ j)
    (h : gap j m < hops id j) : id m < id j := by
  by_contra hc
  have := hops_le_travelled hc
  rw [travelled_of_ne hm] at this
  omega

-- A message in a channel of a reachable state has not travelled more than its hops.
theorem travelled_le_hops {id : Fin (n + 1) → ℕ} {s : State n} (hs : Inv id s)
    {j k : Fin (n + 1)} (hj : j ∈ s.chan k) : travelled j k ≤ hops id j := by
  obtain ⟨k', hk', heq⟩ := exists_hops_eq id j
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  by_cases hk'j : k' = j
  · rw [hk'j, travelled_self] at heq
    have := travelled_le j k
    omega
  · rw [travelled_of_ne hk'j] at heq
    exact hk' (hs.msg k j hj k' hk'j (heq ▸ hlt))

/-! ### Weighted channel sums -/

-- The sum of a weight over the messages of all channels.
private def chanSum (w : Fin (n + 1) → Fin (n + 1) → ℕ) (c : Fin (n + 1) → List (Fin (n + 1))) :
    ℕ :=
  ∑ k, ((c k).map (w k)).sum

-- Replacing one channel changes the sum by the difference of its terms.
private theorem chanSum_update (w : Fin (n + 1) → Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → List (Fin (n + 1))) (i : Fin (n + 1)) (L : List (Fin (n + 1))) :
    chanSum w (Function.update c i L) + ((c i).map (w i)).sum =
      chanSum w c + (L.map (w i)).sum := by
  unfold chanSum
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have : ∑ x ∈ univ.erase i, ((Function.update c i L x).map (w x)).sum =
      ∑ x ∈ univ.erase i, ((c x).map (w x)).sum :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring

-- The remaining deliveries of the message of `j` waiting at `k`.
private def weight (id : Fin (n + 1) → ℕ) (k j : Fin (n + 1)) : ℕ := hops id j + 1 - travelled j k

-- The potential of a state: the number of deliveries its messages still need.
private def potential (id : Fin (n + 1) → ℕ) (s : State n) : ℕ := chanSum (weight id) s.chan

-- The number of messages in the channels of a state.
private def inFlight (s : State n) : ℕ := chanSum (fun _ _ => 1) s.chan

/-- **Messages forwarded along a schedule.** Let $\mathrm{id}$ assign a natural-number identifier
to each process $0, \dots, n$ of the Chang–Roberts ring. For a state $s$ and a list
$k_1, \dots, k_r$ of processes, this is the number of messages forwarded when, starting from $s$,
the oldest message in the channel into $k_1$, then into $k_2$, and so on, is delivered: delivering
the message of $j$ at $k$ forwards it to the successor of $k$ exactly when
$\mathrm{id}(k) < \mathrm{id}(j)$. The count stops at the first process whose channel is empty
at its turn. Each forwarding sends one message.

Source: introduced here, for the message passes of E. Chang and R. Roberts, "An improved algorithm
for decentralized extrema-finding in circular configurations of processes", Communications of the
ACM 22(5) (1979), 281–283, which count there the sendings of a message (Introduction), for the
distinct numbers $1, \dots, n$ on a circle (Performance Analysis). -/
def sent (id : Fin (n + 1) → ℕ) : State n → List (Fin (n + 1)) → ℕ
  | _, [] => 0
  | s, k :: ks =>
      match s.chan k, deliver id s k with
      | j :: _, some t => (if id k < id j then 1 else 0) + sent id t ks
      | _, _ => 0

-- A delivery at `k` is possible exactly when the channel into `k` is nonempty.
theorem deliver_eq_none_iff {id : Fin (n + 1) → ℕ} {s : State n} {k : Fin (n + 1)} :
    deliver id s k = none ↔ s.chan k = [] := by
  unfold deliver
  split
  · simp_all
  · rename_i j rest h
    simp only [h, reduceCtorEq, iff_false]
    split_ifs <;> simp

-- One delivery: how the potential, the messages in flight and the forwards change.
private theorem step_counts {id : Fin (n + 1) → ℕ} {s t : State n} {k : Fin (n + 1)} (hs : Inv id s)
    (h : deliver id s k = some t) :
    potential id t + 1 = potential id s ∧
      ∃ j rest, s.chan k = j :: rest ∧
        inFlight t + 1 = inFlight s + (if id k < id j then 1 else 0) := by
  unfold deliver at h
  split at h
  · simp at h
  · rename_i j rest hchan
    have hjk : j ∈ s.chan k := by rw [hchan]; simp
    have htrav := travelled_le_hops hs hjk
    refine (fun hp hf => ⟨hp, j, rest, hchan, hf⟩) ?_ ?_ <;>
    · split_ifs at h with hlt heq
      · -- forward
        have ht := (Option.some.inj h).symm
        have hjne : k ≠ j := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
        have hsk : succ k ≠ k := fun hs' => hjne (eq_of_succ_eq_self hs' j).symm
        have hts : travelled j (succ k) = travelled j k + 1 := by
          rw [travelled_succ hjne, travelled_of_ne hjne]
        have hck : Function.update s.chan k rest (succ k) = s.chan (succ k) :=
          Function.update_of_ne hsk _ _
        have htc : t.chan = Function.update (Function.update s.chan k rest) (succ k)
            (s.chan (succ k) ++ [j]) := by rw [ht]; simp only [hck]
        first
        | (have h1 := chanSum_update (weight id) s.chan k rest
           have h2 := chanSum_update (weight id) (Function.update s.chan k rest) (succ k)
             (s.chan (succ k) ++ [j])
           rw [hchan] at h1
           rw [hck] at h2
           simp only [List.map_cons, List.sum_cons, List.map_append, List.map_nil,
             List.sum_append, List.sum_nil] at h1 h2
           have hw : weight id (succ k) j + 1 = weight id k j := by
             unfold weight; omega
           unfold potential
           rw [htc]
           omega)
        | (have h1 := chanSum_update (fun _ _ => 1) s.chan k rest
           have h2 := chanSum_update (fun _ _ => 1) (Function.update s.chan k rest) (succ k)
             (s.chan (succ k) ++ [j])
           rw [hchan] at h1
           rw [hck] at h2
           simp only [List.map_cons, List.sum_cons, List.map_append, List.map_nil,
             List.sum_append, List.sum_nil] at h1 h2
           unfold inFlight
           rw [htc]
           simp only [hlt, ↓reduceIte]
           omega)
      · -- leader
        have ht := (Option.some.inj h).symm
        have heqh : travelled j k = hops id j := by
          rw [heq] at htrav ⊢
          exact le_antisymm htrav (hops_le_travelled (heq ▸ hlt))
        have htc : t.chan = Function.update s.chan k rest := by rw [ht]
        first
        | (have h1 := chanSum_update (weight id) s.chan k rest
           rw [hchan] at h1
           simp only [List.map_cons, List.sum_cons] at h1
           have hw : weight id k j = 1 := by unfold weight; omega
           unfold potential
           rw [htc]
           omega)
        | (have h1 := chanSum_update (fun _ _ => 1) s.chan k rest
           rw [hchan] at h1
           simp only [List.map_cons, List.sum_cons] at h1
           unfold inFlight
           rw [htc]
           simp only [hlt, ↓reduceIte]
           omega)
      · -- discard
        have ht := (Option.some.inj h).symm
        have heqh : travelled j k = hops id j := le_antisymm htrav (hops_le_travelled hlt)
        have htc : t.chan = Function.update s.chan k rest := by rw [ht]
        first
        | (have h1 := chanSum_update (weight id) s.chan k rest
           rw [hchan] at h1
           simp only [List.map_cons, List.sum_cons] at h1
           have hw : weight id k j = 1 := by unfold weight; omega
           unfold potential
           rw [htc]
           omega)
        | (have h1 := chanSum_update (fun _ _ => 1) s.chan k rest
           rw [hchan] at h1
           simp only [List.map_cons, List.sum_cons] at h1
           unfold inFlight
           rw [htc]
           simp only [hlt, ↓reduceIte]
           omega)

-- Initially the potential is the total of the hops.
private theorem potential_initial (id : Fin (n + 1) → ℕ) :
    potential id (initial : State n) = ∑ j, hops id j := by
  unfold potential chanSum initial weight
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, travelled_pred,
    Nat.add_sub_cancel]
  exact Equiv.sum_comp (succEquiv.symm) (hops id)

-- Initially every process's message is in flight.
private theorem inFlight_initial : inFlight (initial : State n) = n + 1 := by
  simp [inFlight, chanSum, initial]

-- Along an execution, deliveries and remaining deliveries add up to the initial potential, and
-- deliveries plus messages in flight to the initial messages in flight plus the forwards.
private theorem counts_mtr {id : Fin (n + 1) → ℕ} {s t : State n} {ks : List (Fin (n + 1))}
    (hm : (lts id).MTr s ks t) (hs : Inv id s) :
    ks.length + potential id t = potential id s ∧
      inFlight t + ks.length = inFlight s + sent id s ks := by
  induction hm with
  | refl => simp [sent]
  | @stepL s k s' ks t htr _ ih =>
      obtain ⟨ih1, ih2⟩ := ih (inv_step hs htr)
      obtain ⟨hp, j, rest, hchan, hf⟩ := step_counts hs htr
      have hsent : sent id s (k :: ks) = (if id k < id j then 1 else 0) + sent id s' ks := by
        have htr' : deliver id s k = some s' := htr
        simp only [sent, hchan, htr']
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [hsent, List.length_cons]
      omega

-- In a reachable state the potential vanishes exactly when every channel is empty.
private theorem potential_eq_zero_iff {id : Fin (n + 1) → ℕ} {s : State n} (hs : Inv id s) :
    potential id s = 0 ↔ ∀ k, s.chan k = [] := by
  constructor
  · intro h k
    by_contra hk
    obtain ⟨j, rest, hjr⟩ := List.exists_cons_of_ne_nil hk
    have hpos : 1 ≤ weight id k j := by
      have := travelled_le_hops hs (by rw [hjr]; simp : j ∈ s.chan k)
      unfold weight; omega
    have hle : weight id k j ≤ ((s.chan k).map (weight id k)).sum := by
      rw [hjr]; simp
    have hle2 : ((s.chan k).map (weight id k)).sum ≤ potential id s :=
      Finset.single_le_sum (f := fun k => ((s.chan k).map (weight id k)).sum)
        (fun _ _ => Nat.zero_le _) (mem_univ k)
    omega
  · intro h
    simp [potential, chanSum, h]

-- With every channel empty, no message is in flight.
private theorem inFlight_eq_zero {s : State n} (h : ∀ k, s.chan k = []) : inFlight s = 0 := by
  simp [inFlight, chanSum, h]

-- From every reachable state, some execution empties every channel.
theorem exists_mtr_empty {id : Fin (n + 1) → ℕ} {s : State n} (hs : Inv id s) :
    ∃ ks t, (lts id).MTr s ks t ∧ ∀ k, t.chan k = [] := by
  induction hp : potential id s using Nat.strong_induction_on generalizing s with
  | _ p ih =>
      by_cases hall : ∀ k, s.chan k = []
      · exact ⟨[], s, .refl, hall⟩
      · simp only [not_forall] at hall
        obtain ⟨k, hk⟩ := hall
        obtain ⟨t, ht⟩ : ∃ t, deliver id s k = some t := by
          cases h : deliver id s k with
          | none => exact absurd (deliver_eq_none_iff.mp h) hk
          | some t => exact ⟨t, rfl⟩
        have hpt := (step_counts hs ht).1
        obtain ⟨ks, u, hm, hu⟩ := ih (potential id t) (by omega) (inv_step hs ht) rfl
        exact ⟨k :: ks, u, .stepL ht hm, hu⟩

/-! ### The largest identifier is elected -/

-- The message of a strict maximum is in a channel until its process becomes leader.
theorem max_alive {id : Fin (n + 1) → ℕ} {i : Fin (n + 1)} (hi : ∀ m, m ≠ i → id m < id i)
    {s : State n} (h : Reachable id s) : s.leader i = true ∨ ∃ k, i ∈ s.chan k := by
  obtain ⟨ks, hm⟩ := h
  suffices ∀ {s t : State n} {ks}, (lts id).MTr s ks t →
      (s.leader i = true ∨ ∃ k, i ∈ s.chan k) → (t.leader i = true ∨ ∃ k, i ∈ t.chan k) from
    this hm (Or.inr ⟨succ i, by simp [initial, pred_succ]⟩)
  intro s t ks hm
  induction hm with
  | refl => exact fun h => h
  | @stepL s k s' ks t htr _ ih =>
      intro hs
      apply ih
      have htr' : deliver id s k = some s' := htr
      unfold deliver at htr'
      split at htr'
      · simp at htr'
      · rename_i j rest hchan
        split_ifs at htr' with hlt heq
        · obtain rfl := Option.some.inj htr'
          dsimp only
          rcases hs with hl | ⟨k₀, hk₀⟩
          · exact Or.inl hl
          · right
            by_cases hk : k₀ = k
            · subst hk
              rw [hchan] at hk₀
              rcases List.mem_cons.mp hk₀ with rfl | hr
              · exact ⟨succ k₀, by simp⟩
              · by_cases hsk : succ k₀ = k₀
                · exact absurd (eq_of_succ_eq_self hsk j) (fun he => by
                    rw [he] at hlt; exact lt_irrefl _ hlt)
                · exact ⟨k₀, by rw [Function.update_of_ne (Ne.symm hsk)]; simpa using hr⟩
            · by_cases hks : k₀ = succ k
              · subst hks
                exact ⟨succ k, by
                  simp only [Function.update_self, List.mem_append]
                  left; rw [Function.update_of_ne hk]; exact hk₀⟩
              · exact ⟨k₀, by
                  rw [Function.update_of_ne hks, Function.update_of_ne hk]; exact hk₀⟩
        · obtain rfl := Option.some.inj htr'
          dsimp only
          rcases hs with hl | ⟨k₀, hk₀⟩
          · left
            by_cases hik : i = k
            · subst hik; simp
            · rw [Function.update_of_ne hik]; exact hl
          · by_cases hk : k₀ = k
            · subst hk
              rw [hchan] at hk₀
              rcases List.mem_cons.mp hk₀ with rfl | hr
              · left; subst heq; simp
              · right; exact ⟨k₀, by simpa using hr⟩
            · right; exact ⟨k₀, by rw [Function.update_of_ne hk]; exact hk₀⟩
        · obtain rfl := Option.some.inj htr'
          dsimp only
          rcases hs with hl | ⟨k₀, hk₀⟩
          · exact Or.inl hl
          · by_cases hk : k₀ = k
            · subst hk
              rw [hchan] at hk₀
              rcases List.mem_cons.mp hk₀ with rfl | hr
              · exact absurd (hi k₀ (Ne.symm heq)) hlt
              · right; exact ⟨k₀, by simpa using hr⟩
            · right; exact ⟨k₀, by rw [Function.update_of_ne hk]; exact hk₀⟩

/-! ### The worst case -/

-- The message of `j` passes only processes with smaller identifiers.
theorem hops_le_one_add_card (id : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    hops id j ≤ 1 + #(univ.filter fun m => id m < id j) := by
  have hcard := card_gap_lt j (hops_le id j)
  have hsub : (univ.filter fun m => gap j m < hops id j) ⊆
      insert j (univ.filter fun m => id m < id j) := by
    intro m hm
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hm ⊢
    by_cases hmj : m = j
    · exact Or.inl hmj
    · exact Or.inr (lt_of_gap_lt_hops hmj hm)
  have h1 := card_le_card hsub
  have h2 := card_insert_le j (univ.filter fun m => id m < id j)
  omega

-- The ordered pairs with `id m < id j` are at most half of the pairs of distinct processes.
private theorem two_mul_sum_card_lt_le (id : Fin (n + 1) → ℕ) :
    2 * ∑ j, #(univ.filter fun m => id m < id j) ≤ (n + 1) * n := by
  let P : Finset (Fin (n + 1) × Fin (n + 1)) := univ.filter fun p => id p.2 < id p.1
  have hP : ∑ j, #(univ.filter fun m => id m < id j) = #P := by
    simp only [P, card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  let Q := P.map (Equiv.prodComm _ _).toEmbedding
  have hQ : #Q = #P := card_map _
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [P, Q, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
      Equiv.prodComm_apply, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at ha hb
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hb
    exact lt_asymm ha hxy
  have hsub : P ∪ Q ⊆ (univ : Finset (Fin (n + 1))).offDiag := by
    rintro ⟨a, b⟩ h
    simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
      Equiv.prodComm_apply, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, mem_offDiag] at h ⊢
    rcases h with h | ⟨x, y, hxy, rfl, rfl⟩
    · exact fun he => by rw [he] at h; exact lt_irrefl _ h
    · exact fun he => by rw [he] at hxy; exact lt_irrefl _ hxy
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, offDiag_card, card_univ, Fintype.card_fin] at hc
  have : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
    rw [Nat.mul_succ]; omega
  omega

-- The worst case: at most `(n + 1)(n + 2)/2` hops in all.
theorem sum_hops_le (id : Fin (n + 1) → ℕ) : ∑ j, hops id j ≤ (n + 1) * (n + 2) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : ∑ j, hops id j ≤ ∑ j, (1 + #(univ.filter fun m => id m < id j)) :=
    sum_le_sum fun j _ => hops_le_one_add_card id j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  have h2 := two_mul_sum_card_lt_le id
  nlinarith

-- With decreasing identifiers, the message of `j` makes `n + 1 - j` hops.
theorem hops_decreasing (j : Fin (n + 1)) :
    hops (fun k : Fin (n + 1) => n - k.val) j = n + 1 - j.val := by
  have hj := j.isLt
  apply le_antisymm
  · have h0 : ¬ (n - (0 : Fin (n + 1)).val < n - j.val) := by simp
    refine (hops_le_travelled h0).trans_eq ?_
    by_cases hj0 : j = 0
    · subst hj0; simp [travelled_self]
    · rw [travelled_of_ne (Ne.symm hj0)]
      have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have h0v : (0 : Fin (n + 1)).val = 0 := rfl
      unfold gap
      rw [h0v]
      simp only [Nat.le_zero, this, ↓reduceIte]
      omega
  · obtain ⟨k, hk, heq⟩ := exists_hops_eq (fun k : Fin (n + 1) => n - k.val) j
    rw [← heq]
    by_cases hkj : k = j
    · rw [hkj, travelled_self]; omega
    · rw [travelled_of_ne hkj]
      have hk' := k.isLt
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      unfold gap
      split_ifs <;> omega

-- With decreasing identifiers, the hops add up to `(n + 1)(n + 2)/2`.
theorem sum_hops_decreasing :
    ∑ j, hops (fun k : Fin (n + 1) => n - k.val) j = (n + 1) * (n + 2) / 2 := by
  simp only [hops_decreasing]
  rw [Fin.sum_univ_eq_sum_range (fun i => n + 1 - i) (n + 1)]
  have hr := Finset.sum_range_reflect (fun j => j + 1) (n + 1)
  have hc : ∑ j ∈ range (n + 1), (n + 1 - 1 - j + 1) = ∑ j ∈ range (n + 1), (n + 1 - j) :=
    sum_congr rfl fun j hj => by rw [mem_range] at hj; omega
  rw [hc, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hr
  have hg := Finset.sum_range_id_mul_two (n + 1)
  rw [hr]
  have : (∑ i ∈ range (n + 1), i + (n + 1)) * 2 = (n + 1) * (n + 2) := by
    rw [add_mul, hg, Nat.add_sub_cancel]; ring
  omega

/-! ### The average over arrangements -/

-- For `d ≤ n`, the message of `j` makes more than `d` hops exactly when the `d` processes after
-- `j` all have smaller identifiers.
theorem lt_hops_iff {ι : Fin (n + 1) → ℕ} {j : Fin (n + 1)} {d : ℕ} (hd : d ≤ n) :
    d < hops ι j ↔ ∀ m, m ≠ j → gap j m ≤ d → ι m < ι j := by
  constructor
  · intro h m hm hg
    exact lt_of_gap_lt_hops hm (by omega)
  · intro h
    obtain ⟨k, hk, heq⟩ := exists_hops_eq ι j
    by_contra hle
    replace hle := Nat.le_of_not_lt hle
    by_cases hkj : k = j
    · rw [hkj, travelled_self] at heq; omega
    · rw [travelled_of_ne hkj] at heq
      exact hk (h k hkj (by omega))

-- The hops, as a count of the distances `d < n + 1` below them.
private theorem hops_eq_card (ι : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    hops ι j = ∑ d ∈ range (n + 1), if d < hops ι j then 1 else 0 := by
  rw [← card_filter]
  have : (range (n + 1)).filter (· < hops ι j) = range (hops ι j) := by
    ext d; simp only [mem_filter, mem_range]
    have := hops_le ι j
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [this, card_range]

-- One arrangement in `d + 1` gives `j` the largest identifier within `d` links after `j`.
private theorem card_perm_max_window {id : Fin (n + 1) → ℕ} (hid : Function.Injective id)
    (j : Fin (n + 1)) {d : ℕ} (hd : d ≤ n) :
    #(univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
      ∀ m, m ≠ j → gap j m ≤ d → id (σ m) < id (σ j)) * (d + 1) = (n + 1).factorial := by
  classical
  let W : Finset (Fin (n + 1)) := univ.filter fun m => gap j m ≤ d
  have hW : #W = d + 1 := by
    have := card_gap_lt j (h := d + 1) (by omega)
    simpa [W, Nat.lt_succ_iff] using this
  have hjW : j ∈ W := by simp [W, gap_self]
  let A : Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) := fun c =>
    univ.filter fun σ => ∀ m ∈ W, m ≠ c → id (σ m) < id (σ c)
  have hswapW : ∀ c ∈ W, ∀ m ∈ W, Equiv.swap j c m ∈ W := by
    intro c hc m hm
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hA : ∀ c ∈ W, #(A c) = #(A j) := by
    intro c hc
    refine Finset.card_nbij' (fun σ => σ * Equiv.swap j c) (fun σ => σ * Equiv.swap j c)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      intro m hm hmj
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      refine hσ _ (hswapW c hc m hm) ?_
      intro he
      exact hmj ((Equiv.swap j c).injective (he.trans (Equiv.swap_apply_left j c).symm))
    · intro σ hσ
      simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      intro m hm hmc
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
      refine hσ _ (hswapW c hc m hm) ?_
      intro he
      exact hmc ((Equiv.swap j c).injective (he.trans (Equiv.swap_apply_right j c).symm))
    · intro σ _; simp [mul_assoc]
    · intro σ _; simp [mul_assoc]
  have hcover : (univ : Finset (Equiv.Perm (Fin (n + 1)))) = W.biUnion A := by
    ext σ
    simp only [mem_univ, mem_biUnion, true_iff]
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image W (fun m => id (σ m)) ⟨j, hjW⟩
    refine ⟨c, hc, ?_⟩
    simp only [A, mem_filter, mem_univ, true_and]
    intro m hm hmc
    exact lt_of_le_of_ne (hmax m hm) fun he => hmc (σ.injective (hid he))
  have hdisj : ∀ c ∈ W, ∀ c' ∈ W, c ≠ c' → Disjoint (A c) (A c') := by
    intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [A, mem_filter, mem_univ, true_and] at h1 h2
    exact lt_asymm (h1 c' hc' (Ne.symm hne)) (h2 c hc hne)
  have htot : (n + 1).factorial = ∑ c ∈ W, #(A c) := by
    rw [← card_biUnion hdisj, ← hcover, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [sum_congr rfl hA, sum_const, hW, smul_eq_mul] at htot
  have hAj : A j = univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
      ∀ m, m ≠ j → gap j m ≤ d → id (σ m) < id (σ j) := by
    ext σ
    simp only [A, W, mem_filter, mem_univ, true_and]
    exact ⟨fun h m hm hg => h m hg hm, fun h m hg hm => h m hm hg⟩
  rw [← hAj, htot, mul_comm]

-- With distinct identifiers, over all arrangements the hops of `j` add up to `(n + 1)! H_{n + 1}`.
theorem sum_perm_hops {id : Fin (n + 1) → ℕ} (hid : Function.Injective id) (j : Fin (n + 1)) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), (hops (id ∘ σ) j : ℚ)) =
      (n + 1).factorial * harmonic (n + 1) := by
  have h1 : ∀ σ : Equiv.Perm (Fin (n + 1)), (hops (id ∘ σ) j : ℚ) =
      ∑ d ∈ range (n + 1), if d < hops (id ∘ σ) j then 1 else 0 := by
    intro σ
    exact_mod_cast hops_eq_card (id ∘ σ) j
  simp only [h1]
  rw [sum_comm]
  unfold harmonic
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [Finset.sum_boole]
  have hfilter : (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => d < hops (id ∘ σ) j) =
      univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
        ∀ m, m ≠ j → gap j m ≤ d → id (σ m) < id (σ j) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact lt_hops_iff (ι := id ∘ σ) (by omega)
  have hc := card_perm_max_window hid j (d := d) (by omega)
  rw [hfilter]
  have hc' : ((#(univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
      ∀ m, m ≠ j → gap j m ≤ d → id (σ m) < id (σ j)) : ℕ) : ℚ) * (d + 1) =
      (n + 1).factorial := by exact_mod_cast hc
  have hd1 : ((d : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  linarith [hc']

-- With distinct identifiers, the average over all arrangements is `(n + 1) H_{n + 1}`.
theorem average_sum_hops {id : Fin (n + 1) → ℕ} (hid : Function.Injective id) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), ∑ j, (hops (id ∘ σ) j : ℚ)) / (n + 1).factorial =
      (n + 1) * harmonic (n + 1) := by
  rw [sum_comm]
  simp only [sum_perm_hops hid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### Rotations -/

-- Rotating the identifiers one place moves the hops one place.
theorem hops_comp_succ (id : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    hops (id ∘ succ) j = hops id (succ j) := by
  apply le_antisymm
  · obtain ⟨k', hk', heq⟩ := exists_hops_eq id (succ j)
    have hk : ¬ (id ∘ succ) (pred k') < (id ∘ succ) j := by
      simpa [Function.comp_apply, succ_pred] using hk'
    refine (hops_le_travelled hk).trans_eq ?_
    rw [← travelled_succ_succ, succ_pred, heq]
  · obtain ⟨k, hk, heq⟩ := exists_hops_eq (id ∘ succ) j
    have hk' : ¬ id (succ k) < id (succ j) := by simpa [Function.comp_apply] using hk
    refine (hops_le_travelled hk').trans_eq ?_
    rw [travelled_succ_succ, heq]

-- Rotating the identifiers one place does not change the total.
theorem sum_hops_comp_succ (id : Fin (n + 1) → ℕ) :
    ∑ j, hops (id ∘ succ) j = ∑ j, hops id j := by
  simp only [hops_comp_succ]
  exact Equiv.sum_comp succEquiv (hops id)

/-! ### Cyclic arrangements -/

-- `succ` applied `r ≤ n` times to `0` gives `r`.
theorem succ_iterate_zero_val {r : ℕ} (hr : r < n + 1) :
    (succ^[r] (0 : Fin (n + 1))).val = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', succ_val, ih (by omega)]
      simp [hr]

-- Exactly one rotation of an arrangement puts the identifier of process `0` back at process `0`.
theorem existsUnique_rotation (σ : Equiv.Perm (Fin (n + 1))) :
    ∃! r : Fin (n + 1), σ (succ^[r] 0) = 0 := by
  have key : ∀ r : Fin (n + 1), succ^[r] (0 : Fin (n + 1)) = r :=
    fun r => Fin.ext (succ_iterate_zero_val r.isLt)
  refine ⟨σ.symm 0, ?_, fun r hr => ?_⟩
  · change σ (succ^[(σ.symm 0 : ℕ)] 0) = 0
    rw [key, Equiv.apply_symm_apply]
  · have hr' : σ (succ^[(r : ℕ)] 0) = 0 := hr
    rw [key] at hr'
    exact σ.eq_symm_apply.mpr hr'

-- Rotating one place maps the arrangements with `σ (succ c) = 0` onto those with `σ c = 0`.
private theorem sum_fiber_succ (f : Equiv.Perm (Fin (n + 1)) → ℚ)
    (hf : ∀ σ, f (σ * succEquiv) = f σ) (c : Fin (n + 1)) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ (succ c) = 0), f σ =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ c = 0), f σ := by
  refine Finset.sum_nbij' (fun σ => σ * succEquiv) (fun σ => σ * succEquiv.symm) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact hσ
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    change σ (pred (succ c)) = 0
    rw [pred_succ]; exact hσ
  · intro σ _; ext x; simp
  · intro σ _; ext x; simp
  · intro σ _; exact (hf σ).symm

-- So a rotation-invariant sum is the same over every such fiber.
private theorem sum_fiber_eq_zero (f : Equiv.Perm (Fin (n + 1)) → ℚ)
    (hf : ∀ σ, f (σ * succEquiv) = f σ) (c : Fin (n + 1)) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ c = 0), f σ =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0), f σ := by
  obtain ⟨k, hk⟩ := c
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : (⟨k + 1, hk⟩ : Fin (n + 1)) = succ ⟨k, by omega⟩ := by
        apply Fin.ext; rw [succ_val]; simp [hk]
      rw [hs, sum_fiber_succ f hf, ih]

-- And the sum over all arrangements is `n + 1` times the sum over those with `σ 0 = 0`.
private theorem sum_eq_card_mul_sum_fiber (f : Equiv.Perm (Fin (n + 1)) → ℚ)
    (hf : ∀ σ, f (σ * succEquiv) = f σ) :
    ∑ σ, f σ = (n + 1) *
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0), f σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun σ => σ.symm 0)
    (fun _ _ => mem_univ _) f]
  have : ∀ c : Fin (n + 1), ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ.symm 0 = c),
      f σ = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0), f σ := by
    intro c
    rw [← sum_fiber_eq_zero f hf c]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [← h, Equiv.apply_symm_apply]
    · intro h; rw [← h, Equiv.symm_apply_apply]
  rw [sum_congr rfl fun c _ => this c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

-- With distinct identifiers, the average over the arrangements with `σ 0 = 0`, one per cyclic
-- arrangement.
theorem average_sum_hops_cyclic {id : Fin (n + 1) → ℕ} (hid : Function.Injective id) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0),
      ∑ j, (hops (id ∘ σ) j : ℚ)) / n.factorial = (n + 1) * harmonic (n + 1) := by
  have hf : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (∑ j, (hops (id ∘ ⇑(σ * (succEquiv : Equiv.Perm (Fin (n + 1))))) j : ℚ)) =
        ∑ j, (hops (id ∘ σ) j : ℚ) := by
    intro σ
    have h := sum_hops_comp_succ (id ∘ σ)
    have he : id ∘ ⇑(σ * (succEquiv : Equiv.Perm (Fin (n + 1)))) = (id ∘ σ) ∘ succ := rfl
    rw [he]
    exact_mod_cast h
  have htot := sum_eq_card_mul_sum_fiber (fun σ => ∑ j, (hops (id ∘ σ) j : ℚ)) hf
  have havg := average_sum_hops hid
  rw [htot] at havg
  have h1 : ((n + 1).factorial : ℚ) = (n + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h1] at havg
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp at havg ⊢
  linarith [havg]

/-! ### Main result -/

/-- **Message complexity of Chang–Roberts leader election.** Let $\mathrm{id}$ assign a
natural-number identifier to each process $0, \dots, n$ of the Chang–Roberts ring, in which every
process starts by sending its identifier to its successor, and let
$M = \sum_j \mathrm{hops}(j)$. An execution delivers messages along a schedule of processes,
starting from the initial state.

1. A state admits no delivery exactly when every channel is empty. Every execution has at most $M$
   deliveries, and every reachable state has an execution that empties every channel: the
   algorithm terminates.
2. An execution empties every channel exactly when it has $M$ deliveries. Then the messages sent,
   the $n + 1$ initial ones and the forwarded ones, number exactly $M$.
3. If the identifiers are distinct, every execution that empties every channel has elected the
   process with the largest identifier, and no other process.
4. $M \le (n + 1)(n + 2)/2$, with equality for the identifiers $n, n - 1, \dots, 0$, which
   decrease along the ring.
5. If the identifiers are distinct, the average of $M$ over the $(n + 1)!$ arrangements
   $\mathrm{id} \circ \sigma$ of the identifiers on the ring is $(n + 1) H_{n + 1}$, where
   $H_m = 1 + 1/2 + \dots + 1/m$. Moreover $M$ does not change when the identifiers are rotated
   one place along the ring, so the $n + 1$ rotations
   $\mathrm{id} \circ \sigma \circ \mathrm{succ}^r$ of an arrangement, which make up one cyclic
   arrangement, have the same $M$. Exactly one of these rotations has
   $\sigma(\mathrm{succ}^r(0)) = 0$, that is, puts $\mathrm{id}(0)$ at process $0$; so the $n!$
   arrangements with $\sigma(0) = 0$ stand for the cyclic arrangements, one each, and the average
   of $M$ over them, the average over cyclic arrangements, is also $(n + 1) H_{n + 1}$.

Source's version: Chang and Roberts count message passes, a pass being the sending of a message,
for processes numbered $1, \dots, n$ on a circle. They show that only the highest number is
detected (Proposition); that processes in decreasing order make message $i$ pass $i$ times,
$n(n + 1)/2$ passes in all, which they call the worst case; and that over a random arrangement of
the numbers the expected number of passes is $n(1 + 1/2 + \dots + 1/n)$. Derived here: the
termination; that every execution emptying every channel sends exactly $M$ messages; the bound
$M \le (n + 1)(n + 2)/2$ for all identifiers, distinct or not; the invariance under rotations;
and the average over cyclic arrangements.

Source: E. Chang and R. Roberts, "An improved algorithm for decentralized extrema-finding in
circular configurations of processes", Communications of the ACM 22(5) (1979), 281–283: the
Proposition, and in the Performance Analysis the message passes in (b) Worst Case and
(c) Average Case. -/
theorem changRoberts_message_complexity (id : Fin (n + 1) → ℕ) :
    (∀ s : State n, (∀ k, deliver id s k = none) ↔ ∀ k, s.chan k = []) ∧
    (∀ ks t, (lts id).MTr initial ks t → ks.length ≤ ∑ j, hops id j) ∧
    (∀ s, Reachable id s → ∃ ks t, (lts id).MTr s ks t ∧ ∀ k, t.chan k = []) ∧
    (∀ ks t, (lts id).MTr initial ks t →
      ((∀ k, t.chan k = []) ↔ ks.length = ∑ j, hops id j) ∧
        ((∀ k, t.chan k = []) → n + 1 + sent id initial ks = ∑ j, hops id j)) ∧
    (Function.Injective id → ∀ ks t, (lts id).MTr initial ks t → (∀ k, t.chan k = []) →
      ∃ i, (∀ m, m ≠ i → id m < id i) ∧ t.leader i = true ∧
        ∀ i', t.leader i' = true → i' = i) ∧
    ∑ j, hops id j ≤ (n + 1) * (n + 2) / 2 ∧
    ∑ j, hops (fun k : Fin (n + 1) => n - k.val) j = (n + 1) * (n + 2) / 2 ∧
    (Function.Injective id →
      (∑ σ : Equiv.Perm (Fin (n + 1)), ∑ j, (hops (id ∘ σ) j : ℚ)) / (n + 1).factorial =
        (n + 1) * harmonic (n + 1)) ∧
    ∑ j, hops (id ∘ succ) j = ∑ j, hops id j ∧
    (∀ σ : Equiv.Perm (Fin (n + 1)), ∃! r : Fin (n + 1), σ (succ^[r] 0) = 0) ∧
    #(univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0) = n.factorial ∧
    (Function.Injective id →
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0),
        ∑ j, (hops (id ∘ σ) j : ℚ)) / n.factorial = (n + 1) * harmonic (n + 1)) := by
  -- The arrangements with `σ 0 = 0` are the permutations that move only points of
  -- `univ.erase 0`, which Mathlib counts.
  have hcount : #(univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0) = n.factorial := by
    have hs : (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0) =
        permsOfFinset (univ.erase 0) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_perms_of_finset_iff, mem_erase, ne_eq,
        and_true]
      constructor
      · intro h x hx hx0
        subst hx0
        exact hx h
      · intro h
        by_contra h0
        exact h h0 rfl
    rw [hs, card_perms_of_finset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  refine ⟨fun s => ⟨fun h k => deliver_eq_none_iff.mp (h k),
      fun h k => deliver_eq_none_iff.mpr (h k)⟩,
    fun ks t hm => ?_, fun s hs => exists_mtr_empty (inv_reachable hs),
    fun ks t hm => ?_, fun hid ks t hm he => ?_, sum_hops_le id, sum_hops_decreasing,
    fun hid => average_sum_hops hid, sum_hops_comp_succ id, existsUnique_rotation,
    hcount, fun hid => average_sum_hops_cyclic hid⟩
  · have := (counts_mtr hm (inv_initial id)).1
    rw [potential_initial] at this
    omega
  · obtain ⟨h1, h2⟩ := counts_mtr hm (inv_initial id)
    rw [potential_initial] at h1
    rw [inFlight_initial] at h2
    have hinv : Inv id t := inv_mtr hm (inv_initial id)
    refine ⟨⟨fun he => ?_, fun hl => (potential_eq_zero_iff hinv).mp (by omega)⟩, fun he => ?_⟩
    · rw [(potential_eq_zero_iff hinv).mpr he] at h1
      omega
    · rw [inFlight_eq_zero he] at h2
      have := (potential_eq_zero_iff hinv).mpr he
      omega
  · obtain ⟨i, -, hmax⟩ := Finset.exists_max_image univ id ⟨0, mem_univ _⟩
    have hi : ∀ m, m ≠ i → id m < id i := fun m hm =>
      lt_of_le_of_ne (hmax m (mem_univ _)) fun h => hm (hid h)
    have hr : Reachable id t := ⟨ks, hm⟩
    rcases max_alive hi hr with hl | ⟨k, hk⟩
    · refine ⟨i, hi, hl, fun i' hi' => ?_⟩
      by_contra hne
      exact lt_asymm (hi i' hne) (leader_max hr hi' (Ne.symm hne))
    · rw [he k] at hk
      simp at hk

end Cslib.Distributed.ChangRoberts
