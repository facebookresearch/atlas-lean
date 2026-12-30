/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.CrashConsensus
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

set_option autoImplicit false

/-!
# FloodSet consensus in `f + 1` rounds

The FloodSet protocol (Lynch, *Distributed Algorithms*, Chapter 6, §6.2.1): every process holds the
set of values seen so far, broadcasts that whole set each round, and after `T` rounds decides the
minimum of its set (the standard variant deciding the minimum of the seen set under a linear
order, rather than Lynch's unique-element-if-singleton-else-default rule).

Why `f + 1` rounds suffice: with at most `f` crashes spread over `f + 1` rounds, some round is
clean, so any value held by a correct process reaches every correct process and all of them
decide the same minimum. `CrashProtocol.f_add_one_le_of_solves` shows `f + 1` rounds are
also necessary when there are at least `f + 2` processes and at least two values, so the bound is
tight in that setting: FloodSet meets the lower bound exactly there, while fewer processes can
suffice with fewer rounds.

## Main results

* `floodSet`: the FloodSet protocol as a `CrashProtocol`.
* `floodSet_solves`: `floodSet` solves consensus in `f + 1` rounds with up to `f` crashes.

## References

* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 6, §6.2.1.
* M. K. Aguilera and S. Toueg, *A simple bivalency proof that t-resilient consensus requires
  t + 1 rounds*, Information Processing Letters.
-/

@[expose] public section

namespace Cslib.Distributed.CrashConsensus

/-- The FloodSet protocol on a finite process type with linearly ordered values (minimum-rule
variant): the state pairs the input with the seen set; each round broadcasts the seen set; the
decision is the minimum of the seen set together with the own input (on reachable states the own
input is always in the seen set, so this is the minimum seen value; carrying the input keeps
`decide` total). -/
def floodSet (G V : Type*) [Fintype G] [DecidableEq V] [LinearOrder V] :
    CrashProtocol G V (V × Finset V) (Finset V) where
  init _i v := (v, {v})
  send _r _j s _i := s.2
  recv _r _i s msg := (s.1, s.2 ∪ Finset.biUnion Finset.univ (fun j => (msg j).getD ∅))
  decide _i s := (insert s.1 s.2).min' ⟨s.1, by simp⟩

section

variable {G V : Type*} [DecidableEq G] [Fintype G] [DecidableEq V] [LinearOrder V] {x : G → V}
  {π : CrashPattern G}

/-- Run FloodSet on finitely many processes and linearly ordered values, both with decidable
equality, with any inputs and crash pattern. Process $i$ has seen $v$ after round $r$ iff it had
already seen $v$ or received a message in round $r$ from a process that had seen $v$. -/
private theorem mem_seen_succ {r : ℕ} {i : G} {v : V} :
    v ∈ ((floodSet G V).state x π (r + 1) i).2 ↔ v ∈ ((floodSet G V).state x π r i).2 ∨
      ∃ j, π.delivers r j i = true ∧ v ∈ ((floodSet G V).state x π r j).2 := by
  simp only [CrashProtocol.state, floodSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  refine or_congr_right (exists_congr fun j => ?_)
  split_ifs with h <;> simp [h]

private theorem input_mem_seen (r : ℕ) (i : G) :
    ((floodSet G V).state x π r i).1 ∈ ((floodSet G V).state x π r i).2 := by
  induction r with
  | zero => exact Finset.mem_singleton_self _
  | succ r ih => exact mem_seen_succ.2 (.inl ih)

private theorem mem_input_of_mem_seen {r : ℕ} {i : G} {v : V}
    (h : v ∈ ((floodSet G V).state x π r i).2) : ∃ j, x j = v := by
  induction r generalizing i with
  | zero => exact ⟨i, (Finset.mem_singleton.1 h).symm⟩
  | succ r ih => exact (mem_seen_succ.1 h).elim ih fun ⟨_, _, h⟩ => ih h

omit [DecidableEq G] in
/-- For a crash pattern on a finite process type with at most $f$ faulty processes, some round
$r \le f$ is clean: no process crashes in it. -/
private theorem exists_clean_round {f : ℕ} (hcard : π.faulty.card ≤ f) :
    ∃ r < f + 1, ∀ j D, π j ≠ some (r, D) := by
  obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := π.faulty.image fun j => ((π j).map Prod.fst).getD 0) (t := Finset.range (f + 1))
    (by rw [Finset.card_range]; exact Nat.lt_succ_of_le (Finset.card_image_le.trans hcard))
  refine ⟨r, Finset.mem_range.1 hr, fun j D hj => hr' (Finset.mem_image.2 ⟨j, ?_, ?_⟩)⟩ <;>
    simp [CrashPattern.faulty, hj]

/-- Run FloodSet on finitely many processes and linearly ordered values, both with decidable
equality, with arbitrary inputs. Suppose no process crashes in round $r$ and process $i$ delivers
to itself in that round. For $T \ge r + 1$, process $i$ has seen $v$ after $T$ rounds iff some
process that delivers to itself in round $r$ had seen $v$ before that round. -/
private theorem mem_seen_iff {r T : ℕ} (hr : ∀ j D, π j ≠ some (r, D)) (hT : r + 1 ≤ T) {i : G}
    (hi : π.delivers r i i = true) {v : V} : v ∈ ((floodSet G V).state x π T i).2 ↔
      ∃ j, π.delivers r j j = true ∧ v ∈ ((floodSet G V).state x π r j).2 := by
  -- Any sender in round `r` or later delivers to everyone in the clean round `r`.
  have hdel {t j k} (ht : r ≤ t) (h : π.delivers t j k = true) (k') :
      π.delivers r j k' = true := by
    unfold CrashPattern.delivers at h ⊢
    rcases hj : π j with _ | ⟨ρ, D⟩
    · rfl
    · simp only [hj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hne : r ≠ ρ := fun heq => hr j D (heq ▸ hj)
      have hle : t ≤ ρ := h.elim le_of_lt fun hd => hd.1.le
      exact .inl ((ht.trans hle).lt_of_ne hne)
  induction T, hT using Nat.le_induction generalizing i with
  | base =>
      rw [mem_seen_succ]
      exact ⟨fun h => h.elim (⟨i, hi, ·⟩) fun ⟨j, hj, hv⟩ => ⟨j, hdel le_rfl hj j, hv⟩,
        fun ⟨j, hj, hv⟩ => .inr ⟨j, hdel le_rfl hj i, hv⟩⟩
  | succ T hT ih =>
      -- A later message cannot add a value: the sender saw the same set as `i`.
      refine mem_seen_succ.trans (Iff.trans ?_ (ih hi))
      exact or_iff_left_of_imp fun ⟨j, hj, hv⟩ =>
        (ih hi).2 ((ih (hdel (Nat.le_of_succ_le hT) hj j)).1 hv)

end

/-- For a finite process type and linearly ordered values, with at most `f` crashes, any two correct processes agree after `f + 1` synchronous rounds, and each correct process decides some process's input. -/
theorem floodSet_solves (G V : Type*) [DecidableEq G] [Fintype G] [DecidableEq V]
    [LinearOrder V] (f : ℕ) : (floodSet G V).Solves f (f + 1) := by
  intro x π hcard
  obtain ⟨r, hr, hclean⟩ := exists_clean_round hcard
  let seen (i : G) := ((floodSet G V).state x π (f + 1) i).2
  have hdec (i : G) : IsLeast (seen i : Set V) ((floodSet G V).decision x π (f + 1) i) := by
    unfold seen
    rw [← Finset.insert_eq_of_mem (input_mem_seen _ _)]
    exact Finset.isLeast_min' _ (Finset.insert_nonempty _ _)
  refine ⟨fun i j hi hj => ?_, fun i _ => mem_input_of_mem_seen (hdec i).1⟩
  have hset (k : G) (hk : π k = none) (v : V) := mem_seen_iff (x := x) (v := v) hclean
    (Nat.succ_le_of_lt hr) (CrashPattern.delivers_of_eq_none hk r k)
  have heq : seen i = seen j := Finset.ext fun v => (hset i hi v).trans (hset j hj v).symm
  apply (hdec i).unique
  rw [heq]
  exact hdec j

end Cslib.Distributed.CrashConsensus

end
