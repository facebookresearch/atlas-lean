/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.OrderedInstanceReduction
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card

/-!
# Cost of the choosing sequence

The choosing sequence of the reduction to ordered instances for the maximin share
(`MathlibExt.GameTheory.FairDivision.OrderedInstanceReduction`) as a program in `TimeM ℕ`.

## Main definitions

* `choosingSequence v A'`: the choosing sequence of an allocation `A'` of the ordered instance, as
  a program that returns an allocation of the goods.

## Main results

* `choosingSequence_ret_time`: the program returns `choosingAllocation v A'`, and for `m` goods
  it costs `m (m - 1) / 2`.

## Cost model

`choosingSequence` counts one unit for each comparison of the values of two goods to an agent, and
nothing else. In round `k` the agent goes through the goods not yet taken, one after the other,
comparing each with the best one so far: `m - k - 1` comparisons for the `m - k` goods left.
Listing the goods left, and keeping and updating the goods taken and the allocation, are free.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Cslib.Algorithms.Lean.FairDivision

open MathlibExt.GameTheory.FairDivision.Indivisible
open MathlibExt.GameTheory.FairDivision.Indivisible.ChoosingSequence

variable {ι γ : Type*} [Fintype γ] [DecidableEq γ]

-- The first good of greatest value to `u` among `b` and the goods of `gs`: scanning `gs` in order,
-- the current good gives way only to a good worth strictly more, as Mathlib's `List.argmax` does,
-- with one unit for each comparison of two values.
@[nolint docBlame]
noncomputable def bestOfM (u : γ → ℝ) : γ → List γ → TimeM ℕ γ
  | b, [] => pure b
  | b, g :: gs => TimeM.tick 1 >>= fun _ => bestOfM u (if u b < u g then g else b) gs

omit [Fintype γ] [DecidableEq γ] in
-- `bestOfM` scans `gs` from `b` as `List.argmax` does, and costs one unit for each good of `gs`.
private theorem bestOfM_ret_time (u : γ → ℝ) : ∀ (b : γ) (gs : List γ),
    gs.foldl (List.argAux fun x y => u y < u x) (some b) = some (bestOfM u b gs).ret ∧
      (bestOfM u b gs).time = gs.length
  | b, [] => ⟨rfl, rfl⟩
  | b, g :: gs => by
      obtain ⟨h1, h2⟩ := bestOfM_ret_time u (if u b < u g then g else b) gs
      have hstep : List.argAux (fun x y => u y < u x) (some b) g =
          some (if u b < u g then g else b) := by
        simp only [List.argAux]
        split_ifs <;> rfl
      simp only [bestOfM, List.foldl_cons, hstep, TimeM.ret_bind, TimeM.time_bind,
        TimeM.time_tick, List.length_cons]
      exact ⟨h1, by omega⟩

omit [Fintype γ] [DecidableEq γ] in
-- `List.argmax` of `b :: gs` is the good `bestOfM` returns.
private theorem argmax_cons_eq_bestOfM (u : γ → ℝ) (b : γ) (gs : List γ) :
    (b :: gs).argmax u = some (bestOfM u b gs).ret :=
  (bestOfM_ret_time u b gs).1

-- `pickFrom`, comparing the values of the goods not in `T`.
@[nolint docBlame]
noncomputable def pickFromM (u : γ → ℝ) (T : Finset γ) (d : γ) : TimeM ℕ γ :=
  match (univ \ T).toList with
  | [] => pure d
  | b :: gs => bestOfM u b gs

-- `pickFromM` returns `pickFrom`, and costs one unit less than the number of goods not in `T`.
private theorem pickFromM_ret_time (u : γ → ℝ) (T : Finset γ) (d : γ) :
    (pickFromM u T d).ret = pickFrom u T d ∧ (pickFromM u T d).time = #(univ \ T) - 1 := by
  rw [← Finset.length_toList (univ \ T)]
  unfold pickFromM pickFrom
  split
  next h => simp [h]
  next b gs h =>
    rw [h, argmax_cons_eq_bestOfM]
    simp only [Option.getD_some, List.length_cons, Nat.add_sub_cancel, true_and]
    exact (bestOfM_ret_time u b gs).2

-- `TimeM.bind`, which, unlike `>>=`, binds results in different universes: its result and cost.
private theorem ret_timeMBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (m.bind f).ret = (f m.ret).ret := rfl

private theorem time_timeMBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (m.bind f).time = m.time + (f m.ret).time := rfl

private theorem ret_timeMPure {α : Type*} (a : α) : (TimeM.pure a : TimeM ℕ α).ret = a := rfl

private theorem time_timeMPure {α : Type*} (a : α) : (TimeM.pure a : TimeM ℕ α).time = 0 := rfl

-- The first `k` rounds of the choosing sequence of `A'`: the goods taken, and an allocation that
-- gives each of them to the agent who took it.
@[nolint docBlame]
noncomputable def roundsM (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) :
    ℕ → TimeM ℕ (Finset γ × (γ → ι))
  | 0 => TimeM.pure (∅, fun g => A' (Fintype.equivFin γ g))
  | k + 1 =>
      (roundsM v A' k).bind fun s =>
        if h : k < Fintype.card γ then
          (pickFromM (v (A' ⟨k, h⟩)) s.1 ((Fintype.equivFin γ).symm ⟨k, h⟩)).bind fun g =>
            TimeM.pure (insert g s.1, Function.update s.2 g (A' ⟨k, h⟩))
        else TimeM.pure s

-- After `k ≤ m` rounds, the program has taken the goods of `takenAfter`, and given the good of
-- each round to its taker.
private theorem roundsM_ret (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) {k : ℕ}
    (hk : k ≤ Fintype.card γ) :
    (roundsM v A' k).ret.1 = takenAfter v A' k ∧
      ∀ j : Fin (Fintype.card γ), (j : ℕ) < k → (roundsM v A' k).ret.2 (pickAt v A' j) = A' j := by
  induction k with
  | zero => exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      have hk' : k < Fintype.card γ := by omega
      obtain ⟨ih1, ih2⟩ := ih hk'.le
      have hpick : (pickFromM (v (A' ⟨k, hk'⟩)) (roundsM v A' k).ret.1
          ((Fintype.equivFin γ).symm ⟨k, hk'⟩)).ret = pickAt v A' ⟨k, hk'⟩ := by
        rw [(pickFromM_ret_time _ _ _).1, ih1]
        rfl
      simp only [roundsM, ret_timeMBind, hk', ↓reduceDIte, ret_timeMPure]
      rw [hpick]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [ih1]
        exact (takenAfter_succ_eq_insert v A' ⟨k, hk'⟩).symm
      · by_cases hjk : (j : ℕ) = k
        · have hj' : j = ⟨k, hk'⟩ := Fin.ext hjk
          rw [hj', Function.update_self]
        · have hlt : (j : ℕ) < k := by omega
          have hne : pickAt v A' j ≠ pickAt v A' ⟨k, hk'⟩ := fun h =>
            hjk (by simpa using congrArg Fin.val (pickAt_injective v A' h))
          rw [Function.update_of_ne hne]
          exact ih2 j hlt

-- After `k ≤ m` rounds, the program has made `m - 1 - j` comparisons in each round `j < k`.
private theorem roundsM_time (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) {k : ℕ}
    (hk : k ≤ Fintype.card γ) :
    (roundsM v A' k).time = ∑ j ∈ range k, (Fintype.card γ - 1 - j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k < Fintype.card γ := by omega
      have h1 := (roundsM_ret v A' hk'.le).1
      have htime : (pickFromM (v (A' ⟨k, hk'⟩)) (roundsM v A' k).ret.1
          ((Fintype.equivFin γ).symm ⟨k, hk'⟩)).time = Fintype.card γ - 1 - k := by
        rw [(pickFromM_ret_time _ _ _).2, h1, Finset.card_univ_sdiff, card_takenAfter v A' hk'.le]
        omega
      simp only [roundsM, time_timeMBind, hk', ↓reduceDIte, time_timeMPure, add_zero]
      rw [htime, ih hk'.le, sum_range_succ]

/-- **The choosing sequence as a program.** Let agent $i$ value each good $g$ of a finite set $M$
of $m$ goods at a real number $v_i(g)$, and let $A'$ be an allocation of the goods
$0, \dots, m - 1$ of the ordered instance. The program runs the $m$ rounds of the choosing sequence
of $A'$: in round $k$, the agent $A'(k)$ goes through the goods of $M$ not yet taken, in a listing
that depends only on which goods these are, comparing the value to her of each with that of the
best one so far, and takes the first good of greatest value. It returns the allocation that gives
every good to the agent who took it. Its cost counts one unit for each comparison of two values.

Source: introduced here, for the picking protocol of the proof of Proposition 14 of
S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods using
a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290 (numbering
of the authors' manuscript, the version read), and the choosing sequence of the proof of
Proposition 8 of U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair
allocations*, Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer,
2022, 355–372 (numbering of arXiv:2104.04977v2, the version read), which are stated there for
nonnegative weights, with ties broken arbitrarily, and with no cost. -/
noncomputable def choosingSequence (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) :
    TimeM ℕ (γ → ι) :=
  (fun s => s.2) <$> roundsM v A' (Fintype.card γ)

/-- **Cost of the choosing sequence.** Let agent $i$ value each good $g$ of a finite set $M$ of
$m$ goods at a real number $v_i(g)$, and let $A'$ be an allocation of the goods $0, \dots, m - 1$
of the ordered instance. Counting one unit for each comparison of the values of two goods to an
agent, and nothing else, the program that runs the choosing sequence of $A'$:
1. returns the choosing-sequence allocation of $A'$;
2. costs $m(m - 1)/2$: in round $k$ the agent compares $m - k - 1$ times, going through the
   $m - k$ goods left.
So the conversion of the reduction to ordered instances, from an allocation of the ordered
instance to the choosing-sequence allocation of the instance, is polynomial in $m$ in this cost
model.

Source's version: Garg and Taki state, crediting Bouveret and Lemaître, that the conversion takes
polynomial time (Section 2.1.1). Derived here: the cost $m(m - 1)/2$ in comparisons of two values.

Source: J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
Intelligence 300 (2021), 103547, Section 2.1.1 (arXiv:1903.00029v2, the version read). -/
theorem choosingSequence_ret_time (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) :
    (choosingSequence v A').ret = choosingAllocation v A' ∧
      (choosingSequence v A').time = Fintype.card γ * (Fintype.card γ - 1) / 2 := by
  refine ⟨?_, ?_⟩
  · funext g
    have h2 := (roundsM_ret v A' le_rfl).2
    simp only [choosingSequence, TimeM.ret_map]
    obtain ⟨j, rfl⟩ := (pickEquiv v A').surjective g
    have hj : pickEquiv v A' j = pickAt v A' j := rfl
    rw [hj, h2 j j.isLt, choosingAllocation, ← hj, Equiv.symm_apply_apply]
  · simp only [choosingSequence, TimeM.time_map]
    rw [roundsM_time v A' le_rfl]
    rw [Finset.sum_range_reflect (fun j => j) (Fintype.card γ), Finset.sum_range_id]

end Cslib.Algorithms.Lean.FairDivision
