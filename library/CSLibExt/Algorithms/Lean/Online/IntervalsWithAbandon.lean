/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.IntervalScheduling
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Intervals arriving online: keeping the one that ends first is optimal when abandoning is allowed

**Question.** Intervals of time arrive one at a time, in order of their starts, and a server can
work on one interval at a time; an interval counts when the server works on it to its end. How
many intervals can an online rule complete, compared with the most intervals that can be chosen
pairwise compatible with hindsight?

Intervals are half-open, $[s, e)$ with $s < e$; two intervals are compatible when they do not
overlap (`IntervalCompatible` of `Greedy.IntervalScheduling`). Arrivals come in order of the
starts, ties in any order.

* `step`, `completed`: the rule that may abandon the interval it holds: when a new interval
  overlaps the held one, it keeps whichever of the two ends first.
* `completed_spec`: this rule completes pairwise compatible intervals, as many as the most
  pairwise compatible intervals of the arrivals.
* `Rule`, `accepted`: deterministic rules that never abandon an interval they hold.
* `exists_accepted_le_one`: for every such rule and every $n \ge 1$, some arrivals contain $n$
  pairwise compatible intervals while the rule completes at most one interval.

**Reading.** With abandoning, the online rule loses nothing against hindsight; without it, every
deterministic rule can be held to one interval against $n$.

## References

* U. Faigle and W. M. Nawijn, *Note on scheduling intervals on-line*, Discrete Applied
  Mathematics 58 (1995), 13–17.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.IntervalsWithAbandon

open Cslib.Algorithms.Lean.TimeM

variable {τ : Type*} [LinearOrder τ]

/-! ### The rule that may abandon -/

/-- **One arrival for the rule that may abandon.** The state is the list of completed intervals
and the interval held, if any; an interval $(s, e)$ stands for $[s, e)$. When an interval $x$
arrives: with nothing held, the rule holds $x$; if the held interval $h$ ends by the start of $x$,
then $h$ is completed and $x$ is held; otherwise the rule keeps whichever of $h$ and $x$ ends
first, and $h$ on equal ends.

Source: U. Faigle and W. M. Nawijn, *Note on scheduling intervals on-line*, Discrete Applied
Mathematics 58 (1995). -/
def step (st : List (τ × τ) × Option (τ × τ)) (x : τ × τ) : List (τ × τ) × Option (τ × τ) :=
  match st.2 with
  | none => (st.1, some x)
  | some h => if h.2 ≤ x.1 then (st.1 ++ [h], some x) else if x.2 < h.2 then (st.1, some x) else st

/-- **Completed intervals.** For a list $L$ of arrivals, run the rule that may abandon along $L$
from no completed and no held interval; the completed intervals are those it completed, followed
by the interval it holds at the end, which it then completes.

Source: introduced here. -/
def completed (L : List (τ × τ)) : List (τ × τ) :=
  (L.foldl step ([], none)).1 ++ (L.foldl step ([], none)).2.toList

-- The invariant of the rule after the arrivals `P`.
private def Inv (P : List (τ × τ)) (st : List (τ × τ) × Option (τ × τ)) : Prop :=
  (st.1 ++ st.2.toList).Sublist P ∧ st.1.Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧
    (st.2 = none → st.1 = []) ∧ (∀ h, st.2 = some h → ∀ c ∈ st.1, c.2 ≤ h.1) ∧
    ∀ ys : List (τ × τ), ys.Subperm P → ys.Pairwise (IntervalCompatible Prod.fst Prod.snd) →
      ys.length ≤ st.1.length + st.2.toList.length ∧
        ∀ h, st.2 = some h → ys.length = st.1.length + 1 → ∃ y ∈ ys, h.2 ≤ y.2

-- A family of compatible intervals of positive length has no repeated interval.
private theorem nodup_of_pairwise {ys : List (τ × τ)} (hpos : ∀ a ∈ ys, a.1 < a.2)
    (hys : ys.Pairwise (IntervalCompatible Prod.fst Prod.snd)) : ys.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab => ?_) hys
  rintro rfl
  rcases hab with h | h <;> exact absurd (hpos a ha) (not_lt.2 h)

-- Removing the new arrival from a family of the arrivals so far and the new one.
private theorem subperm_erase {P ys : List (τ × τ)} {x : τ × τ} (h : ys.Subperm (P ++ [x])) :
    (ys.erase x).Subperm P := by
  rw [List.subperm_ext_iff] at h ⊢
  intro a ha
  have h1 := h a (List.mem_of_mem_erase ha)
  simp only [List.count_append, List.count_singleton, List.count_erase, beq_iff_eq] at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

-- A family that avoids the new arrival is a family of the arrivals so far.
private theorem subperm_of_not_mem {P ys : List (τ × τ)} {x : τ × τ}
    (h : ys.Subperm (P ++ [x])) (hx : x ∉ ys) : ys.Subperm P := by
  rw [List.subperm_ext_iff] at h ⊢
  intro a ha
  have h1 := h a ha
  simp only [List.count_append, List.count_singleton, beq_iff_eq] at h1
  split_ifs at h1 with hax
  · subst hax; exact absurd ha hx
  · simpa using h1

-- The invariant is kept by one arrival.
private theorem inv_step {P : List (τ × τ)} {st : List (τ × τ) × Option (τ × τ)} {x : τ × τ}
    (hinv : Inv P st) (hP : ∀ a ∈ P ++ [x], a.1 < a.2) (hx : ∀ a ∈ P, a.1 ≤ x.1) :
    Inv (P ++ [x]) (step st x) := by
  obtain ⟨C, h⟩ := st
  dsimp only [Inv] at hinv ⊢
  obtain ⟨hsub, hC, hnone, hlt, hopt⟩ := hinv
  have : Std.Symm (IntervalCompatible (ι := τ × τ) Prod.fst Prod.snd) := ⟨fun _ _ h => h.symm⟩
  have hxpos : x.1 < x.2 := hP x (by simp)
  -- A family through the new arrival: the rest ends by its start.
  have hrest : ∀ ys : List (τ × τ), ys.Subperm (P ++ [x]) →
      ys.Pairwise (IntervalCompatible Prod.fst Prod.snd) → x ∈ ys →
      (ys.erase x).Subperm P ∧ (ys.erase x).Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧
        (ys.erase x).length + 1 = ys.length ∧ ∀ y ∈ ys.erase x, y.2 ≤ x.1 := by
    intro ys hys hpw hxy
    have hnd := nodup_of_pairwise (fun a ha => hP a (hys.subset ha)) hpw
    refine ⟨subperm_erase hys, hpw.sublist (List.erase_sublist), ?_, fun y hy => ?_⟩
    · rw [List.length_erase_of_mem hxy]
      have := List.length_pos_of_mem hxy
      omega
    · have hyx : y ≠ x := (hnd.mem_erase_iff.1 hy).1
      have hyP : y ∈ P := (subperm_erase hys).subset hy
      rcases hpw.forall (List.mem_of_mem_erase hy) hxy hyx with h | h
      · exact h
      · exact absurd (h.trans (hx y hyP)) (not_le.2 hxpos)
  cases h with
  | none =>
    obtain rfl := hnone rfl
    simp only [step]
    refine ⟨List.singleton_sublist.2 (by simp), List.Pairwise.nil, by simp, by simp,
      fun ys hys hpw => ?_⟩
    by_cases hxy : x ∈ ys
    · obtain ⟨h1, h2, h3, -⟩ := hrest ys hys hpw hxy
      have := (hopt _ h1 h2).1
      simp only [List.length_nil, Option.toList_none, Option.toList_some, List.length_singleton,
        zero_add, List.length_nil] at this ⊢
      refine ⟨by omega, fun y hy _ => ⟨x, hxy, ?_⟩⟩
      simp only [Option.some.injEq] at hy
      rw [hy]
    · have := (hopt _ (subperm_of_not_mem hys hxy) hpw).1
      simp only [List.length_nil, Option.toList_none, Option.toList_some, List.length_singleton,
        zero_add, List.length_nil] at this ⊢
      exact ⟨by omega, fun _ _ h => by omega⟩
  | some hh =>
    have hhP : hh ∈ P := hsub.subset (by simp)
    have hhpos : hh.1 < hh.2 := hP hh (by simp [hhP])
    simp only [step]
    split_ifs with h1 h2
    · -- The held interval is completed and the new one is held.
      refine ⟨by simpa using hsub.append_right [x], ?_, by simp, ?_, fun ys hys hpw => ?_⟩
      · exact List.pairwise_append.2 ⟨hC, by simp, fun c hc d hd => by
          rw [List.mem_singleton] at hd; rw [hd]; exact Or.inl (hlt hh rfl c hc)⟩
      · intro y hy c hc
        simp only [Option.some.injEq] at hy
        subst hy
        rcases List.mem_append.1 hc with hc | hc
        · exact (hlt hh rfl c hc).trans (hhpos.le.trans h1)
        · rw [List.mem_singleton] at hc; rw [hc]; exact h1
      · by_cases hxy : x ∈ ys
        · obtain ⟨e1, e2, e3, -⟩ := hrest ys hys hpw hxy
          have := (hopt _ e1 e2).1
          simp only [List.length_append, Option.toList_some, List.length_singleton] at this ⊢
          refine ⟨by omega, fun y hy _ => ⟨x, hxy, ?_⟩⟩
          simp only [Option.some.injEq] at hy
          rw [hy]
        · have := (hopt _ (subperm_of_not_mem hys hxy) hpw).1
          simp only [List.length_append, Option.toList_some, List.length_singleton] at this ⊢
          exact ⟨by omega, fun _ _ h => by omega⟩
    · -- The new interval ends first: it replaces the held one.
      refine ⟨?_, hC, by simp, ?_, fun ys hys hpw => ?_⟩
      · exact ((List.sublist_append_left C [hh]).trans hsub).append (List.Sublist.refl [x])
          |>.trans (by simp)
      · intro y hy c hc
        simp only [Option.some.injEq] at hy
        subst hy
        exact (hlt hh rfl c hc).trans (hx hh hhP)
      · by_cases hxy : x ∈ ys
        · obtain ⟨e1, e2, e3, e4⟩ := hrest ys hys hpw hxy
          obtain ⟨o1, o2⟩ := hopt _ e1 e2
          simp only [Option.toList_some, List.length_singleton] at o1 ⊢
          have hle : (ys.erase x).length ≤ C.length := by
            by_contra hc
            obtain ⟨y, hy, hhy⟩ := o2 hh rfl (by omega)
            exact absurd (hhy.trans (e4 y hy)) (not_le.2 (lt_of_not_ge h1))
          refine ⟨by omega, fun y hy _ => ⟨x, hxy, ?_⟩⟩
          simp only [Option.some.injEq] at hy
          rw [hy]
        · obtain ⟨o1, o2⟩ := hopt _ (subperm_of_not_mem hys hxy) hpw
          refine ⟨o1, fun y hy hlen => ?_⟩
          simp only [Option.some.injEq] at hy
          subst hy
          obtain ⟨z, hz, hhz⟩ := o2 hh rfl hlen
          exact ⟨z, hz, (lt_of_lt_of_le h2 hhz).le⟩
    · -- The held interval ends first: it is kept.
      refine ⟨hsub.trans (List.sublist_append_left P [x]), hC, by simp, hlt,
        fun ys hys hpw => ?_⟩
      by_cases hxy : x ∈ ys
      · obtain ⟨e1, e2, e3, e4⟩ := hrest ys hys hpw hxy
        obtain ⟨o1, o2⟩ := hopt _ e1 e2
        simp only [Option.toList_some, List.length_singleton] at o1 ⊢
        have hle : (ys.erase x).length ≤ C.length := by
          by_contra hc
          obtain ⟨y, hy, hhy⟩ := o2 hh rfl (by omega)
          exact absurd (hhy.trans (e4 y hy)) (not_le.2 (lt_of_not_ge h1))
        refine ⟨by omega, fun y hy _ => ⟨x, hxy, ?_⟩⟩
        simp only [Option.some.injEq] at hy
        subst hy
        exact not_lt.1 h2
      · exact hopt _ (subperm_of_not_mem hys hxy) hpw

/-- **The rule that may abandon completes as many intervals as the most pairwise compatible
ones, for arrivals in order of the starts and half-open intervals of positive length.** Let $L$ be
a list of intervals $[s, e)$ with $s < e$, in nondecreasing order of their starts. Then the
intervals completed by the rule that, when a new interval overlaps the held one, keeps whichever
of the two ends first, are pairwise compatible intervals of $L$, and no family of pairwise
compatible intervals of $L$ has more elements.

Source: U. Faigle and W. M. Nawijn, *Note on scheduling intervals on-line*, Discrete Applied
Mathematics 58 (1995), in substance. -/
theorem completed_spec {L : List (τ × τ)} (hsort : L.Pairwise fun a b => a.1 ≤ b.1)
    (hpos : ∀ a ∈ L, a.1 < a.2) :
    (completed L).Subperm L ∧ (completed L).Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧
      ∀ ys : List (τ × τ), ys.Subperm L → ys.Pairwise (IntervalCompatible Prod.fst Prod.snd) →
        ys.length ≤ (completed L).length := by
  have key : ∀ P : List (τ × τ), (P.Pairwise fun a b => a.1 ≤ b.1) → (∀ a ∈ P, a.1 < a.2) →
      Inv P (P.foldl step ([], none)) := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨by simp, List.Pairwise.nil, by simp, by simp, fun ys hys _ => ?_⟩
      have := hys.length_le
      simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
      subst this
      simp
    | append_singleton P x ih =>
      intro hs hp
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hs' := List.pairwise_append.1 hs
      exact inv_step (ih hs'.1 fun a ha => hp a (by simp [ha])) hp
        fun a ha => hs'.2.2 a ha x (by simp)
  obtain ⟨hsub, hC, -, hlt, hopt⟩ := key L hsort hpos
  refine ⟨hsub.subperm, ?_, fun ys hys hpw => by
    simpa [completed] using (hopt ys hys hpw).1⟩
  unfold completed
  rcases hst : (L.foldl step ([], none)).2 with _ | h
  · simpa using hC
  · refine List.pairwise_append.2 ⟨hC, by simp, fun c hc d hd => ?_⟩
    simp only [Option.toList_some, List.mem_singleton] at hd
    subst hd
    exact Or.inl (hlt _ hst c hc)

/-! ### Rules that never abandon -/

/-- **Deterministic rule that never abandons.** A rule sees the earlier arrivals and the new
interval, and says whether to take the new interval when the server is free; when the server is
busy, when the held interval ends after the start of the new one, the new interval is
refused. An interval taken is never abandoned, so it is completed.

Source: introduced here. -/
abbrev Rule (τ : Type*) := List (τ × τ) → τ × τ → Bool

/-- **One arrival for a rule that never abandons.** The state is the list of earlier arrivals, the
end of the held interval, if any, and the number of intervals taken. A new interval that starts
before the end of the held one is refused; otherwise the rule decides, and an interval taken
becomes the held one.

Source: introduced here. -/
def ruleStep (ρ : Rule τ) (st : List (τ × τ) × Option τ × ℕ) (x : τ × τ) :
    List (τ × τ) × Option τ × ℕ :=
  if (∃ e, st.2.1 = some e ∧ x.1 < e) then (st.1 ++ [x], st.2)
  else if ρ st.1 x then (st.1 ++ [x], some x.2, st.2.2 + 1) else (st.1 ++ [x], none, st.2.2)

/-- **Intervals taken by a rule that never abandons.** For a rule $\rho$ and a list $L$ of
arrivals, the number of intervals that $\rho$ takes, all of which it completes.

Source: introduced here. -/
def accepted (ρ : Rule τ) (L : List (τ × τ)) : ℕ :=
  (L.foldl (ruleStep ρ) ([], none, 0)).2.2

-- The unit intervals `[j, j + 1)` for `j < k`.
private noncomputable def units (k : ℕ) : List (ℝ × ℝ) :=
  (List.range k).map fun j : ℕ => ((j : ℝ), (j : ℝ) + 1)

-- The `n` intervals `[k + j/n, k + (j + 1)/n)` for `j < n`.
private noncomputable def shorts (k n : ℕ) : List (ℝ × ℝ) :=
  (List.range n).map fun i : ℕ => ((k : ℝ) + i / n, (k : ℝ) + (i + 1) / n)

-- A rule that refuses the first `k` unit intervals ends them free, having taken none.
private theorem foldl_units (ρ : Rule ℝ) {k : ℕ}
    (hk : ∀ j < k, ρ (units j) ((j : ℝ), (j : ℝ) + 1) = false) :
    (units k).foldl (ruleStep ρ) ([], none, 0) = (units k, none, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hu : units (k + 1) = units k ++ [((k : ℝ), (k : ℝ) + 1)] := by
      simp [units, List.range_succ]
    rw [hu, List.foldl_append, ih fun j hj => hk j (by omega)]
    simp [ruleStep, hk k (by omega)]

-- Busy until `k + 1`, the rule refuses every short interval.
private theorem foldl_shorts (ρ : Rule ℝ) {k n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (H : List (ℝ × ℝ)), m ≤ n →
      ((shorts k n).take m).foldl (ruleStep ρ) (H, some ((k : ℝ) + 1), 1) =
        (H ++ (shorts k n).take m, some ((k : ℝ) + 1), 1)
  | 0, H, _ => by simp
  | m + 1, H, hm => by
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : (shorts k n).take (m + 1) = (shorts k n).take m ++
        [((k : ℝ) + m / n, (k : ℝ) + (m + 1) / n)] := by
      simp [shorts, List.take_add_one, show m < n by omega]
    rw [ht, List.foldl_append, foldl_shorts ρ hn m H (by omega)]
    have hlt : (k : ℝ) + m / n < k + 1 := by
      have : (m : ℝ) / n < 1 := by
        rw [div_lt_one hnr]; exact_mod_cast (show m < n by omega)
      linarith
    simp [ruleStep, hlt]

/-- **For every deterministic rule that never abandons and every n ≥ 1, some arrivals contain n
pairwise compatible intervals of which the rule completes at most one interval in all.** Let
$\rho$ be a deterministic rule that never abandons and $n \ge 1$. The unit intervals
$[0, 1), [1, 2), \dots$ arrive one after the other. If the rule refuses the first $n$ of them, the
arrivals stop: the rule completes no interval, and the $n$ unit intervals are pairwise compatible.
Otherwise, at the first unit interval $[k, k + 1)$ that the rule takes, the $n$ intervals
$[k + j/n, k + (j + 1)/n)$, $j < n$, follow; the server is busy, so the rule refuses them and
completes one interval, while these $n$ intervals are pairwise compatible.

Source: U. Faigle and W. M. Nawijn, *Note on scheduling intervals on-line*, Discrete Applied
Mathematics 58 (1995), in substance. -/
theorem exists_accepted_le_one (ρ : Rule ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : List (ℝ × ℝ), (L.Pairwise fun a b => a.1 ≤ b.1) ∧ (∀ a ∈ L, a.1 < a.2) ∧
      (∃ ys : List (ℝ × ℝ), ys.Subperm L ∧ ys.Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧
        ys.length = n) ∧ accepted ρ L ≤ 1 := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hunits : ∀ k, ((units k).Pairwise fun a b => a.1 ≤ b.1) ∧
      (units k).Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧ ∀ a ∈ units k, a.1 < a.2 := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · simp only [units, List.pairwise_map]
      exact (List.pairwise_lt_range (n := k)).imp fun hij => by exact_mod_cast hij.le
    · simp only [units, List.pairwise_map]
      exact (List.pairwise_lt_range (n := k)).imp fun hij => Or.inl (by
        dsimp only; exact_mod_cast Nat.succ_le_of_lt hij)
    · simp [units]
  by_cases hex : ∃ k < n, ρ (units k) ((k : ℝ), (k : ℝ) + 1) = true
  · -- The rule takes the `k`-th unit interval: short intervals follow inside it.
    let k := Nat.find hex
    have hk : k < n ∧ ρ (units k) ((k : ℝ), (k : ℝ) + 1) = true := Nat.find_spec hex
    have hbefore : ∀ j < k, ρ (units j) ((j : ℝ), (j : ℝ) + 1) = false := fun j hj => by
      have := Nat.find_min hex hj
      simpa [show j < n by omega] using this
    have hsh : ((shorts k n).Pairwise fun a b => a.1 ≤ b.1) ∧
        (shorts k n).Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧
        ∀ a ∈ shorts k n, k ≤ a.1 ∧ a.1 < a.2 := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [shorts, List.pairwise_map]
        refine (List.pairwise_lt_range (n := n)).imp fun {i j} hij => ?_
        have : (i : ℝ) ≤ j := by exact_mod_cast hij.le
        have := div_le_div_of_nonneg_right this hnr.le
        linarith
      · simp only [shorts, List.pairwise_map]
        refine (List.pairwise_lt_range (n := n)).imp fun {i j} hij => Or.inl ?_
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        have := div_le_div_of_nonneg_right this hnr.le
        linarith
      · intro a ha
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
        have := div_lt_div_of_pos_right (show (i : ℝ) < i + 1 by linarith) hnr
        dsimp only
        linarith
    refine ⟨units k ++ [((k : ℝ), (k : ℝ) + 1)] ++ shorts k n, ?_, ?_,
      ⟨shorts k n, (List.sublist_append_right _ _).subperm, hsh.2.1, by simp [shorts]⟩, ?_⟩
    · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨(hunits k).1, by simp,
        fun a ha b hb => ?_⟩, hsh.1, fun a ha b hb => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        simp only [List.mem_singleton] at hb
        subst hb
        dsimp only
        exact_mod_cast (List.mem_range.1 hj).le
      · refine le_trans ?_ (hsh.2.2 b hb).1
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
          dsimp only
          exact_mod_cast (List.mem_range.1 hj).le
        · simp only [List.mem_singleton] at ha
          subst ha
          exact le_rfl
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact (hunits k).2.2 a ha
        · simp only [List.mem_singleton] at ha
          subst ha
          simp
      · exact (hsh.2.2 a ha).2
    · unfold accepted
      rw [List.foldl_append, List.foldl_append, foldl_units ρ hbefore]
      have h1 : List.foldl (ruleStep ρ) (units k, none, 0) [((k : ℝ), (k : ℝ) + 1)] =
          (units k ++ [((k : ℝ), (k : ℝ) + 1)], some ((k : ℝ) + 1), 1) := by
        simp [ruleStep, hk.2]
      rw [h1]
      have := foldl_shorts ρ (k := k) hn n (units k ++ [((k : ℝ), (k : ℝ) + 1)]) le_rfl
      rw [List.take_of_length_le (by simp [shorts])] at this
      rw [this]
  · -- The rule refuses the first `n` unit intervals.
    push Not at hex
    refine ⟨units n, (hunits n).1, (hunits n).2.2, ⟨units n, List.Subperm.refl _,
      (hunits n).2.1, by simp [units]⟩, ?_⟩
    unfold accepted
    rw [foldl_units ρ fun j hj => by simpa using hex j hj]
    simp

end Cslib.Algorithms.Lean.Online.IntervalsWithAbandon
