/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.IterativeDeepening

/-!
# Space used by iterative deepening

For any deterministic search problem with at most `b` actions per state and a solution of
length `d`, `peakNodes_le` bounds the peak storage by `b * d + 1` node slots for every cap.
The measure counts the current path and one slot per pending sibling, not bytes. The full
result `search_of_minimum_depth_with_space` includes the length and generation bounds of
`search_of_minimum_depth` and the initial-goal case of `search_of_goal`.
-/

@[expose] public section

namespace Cslib.Planning.DeterministicSearch.IterativeDeepening

variable {State : Type*} (P : Problem State) (actions : ∀ s, FinEnum (P.Action s))

local instance instGoalDecidable : DecidablePred P.goal := P.goalDecidable

/-- Peak node slots in a depth-limited pass from `s`. A goal or a cutoff needs only the current
node. Otherwise keep that node and, while visiting a child, reserve a slot for each later sibling.
Such a slot holds a pending action, not a generated node. A successful child ends the pass. -/
def passPeak : Nat → State → Nat
  | 0, _ => 1
  | n + 1, s =>
    if P.goal s then 1
    else 1 + visitActions n s (fun a => passPeak n (P.step s a)) (@FinEnum.toList _ (actions s))
where
  /-- Peak below the parent, with the remaining actions in enumeration order. -/
  visitActions (n : Nat) (s : State) (peak : P.Action s → Nat) : List (P.Action s) → Nat
    | [] => 0
    | a :: rest =>
      let here := peak a + rest.length
      if (depthLimited P actions n (P.step s a)).1.isSome then here
      else max here (visitActions n s peak rest)

private theorem passPeak_le {b : Nat} (hbranch : ∀ s, (actions s).card ≤ b) (n : Nat) (s : State) :
    passPeak P actions n s ≤ b * n + 1 := by
  induction n generalizing s with
  | zero => simp [passPeak]
  | succ n ih =>
    have visit (xs : List (P.Action s)) :
        passPeak.visitActions P actions n s (fun a => passPeak P actions n (P.step s a)) xs ≤
          b * n + xs.length := by
      induction xs with
      | nil => simp [passPeak.visitActions]
      | cons a xs ihxs =>
        have := ih (P.step s a)
        simp only [passPeak.visitActions, List.length_cons]
        split <;> omega
    have hsize : (@FinEnum.toList _ (actions s)).length ≤ b := by
      simpa [FinEnum.toList] using hbranch s
    have := visit (@FinEnum.toList _ (actions s))
    rw [passPeak, Nat.mul_succ]
    split <;> omega

/-- Peak node slots over the passes of `search` through the given cap. The first pass tests
only the root. A new pass runs only if the preceding search failed, reusing its storage. -/
def peakNodes : Nat → Nat
  | 0 => 1
  | cap + 1 =>
    let prev := peakNodes cap
    match (search P actions cap).1 with
    | some _ => prev
    | none => max prev (passPeak P actions (cap + 1) P.initial)

/-- With at most `b` actions per state, any solution bounds the peak space of iterative
deepening by one root slot plus `b` slots per action of that solution, for every cap. -/
theorem peakNodes_le {b : Nat} (hbranch : ∀ s, (actions s).card ≤ b)
    (q : P.Solution P.initial) (cap : Nat) :
    peakNodes P actions cap ≤ b * q.1.length + 1 := by
  induction cap with
  | zero => simp [peakNodes]
  | succ cap ih =>
    rw [peakNodes]
    cases h : (search P actions cap).1 with
    | some => exact ih
    | none =>
      have hs := search_spec P actions cap
      rw [h] at hs
      exact max_le ih ((passPeak_le P actions hbranch (cap + 1) P.initial).trans
        (Nat.succ_le_succ (Nat.mul_le_mul_left b (hs q))))

/-- **Iterative deepening depth-first search.** Suppose each state has at most `b ≥ 1`
applicable actions, enumerated in any order, and the minimum solution depth is `d`. With any
cap at least `d`, depth-first passes with limits starting at zero and goal tests on generation
return a solution of length `d`. They generate at most `∑ i ≤ d, (d + 1 - i) * b ^ i` nodes,
counting each pass's root. For positive `d` at most `2 * (b * d)` node slots are live at once
(path and pending siblings). At depth zero the plan is empty and only the root is generated
and stored. -/
theorem search_of_minimum_depth_with_space {b d cap : Nat} (hb : 1 ≤ b)
    (hbranch : ∀ s, (actions s).card ≤ b) (hcap : d ≤ cap)
    (q : P.Solution P.initial) (hq : q.1.length = d)
    (hmin : ∀ r : P.Solution P.initial, d ≤ r.1.length) :
    ∃ p : P.Solution P.initial, (search P actions cap).1 = some p ∧ p.1.length = d ∧
      (search P actions cap).2 ≤ ∑ i ∈ Finset.range (d + 1), (d + 1 - i) * b ^ i ∧
      (0 < d → peakNodes P actions cap ≤ 2 * (b * d)) ∧
      (d = 0 → p.1 = .nil P.initial ∧ (search P actions cap).2 = 1 ∧
        peakNodes P actions cap = 1) := by
  obtain ⟨p, hp, hl, hc⟩ := search_of_minimum_depth P actions hbranch hcap q hq hmin
  refine ⟨p, hp, hl, hc, ?_, ?_⟩
  · intro hd
    have hpeak := peakNodes_le P actions hbranch q cap
    rw [hq] at hpeak
    have : 0 < b * d := Nat.mul_pos hb hd
    omega
  · intro hd
    have he : p.1 = .nil P.initial := by
      have hz := hl.trans hd
      cases h : p.1 with
      | nil => rfl
      | cons => simp [h, Problem.Plan.length] at hz
    have hg := p.2
    rw [he] at hg
    refine ⟨he, congrArg Prod.snd (search_of_goal P actions cap hg), ?_⟩
    clear hp hc hcap
    induction cap with
    | zero => rfl
    | succ cap ih => simp [peakNodes, search_of_goal P actions cap hg, ih]

end Cslib.Planning.DeterministicSearch.IterativeDeepening
