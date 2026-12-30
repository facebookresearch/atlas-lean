/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PUCTEveryAction

/-!
# Every action with positive prior is played infinitely often by PUCT: tests

* A floating-point diagnostic: runs of the PUCT rule with three actions, priors `(1/2, 3/10, 1/5)`,
  `c ∈ {1/2, 1, 2}` and adversarial values (the action of smallest prior has value `0`, the others
  `1`), over `20000` plays. For every action and every `m` it reaches, the first time at which its
  play count exceeds `m` is compared with the bound of the theorem. It throws if a count is late.
* Closed checks: every prior, constant and value sequence has a PUCT run (a run that breaks ties
  by a fixed choice), so the hypotheses are satisfiable; for that run every action with positive
  prior is played infinitely often; and the bound for two actions with prior `1/2` each and
  `c = 1` gives at least two plays of each action after `73` plays.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.PUCT.Tests

open Finset Filter

/-! ### A floating-point diagnostic -/

/-- Simulate `T` plays of the PUCT rule with priors `p`, constant `c` and the adversarial values,
and check the bound for every action and count. -/
private meta def checkRun (p : Array Float) (c : Float) (T : Nat) : Except String Nat := Id.run do
  let K := p.size
  let low := (List.range K).foldl (fun i j => if p.getD j 0 < p.getD i 0 then j else i) 0
  let mut n : Array Nat := Array.replicate K 0
  let mut checks := 0
  for t in [0:T] do
    let score := fun j =>
      (if j == low then 0 else 1) + c * p.getD j 0 * Float.sqrt t.toFloat /
        (1 + (n.getD j 0).toFloat)
    let a := (List.range K).foldl (fun i j => if score j > score i then j else i) 0
    n := n.modify a (· + 1)
    -- after `t + 1` plays, action `a` has been played `n[a]` times; the theorem says this happens
    -- no later than the bound for `m = n[a] - 1`
    let m := (n.getD a 0 - 1).toFloat
    let pa := p.getD a 0
    let bound := (2 * (m + 1) / (c * pa)) ^ 2 + 2 * (m + 1) / pa + 1
    if (t + 1).toFloat > bound + 1 then
      return .error s!"action {a} reached {n.getD a 0} plays at time {t + 1}, after {bound}"
    checks := checks + 1
  return .ok checks

#eval do
  let mut total := 0
  for c in [0.5, 1.0, 2.0] do
    match checkRun #[0.5, 0.3, 0.2] c 20000 with
    | .ok k => total := total + k
    | .error e => throw (IO.userError e)
  IO.println s!"PUCT: {total} first-play times within the bound"

/-! ### Every prior, constant and value sequence has a PUCT run -/

variable {K : ℕ} [NeZero K]

/-- A maximizer of `f`, chosen once and for all. -/
noncomputable def best (f : Fin K → ℝ) : Fin K :=
  Classical.choose (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)

theorem le_best (f : Fin K → ℝ) (j : Fin K) : f j ≤ f (best f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)).2 j
    (mem_univ j)

/-- The PUCT index after `t` plays with play counts `n`. -/
noncomputable def index (p : Fin K → ℝ) (c : ℝ) (Q : ℕ → Fin K → ℝ) (t : ℕ) (n : Fin K → ℕ)
    (j : Fin K) : ℝ :=
  Q t j + c * p j * √t / (1 + n j)

/-- The play counts of the run that plays `best` of the index. -/
noncomputable def counts (p : Fin K → ℝ) (c : ℝ) (Q : ℕ → Fin K → ℝ) : ℕ → Fin K → ℕ
  | 0 => 0
  | t + 1 => Function.update (counts p c Q t) (best (index p c Q t (counts p c Q t)))
      (counts p c Q t (best (index p c Q t (counts p c Q t))) + 1)

/-- The run that plays `best` of the index. -/
noncomputable def run (p : Fin K → ℝ) (c : ℝ) (Q : ℕ → Fin K → ℝ) (t : ℕ) : Fin K :=
  best (index p c Q t (counts p c Q t))

theorem count_run (p : Fin K → ℝ) (c : ℝ) (Q : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    Nat.count (run p c Q · = j) t = counts p c Q t j := by
  induction t with
  | zero => simp [counts]
  | succ t ih =>
      rw [Nat.count_succ, ih, counts, Function.update_apply]
      by_cases h : run p c Q t = j
      · subst h
        simp [run]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [run, ← h']))]
        simp

/-- The run satisfies the PUCT rule, for any prior, constant and values. -/
theorem run_spec (p : Fin K → ℝ) (c : ℝ) (Q : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    Q t j + c * p j * √t / (1 + Nat.count (run p c Q · = j) t) ≤
      Q t (run p c Q t) + c * p (run p c Q t) * √t /
        (1 + Nat.count (run p c Q · = run p c Q t) t) := by
  simp only [count_run]
  exact le_best (index p c Q t (counts p c Q t)) j

/-- For that run, every action with positive prior is played infinitely often. -/
example (p : Fin K → ℝ) {c : ℝ} (hc : 0 < c) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    (Q : ℕ → Fin K → ℝ) (hQ : ∀ t j, Q t j ∈ Set.Icc (0 : ℝ) 1) {a : Fin K} (ha : 0 < p a) :
    Tendsto (fun t ↦ Nat.count (run p c Q · = a) t) atTop atTop :=
  (count_gt_and_tendsto_count_of_prior_pos hc hp hp1 hQ (run_spec p c Q) ha).2

/-- Two actions with prior `1/2` each and `c = 1`: after `73` plays, each action has been played
at least twice, since `(2 · 2 / (1/2))² + 2 · 2 / (1/2) + 1 = 73`. -/
example (Q : ℕ → Fin 2 → ℝ) (hQ : ∀ t j, Q t j ∈ Set.Icc (0 : ℝ) 1) (a : Fin 2) {t : ℕ}
    (ht : 73 < t) : 1 < Nat.count (run (fun _ => 1 / 2) 1 Q · = a) t := by
  have h := (count_gt_and_tendsto_count_of_prior_pos (p := fun _ => (1 / 2 : ℝ)) (c := 1) one_pos
    (fun _ => by norm_num) (by simp) hQ
    (run_spec (fun _ => 1 / 2) 1 Q) (a := a) (by norm_num)).1 (m := 1) (t := t)
  apply h
  have : (73 : ℝ) < t := by exact_mod_cast ht
  norm_num
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.PUCT.Tests
