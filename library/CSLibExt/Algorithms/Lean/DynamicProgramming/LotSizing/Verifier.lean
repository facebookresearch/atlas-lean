/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing

/-!
# Checking an inventory plan independently of its optimizer

A forward pass consumes exactly one action per input row and checks every balance.
It either rejects the proposal or returns final inventory and the directly accumulated
bill. The caller can check a restricted zero-inventory-ordering plan or an unrestricted
competitor. A separate input check points to the first row violating the model's signs.
-/

public section
namespace Cslib.Algorithms.Lean.LotSizing
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Replay the actions from left to right, accumulating the original physical bill.**
Reject a length mismatch, a negative quantity or stock, a balance failure, or a
violation of the optional zero-inventory-order condition.

Source: direct balance-and-cost verifier for the chronological inventory model. -/
@[expose] def replay (strict : Bool) : List (Period K) → List (K × K) → K → K → Option (K × K)
  | [],[],t,C => some (t,C)
  | p::ps,(q,z)::acts,t,C =>
    if 0 ≤ q ∧ 0 ≤ z ∧ t + q = p.demand + z ∧ (strict = true → t = 0 ∨ q = 0) then
      replay strict ps acts z (C+charge p q z) else none
  | _,_,_,_ => none

omit [IsStrictOrderedRing K] in
private theorem replay_from {strict : Bool} {ps : List (Period K)} {acts i t C}
    (h : Run strict i ps acts t C)
    (tail : List (Period K)) (extra : List (K × K)) (base : K) :
    replay strict (ps++tail) (acts++extra) i base = replay strict tail extra t (base+C) := by
  induction h generalizing tail extra with
  | nil => simp
  | @snoc ps acts t C p q z _ hq hz bal rule ih =>
    rw [List.append_assoc,List.append_assoc,ih]
    simp only [List.singleton_append,replay,add_assoc]
    exact ite_eq_left ⟨hq,hz,bal,rule⟩

omit [IsStrictOrderedRing K] in
/-- **Every feasible execution replays to its true final inventory and exact bill.**

Source: stock accounting along the chronological trace. -/
theorem Run.replay_ok {strict : Bool} {ps : List (Period K)} {acts i t C}
    (h : Run strict i ps acts t C) :
    replay strict ps acts i 0 = some (t,C) := by simpa [replay] using replay_from h [] [] 0

omit [IsStrictOrderedRing K] in
private theorem of_replay {strict : Bool} (ps : List (Period K)) (acts : List (K × K))
    (i base t D : K)
    (h : replay strict ps acts i base = some (t, D)) : Run strict i ps acts t (D-base) := by
  induction ps generalizing acts i base with
  | nil => cases acts with
    | nil =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simpa using (Run.nil (strict := strict) (initial := i))
    | cons => contradiction
  | cons p ps ih => cases acts with
    | nil => contradiction
    | cons pair acts =>
      obtain ⟨q,z⟩ := pair; rw [replay] at h; split at h
      next ok =>
        obtain ⟨hq,hz,bal,rule⟩ := ok
        have first := (Run.nil (strict := strict) (initial := i)).snoc hq hz bal rule
        have later := ih acts z (base+charge p q z) h
        have joined := first.append later
        simpa [add_sub_cancel_left,sub_add_eq_sub_sub,add_comm,add_left_comm,add_assoc] using joined
      next => contradiction

omit [IsStrictOrderedRing K] in
/-- **Replay returns the final stock and bill exactly when the execution relation holds.**
The result is an optional pair, not a Boolean. With `strict = true`, replay checks the
zero-inventory rule as well. It neither validates period coefficients nor proves optimality.

Source: equivalence between forward replay and the physical execution relation. -/
theorem replay_iff {strict : Bool} {ps : List (Period K)} {acts i t C} :
    replay strict ps acts i 0 = some (t,C) ↔ Run strict i ps acts t C := by
  constructor
  · intro h; simpa using of_replay ps acts i 0 t C h
  · exact Run.replay_ok

/-- **First original row with invalid data.** Purchase prices may vary without a
monotonicity condition. Only demand, setup and holding terms are required nonnegative.

Source: explicit input check for `Good`. -/
@[expose] def bad (ps : List (Period K)) :=
  ps.findIdx? (fun p => @decide (¬Good p) (by unfold Good; infer_instance))

omit [IsStrictOrderedRing K] in
/-- **The bad-row diagnostic identifies the earliest invalid period.**

Source: `List.findIdx?` applied to the three sign conditions. -/
theorem bad_spec (ps : List (Period K)) :
    (bad ps = none ↔ ∀ p ∈ ps, Good p) ∧ ∀ i, bad ps = some i ↔
      ∃ h : i < ps.length, ¬Good ps[i] ∧ ∀ j (lt : j < i), Good (ps[j]'(lt.trans h)) := by
  simp [bad,List.findIdx?_eq_none_iff,List.findIdx?_eq_some_iff_getElem]

/-- **Reject malformed inputs or return a globally optimal original-period schedule.**

Source: checked interface to the Wagner–Whitin recursion. -/
@[expose] def checked (ps : List (Period K)) :=
  match bad ps with
  | some i => Except.error i
  | none => Except.ok (solve ps)

/-- **Every accepted plan passes zero-inventory replay and costs no more than any plan that
starts and ends with zero stock.** `checked ps = .error i` exactly when `bad ps = some i`. If
`checked ps = .ok r`, then `replay true ps r.2 0 0 = some (0, r.1)`. That is, starting from zero
stock, the actions `r.2` order positively only at zero entering stock, end with zero stock and
cost `r.1`. Every run on `ps` that starts and ends with zero stock costs at least `r.1`.

Source: `solve_spec`, `bad_spec`, and the independent replay checker. -/
theorem checked_spec (ps : List (Period K)) :
    (∀ i, checked ps = .error i ↔ bad ps = some i) ∧
      ∀ r, checked ps = .ok r → replay true ps r.2 0 0 = some (0,r.1) ∧
        ∀ a C, Run false 0 ps a 0 C → r.1 ≤ C := by
  cases h : bad ps with
  | some i => simp [checked,h]
  | none =>
    have ok := (bad_spec ps).1.mp h; have ⟨phys,lower⟩ := solve_spec ps ok
    simp only [checked,h,Except.ok.injEq]; exact ⟨by simp,fun _ e => e ▸ ⟨phys.replay_ok,lower⟩⟩

end Cslib.Algorithms.Lean.LotSizing
