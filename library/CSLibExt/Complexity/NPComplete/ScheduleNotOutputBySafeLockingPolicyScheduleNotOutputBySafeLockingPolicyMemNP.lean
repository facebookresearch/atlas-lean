/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY belongs to NP

A certificate is a nonempty list `A` of transactions such that, in the subschedule of the
transactions in `A`, every member of `A` has an outgoing edge (`Out`): it writes an entity that
another transaction writes later or whose value a live step reads later, or it reads an entity that
another transaction writes later and itself makes some later write.

* If there is a certificate, no SSR-safe policy produces the schedule. Some subschedule is not
  serializable (`exists_not_serializable`), and restricting a legal schedule of locked transactions
  to a subset of them keeps it legal (`not_safe`).
* If there is no certificate, some SSR-safe policy produces the schedule (`exists_safe_policy`).
  The steps of the schedule are numbered by a clock. A transaction locks a single variable, and the
  modes are the intervals of clock times between its consecutive steps; two modes are compatible
  when the intervals meet (`Meet`). In a legal schedule every nonempty set of transactions has a
  nonempty subset that runs after the rest of the set, in the order of the clock (`last_block`), so
  the set has a member without outgoing edges. Such a transaction can be moved to the end without
  changing the final values (`peel`), and repeating this gives an equivalent serial schedule
  (`serial_of_sinks`).
* `outs` computes the transactions with an outgoing edge by a reverse fold from the end of the
  schedule (querying the accumulated suffix at each step),
  and `verifier` checks an encoded instance and an encoded certificate in polynomial time. At most
  one of the pairwise distinct transactions has no step (`card_le`), so a certificate without
  repetitions is polynomially bounded (`size_certificate_le`), although the number of transactions
  is encoded in binary.

## Main results

In the namespace `MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy`:

* `scheduleNotOutputBySafeLockingPolicy_mem_NP`: the decision problem
  `scheduleNotOutputBySafeLockingPolicyDec` belongs to `Cslib.Complexity.NP`.

Sources: M. Yannakakis, "Serializability by locking", J. ACM 31(2) (1984), 227-244 (Section 2:
the model; Section 5: locking policies, Corollaries 2 and 3, Theorem 6 and Corollary 4);
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 286-300,
comments to problem [6] UNSAFE LOCKING POLICY.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule MultiversionSerializabilityInstance Value action standard stepValue values finalValue
    serial)
open MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy (IsSerializable)

/-! ### Running a schedule -/

/-- A step `(t, x, w)` of a schedule. -/
private abbrev Ev := ℕ × ℕ × Bool

/-- The current value of every entity, the values each transaction has read, and the number of
steps each transaction has taken. -/
private structure St where
  env : ℕ → Value
  log : ℕ → List Value
  cnt : ℕ → ℕ

/-- The state after one more step. -/
private def step (s : St) (a : Ev) : St where
  env := if a.2.2 then Function.update s.env a.2.1 (.app a.1 (s.cnt a.1) (s.log a.1)) else s.env
  log := if a.2.2 then s.log else Function.update s.log a.1 (s.log a.1 ++ [s.env a.2.1])
  cnt := Function.update s.cnt a.1 (s.cnt a.1 + 1)

/-- The state after running a schedule. -/
private def exec (s : St) (S : Schedule) : St := S.foldl step s

/-- The state before any step. -/
private def start : St := ⟨.init, fun _ => [], fun _ => 0⟩

private theorem exec_nil (s : St) : exec s [] = s := rfl

private theorem exec_cons (s : St) (a : Ev) (S : Schedule) :
    exec s (a :: S) = exec (step s a) S := rfl

private theorem exec_append (s : St) (S T : Schedule) :
    exec s (S ++ T) = exec (exec s S) T := List.foldl_append

private theorem step_write (s : St) (t x : ℕ) : step s (t, x, true) =
    ⟨Function.update s.env x (.app t (s.cnt t) (s.log t)), s.log,
      Function.update s.cnt t (s.cnt t + 1)⟩ := rfl

private theorem step_read (s : St) (t x : ℕ) : step s (t, x, false) =
    ⟨s.env, Function.update s.log t (s.log t ++ [s.env x]),
      Function.update s.cnt t (s.cnt t + 1)⟩ := rfl

/-- The last write of `x` among the first `k` positions of `S`. -/
private def lastWrite (S : Schedule) (k x : ℕ) : Option ℕ :=
  ((List.range k).filter fun q => (action S q).2.2 && (action S q).2.1 == x).getLast?

/-- The values of the first `k` positions of `S` under the standard interpretation. -/
private def valsUpTo (S : Schedule) (k : ℕ) : List Value :=
  (S.take k).foldl (fun vals a => vals ++ [stepValue S (standard S) vals a]) []

/-- The reads of transaction `t` among the first `k` positions of `S`. -/
private def readsUpTo (S : Schedule) (k t : ℕ) : List ℕ :=
  (List.range k).filter fun q => (action S q).1 == t && !(action S q).2.2

private theorem lastWrite_lt {S : Schedule} {k x q : ℕ} (h : lastWrite S k x = some q) : q < k := by
  have := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range] at this
  exact this.1

private theorem lastWrite_succ (S : Schedule) (k x : ℕ) : lastWrite S (k + 1) x =
    if (action S k).2.2 = true ∧ (action S k).2.1 = x then some k else lastWrite S k x := by
  unfold lastWrite
  rw [List.range_succ, List.filter_append]
  by_cases h : (action S k).2.2 = true ∧ (action S k).2.1 = x
  · simp [h]
  · rw [ite_eq_right h, List.filter_singleton]
    simp [show ((action S k).2.2 && (action S k).2.1 == x) = false by
      cases h' : (action S k).2.2 <;> simp_all]

private theorem exec_spec (S : Schedule) : ∀ k ≤ S.length,
    (valsUpTo S k).length = k ∧
    (∀ x, (exec start (S.take k)).env x =
      match lastWrite S k x with
      | none => .init x
      | some q => (valsUpTo S k).getD q (.init x)) ∧
    (∀ t, (exec start (S.take k)).log t =
      (readsUpTo S k t).map fun q => (valsUpTo S k).getD q (.init 0)) ∧
    ∀ t, (exec start (S.take k)).cnt t = ((S.take k).filter fun b => b.1 == t).length := by
  intro k
  induction k with
  | zero => intro _; simp [valsUpTo, exec, start, lastWrite, readsUpTo]
  | succ k ih =>
    intro hk
    obtain ⟨hl, he, hg, hc⟩ := ih (by omega)
    have ht : S.take (k + 1) = S.take k ++ [S[k]] := List.take_succ_eq_append_getElem (by omega)
    have ha : action S k = S[k] := List.getD_eq_getElem _ _ (by omega)
    have hv : valsUpTo S (k + 1) =
        valsUpTo S k ++ [stepValue S (standard S) (valsUpTo S k) S[k]] := by
      unfold valsUpTo
      rw [ht, List.foldl_append]
      rfl
    have hx : exec start (S.take (k + 1)) = step (exec start (S.take k)) S[k] := by
      rw [ht, exec_append]; rfl
    have hold : ∀ q < k, ∀ d, (valsUpTo S (k + 1)).getD q d = (valsUpTo S k).getD q d := by
      intro q hq d
      rw [hv, List.getD_append _ _ _ _ (by omega)]
    have hnew : ∀ d, (valsUpTo S (k + 1)).getD k d =
        stepValue S (standard S) (valsUpTo S k) S[k] := by
      intro d
      rw [hv, List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]
    have hreads : ∀ t, (readsUpTo S k t).map (fun q => (valsUpTo S (k + 1)).getD q (.init 0)) =
        (readsUpTo S k t).map fun q => (valsUpTo S k).getD q (.init 0) := by
      intro t
      refine List.map_congr_left fun q hq => hold q ?_ _
      simp only [readsUpTo, List.mem_filter, List.mem_range] at hq
      exact hq.1
    have hrs : ∀ t, readsUpTo S (k + 1) t = readsUpTo S k t ++
        if S[k].1 = t ∧ S[k].2.2 = false then [k] else [] := by
      intro t
      unfold readsUpTo
      rw [List.range_succ, List.filter_append, List.filter_singleton, ha]
      by_cases h₁ : S[k].1 = t <;> cases h₂ : S[k].2.2 <;> simp [h₁]
    obtain ⟨t, x, w, hs⟩ : ∃ t x w, S[k] = (t, x, w) := ⟨_, _, _, rfl⟩
    rw [hs] at ha hnew hrs hx ht
    refine ⟨by rw [hv]; simp [hl], fun z => ?_, fun u => ?_, fun u => ?_⟩
    · rw [hx, lastWrite_succ, ha]
      cases w with
      | true =>
        rw [step_write]
        by_cases hz : x = z
        · subst hz
          simp only [Function.update_self, and_self, ite_true]
          rw [hnew]
          simp only [stepValue, ite_true, hl]
          rw [hc, hg]
          rfl
        · simp only [Function.update_of_ne (Ne.symm hz), hz, and_false, ite_false]
          rw [he]
          cases hw : lastWrite S k z with
          | none => rfl
          | some q => exact (hold q (lastWrite_lt hw) _).symm
      | false =>
        rw [step_read]
        simp only [Bool.false_eq_true, false_and, ite_false]
        rw [he]
        cases hw : lastWrite S k z with
        | none => rfl
        | some q => exact (hold q (lastWrite_lt hw) _).symm
    · rw [hx, hrs, List.map_append, hreads, ← hg]
      cases w with
      | true => simp [step_write]
      | false =>
        rw [step_read]
        by_cases hu : t = u
        · subst hu
          simp only [Function.update_self, and_self, ite_true, List.map_cons, List.map_nil]
          rw [hnew, he]
          congr 2
          simp only [stepValue, Bool.false_eq_true, ite_false, hl]
          have : standard S k = lastWrite S k x := by simp [standard, lastWrite, ha]
          rw [this]
          cases lastWrite S k x <;> rfl
        · simp [Function.update_of_ne (Ne.symm hu), hu]
    · rw [hx, ht, List.filter_append, List.length_append, ← hc]
      by_cases hu : t = u
      · subst hu; simp [step]
      · simp [step, Function.update_of_ne (Ne.symm hu), hu]

private theorem finalValue_eq (S : Schedule) (x : ℕ) :
    finalValue S (standard S) x = (exec start S).env x := by
  obtain ⟨-, he, -⟩ := exec_spec S S.length le_rfl
  have hv : valsUpTo S S.length = values S (standard S) := by simp [valsUpTo, values]
  rw [List.take_length, hv] at he
  rw [he]
  rfl

/-! ### Live steps -/

/-- The entities whose current value is read by a live step of `Y` before it is overwritten, and
the transactions with a live write in `Y`. -/
private def Live : Schedule → (ℕ → Prop) × (ℕ → Prop)
  | [] => (fun _ => False, fun _ => False)
  | (t, x, true) :: Y => (fun z => z ≠ x ∧ (Live Y).1 z,
      fun u => (Live Y).2 u ∨ u = t ∧ ((Live Y).1 x ∨ ∀ b ∈ Y, b.2 ≠ (x, true)))
  | (t, x, false) :: Y => (fun z => (Live Y).1 z ∨ z = x ∧ (Live Y).2 t, (Live Y).2)

/-- Transaction `v` has a step in `Y` that must precede a later step of another transaction. -/
private def Out : Schedule → ℕ → Prop
  | [], _ => False
  | (t, x, true) :: Y, v => Out Y v ∨
      v = t ∧ ((∃ b ∈ Y, b.1 ≠ t ∧ b.2 = (x, true)) ∨ (Live Y).1 x)
  | (t, x, false) :: Y, v => Out Y v ∨
      v = t ∧ (∃ b ∈ Y, b.1 ≠ t ∧ b.2 = (x, true)) ∧ ∃ b ∈ Y, b.1 = t ∧ b.2.2 = true

/-- No transaction touches an entity after writing it. -/
private def Ok (S : Schedule) : Prop :=
  S.Pairwise fun a b => a.1 = b.1 → a.2.2 = true → b.2.1 ≠ a.2.1

private theorem exec_agree : ∀ (Y : Schedule) (s s' : St), s.cnt = s'.cnt →
    (∀ t, (Live Y).2 t → s.log t = s'.log t) → (∀ x, (Live Y).1 x → s.env x = s'.env x) →
    ∀ z, ((∀ b ∈ Y, b.2 ≠ (z, true)) → s.env z = s'.env z) →
      (exec s Y).env z = (exec s' Y).env z := by
  intro Y
  induction Y with
  | nil => intro s s' _ _ _ z hz; exact hz (by simp)
  | cons a Y ih =>
    obtain ⟨t, x, w⟩ := a
    intro s s' hc hl he z hz
    rw [exec_cons, exec_cons]
    cases w with
    | true =>
      rw [step_write, step_write]
      have hv : ((Live Y).1 x ∨ ∀ b ∈ Y, b.2 ≠ (x, true)) →
          Value.app t (s.cnt t) (s.log t) = .app t (s'.cnt t) (s'.log t) := fun h => by
        rw [hc, hl t (Or.inr ⟨rfl, h⟩)]
      refine ih _ _ ?_ ?_ ?_ z ?_
      · simp [hc]
      · exact fun u hu => hl u (Or.inl hu)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          simpa using hv (Or.inl hy)
        · simpa [Function.update_of_ne hyx] using he y ⟨hyx, hy⟩
      · intro hw
        by_cases hzx : z = x
        · subst hzx
          simpa using hv (Or.inr hw)
        · simp only [Function.update_of_ne hzx]
          refine hz fun b hb => ?_
          rcases List.mem_cons.mp hb with rfl | hb
          · intro h
            exact hzx (congrArg Prod.fst h).symm
          · exact hw b hb
    | false =>
      rw [step_read, step_read]
      refine ih _ _ ?_ ?_ ?_ z ?_
      · simp [hc]
      · intro u hu
        by_cases hut : u = t
        · subst hut
          simp only [Function.update_self]
          rw [hl u hu, he x (Or.inr ⟨rfl, hu⟩)]
        · simpa [Function.update_of_ne hut] using hl u hu
      · exact fun y hy => he y (Or.inl hy)
      · intro hw
        refine hz fun b hb => ?_
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · exact hw b hb

/-- Steps of other transactions keep the log and the step count of `v`. -/
private theorem exec_other {v : ℕ} : ∀ (Z : Schedule) (s : St), (∀ b ∈ Z, b.1 ≠ v) →
    (exec s Z).log v = s.log v ∧ (exec s Z).cnt v = s.cnt v := by
  intro Z
  induction Z with
  | nil => intro s _; exact ⟨rfl, rfl⟩
  | cons b Z ih =>
    intro s h
    have hb : v ≠ b.1 := fun e => h b (by simp) e.symm
    obtain ⟨h₁, h₂⟩ := ih (step s b) fun c hc => h c (by simp [hc])
    rw [exec_cons, h₁, h₂]
    constructor
    · unfold step
      split <;> simp [Function.update_of_ne hb]
    · simp [step, Function.update_of_ne hb]

private theorem exec_env_of_not_write {x : ℕ} : ∀ (Z : Schedule) (s : St),
    (∀ b ∈ Z, b.2 ≠ (x, true)) → (exec s Z).env x = s.env x := by
  intro Z
  induction Z with
  | nil => intro s _; rfl
  | cons b Z ih =>
    intro s h
    rw [exec_cons, ih _ fun c hc => h c (by simp [hc])]
    obtain ⟨t, y, w⟩ := b
    cases w with
    | true =>
      have : x ≠ y := fun e => h _ List.mem_cons_self (by rw [e])
      simp [step_write, Function.update_of_ne this]
    | false => rfl

/-- States that agree on everything but the log and the step count of `v`. -/
private def Same (v : ℕ) (s s' : St) : Prop :=
  s.env = s'.env ∧ ∀ t ≠ v, s.log t = s'.log t ∧ s.cnt t = s'.cnt t

private theorem Same.exec {v : ℕ} : ∀ (Z : Schedule) {s s' : St}, Same v s s' →
    (∀ b ∈ Z, b.1 ≠ v) → Same v (exec s Z) (exec s' Z) := by
  intro Z
  induction Z with
  | nil => intro s s' h _; exact h
  | cons b Z ih =>
    intro s s' h hZ
    refine ih ?_ fun c hc => hZ c (by simp [hc])
    obtain ⟨t, y, w⟩ := b
    have ht : t ≠ v := hZ _ List.mem_cons_self
    obtain ⟨he, hl⟩ := h
    cases w with
    | true =>
      refine ⟨by simp [step_write, he, hl t ht], fun u hu => ⟨(hl u hu).1, ?_⟩⟩
      by_cases hut : u = t
      · subst hut; simp [step_write, hl u hu]
      · simp [step_write, Function.update_of_ne hut, hl u hu]
    | false =>
      refine ⟨he, fun u hu => ?_⟩
      by_cases hut : u = t
      · subst hut; simp [step_read, hl u hu, he]
      · simp [step_read, Function.update_of_ne hut, hl u hu]

/-- Steps of `v` alone depend only on the values of the entities and on the log and the step
count of `v`. -/
private theorem exec_own {v : ℕ} : ∀ (V : Schedule) {s s' : St}, (∀ b ∈ V, b.1 = v) →
    s.env = s'.env → s.log v = s'.log v → s.cnt v = s'.cnt v →
      (exec s V).env = (exec s' V).env := by
  intro V
  induction V with
  | nil => intro s s' _ h _ _; exact h
  | cons b V ih =>
    intro s s' hV he hl hc
    obtain ⟨t, y, w⟩ := b
    obtain rfl : t = v := hV _ List.mem_cons_self
    refine ih (fun c hc' => hV c (by simp [hc'])) ?_ ?_ ?_ <;>
      cases w <;> simp [step_read, step_write, he, hl, hc]

/-- Steps of `v` that never write leave the entities unchanged. -/
private theorem exec_reads {V : Schedule} (h : ∀ b ∈ V, b.2.2 = false) (s : St) :
    (exec s V).env = s.env :=
  funext fun _ => exec_env_of_not_write V s fun b hb e => by
    have := h b hb
    simp [e] at this

/-- Steps that do not touch `x` run the same way whatever its value. -/
private theorem exec_untouched {x : ℕ} (u : Value) : ∀ (V : Schedule) (s : St),
    (∀ b ∈ V, b.2.1 ≠ x) → ∀ z ≠ x,
      (exec ⟨Function.update s.env x u, s.log, s.cnt⟩ V).env z = (exec s V).env z := by
  intro V
  induction V with
  | nil => intro s _ z hz; simp [exec_nil, Function.update_of_ne hz]
  | cons b V ih =>
    intro s hV z hz
    obtain ⟨t, y, w⟩ := b
    have hy : y ≠ x := hV _ List.mem_cons_self
    rw [exec_cons, exec_cons, ← ih (step s (t, y, w)) (fun c hc => hV c (by simp [hc])) z hz]
    cases w with
    | true => rw [step_write, step_write, Function.update_comm hy]
    | false => simp only [step_read, Function.update_of_ne hy]

/-- A transaction with no outgoing edge can be moved to the end. -/
private theorem peel (v : ℕ) : ∀ Y : Schedule, Ok Y → ¬ Out Y v → ∀ s,
    (exec s Y).env =
      (exec s (Y.filter (fun b => b.1 != v) ++ Y.filter fun b => b.1 == v)).env := by
  intro Y
  induction Y with
  | nil => intro _ _ s; rfl
  | cons a Y ih =>
    intro hok hout s
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hok
    obtain ⟨t, x, w⟩ := a
    have hout' : ¬ Out Y v := fun h => hout (by cases w <;> exact Or.inl h)
    have ih := ih htail hout'
    by_cases ht : t = v
    · subst ht
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
        beq_self_eq_true, ite_true]
      set Z := Y.filter fun b => b.1 != t with hZ
      set V := Y.filter fun b => b.1 == t with hV
      have hZt : ∀ b ∈ Z, b.1 ≠ t := fun b hb => by simpa using (List.mem_filter.mp hb).2
      have hVt : ∀ b ∈ V, b.1 = t := fun b hb => by simpa using (List.mem_filter.mp hb).2
      have hZY : ∀ b ∈ Z, b ∈ Y := fun b hb => (List.mem_filter.mp hb).1
      have hVY : ∀ b ∈ V, b ∈ Y := fun b hb => (List.mem_filter.mp hb).1
      cases w with
      | true =>
        have hVx : ∀ b ∈ V, b.2.1 ≠ x := fun b hb => hhead b (hVY b hb) (hVt b hb).symm rfl
        have hw : ∀ b ∈ Y, b.2 ≠ (x, true) := by
          intro b hb e
          by_cases hbt : b.1 = t
          · exact hhead b hb hbt.symm rfl (by rw [e])
          · exact hout (Or.inr ⟨rfl, Or.inl ⟨b, hb, hbt, e⟩⟩)
        have hlive : ¬ (Live Y).1 x := fun h => hout (Or.inr ⟨rfl, Or.inr h⟩)
        rw [exec_append, exec_cons, exec_cons, step_write, step_write]
        obtain ⟨hl, hc⟩ := exec_other Z s hZt
        rw [hl, hc]
        set val := Value.app t (s.cnt t) (s.log t) with hval
        funext z
        by_cases hz : z = x
        · subst hz
          rw [exec_env_of_not_write Y _ hw, exec_env_of_not_write V _ fun b hb => hw b (hVY b hb)]
          simp
        · let s₂ : St := ⟨s.env, s.log, Function.update s.cnt t (s.cnt t + 1)⟩
          have h₁ : (exec ⟨Function.update s.env x val, s.log,
              Function.update s.cnt t (s.cnt t + 1)⟩ Y).env z = (exec s₂ Y).env z :=
            exec_agree Y ⟨Function.update s.env x val, s.log, _⟩ s₂ rfl (fun _ _ => rfl)
              (fun y hy => Function.update_of_ne (fun e : y = x => hlive (e ▸ hy)) _ _) z
              fun _ => Function.update_of_ne hz _ _
          rw [h₁, ih s₂, exec_append]
          have h₂ := exec_untouched val V ⟨(exec s Z).env, (exec s Z).log,
            Function.update (exec s Z).cnt t (s.cnt t + 1)⟩ hVx z hz
          rw [h₂]
          have h₃ : Same t (exec s₂ Z) (exec s Z) := by
            refine Same.exec Z ⟨rfl, fun u hu => ⟨rfl, ?_⟩⟩ hZt
            exact Function.update_of_ne hu _ _
          obtain ⟨h₄, h₅⟩ := exec_other Z s₂ hZt
          refine congrFun (exec_own (s' := ⟨(exec s Z).env, (exec s Z).log,
            Function.update (exec s Z).cnt t (s.cnt t + 1)⟩) V hVt h₃.1 ?_ ?_) z
          · rw [h₄, hl]
          · rw [h₅]; simp [s₂]
      | false =>
        rw [exec_append, exec_cons, exec_cons, step_read, step_read, ih, exec_append]
        obtain ⟨hl, hc⟩ := exec_other Z s hZt
        have h₃ : Same t (exec ⟨s.env, Function.update s.log t (s.log t ++ [s.env x]),
            Function.update s.cnt t (s.cnt t + 1)⟩ Z) (exec s Z) := by
          refine Same.exec Z ⟨rfl, fun u hu => ⟨?_, ?_⟩⟩ hZt <;>
            exact Function.update_of_ne hu _ _
        obtain ⟨h₄, h₅⟩ := exec_other Z ⟨s.env, Function.update s.log t (s.log t ++ [s.env x]),
            Function.update s.cnt t (s.cnt t + 1)⟩ hZt
        by_cases hu : ∃ b ∈ Y, b.1 = t ∧ b.2.2 = true
        · have hw : ∀ b ∈ Z, b.2 ≠ (x, true) := fun b hb e =>
            hout (Or.inr ⟨rfl, ⟨b, hZY b hb, hZt b hb, e⟩, hu⟩)
          refine exec_own V hVt h₃.1 ?_ ?_
          · rw [h₄, hl, exec_env_of_not_write Z s hw]; simp
          · rw [h₅, hc]; simp
        · have hr : ∀ b ∈ V, b.2.2 = false := fun b hb => by
            by_contra h
            exact hu ⟨b, hVY b hb, hVt b hb, by simpa using h⟩
          rw [exec_reads hr, exec_reads hr, h₃.1]
    · have h₁ : ((t, x, w) :: Y).filter (fun b => b.1 != v) =
          (t, x, w) :: Y.filter fun b => b.1 != v := by simp [ht]
      have h₂ : ((t, x, w) :: Y).filter (fun b => b.1 == v) = Y.filter fun b => b.1 == v := by
        simp [ht]
      rw [h₁, h₂, List.cons_append, exec_cons, exec_cons, ih]

/-- Without a sink-free set of transactions, the schedule is serializable. -/
private theorem serial_of_sinks {W : Schedule} (hok : Ok W) : ∀ (m : ℕ) (A : List ℕ),
    A.length = m → A.Nodup →
    (∀ B : List ℕ, B ≠ [] → B ⊆ A → ∃ v ∈ B, ¬ Out (W.filter fun b => decide (b.1 ∈ B)) v) →
    ∃ π : List ℕ, π.Perm A ∧
      (exec start (W.filter fun b => decide (b.1 ∈ A))).env = (exec start (serial W π)).env := by
  intro m
  induction m with
  | zero =>
    intro A hA _ _
    obtain rfl := List.eq_nil_of_length_eq_zero hA
    exact ⟨[], List.Perm.refl _, by simp [serial]⟩
  | succ m ih =>
    intro A hA hnd hsink
    have hne : A ≠ [] := by rintro rfl; simp at hA
    obtain ⟨v, hv, hout⟩ := hsink A hne fun _ h => h
    obtain ⟨π, hπ, he⟩ := ih (A.erase v) (by rw [List.length_erase_of_mem hv]; omega)
      (hnd.erase v) fun B hB hBA => hsink B hB fun b hb => List.mem_of_mem_erase (hBA hb)
    refine ⟨π ++ [v], ?_, ?_⟩
    · exact ((hπ.append_right [v]).trans List.perm_append_comm).trans
        (List.perm_cons_erase hv).symm
    · rw [peel v _ (hok.filter _) hout]
      have h₁ : (W.filter fun b => decide (b.1 ∈ A)).filter (fun b => b.1 != v) =
          W.filter fun b => decide (b.1 ∈ A.erase v) := by
        rw [List.filter_filter]
        refine List.filter_congr fun b _ => ?_
        simp only [hnd.mem_erase_iff, bne, Bool.decide_and, decide_not, Bool.beq_eq_decide_eq]
      have h₂ : (W.filter fun b => decide (b.1 ∈ A)).filter (fun b => b.1 == v) =
          W.filter fun b => b.1 == v := by
        rw [List.filter_filter]
        refine List.filter_congr fun b _ => ?_
        by_cases hb : b.1 = v <;> simp [hb, hv]
      have h₃ : serial W (π ++ [v]) = serial W π ++ W.filter fun b => b.1 == v := by
        simp [serial]
      rw [h₁, h₂, h₃, exec_append, exec_append]
      have hπv : v ∉ π := fun h => (hnd.mem_erase_iff.mp (hπ.subset h)).1 rfl
      obtain ⟨h₄, h₅⟩ := exec_other (v := v)
        (W.filter fun b => decide (b.1 ∈ A.erase v)) start fun b hb e => by
          have := (List.mem_filter.mp hb).2
          rw [e, decide_eq_true_eq, hnd.mem_erase_iff] at this
          exact this.1 rfl
      obtain ⟨h₆, h₇⟩ := exec_other (v := v) (serial W π) start fun b hb e => by
        obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
        have := (List.mem_filter.mp hb).2
        rw [beq_iff_eq, e] at this
        exact hπv (this ▸ hu)
      exact exec_own _ (fun b hb => by simpa using (List.mem_filter.mp hb).2) he
        (h₄.trans h₆.symm) (h₅.trans h₇.symm)

/-! ### The last transaction of an equivalent serial schedule -/

private theorem Out.split {v : ℕ} : ∀ {W : Schedule}, Out W v → ∃ X x w Y, W = X ++ (v, x, w) :: Y ∧
    (w = true ∧ ((∃ b ∈ Y, b.1 ≠ v ∧ b.2 = (x, true)) ∨ (Live Y).1 x) ∨
      w = false ∧ (∃ b ∈ Y, b.1 ≠ v ∧ b.2 = (x, true)) ∧ ∃ b ∈ Y, b.1 = v ∧ b.2.2 = true) := by
  intro W
  induction W with
  | nil => exact False.elim
  | cons a W ih =>
    obtain ⟨t, x, w⟩ := a
    intro h
    cases w with
    | true =>
      rcases h with h | ⟨rfl, h⟩
      · obtain ⟨X, x', w', Y, rfl, h'⟩ := ih h
        exact ⟨_ :: X, x', w', Y, rfl, h'⟩
      · exact ⟨[], x, true, W, rfl, Or.inl ⟨rfl, h⟩⟩
    | false =>
      rcases h with h | ⟨rfl, h⟩
      · obtain ⟨X, x', w', Y, rfl, h'⟩ := ih h
        exact ⟨_ :: X, x', w', Y, rfl, h'⟩
      · exact ⟨[], x, false, W, rfl, Or.inr ⟨rfl, h⟩⟩

private theorem exec_env_writer {x : ℕ} : ∀ (Y : Schedule) (s : St), (∃ b ∈ Y, b.2 = (x, true)) →
    ∃ b ∈ Y, b.2 = (x, true) ∧ ∃ k args, (exec s Y).env x = .app b.1 k args := by
  intro Y
  induction Y with
  | nil => intro s h; simp at h
  | cons a Y ih =>
    intro s h
    by_cases hY : ∃ b ∈ Y, b.2 = (x, true)
    · obtain ⟨b, hb, hbx, k, args, he⟩ := ih (step s a) hY
      exact ⟨b, List.mem_cons_of_mem _ hb, hbx, k, args, he⟩
    · obtain ⟨b, hb, hbx⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨t, y, w⟩ := b
        obtain ⟨rfl, rfl⟩ : y = x ∧ w = true := by simpa using hbx
        refine ⟨_, List.mem_cons_self, rfl, s.cnt t, s.log t, ?_⟩
        rw [exec_cons, exec_env_of_not_write Y _ fun b hb e => hY ⟨b, hb, e⟩, step_write]
        simp
      · exact absurd ⟨b, hb, hbx⟩ hY

/-- The value contains one written by `v`. -/
private inductive Has (v : ℕ) : Value → Prop
  | here (k : ℕ) (args : List Value) : Has v (.app v k args)
  | there (t k : ℕ) (args : List Value) (a : Value) : a ∈ args → Has v a → Has v (.app t k args)

/-- The value was computed from one written by `v`. -/
private def Uses (v : ℕ) (u : Value) : Prop :=
  ∃ t k args, u = .app t k args ∧ ∃ a ∈ args, Has v a

private theorem Uses.has {v : ℕ} {u : Value} (h : Uses v u) : Has v u := by
  obtain ⟨t, k, args, rfl, a, ha, h⟩ := h
  exact .there t k args a ha h

private theorem uses_of_live {v : ℕ} : ∀ (Y : Schedule) (s : St),
    ((∃ x, (Live Y).1 x ∧ Has v (s.env x)) ∨ ∃ t, (Live Y).2 t ∧ ∃ a ∈ s.log t, Has v a) →
      ∃ z, Uses v ((exec s Y).env z) := by
  intro Y
  induction Y with
  | nil => rintro s (⟨x, h, -⟩ | ⟨t, h, -⟩) <;> exact h.elim
  | cons b Y ih =>
    obtain ⟨t, y, w⟩ := b
    intro s h
    rw [exec_cons]
    cases w with
    | true =>
      rw [step_write]
      rcases h with ⟨x, ⟨hxy, hx⟩, hv⟩ | ⟨u, hu | ⟨rfl, hu⟩, a, ha, hv⟩
      · exact ih _ (Or.inl ⟨x, hx, by simpa [Function.update_of_ne hxy] using hv⟩)
      · exact ih _ (Or.inr ⟨u, hu, a, ha, hv⟩)
      · have huse : Uses v (.app u (s.cnt u) (s.log u)) := ⟨u, _, _, rfl, a, ha, hv⟩
        by_cases hy : (Live Y).1 y
        · exact ih _ (Or.inl ⟨y, hy, by simpa using huse.has⟩)
        · refine ⟨y, ?_⟩
          rw [exec_env_of_not_write Y _ (hu.resolve_left hy)]
          simpa using huse
    | false =>
      rw [step_read]
      rcases h with ⟨x, hx | ⟨rfl, ht⟩, hv⟩ | ⟨u, hu, a, ha, hv⟩
      · exact ih _ (Or.inl ⟨x, hx, hv⟩)
      · exact ih _ (Or.inr ⟨t, ht, s.env x, by simp, hv⟩)
      · refine ih _ (Or.inr ⟨u, hu, a, ?_, hv⟩)
        by_cases hut : u = t
        · subst hut; simp [ha]
        · simpa [Function.update_of_ne hut] using ha

private theorem not_has_of_other {v : ℕ} : ∀ (U : Schedule) (s : St), (∀ b ∈ U, b.1 ≠ v) →
    (∀ x, ¬ Has v (s.env x)) → (∀ t, ∀ a ∈ s.log t, ¬ Has v a) →
      ∀ x, ¬ Has v ((exec s U).env x) := by
  intro U
  induction U with
  | nil => intro s _ h _; exact h
  | cons b U ih =>
    obtain ⟨t, y, w⟩ := b
    intro s hU he hl
    have ht : t ≠ v := hU _ List.mem_cons_self
    have hU' : ∀ b ∈ U, b.1 ≠ v := fun b hb => hU b (List.mem_cons_of_mem _ hb)
    rw [exec_cons]
    cases w with
    | true =>
      refine ih _ hU' (fun x => ?_) hl
      rw [step_write]
      by_cases hx : x = y
      · subst hx
        simp only [Function.update_self]
        intro h
        cases h with
        | here => exact ht rfl
        | there _ _ _ a ha h => exact hl t a ha h
      · simpa [Function.update_of_ne hx] using he x
    | false =>
      refine ih _ hU' he fun u a ha => ?_
      rw [step_read] at ha
      by_cases hu : u = t
      · subst hu
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hl u a ha
        · exact he y
      · exact hl u a (by simpa [Function.update_of_ne hu] using ha)

private theorem not_uses_of_own {v : ℕ} : ∀ (T : Schedule) (s : St), (∀ b ∈ T, b.1 = v) → Ok T →
    (∀ a ∈ s.log v, ¬ Has v a) → (∀ b ∈ T, b.2.2 = false → ¬ Has v (s.env b.2.1)) →
      (∀ z, ¬ Uses v (s.env z)) → ∀ z, ¬ Uses v ((exec s T).env z) := by
  intro T
  induction T with
  | nil => intro s _ _ _ _ h; exact h
  | cons b T ih =>
    obtain ⟨t, y, w⟩ := b
    intro s hT hok hl hr hu
    obtain rfl : t = v := hT _ List.mem_cons_self
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hok
    have hT' : ∀ b ∈ T, b.1 = t := fun b hb => hT b (List.mem_cons_of_mem _ hb)
    have hr' : ∀ b ∈ T, b.2.2 = false → ¬ Has t (s.env b.2.1) :=
      fun b hb => hr b (List.mem_cons_of_mem _ hb)
    rw [exec_cons]
    cases w with
    | true =>
      refine ih _ hT' htail hl (fun b hb hw => ?_) fun z => ?_
      · rw [step_write]
        have : b.2.1 ≠ y := hhead b hb (hT' b hb).symm rfl
        simpa [Function.update_of_ne this] using hr' b hb hw
      · rw [step_write]
        by_cases hz : z = y
        · subst hz
          simp only [Function.update_self]
          rintro ⟨_, _, _, e, a, ha, h⟩
          injection e with _ _ e
          exact hl a (e ▸ ha) h
        · simpa [Function.update_of_ne hz] using hu z
    | false =>
      refine ih _ hT' htail (fun a ha => ?_) hr' hu
      simp only [step_read, Function.update_self, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hl a ha
      · exact hr _ List.mem_cons_self rfl

private theorem exec_log {v : ℕ} : ∀ (X : Schedule) (s : St), ∃ l : List Value,
    (exec s X).log v = s.log v ++ l ∧
      l.length = (X.filter fun b => b.1 == v && !b.2.2).length := by
  intro X
  induction X with
  | nil => intro s; exact ⟨[], by simp [exec_nil], rfl⟩
  | cons b X ih =>
    obtain ⟨t, y, w⟩ := b
    intro s
    obtain ⟨l, hl, hn⟩ := ih (step s (t, y, w))
    rw [exec_cons]
    cases w with
    | true => exact ⟨l, hl, by simpa using hn⟩
    | false =>
      by_cases ht : t = v
      · subst ht
        refine ⟨s.env y :: l, ?_, by simp [hn]⟩
        rw [hl, step_read]
        simp
      · refine ⟨l, ?_, by simpa [ht] using hn⟩
        rw [hl, step_read]
        simp [Function.update_of_ne (Ne.symm ht)]

section Last

variable {W U : Schedule} {v : ℕ} (hok : Ok W) (hU : ∀ b ∈ U, b.1 ≠ v)
  (he : (exec start W).env = (exec start (U ++ W.filter fun b => b.1 == v)).env)

include hok he

/-- Nobody overwrites the last transaction. -/
private theorem last_write {X Y : Schedule} {x : ℕ} (hW : W = X ++ (v, x, true) :: Y) :
    ∀ b ∈ Y, b.2 ≠ (x, true) := by
  intro b hb hbx
  have hx := congrFun he x
  obtain ⟨c, hc, hcx, k, args, h₁⟩ := exec_env_writer Y (exec (exec start X) [(v, x, true)])
    ⟨b, hb, hbx⟩
  have hT : ∃ b ∈ W.filter (fun b => b.1 == v), b.2 = (x, true) :=
    ⟨(v, x, true), by simp [hW], rfl⟩
  obtain ⟨d, hd, hdx, k', args', h₂⟩ := exec_env_writer _ (exec start U) hT
  have e : exec start W = exec (exec (exec start X) [(v, x, true)]) Y := by
    rw [hW, exec_append, exec_cons]; rfl
  rw [e, h₁, exec_append, h₂] at hx
  injection hx with hcd
  have hdv : d.1 = v := by simpa using (List.mem_filter.mp hd).2
  subst hW
  have := (List.pairwise_cons.mp (List.pairwise_append.mp hok).2.1).1 c hc
    (by rw [hcd, hdv]) rfl
  exact this (by rw [hcx])

include hU in
/-- Every value that the last transaction reads before a write is the one left by the other
transactions. -/
private theorem last_read {X Y₁ Y₂ : Schedule} {x y : ℕ}
    (hW : W = X ++ (v, x, false) :: (Y₁ ++ (v, y, true) :: Y₂)) :
    (exec start X).env x = (exec start U).env x := by
  have hy := congrFun he y
  have hw := last_write hok he (X := X ++ (v, x, false) :: Y₁) (Y := Y₂) (x := y)
    (by simp [hW])
  have hvx : ∀ b ∈ X.filter (fun b => b.1 == v), b.2 ≠ (x, true) := by
    intro b hb e
    obtain ⟨hb, hbv⟩ := List.mem_filter.mp hb
    subst hW
    exact (List.pairwise_append.mp hok).2.2 b hb (v, x, false) List.mem_cons_self
      (by simpa using hbv) (by rw [e]) (by rw [e])
  have run : ∀ (s : St) (P Q R : Schedule), (∀ b ∈ R, b.2 ≠ (y, true)) → s.log v = [] →
      ∃ k l₁ l₂, (exec s (P ++ (v, x, false) :: (Q ++ (v, y, true) :: R))).env y =
        .app v k (l₁ ++ (exec s P).env x :: l₂) ∧
          l₁.length = (P.filter fun b => b.1 == v && !b.2.2).length := by
    intro s P Q R hR hs
    obtain ⟨l₁, h₁, hn⟩ := exec_log (v := v) P s
    rw [exec_append, exec_cons, exec_append, exec_cons, exec_env_of_not_write R _ hR]
    obtain ⟨l₂, h₂, -⟩ := exec_log (v := v) Q (step (exec s P) (v, x, false))
    refine ⟨(exec (step (exec s P) (v, x, false)) Q).cnt v, l₁, l₂, ?_, hn⟩
    rw [step_write]
    simp only [Function.update_self]
    rw [h₂, step_read]
    simp [h₁, hs]
  obtain ⟨k, l₁, l₂, h₁, n₁⟩ := run start X Y₁ Y₂ hw rfl
  obtain ⟨k', l₁', l₂', h₂, n₂⟩ := run (exec start U) (X.filter fun b => b.1 == v)
    (Y₁.filter fun b => b.1 == v) (Y₂.filter fun b => b.1 == v)
    (fun b hb => hw b (List.mem_filter.mp hb).1) (exec_other U start hU).1
  have hT : W.filter (fun b => b.1 == v) = X.filter (fun b => b.1 == v) ++
      (v, x, false) :: (Y₁.filter (fun b => b.1 == v) ++
        (v, y, true) :: Y₂.filter fun b => b.1 == v) := by simp [hW]
  rw [hW, h₁, ← hW, hT, exec_append, h₂] at hy
  injection hy with _ _ hy
  have hlen : l₁.length = l₁'.length := by
    rw [n₁, n₂, List.filter_filter]
    congr 1
    refine List.filter_congr fun b _ => ?_
    cases b.1 == v <;> simp
  have := List.append_inj_right hy hlen
  rw [List.cons.injEq] at this
  rw [this.1, exec_env_of_not_write _ _ hvx]

include hU in
/-- The last transaction has no outgoing edge, unless another transaction writes an entity
between its read and its write. -/
private theorem last_not_out
    (hUW : ∀ x, (∃ b ∈ W, b.1 ≠ v ∧ b.2 = (x, true)) → ∃ b ∈ U, b.2 = (x, true))
    (hsand : ∀ q x, q ≠ v → ¬ List.Sublist [(v, x, false), (q, x, true), (v, x, true)] W) :
    ¬ Out W v := by
  intro h
  obtain ⟨X, x, w, Y, hW,
    ⟨rfl, ⟨b, hb, -, hbx⟩ | hlive⟩ | ⟨rfl, ⟨b, hb, hbv, hbx⟩, c, hc, hcv, hcw⟩⟩ := h.split
  · exact last_write hok he hW b hb hbx
  · have e : exec start W = exec (step (exec start X) (v, x, true)) Y := by
      rw [hW, exec_append, exec_cons]
    obtain ⟨z, hz⟩ := uses_of_live (v := v) Y (step (exec start X) (v, x, true))
      (Or.inl ⟨x, hlive, by simpa [step_write] using Has.here _ _⟩)
    rw [← e, he, exec_append] at hz
    have h₀ : ∀ x, ¬ Has v ((exec start U).env x) :=
      not_has_of_other U start hU (fun x h => by cases h) fun t a ha => by simp [start] at ha
    refine not_uses_of_own _ _ (fun b hb => by simpa using (List.mem_filter.mp hb).2)
      (hok.filter _) ?_ (fun b _ _ => h₀ _) (fun z h => h₀ z h.has) z hz
    rw [(exec_other U start hU).1]
    simp [start]
  · obtain ⟨t, y, w⟩ := c
    obtain ⟨rfl, rfl⟩ : t = v ∧ w = true := ⟨hcv, hcw⟩
    obtain ⟨q, x', w'⟩ := b
    obtain ⟨rfl, rfl⟩ : x' = x ∧ w' = true := by simpa using hbx
    obtain ⟨Y₁, Y₂, rfl⟩ := List.append_of_mem hc
    have hr := last_read hok hU he hW
    have hvx : ∀ b ∈ W, b.1 = t → b.2 ≠ (x', true) := by
      intro d hd hdv e
      obtain ⟨t', x'', w''⟩ := d
      obtain rfl : t' = t := hdv
      obtain ⟨rfl, rfl⟩ : x'' = x' ∧ w'' = true := by simpa using e
      rw [hW, List.mem_append, List.mem_cons] at hd
      rcases hd with hd | hd | hd
      · subst hW
        exact (List.pairwise_append.mp hok).2.2 _ hd _ List.mem_cons_self rfl rfl rfl
      · simp at hd
      · generalize Y₁ ++ (t', y, true) :: Y₂ = Y at hW hb hd
        obtain ⟨Y₃, Y₄, rfl⟩ := List.append_of_mem hd
        rcases List.mem_append.mp hb with hb | hb
        · refine hsand q x'' hbv ?_
          rw [hW]
          refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
          refine List.Sublist.cons_cons _ ?_
          exact List.Sublist.append (List.singleton_sublist.mpr hb)
            (List.singleton_sublist.mpr List.mem_cons_self)
        · rcases List.mem_cons.mp hb with hb | hb
          · exact hbv (congrArg Prod.fst hb)
          · exact last_write hok he (X := X ++ (t', x'', false) :: Y₃) (by simp [hW]) _ hb rfl
    have hx := congrFun he x'
    rw [exec_append, exec_env_of_not_write _ (exec start U)
      fun d hd => hvx d (List.mem_filter.mp hd).1 (by simpa using (List.mem_filter.mp hd).2),
      ← hr] at hx
    have e : exec start W =
        exec (step (exec start X) (t, x', false)) (Y₁ ++ (t, y, true) :: Y₂) := by
      rw [hW, exec_append, exec_cons]
    obtain ⟨d, hd, hdx, k, args, h₁⟩ := exec_env_writer _ (step (exec start X) (t, x', false))
      ⟨_, hb, rfl⟩
    rw [e, h₁] at hx
    by_cases hX : ∃ b ∈ X, b.2 = (x', true)
    · obtain ⟨f, hf, hfx, k', args', h₂⟩ := exec_env_writer X start hX
      rw [h₂] at hx
      injection hx with hdf
      subst hW
      exact (List.pairwise_append.mp hok).2.2 f hf d (List.mem_cons_of_mem _ hd) hdf.symm
        (by rw [hfx]) (by rw [hdx, hfx])
    · rw [exec_env_of_not_write X _ fun b hb e => hX ⟨b, hb, e⟩] at hx
      cases hx

end Last

/-! ### Subsets of transactions and renaming -/

/-- Rename the transaction of a step. -/
private def ren (r : ℕ → ℕ) (a : Ev) : Ev := (r a.1, a.2)

private theorem Live.ren (r : ℕ → ℕ) : ∀ Y : Schedule,
    (∀ x, (Live Y).1 x → (Live (Y.map (ren r))).1 x) ∧
      ∀ t, (Live Y).2 t → (Live (Y.map (ren r))).2 (r t) := by
  intro Y
  induction Y with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons a Y ih =>
    obtain ⟨t, y, w⟩ := a
    obtain ⟨h₁, h₂⟩ := ih
    cases w with
    | true =>
      refine ⟨fun x h => ⟨h.1, h₁ x h.2⟩, ?_⟩
      rintro u (h | ⟨rfl, h | h⟩)
      · exact Or.inl (h₂ u h)
      · exact Or.inr ⟨rfl, Or.inl (h₁ y h)⟩
      · refine Or.inr ⟨rfl, Or.inr fun b hb => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        exact h c hc
    | false =>
      refine ⟨?_, fun u h => h₂ u h⟩
      rintro x (h | ⟨rfl, h⟩)
      · exact Or.inl (h₁ x h)
      · exact Or.inr ⟨rfl, h₂ t h⟩

private theorem Out.ren {r : ℕ → ℕ} {v : ℕ} : ∀ {Y : Schedule},
    (∀ a ∈ Y, ∀ b ∈ Y, r a.1 = r b.1 → a.1 = b.1) → Out Y v →
      Out (Y.map (ren r)) (r v) := by
  intro Y
  induction Y with
  | nil => exact fun _ h => h
  | cons a Y ih =>
    obtain ⟨t, y, w⟩ := a
    intro hr h
    have ih := ih fun a ha b hb => hr a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have other : (∃ b ∈ Y, b.1 ≠ t ∧ b.2 = (y, true)) →
        ∃ b ∈ Y.map (ScheduleNotOutputBySafeLockingPolicy.ren r), b.1 ≠ r t ∧ b.2 = (y, true) := by
      rintro ⟨b, hb, hbt, hby⟩
      exact ⟨_, List.mem_map_of_mem hb, fun e =>
        hbt (hr b (List.mem_cons_of_mem _ hb) _ List.mem_cons_self e), hby⟩
    cases w with
    | true =>
      rcases h with h | ⟨rfl, h | h⟩
      · exact Or.inl (ih h)
      · exact Or.inr ⟨rfl, Or.inl (other h)⟩
      · exact Or.inr ⟨rfl, Or.inr ((Live.ren r Y).1 y h)⟩
    | false =>
      rcases h with h | ⟨rfl, h, b, hb, hbt, hbw⟩
      · exact Or.inl (ih h)
      · exact Or.inr ⟨rfl, other h, _, List.mem_map_of_mem hb, congrArg r hbt, hbw⟩

private theorem Ok.filter {Y : Schedule} (h : Ok Y) (q : Ev → Bool) : Ok (Y.filter q) :=
  List.Pairwise.filter q h

private theorem Ok.ren {r : ℕ → ℕ} {Y : Schedule} (h : Ok Y)
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, r a.1 = r b.1 → a.1 = b.1) : Ok (Y.map (ren r)) := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ h)
  exact fun ha hb h e => h (hr _ ha _ hb e)

private theorem not_serializable {W : Schedule} {n : ℕ} (hn : ∀ a ∈ W, a.1 < n) (h₀ : 0 < n)
    (hlast : ∀ v < n, ∀ U : Schedule, (∀ b ∈ U, b.1 ≠ v) →
      (∀ x, (∃ b ∈ W, b.1 ≠ v ∧ b.2 = (x, true)) → ∃ b ∈ U, b.2 = (x, true)) →
        (exec start W).env ≠ (exec start (U ++ W.filter fun b => b.1 == v)).env) :
    ¬ IsSerializable n W := by
  rintro ⟨π, hπ, h⟩
  have hne : π ≠ [] := by
    rintro rfl
    have := hπ.length_eq
    simp at this
    omega
  obtain ⟨ρ, v, rfl⟩ : ∃ ρ v, π = ρ ++ [v] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  have hnd : (ρ ++ [v]).Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hv : v ∉ ρ := fun hv => (List.nodup_append.mp hnd).2.2 v hv v (by simp) rfl
  refine hlast v (List.mem_range.mp (hπ.subset (by simp))) (serial W ρ) ?_ ?_ ?_
  · intro b hb e
    obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
    have := (List.mem_filter.mp hb).2
    rw [beq_iff_eq, e] at this
    exact hv (this ▸ hu)
  · rintro x ⟨b, hb, hbv, hbx⟩
    have : b.1 ∈ ρ ++ [v] := hπ.symm.subset (List.mem_range.mpr (hn b hb))
    have : b.1 ∈ ρ := by simpa [hbv] using this
    exact ⟨b, List.mem_flatMap.mpr ⟨b.1, this, List.mem_filter.mpr ⟨hb, by simp⟩⟩, hbx⟩
  · funext x
    have := h x
    rw [finalValue_eq, finalValue_eq] at this
    simpa [serial] using this

/-- The subschedule on the transactions of `B`, renamed to their positions in `B`. -/
private def restrict (S : Schedule) (B : List ℕ) : Schedule :=
  (S.filter fun a => decide (a.1 ∈ B)).map (ren fun t => B.idxOf t)

private theorem restrict_inj {S : Schedule} {B : List ℕ} :
    ∀ a ∈ S.filter (fun a => decide (a.1 ∈ B)), ∀ b ∈ S.filter fun a => decide (a.1 ∈ B),
      B.idxOf a.1 = B.idxOf b.1 → a.1 = b.1 := fun a ha _ _ h =>
  (List.idxOf_inj (by simpa using (List.mem_filter.mp ha).2)).mp h

private theorem restrict_lt {S : Schedule} {B : List ℕ} : ∀ a ∈ restrict S B, a.1 < B.length := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact List.idxOf_lt_length_iff.mpr (by simpa using (List.mem_filter.mp hb).2)

private theorem sublist_three {W : Schedule} {a b c : Ev} (h : List.Sublist [a, b, c] W) :
    ∃ X Y Z T, W = X ++ a :: (Y ++ b :: (Z ++ c :: T)) := by
  obtain ⟨r₁, r₂, rfl, ha, h₂⟩ := List.cons_sublist_iff.mp h
  obtain ⟨r₃, r₄, rfl, hb, h₃⟩ := List.cons_sublist_iff.mp h₂
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem ha
  obtain ⟨Y', Z, rfl⟩ := List.append_of_mem hb
  obtain ⟨Z', T, rfl⟩ := List.append_of_mem (h₃.subset List.mem_cons_self)
  exact ⟨X, Y ++ Y', Z ++ Z', T, by simp⟩

/-- A sandwich of a write by another transaction on the same entity `x` between a read and a
write of `x` by the same transaction makes the pair of transactions non-serializable. -/
private theorem not_serializable_sandwich {S : Schedule} (hok : Ok S) {v q x : ℕ} (hq : q ≠ v)
    (h : List.Sublist [(v, x, false), (q, x, true), (v, x, true)] S) :
    ¬ IsSerializable [v, q].length (restrict S [v, q]) := by
  have hok' : Ok (restrict S [v, q]) := (Ok.filter hok _).ren restrict_inj
  have h' : List.Sublist [(0, x, false), (1, x, true), (0, x, true)] (restrict S [v, q]) := by
    have := (h.filter fun a => decide (a.1 ∈ [v, q])).map (ren fun t => [v, q].idxOf t)
    simpa [restrict, ren, List.idxOf_cons, hq, Ne.symm hq, cond_eq_ite] using this
  have hlt := restrict_lt (S := S) (B := [v, q])
  refine not_serializable hlt (by simp) fun u hu U hU hUW he => ?_
  obtain ⟨X, Y, Z, T, hW⟩ := sublist_three h'
  have hu : u = 0 ∨ u = 1 := by simp at hu; omega
  rcases hu with rfl | rfl
  · have hr := last_read hok' hU he (X := X) (Y₁ := Y ++ (1, x, true) :: Z) (Y₂ := T) (x := x)
      (y := x) (by simp [hW])
    obtain ⟨b, -, -, k, args, hb⟩ := exec_env_writer U start
      (hUW x ⟨(1, x, true), by simp [hW], by simp, rfl⟩)
    have hX : ∀ d ∈ X, d.2 ≠ (x, true) := by
      intro d hd e
      have hd' : d.1 < 2 := hlt d (by simp [hW, hd])
      have hp := (List.pairwise_append.mp (hW ▸ hok')).2.2 d hd
      have : d.1 = 0 ∨ d.1 = 1 := by omega
      rcases this with h | h
      · exact hp (0, x, false) (by simp) h (by rw [e]) (by rw [e])
      · exact hp (1, x, true) (by simp) h (by rw [e]) (by rw [e])
    rw [exec_env_of_not_write X _ hX, hb] at hr
    cases hr
  · exact last_write hok' he (X := X ++ (0, x, false) :: Y) (Y := Z ++ (0, x, true) :: T) (x := x)
      (by simp [hW]) (0, x, true) (by simp) rfl

/-- A nonempty certificate `A` implies that the full schedule `S` has a non-serializable
subschedule (not necessarily a subset of `A`). -/
private theorem exists_not_serializable {S : Schedule} (hok : Ok S) {A : List ℕ} (hA : A ≠ [])
    (hout : ∀ v ∈ A, Out (S.filter fun a => decide (a.1 ∈ A)) v) :
    ∃ B : List ℕ, B.Nodup ∧ (∀ v ∈ B, ∃ a ∈ S, a.1 = v) ∧
      ¬ IsSerializable B.length (restrict S B) := by
  by_cases hs : ∃ v q x, q ≠ v ∧ List.Sublist [(v, x, false), (q, x, true), (v, x, true)] S
  · obtain ⟨v, q, x, hq, h⟩ := hs
    refine ⟨[v, q], by simpa using Ne.symm hq, ?_, not_serializable_sandwich hok hq h⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, h.subset List.mem_cons_self, rfl⟩
    · obtain rfl := List.mem_singleton.mp hu
      exact ⟨_, h.subset (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  · have hAB : (S.filter fun a => decide (a.1 ∈ A)) = S.filter fun a => decide (a.1 ∈ A.dedup) := by
      simp only [List.mem_dedup]
    rw [hAB] at hout
    refine ⟨A.dedup, A.nodup_dedup, fun v hv => ?_, ?_⟩
    · obtain ⟨X, x, w, Y, h, -⟩ := (hout v (List.mem_dedup.mp hv)).split
      exact ⟨(v, x, w), (List.mem_filter.mp (h ▸ by simp :
        (v, x, w) ∈ S.filter fun a => decide (a.1 ∈ A.dedup))).1, rfl⟩
    · refine not_serializable restrict_lt ?_ fun v hv U hU hUW he => ?_
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA
        exact List.length_pos_of_mem (List.mem_dedup.mpr ha)
      · have hv' : A.dedup.idxOf A.dedup[v] = v := A.nodup_dedup.idxOf_getElem v hv
        have h := (hout A.dedup[v] (List.mem_dedup.mp (List.getElem_mem hv))).ren
          (r := fun t => A.dedup.idxOf t) restrict_inj
        simp only [hv'] at h
        refine last_not_out ((Ok.filter hok _).ren restrict_inj) hU he hUW ?_ h
        intro q x hq hsub
        obtain ⟨l, hl, e⟩ := List.sublist_map_iff.mp hsub
        match l, e, hl with
        | [], e, _ => simp at e
        | [_], e, _ => simp at e
        | [_, _], e, _ => simp at e
        | _ :: _ :: _ :: _ :: _, e, _ => simp at e
        | [a, b, c], e, hl =>
          obtain ⟨a₁, a₂⟩ := a
          obtain ⟨b₁, b₂⟩ := b
          obtain ⟨c₁, c₂⟩ := c
          simp only [List.map_cons, List.map_nil, ren, List.cons.injEq, Prod.mk.injEq,
            and_true] at e
          obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩, hc, rfl⟩ := e
          have hac : a₁ = c₁ := restrict_inj (a₁, x, false) (hl.subset (by simp)) (c₁, x, true)
            (hl.subset (by simp)) (ha.symm.trans hc)
          subst hac
          refine hs ⟨a₁, b₁, x, ?_, hl.trans List.filter_sublist⟩
          rintro rfl
          exact hq (hb.trans ha.symm)

/-! ### Schedules as lists of steps tagged with their transactions -/

/-- The steps of transaction `t` in a list of steps tagged with their transactions. -/
private def proj {α : Type} (t : ℕ) (G : List (ℕ × α)) : List α :=
  (G.filter fun e => e.1 == t).map Prod.snd

private theorem proj_nil {α : Type} (t : ℕ) : proj t ([] : List (ℕ × α)) = [] := rfl

private theorem proj_cons {α : Type} (t : ℕ) (e : ℕ × α) (G : List (ℕ × α)) :
    proj t (e :: G) = if e.1 = t then e.2 :: proj t G else proj t G := by
  by_cases h : e.1 = t <;> simp [proj, h]

private theorem proj_append {α : Type} (t : ℕ) (G H : List (ℕ × α)) :
    proj t (G ++ H) = proj t G ++ proj t H := by simp [proj]

private theorem mem_proj {α : Type} {t : ℕ} {s : α} {G : List (ℕ × α)} :
    s ∈ proj t G ↔ (t, s) ∈ G := by simp [proj]

private theorem length_proj {α : Type} (t : ℕ) (G : List (ℕ × α)) :
    (proj t G).length = (G.map Prod.fst).count t := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    rw [proj_cons, List.map_cons, List.count_cons, ← ih]
    by_cases h : e.1 = t <;> simp [h]

private theorem proj_map {α β : Type} (f : α → β) (t : ℕ) (G : List (ℕ × α)) :
    proj t (G.map fun e => (e.1, f e.2)) = (proj t G).map f := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    rw [List.map_cons, proj_cons, proj_cons, ih]
    by_cases h : e.1 = t <;> simp [h]

/-- Lists of steps are merged in any prescribed order of their owners. -/
private theorem exists_merge {α : Type} : ∀ (σ : List ℕ) (L : ℕ → List α),
    (∀ t, σ.count t = (L t).length) →
      ∃ G : List (ℕ × α), G.map Prod.fst = σ ∧ ∀ t, proj t G = L t := by
  intro σ
  induction σ with
  | nil =>
    intro L h
    exact ⟨[], rfl, fun t => (List.eq_nil_of_length_eq_zero (by simpa using (h t).symm)).symm⟩
  | cons t σ ih =>
    intro L h
    obtain ⟨a, r, hr⟩ : ∃ a r, L t = a :: r := by
      have := h t
      cases hL : L t with
      | nil => simp [hL] at this
      | cons a r => exact ⟨a, r, rfl⟩
    obtain ⟨G, hG, hp⟩ := ih (Function.update L t r) fun u => by
      have := h u
      by_cases hu : u = t
      · subst hu; simpa [hr] using this
      · simpa [Function.update_of_ne hu, List.count_cons_of_ne (Ne.symm hu)] using this
    refine ⟨(t, a) :: G, by simp [hG], fun u => ?_⟩
    rw [proj_cons, hp]
    by_cases hu : t = u
    · subst hu; simp [hr]
    · simp [hu, Function.update_of_ne (Ne.symm hu)]

private theorem count_blocks (f : ℕ → ℕ) (t n : ℕ) :
    ((List.range n).flatMap fun u => List.replicate (f u) u).count t =
      if t < n then f t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
    by_cases h : t = n
    · subst h; simp
    · by_cases h' : t < n
      · simp [h', Nat.lt_succ_of_lt h', Ne.symm h]
      · have : ¬ t < n + 1 := by omega
        simp [h', this, Ne.symm h]

private theorem isInterleaving_iff {α : Type} (Ls : List (List α)) (σ : List ℕ) :
    IsInterleaving (Ls.map List.length) σ ↔ ∀ t, σ.count t = (Ls.getD t []).length := by
  have key (t : ℕ) : (if t < (Ls.map List.length).length then
      (Ls.map List.length).getD t 0 else 0) = (Ls.getD t []).length := by
    by_cases h : t < Ls.length
    · simp [h, List.getD_eq_getElem?_getD]
    · simp [h, List.getD_eq_getElem?_getD]
  unfold IsInterleaving
  rw [List.perm_iff_count]
  refine forall_congr' fun t => ?_
  rw [count_blocks, key]

section Locks

variable {LV M : Type}

/-- After the steps `L` the locking variable `v` is held in mode `m`. -/
private def Held (v : LV) (m : M) : List (LockedStep LV M) → Prop
  | [] => False
  | s :: L => s = .lock v m ∧ .unlock v m ∉ L ∨ Held v m L

private theorem holdsAt_iff {v : LV} {m : M} : ∀ (L : List (LockedStep LV M)) (k : ℕ),
    HoldsAt L k v m ↔ Held v m (L.take k) := by
  intro L
  induction L with
  | nil => intro k; simp [HoldsAt, Held]
  | cons s L ih =>
    intro k
    cases k with
    | zero => simp [HoldsAt, Held]
    | succ k =>
      rw [List.take_succ_cons, Held, ← ih]
      constructor
      · rintro ⟨i, hi, hs, hu⟩
        cases i with
        | zero =>
          refine Or.inl ⟨by simpa using hs, fun h => ?_⟩
          obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp h
          rw [List.getElem?_take] at hl
          split at hl
          · exact hu (l + 1) (by omega) (by omega) (by simpa using hl)
          · simp at hl
        | succ i =>
          exact Or.inr ⟨i, by omega, by simpa using hs, fun l h₁ h₂ => by
            simpa using hu (l + 1) (by omega) (by omega)⟩
      · rintro (⟨rfl, hu⟩ | ⟨i, hi, hs, hu⟩)
        · refine ⟨0, by omega, rfl, fun l h₁ h₂ h => hu ?_⟩
          obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
          refine List.mem_iff_getElem?.mpr ⟨l, ?_⟩
          have hlk : l < k := by omega
          simpa [List.getElem?_take, hlk] using h
        · refine ⟨i + 1, by omega, by simpa using hs, fun l h₁ h₂ => ?_⟩
          obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
          simpa using hu l (by omega) (by omega)

private theorem proj_take {α : Type} (t : ℕ) : ∀ (G : List (ℕ × α)) (p : ℕ),
    (proj t G).take (((G.map Prod.fst).take p).count t) = proj t (G.take p) := by
  intro G
  induction G with
  | nil => intro p; simp [proj]
  | cons e G ih =>
    intro p
    cases p with
    | zero => simp [proj]
    | succ p =>
      rw [List.map_cons, List.take_succ_cons, List.take_succ_cons, proj_cons, proj_cons,
        List.count_cons, ← ih]
      by_cases h : e.1 = t <;> simp [h]

private theorem proj_getElem {α : Type} : ∀ (G : List (ℕ × α)) (p : ℕ) (hp : p < G.length),
    (proj G[p].1 G)[((G.map Prod.fst).take p).count G[p].1]? = some G[p].2 := by
  intro G
  induction G with
  | nil => intro p hp; simp at hp
  | cons e G ih =>
    intro p hp
    cases p with
    | zero => simp [proj_cons]
    | succ p =>
      have hp' : p < G.length := by simpa using hp
      have := ih p hp'
      rw [List.getElem_cons_succ, List.map_cons, List.take_succ_cons, proj_cons, List.count_cons]
      by_cases h : e.1 = G[p].1 <;> simpa [h] using this

private theorem filterMap_range {α β : Type} : ∀ (l : List α) (F : ℕ → Option β)
    (g : α → Option β), (∀ p (hp : p < l.length), F p = g l[p]) →
      (List.range l.length).filterMap F = l.filterMap g := by
  intro l
  induction l with
  | nil => intro F g _; rfl
  | cons a l ih =>
    intro F g h
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons,
      List.filterMap_map, ih (F ∘ Nat.succ) g fun p hp => h (p + 1) (by simpa using hp),
      h 0 (by simp)]
    rfl

/-- The action steps of a list of steps tagged with their transactions. -/
private def acts (G : List (ℕ × LockedStep LV M)) : Schedule :=
  G.filterMap fun e => match e.2 with
    | .act a => some (e.1, a.1, a.2)
    | _ => none

private theorem deleteLocks_eq {Ls : List (List (LockedStep LV M))}
    {G : List (ℕ × LockedStep LV M)} (h : ∀ t, proj t G = Ls.getD t []) :
    deleteLocks Ls (G.map Prod.fst) = acts G := by
  unfold deleteLocks acts
  rw [List.length_map]
  refine filterMap_range G _ _ fun p hp => ?_
  have h₁ : (G.map Prod.fst).getD p 0 = G[p].1 := by simp [List.getD_eq_getElem?_getD, hp]
  simp only [h₁, ← h, proj_getElem G p hp]
  cases G[p].2 <;> rfl

private theorem txn_acts (G : List (ℕ × LockedStep LV M)) (t : ℕ) :
    txn (acts G) t = actions (proj t G) := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨u, s⟩ := e
    rw [proj_cons]
    unfold txn acts actions at ih ⊢
    by_cases h : u = t <;> cases s <;> simp [h, ih]

/-- No two transactions hold a common variable in incompatible modes after any prefix. -/
private def Legal (compat : M → M → Prop) (G : List (ℕ × LockedStep LV M)) : Prop :=
  ∀ G₁ G₂, G = G₁ ++ G₂ → ∀ t t', t ≠ t' → ∀ v m m', Held v m (proj t G₁) →
    Held v m' (proj t' G₁) → compat m m'

private theorem isLegal_iff {compat : M → M → Prop} {Ls : List (List (LockedStep LV M))}
    {G : List (ℕ × LockedStep LV M)} (h : ∀ t, proj t G = Ls.getD t []) :
    IsLegal compat Ls (G.map Prod.fst) ↔ Legal compat G := by
  have hc : IsInterleaving (Ls.map List.length) (G.map Prod.fst) :=
    (isInterleaving_iff _ _).mpr fun t => by rw [← length_proj, h]
  simp only [IsLegal, hc, true_and, holdsAt_iff, ← h, proj_take]
  constructor
  · rintro hl G₁ G₂ rfl
    have := hl G₁.length (by simp)
    rwa [List.take_left' rfl] at this
  · intro hl p _
    exact hl _ _ (List.take_append_drop p G).symm

private theorem exists_merged {compat : M → M → Prop} {Ls : List (List (LockedStep LV M))}
    {σ : List ℕ} (h : IsLegal compat Ls σ) : ∃ G : List (ℕ × LockedStep LV M),
      G.map Prod.fst = σ ∧ (∀ t, proj t G = Ls.getD t []) ∧ Legal compat G := by
  obtain ⟨G, rfl, hG⟩ := exists_merge σ (fun t => Ls.getD t []) ((isInterleaving_iff _ _).mp h.1)
  exact ⟨G, rfl, hG, (isLegal_iff hG).mp h⟩

end Locks

/-- The model's assumptions on every transaction, as a condition on the schedule. -/
private theorem ok_of_txnOK {W : Schedule} (h : ∀ t, TxnOK (txn W t)) : Ok W := by
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab he hw => ?_
  have hs : List.Sublist [a.2, b.2] (txn W a.1) := by
    simpa [he, txn] using (hab.filter fun c => c.1 == a.1).map fun c => (c.2.1, c.2.2)
  have hp : (txn W a.1).Pairwise fun c d => c.2 = true → d.1 ≠ c.1 :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => h a.1 ⟨i, hi⟩ ⟨j, hj⟩ hij
  exact List.pairwise_iff_forall_sublist.mp hp hs hw

/-! ### Interval locks -/

/-- A step of an interval-locked transaction: locking or unlocking an interval of clock times, or
the action `a` with clock time `p`. -/
private inductive Tag where
  | lk (m : ℕ × ℕ)
  | ul (m : ℕ × ℕ)
  | ac (p : ℕ) (a : Act)

/-- The step of a locked transaction with one locking variable and intervals as modes. -/
private def Tag.toStep : Tag → LockedStep Unit (ℕ × ℕ)
  | .lk m => .lock () m
  | .ul m => .unlock () m
  | .ac _ a => .act a

/-- Intervals are compatible when they meet. -/
private def Meet (m m' : ℕ × ℕ) : Prop := ∃ k, (m.1 ≤ k ∧ k ≤ m.2) ∧ m'.1 ≤ k ∧ k ≤ m'.2

/-- After the steps `L` the interval `m` is held. -/
private def Holds (m : ℕ × ℕ) (L : List Tag) : Prop := Held () m (L.map Tag.toStep)

private theorem not_holds_nil (m : ℕ × ℕ) : ¬ Holds m [] := id

private theorem holds_cons {m : ℕ × ℕ} {s : Tag} {L : List Tag} :
    Holds m (s :: L) ↔ s = .lk m ∧ .ul m ∉ L ∨ Holds m L := by
  have h₁ : s.toStep = .lock () m ↔ s = .lk m := by cases s <;> simp [Tag.toStep]
  have h₂ : (.unlock () m ∈ L.map Tag.toStep) ↔ .ul m ∈ L := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨a, ha, h⟩
      cases a <;> simp_all [Tag.toStep]
    · exact fun h => ⟨_, h, rfl⟩
  unfold Holds
  rw [List.map_cons, Held, h₁, h₂]

private theorem Holds.mem {m : ℕ × ℕ} : ∀ {L : List Tag}, Holds m L → Tag.lk m ∈ L := by
  intro L
  induction L with
  | nil => exact fun h => (not_holds_nil m h).elim
  | cons s L ih =>
    intro h
    rcases holds_cons.mp h with ⟨rfl, -⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The first clock time of the listed actions, or the final time `E`. -/
private def nxt (E : ℕ) : List (ℕ × Act) → ℕ
  | [] => E
  | q :: _ => q.1

/-- The steps after the clock time `lo`: around each action the interval up to it is exchanged
for the interval up to the next one. -/
private def chain (E : ℕ) : ℕ → List (ℕ × Act) → List Tag
  | lo, [] => [.ul (lo, E)]
  | lo, q :: ps => .lk (q.1, nxt E ps) :: .ac q.1 q.2 :: .ul (lo, q.1) :: chain E q.1 ps

/-- The interval-locked transaction with the actions `ps`. -/
private def full (E : ℕ) (ps : List (ℕ × Act)) : List Tag :=
  .lk (0, 0) :: .lk (0, nxt E ps) :: .ul (0, 0) :: chain E 0 ps

/-- The clock times increase, start after `lo` and stay below `E`. -/
private def Inc (E : ℕ) : ℕ → List (ℕ × Act) → Prop
  | lo, [] => lo < E
  | lo, q :: ps => lo < q.1 ∧ Inc E q.1 ps

private theorem Inc.lt_nxt {E lo : ℕ} {ps : List (ℕ × Act)} (h : Inc E lo ps) :
    lo < nxt E ps := by
  cases ps with
  | nil => exact h
  | cons q ps => exact h.1

private theorem Inc.lt_mem {E : ℕ} : ∀ {ps : List (ℕ × Act)} {lo : ℕ}, Inc E lo ps →
    ∀ q ∈ ps, lo < q.1 := by
  intro ps
  induction ps with
  | nil => intro lo _ q hq; simp at hq
  | cons r ps ih =>
    intro lo h q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact h.1.trans (ih h.2 q hq)

private theorem Inc.nxt_le {E lo : ℕ} {ps : List (ℕ × Act)} (h : Inc E lo ps) :
    ∀ q ∈ ps, nxt E ps ≤ q.1 := by
  cases ps with
  | nil => intro q hq; simp at hq
  | cons r ps =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_rfl
    · exact (h.2.lt_mem q hq).le

private theorem Inc.pairwise {E : ℕ} : ∀ {ps : List (ℕ × Act)} {lo : ℕ}, Inc E lo ps →
    ps.Pairwise fun a b => a.1 < b.1 := by
  intro ps
  induction ps with
  | nil => exact fun _ => List.Pairwise.nil
  | cons q ps ih => exact fun h => List.pairwise_cons.mpr ⟨h.2.lt_mem, ih h.2⟩

/-- The actions of a list of steps, with their clock times. -/
private def timed (L : List Tag) : List (ℕ × Act) :=
  L.filterMap fun s => match s with
    | .ac p a => some (p, a)
    | _ => none

private theorem mem_timed {L : List Tag} {p : ℕ} {a : Act} :
    (p, a) ∈ timed L ↔ Tag.ac p a ∈ L := by
  simp only [timed, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

private theorem timed_chain (E : ℕ) : ∀ (ps : List (ℕ × Act)) (lo : ℕ),
    timed (chain E lo ps) = ps := by
  intro ps
  induction ps with
  | nil => intro lo; rfl
  | cons q ps ih =>
    intro lo
    have := ih q.1
    unfold timed at this ⊢
    simp [chain, this]

private theorem timed_full (E : ℕ) (ps : List (ℕ × Act)) : timed (full E ps) = ps := by
  have := timed_chain E ps 0
  unfold timed at this ⊢
  simp [full, this]

private theorem actions_toStep (L : List Tag) :
    actions (L.map Tag.toStep) = (timed L).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    unfold actions timed at ih ⊢
    cases s <;> simp [Tag.toStep, ih]

private theorem lk_mem_chain {E : ℕ} {m : ℕ × ℕ} : ∀ {ps : List (ℕ × Act)} {lo : ℕ},
    Inc E lo ps → Tag.lk m ∈ chain E lo ps → lo < m.1 := by
  intro ps
  induction ps with
  | nil => intro lo _ h; simp [chain] at h
  | cons q ps ih =>
    intro lo hi h
    simp only [chain, List.mem_cons, Tag.lk.injEq, reduceCtorEq, false_or] at h
    rcases h with rfl | h
    · exact hi.1
    · exact hi.1.trans (ih hi.2 h)

private theorem chain_last {E : ℕ} : ∀ {ps : List (ℕ × Act)} {lo : ℕ} {Q : List Tag} {s : Tag},
    chain E lo ps = Q ++ [s] → ∃ m, s = .ul m := by
  intro ps
  induction ps with
  | nil =>
    intro lo Q s h
    have h : [Tag.ul (lo, E)] = Q ++ [s] := h
    have := congrArg List.getLast? h
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at this
    exact ⟨_, this.symm⟩
  | cons q ps ih =>
    intro lo Q s h
    have hne : chain E q.1 ps ≠ [] := by cases ps <;> simp [chain]
    have hd := (List.dropLast_concat_getLast hne).symm
    obtain ⟨m, hm⟩ := ih hd
    refine ⟨m, ?_⟩
    have := congrArg List.getLast? h
    rw [chain, hd] at this
    simpa [List.getLast?_cons, hm] using this.symm

private theorem full_last {E : ℕ} {ps : List (ℕ × Act)} {Q : List Tag} {s : Tag}
    (h : full E ps = Q ++ [s]) : ∃ m, s = .ul m := by
  have hne : chain E 0 ps ≠ [] := by cases ps <;> simp [chain]
  have hd := (List.dropLast_concat_getLast hne).symm
  obtain ⟨m, hm⟩ := chain_last hd
  refine ⟨m, ?_⟩
  have := congrArg List.getLast? h
  rw [full, hd] at this
  simpa [List.getLast?_cons, hm] using this.symm

private theorem chain_state {E : ℕ} : ∀ {ps : List (ℕ × Act)} {lo : ℕ} {Q R : List Tag},
    Inc E lo ps → chain E lo ps = Q ++ R → R ≠ [] →
      ∃ m, (m = (lo, nxt E ps) ∧ Tag.ul m ∉ Q ∨ Holds m Q) ∧ lo ≤ m.1 ∧
        (∀ p a, Tag.ac p a ∈ Q → p ≤ m.1) ∧
          ∀ q ∈ ps, Tag.ac q.1 q.2 ∉ Q → m.2 ≤ q.1 := by
  intro ps
  induction ps with
  | nil =>
    intro lo Q R hi h hR
    obtain rfl : Q = [] := by
      cases Q with
      | nil => rfl
      | cons s Q =>
        have := congrArg List.length h
        have hl := List.length_pos_of_ne_nil hR
        simp only [chain, List.length_cons, List.length_append, List.length_nil] at this
        omega
    exact ⟨_, Or.inl ⟨rfl, by simp⟩, le_rfl, by simp, by simp⟩
  | cons q ps ih =>
    intro lo Q R hi h hR
    rcases Q with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, Q⟩⟩⟩
    · exact ⟨_, Or.inl ⟨rfl, by simp⟩, le_rfl, by simp, fun r hr _ => hi.nxt_le r hr⟩
    · simp only [chain, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, Or.inl ⟨rfl, by simp⟩, le_rfl, by simp, fun r hr _ => hi.nxt_le r hr⟩
    · simp only [chain, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      refine ⟨(q.1, nxt E ps), Or.inr (holds_cons.mpr (Or.inl ⟨rfl, by simp⟩)), hi.1.le,
        fun p a hp => ?_, fun r hr hrQ => ?_⟩
      · simp only [List.mem_cons, reduceCtorEq, Tag.ac.injEq, List.not_mem_nil, or_false,
          false_or] at hp
        exact hp.1.le
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp at hrQ
        · exact hi.2.nxt_le r hr
    · simp only [chain, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨m, hm, h₁, h₂, h₃⟩ := ih hi.2 h hR
      refine ⟨m, Or.inr ?_, hi.1.le.trans h₁, fun p a hp => ?_, fun r hr hrQ => ?_⟩
      · rcases hm with ⟨rfl, hm⟩ | hm
        · refine holds_cons.mpr (Or.inl ⟨rfl, ?_⟩)
          have : lo ≠ q.1 := hi.1.ne
          simp [hm, Ne.symm this]
        · exact holds_cons.mpr (Or.inr (holds_cons.mpr (Or.inr (holds_cons.mpr (Or.inr hm)))))
      · simp only [List.mem_cons, reduceCtorEq, Tag.ac.injEq, false_or] at hp
        rcases hp with ⟨rfl, -⟩ | hp
        · exact h₁
        · exact h₂ p a hp
      · simp only [List.mem_cons, reduceCtorEq, Tag.ac.injEq, false_or, not_or] at hrQ
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd ⟨rfl, rfl⟩ hrQ.1
        · exact h₃ r hr hrQ.2

/-- A started and unfinished transaction holds an interval between its past and its future
actions. -/
private theorem full_state {E : ℕ} {ps : List (ℕ × Act)} {Q R : List Tag} (hi : Inc E 0 ps)
    (h : full E ps = Q ++ R) (hQ : Q ≠ []) (hR : R ≠ []) :
    ∃ m, Holds m Q ∧ (∀ p a, Tag.ac p a ∈ Q → p ≤ m.1) ∧
      ∀ q ∈ ps, Tag.ac q.1 q.2 ∉ Q → m.2 ≤ q.1 := by
  have h0 : (0, 0) ≠ (0, nxt E ps) := fun e => hi.lt_nxt.ne (congrArg Prod.snd e)
  rcases Q with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, Q⟩⟩⟩
  · exact absurd rfl hQ
  · simp only [full, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨(0, 0), holds_cons.mpr (Or.inl ⟨rfl, by simp⟩), by simp, fun _ _ _ => Nat.zero_le _⟩
  · simp only [full, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨(0, 0), holds_cons.mpr (Or.inl ⟨rfl, by simp⟩), by simp, fun _ _ _ => Nat.zero_le _⟩
  · simp only [full, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    obtain ⟨m, hm, -, h₂, h₃⟩ := chain_state hi h hR
    refine ⟨m, ?_, fun p a hp => h₂ p a (by simpa using hp), fun q hq hqQ =>
      h₃ q hq fun hc => hqQ (by simp [hc])⟩
    rcases hm with ⟨rfl, hm⟩ | hm
    · exact holds_cons.mpr (Or.inr (holds_cons.mpr (Or.inl ⟨rfl, by simp [hm, Ne.symm h0]⟩)))
    · exact holds_cons.mpr (Or.inr (holds_cons.mpr (Or.inr (holds_cons.mpr (Or.inr hm)))))

/-! ### Interval-locked transactions are well formed -/

section Locks

variable {LV M : Type}

/-- What is held after the step `s` when `H` is held before it. -/
private def after (H : LV → M → Prop) (s : LockedStep LV M) (v : LV) (m : M) : Prop :=
  s = .lock v m ∨ H v m ∧ s ≠ .unlock v m

/-- Well-formedness of the remaining steps when `H` is held. -/
private def WF : (LV → M → Prop) → List (LockedStep LV M) → Prop
  | H, [] => ∀ v m, ¬ H v m
  | H, s :: L => (∀ v m, s = .unlock v m → H v m) ∧ (∀ v m, s = .lock v m → ¬ H v m) ∧
      WF (after H s) L

private theorem after_held {H : LV → M → Prop} {s : LockedStep LV M} {v : LV} {m : M}
    {Q : List (LockedStep LV M)} : after H s v m ∧ .unlock v m ∉ Q ∨ Held v m Q ↔
      H v m ∧ .unlock v m ∉ s :: Q ∨ Held v m (s :: Q) := by
  rw [Held, List.mem_cons, after]
  have : s = .unlock v m ↔ .unlock v m = s := eq_comm
  have : ¬ (s = .lock v m ∧ s = .unlock v m) := by rintro ⟨rfl, h⟩; cases h
  tauto

private theorem WF.spec : ∀ {L : List (LockedStep LV M)} {H : LV → M → Prop}, WF H L →
    (∀ (j : ℕ) v m, L[j]? = some (.unlock v m) →
      H v m ∧ .unlock v m ∉ L.take j ∨ Held v m (L.take j)) ∧
    (∀ (j : ℕ) v m, L[j]? = some (.lock v m) →
      ¬ (H v m ∧ .unlock v m ∉ L.take j ∨ Held v m (L.take j))) ∧
    ∀ v m, ¬ (H v m ∧ .unlock v m ∉ L ∨ Held v m L) := by
  intro L
  induction L with
  | nil => intro H h; exact ⟨by simp, by simp, fun v m => by simpa [Held] using h v m⟩
  | cons s L ih =>
    intro H h
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain ⟨i₁, i₂, i₃⟩ := ih h₃
    refine ⟨fun j v m hj => ?_, fun j v m hj => ?_, fun v m => ?_⟩
    · cases j with
      | zero => exact Or.inl ⟨h₁ v m (by simpa using hj), by simp⟩
      | succ j =>
        rw [List.take_succ_cons, ← after_held]
        exact i₁ j v m (by simpa using hj)
    · cases j with
      | zero => simpa [Held] using h₂ v m (by simpa using hj)
      | succ j =>
        rw [List.take_succ_cons, ← after_held]
        exact i₂ j v m (by simpa using hj)
    · rw [← after_held]
      exact i₃ v m

private theorem WF.lockedWF {L : List (LockedStep LV M)} (h : WF (fun _ _ => False) L) :
    LockedWF L := by
  obtain ⟨h₁, h₂, h₃⟩ := h.spec
  refine ⟨fun j v m hj => ?_, fun j v m hj => ?_, fun v m => ?_⟩
  · simpa [holdsAt_iff] using h₁ j v m hj
  · simpa [holdsAt_iff] using h₂ j v m hj
  · simpa [holdsAt_iff] using h₃ v m

end Locks

private theorem wf_chain {E : ℕ} : ∀ {ps : List (ℕ × Act)} {lo : ℕ}, Inc E lo ps →
    WF (fun _ m => m = (lo, nxt E ps)) ((chain E lo ps).map Tag.toStep) := by
  intro ps
  induction ps with
  | nil =>
    intro lo h
    refine ⟨fun v m e => ?_, fun v m e => ?_, fun v m e => ?_⟩
    · simp only [Tag.toStep, LockedStep.unlock.injEq] at e
      exact e.2.symm
    · simp [Tag.toStep] at e
    · rcases e with e | ⟨rfl, e⟩
      · simp [Tag.toStep] at e
      · exact e rfl
  | cons q ps ih =>
    intro lo h
    have hne : lo ≠ q.1 := h.1.ne
    have key : after (after (after (fun (_ : Unit) m => m = (lo, nxt E (q :: ps)))
        (Tag.lk (q.1, nxt E ps)).toStep) (Tag.ac q.1 q.2).toStep) (Tag.ul (lo, q.1)).toStep =
          fun _ m => m = (q.1, nxt E ps) := by
      funext v m
      simp only [after, Tag.toStep, nxt, eq_iff_iff, LockedStep.lock.injEq, reduceCtorEq,
        LockedStep.unlock.injEq, false_or, not_false_eq_true, and_true, ne_eq]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h.2.symm
        · exact absurd ⟨trivial, h.symm⟩ h'
      · rintro rfl
        exact ⟨Or.inl ⟨trivial, rfl⟩, fun e => hne (congrArg Prod.fst e.2)⟩
    refine ⟨fun v m e => ?_, fun v m e e' => ?_, fun v m e => ?_, fun v m e => ?_,
      fun v m e => ?_, fun v m e => ?_, ?_⟩
    · simp [Tag.toStep] at e
    · simp only [Tag.toStep, LockedStep.lock.injEq] at e
      exact hne (congrArg Prod.fst (e.2.trans e')).symm
    · simp [Tag.toStep] at e
    · simp [Tag.toStep] at e
    · simp only [Tag.toStep, LockedStep.unlock.injEq] at e
      exact Or.inr ⟨Or.inr ⟨e.2.symm, by simp [Tag.toStep]⟩, by simp [Tag.toStep]⟩
    · simp [Tag.toStep] at e
    · rw [key]
      exact ih h.2

private theorem wf_full {E : ℕ} {ps : List (ℕ × Act)} (h : Inc E 0 ps) :
    LockedWF ((full E ps).map Tag.toStep) := by
  have hne : 0 ≠ nxt E ps := h.lt_nxt.ne
  have key : after (after (after (fun (_ : Unit) (_ : ℕ × ℕ) => False) (Tag.lk (0, 0)).toStep)
      (Tag.lk (0, nxt E ps)).toStep) (Tag.ul (0, 0)).toStep = fun _ m => m = (0, nxt E ps) := by
    funext v m
    simp only [after, Tag.toStep, eq_iff_iff, LockedStep.lock.injEq, reduceCtorEq,
      LockedStep.unlock.injEq, false_or, not_false_eq_true, and_true, ne_eq, or_false]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h.2.symm
      · exact absurd h h'
    · rintro rfl
      exact ⟨Or.inl ⟨trivial, rfl⟩, fun e => hne (congrArg Prod.snd e.2)⟩
  refine WF.lockedWF ⟨fun v m e => ?_, fun v m _ => id, fun v m e => ?_, fun v m e e' => ?_,
    fun v m e => ?_, fun v m e => ?_, ?_⟩
  · simp [Tag.toStep] at e
  · simp [Tag.toStep] at e
  · simp only [Tag.toStep, LockedStep.lock.injEq] at e
    simp only [after, Tag.toStep, LockedStep.lock.injEq, false_and, or_false] at e'
    exact hne (congrArg Prod.snd (e'.2.trans e.2.symm))
  · simp only [Tag.toStep, LockedStep.unlock.injEq] at e
    exact Or.inr ⟨Or.inl (by simp [Tag.toStep, ← e.2]), by simp [Tag.toStep]⟩
  · simp [Tag.toStep] at e
  · rw [key]
    exact wf_chain h

/-! ### The schedule of the interval-locked transactions -/

/-- The actions of a schedule with their transactions and clock times, counted from `p`. -/
private def clocked : ℕ → Schedule → List (ℕ × ℕ × Act)
  | _, [] => []
  | p, a :: S => (a.1, p, a.2) :: clocked (p + 1) S

private theorem clocked_map : ∀ (S : Schedule) (p : ℕ),
    (clocked p S).map (fun e => (e.1, e.2.2)) = S := by
  intro S
  induction S with
  | nil => intro p; rfl
  | cons a S ih => intro p; simp [clocked, ih]

private theorem clocked_mem : ∀ (S : Schedule) (p : ℕ), ∀ e ∈ clocked p S,
    p ≤ e.2.1 ∧ e.2.1 < p + S.length ∧ (e.1, e.2.2) ∈ S := by
  intro S
  induction S with
  | nil => intro p e he; simp [clocked] at he
  | cons a S ih =>
    intro p e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨le_rfl, by simp, List.mem_cons_self⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih (p + 1) e he
      refine ⟨by omega, ?_, List.mem_cons_of_mem _ h₃⟩
      rw [List.length_cons]
      omega

private theorem clocked_pairwise : ∀ (S : Schedule) (p : ℕ),
    (clocked p S).Pairwise fun a b => a.2.1 < b.2.1 := by
  intro S
  induction S with
  | nil => intro p; exact List.Pairwise.nil
  | cons a S ih =>
    intro p
    exact List.pairwise_cons.mpr ⟨fun e he => (clocked_mem S (p + 1) e he).1, ih (p + 1)⟩

/-- Clock times increase, start after every `lo t`, and stay below `E`. -/
private structure Timely (E : ℕ) (lo : ℕ → ℕ) (D : List (ℕ × ℕ × Act)) : Prop where
  lo_lt : ∀ t, lo t < E
  lo_mem : ∀ t, ∀ e ∈ D, lo t < e.2.1
  lt : ∀ e ∈ D, e.2.1 < E
  sorted : D.Pairwise fun a b => a.2.1 < b.2.1

private theorem timely_clocked (S : Schedule) :
    Timely (S.length + 1) (fun _ => 0) (clocked 1 S) :=
  ⟨fun _ => Nat.succ_pos _, fun _ e he => (clocked_mem S 1 e he).1, fun e he => by
    have := (clocked_mem S 1 e he).2.1
    omega, clocked_pairwise S 1⟩

private theorem Timely.tail {E : ℕ} {lo : ℕ → ℕ} {e : ℕ × ℕ × Act} {D : List (ℕ × ℕ × Act)}
    (h : Timely E lo (e :: D)) : Timely E (Function.update lo e.1 e.2.1) D := by
  refine ⟨fun t => ?_, fun t d hd => ?_, fun d hd => h.lt d (List.mem_cons_of_mem _ hd),
    (List.pairwise_cons.mp h.sorted).2⟩
  · by_cases ht : t = e.1
    · rw [ht, Function.update_self]; exact h.lt e List.mem_cons_self
    · rw [Function.update_of_ne ht]; exact h.lo_lt t
  · by_cases ht : t = e.1
    · rw [ht, Function.update_self]; exact (List.pairwise_cons.mp h.sorted).1 d hd
    · rw [Function.update_of_ne ht]; exact h.lo_mem t d (List.mem_cons_of_mem _ hd)

private theorem Timely.inc {E : ℕ} : ∀ {D : List (ℕ × ℕ × Act)} {lo : ℕ → ℕ}, Timely E lo D →
    ∀ t, Inc E (lo t) (proj t D) := by
  intro D
  induction D with
  | nil => exact fun h t => h.lo_lt t
  | cons e D ih =>
    intro lo h t
    have := ih h.tail t
    rw [proj_cons]
    by_cases ht : e.1 = t
    · subst ht
      rw [Function.update_self] at this
      simpa using ⟨h.lo_mem e.1 e List.mem_cons_self, this⟩
    · simpa [ht, Function.update_of_ne (Ne.symm ht)] using this

private theorem le_nxt {E p : ℕ} {ps : List (ℕ × Act)} (hE : p ≤ E) (h : ∀ q ∈ ps, p ≤ q.1) :
    p ≤ nxt E ps := by
  cases ps with
  | nil => exact hE
  | cons q ps => exact h q List.mem_cons_self

/-- The steps around the actions `D` and the final steps, for the transactions below `n`. -/
private def run (E n : ℕ) : (ℕ → ℕ) → List (ℕ × ℕ × Act) → List (ℕ × Tag)
  | lo, [] => (List.range n).map fun t => (t, .ul (lo t, E))
  | lo, e :: D => (e.1, .lk (e.2.1, nxt E (proj e.1 D))) :: (e.1, .ac e.2.1 e.2.2) ::
      (e.1, .ul (lo e.1, e.2.1)) :: run E n (Function.update lo e.1 e.2.1) D

private theorem proj_range {α : Type} (f : ℕ → α) (t n : ℕ) :
    proj t ((List.range n).map fun u => (u, f u)) = if t < n then [f t] else [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, proj_append, ih, List.map_singleton, proj_cons, proj_nil]
    by_cases h : t = n
    · subst h; simp
    · have h₁ : t < n + 1 ↔ t < n := by omega
      simp [h₁, Ne.symm h]

private theorem proj_run {E n t : ℕ} (ht : t < n) : ∀ (D : List (ℕ × ℕ × Act)) (lo : ℕ → ℕ),
    proj t (run E n lo D) = chain E (lo t) (proj t D) := by
  intro D
  induction D with
  | nil => intro lo; rw [run, proj_range, ite_eq_left ht]; rfl
  | cons e D ih =>
    intro lo
    rw [run, proj_cons, proj_cons, proj_cons, ih, proj_cons]
    by_cases h : e.1 = t
    · subst h; simp [chain]
    · simp [h, Function.update_of_ne (Ne.symm h)]

/-- After every prefix some clock time lies in all intervals that are held. -/
private theorem run_clock {E n : ℕ} : ∀ {D : List (ℕ × ℕ × Act)} {lo : ℕ → ℕ}
    {Q R : List (ℕ × Tag)}, Timely E lo D → run E n lo D = Q ++ R →
      ∃ k, ∀ t m, (m = (lo t, nxt E (proj t D)) ∧ Tag.ul m ∉ proj t Q ∨ Holds m (proj t Q)) →
        m.1 ≤ k ∧ k ≤ m.2 := by
  intro D
  induction D with
  | nil =>
    intro lo Q R h hQ
    refine ⟨E, fun t m hm => ?_⟩
    rcases hm with ⟨rfl, -⟩ | hm
    · exact ⟨(h.lo_lt t).le, le_rfl⟩
    · have : (t, Tag.lk m) ∈ run E n lo [] := hQ ▸ List.mem_append_left _ (mem_proj.mp hm.mem)
      simp [run] at this
  | cons e D ih =>
    intro lo Q R h hQ
    have hD := (List.pairwise_cons.mp h.sorted).1
    have hE := h.lt e List.mem_cons_self
    have hbase : ∀ t, lo t ≤ e.2.1 ∧ e.2.1 ≤ nxt E (proj t (e :: D)) := fun t =>
      ⟨(h.lo_mem t e List.mem_cons_self).le, le_nxt hE.le fun q hq => by
        rcases List.mem_cons.mp (mem_proj.mp hq) with hq | hq
        · rw [← hq]
        · exact (hD _ hq).le⟩
    have hnew : e.2.1 ≤ nxt E (proj e.1 D) :=
      le_nxt hE.le fun q hq => (hD _ (mem_proj.mp hq)).le
    have small : (∀ x ∈ Q, x = (e.1, Tag.lk (e.2.1, nxt E (proj e.1 D))) ∨
        ∀ m, x.2 ≠ .lk m) → ∃ k, ∀ t m, (m = (lo t, nxt E (proj t (e :: D))) ∧
          Tag.ul m ∉ proj t Q ∨ Holds m (proj t Q)) → m.1 ≤ k ∧ k ≤ m.2 := by
      intro hs
      refine ⟨e.2.1, fun t m hm => ?_⟩
      rcases hm with ⟨rfl, -⟩ | hm
      · exact hbase t
      · rcases hs _ (mem_proj.mp hm.mem) with h | h
        · simp only [Prod.mk.injEq, Tag.lk.injEq] at h
          rw [h.2]
          exact ⟨le_rfl, hnew⟩
        · exact absurd rfl (h m)
    rcases Q with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, Q⟩⟩⟩
    · exact small (by simp)
    · simp only [run, List.cons_append, List.nil_append, List.cons.injEq] at hQ
      obtain ⟨rfl, -⟩ := hQ
      exact small (by simp)
    · simp only [run, List.cons_append, List.nil_append, List.cons.injEq] at hQ
      obtain ⟨rfl, rfl, -⟩ := hQ
      exact small (by simp)
    · simp only [run, List.cons_append, List.cons.injEq] at hQ
      obtain ⟨rfl, rfl, rfl, hQ⟩ := hQ
      obtain ⟨k, hk⟩ := ih h.tail hQ
      refine ⟨k, fun t m hm => hk t m ?_⟩
      by_cases ht : e.1 = t
      · subst ht
        simp only [proj_cons, ite_true, Function.update_self] at hm ⊢
        rcases hm with ⟨rfl, hm⟩ | hm
        · simp [nxt] at hm
        · rcases holds_cons.mp hm with ⟨h, hm⟩ | hm
          · simp only [Tag.lk.injEq] at h
            exact Or.inl ⟨h.symm, fun hu => hm (by simp [hu])⟩
          · rcases holds_cons.mp hm with ⟨h, -⟩ | hm
            · cases h
            · rcases holds_cons.mp hm with ⟨h, -⟩ | hm
              · cases h
              · exact Or.inr hm
      · simpa [proj_cons, ht, Function.update_of_ne (Ne.symm ht)] using hm

/-- The first steps of the transactions below `n`. -/
private def warmup (E n : ℕ) (D : List (ℕ × ℕ × Act)) : List (ℕ × Tag) :=
  ((List.range n).map fun t => (t, .lk (0, 0))) ++
    (((List.range n).map fun t => (t, .lk (0, nxt E (proj t D)))) ++
      (List.range n).map fun t => (t, .ul (0, 0)))

/-- The interval-locked transactions, scheduled in the order of the clock. -/
private def canon (E n : ℕ) (D : List (ℕ × ℕ × Act)) : List (ℕ × Tag) :=
  warmup E n D ++ run E n (fun _ => 0) D

private theorem proj_warmup {E n t : ℕ} (ht : t < n) (D : List (ℕ × ℕ × Act)) :
    proj t (warmup E n D) = [.lk (0, 0), .lk (0, nxt E (proj t D)), .ul (0, 0)] := by
  simp [warmup, proj_append, proj_range, ht]

private theorem proj_canon {E n t : ℕ} (ht : t < n) (D : List (ℕ × ℕ × Act)) :
    proj t (canon E n D) = full E (proj t D) := by
  rw [canon, proj_append, proj_warmup ht, proj_run ht]
  rfl

private theorem run_lt {E n : ℕ} : ∀ {D : List (ℕ × ℕ × Act)} {lo : ℕ → ℕ},
    (∀ e ∈ D, e.1 < n) → ∀ x ∈ run E n lo D, x.1 < n := by
  intro D
  induction D with
  | nil =>
    intro lo _ x hx
    simp only [run, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ht
  | cons e D ih =>
    intro lo h x hx
    have he := h e List.mem_cons_self
    simp only [run, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact he
    · exact he
    · exact he
    · exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) x hx

private theorem canon_lt {E n : ℕ} {D : List (ℕ × ℕ × Act)} (h : ∀ e ∈ D, e.1 < n) :
    ∀ x ∈ canon E n D, x.1 < n := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [warmup, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> exact ht
  · exact run_lt h x hx

private theorem canon_clock {E n : ℕ} {D : List (ℕ × ℕ × Act)} (hD : Timely E (fun _ => 0) D)
    (hn : ∀ e ∈ D, e.1 < n) {Q R : List (ℕ × Tag)} (h : canon E n D = Q ++ R) :
    ∃ k, ∀ t m, Holds m (proj t Q) → m.1 ≤ k ∧ k ≤ m.2 := by
  rcases List.append_eq_append_iff.mp h with ⟨Q', rfl, hQ⟩ | ⟨Q', hQ, -⟩
  · obtain ⟨k, hk⟩ := run_clock hD hQ
    refine ⟨k, fun t m hm => hk t m ?_⟩
    have ht : t < n := canon_lt hn (t, .lk m) (by
      rw [h]
      exact List.mem_append_left _ (mem_proj.mp hm.mem))
    rw [proj_append, proj_warmup ht] at hm
    simp only [List.cons_append, List.nil_append] at hm
    rcases holds_cons.mp hm with ⟨h, hm⟩ | hm
    · cases h; simp at hm
    · rcases holds_cons.mp hm with ⟨h, hm⟩ | hm
      · simp only [Tag.lk.injEq] at h
        exact Or.inl ⟨h.symm, fun hu => hm (by simp [hu])⟩
      · rcases holds_cons.mp hm with ⟨h, -⟩ | hm
        · cases h
        · exact Or.inr hm
  · refine ⟨0, fun t m hm => ⟨?_, Nat.zero_le _⟩⟩
    have : (t, Tag.lk m) ∈ warmup E n D := hQ ▸ List.mem_append_left _ (mem_proj.mp hm.mem)
    simp only [warmup, List.mem_append, List.mem_map, Prod.mk.injEq, Tag.lk.injEq, reduceCtorEq,
      and_false, exists_false, or_false] at this
    rcases this with ⟨u, -, -, rfl⟩ | ⟨u, -, -, rfl⟩ <;> exact le_rfl

/-- The action steps of a tagged list of steps, with their clock times. -/
private def tacts (G : List (ℕ × Tag)) : List (ℕ × ℕ × Act) :=
  G.filterMap fun e => match e.2 with
    | .ac p a => some (e.1, p, a)
    | _ => none

private theorem mem_tacts {G : List (ℕ × Tag)} {t p : ℕ} {a : Act} :
    (t, p, a) ∈ tacts G ↔ (t, Tag.ac p a) ∈ G := by
  simp only [tacts, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, s⟩, hs, h⟩
    cases s <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

private theorem tacts_append (G H : List (ℕ × Tag)) : tacts (G ++ H) = tacts G ++ tacts H :=
  List.filterMap_append

private theorem acts_toStep (G : List (ℕ × Tag)) :
    acts (G.map fun e => (e.1, e.2.toStep)) = (tacts G).map fun e => (e.1, e.2.2) := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨t, s⟩ := e
    unfold acts tacts at ih ⊢
    cases s <;> simpa [Tag.toStep] using ih

private theorem tacts_run {E n : ℕ} : ∀ (D : List (ℕ × ℕ × Act)) (lo : ℕ → ℕ),
    tacts (run E n lo D) = D := by
  intro D
  induction D with
  | nil => intro lo; simp [tacts, run]
  | cons e D ih =>
    intro lo
    have := ih (Function.update lo e.1 e.2.1)
    unfold tacts at this ⊢
    simp [run, this]

private theorem tacts_canon (E n : ℕ) (D : List (ℕ × ℕ × Act)) : tacts (canon E n D) = D := by
  have : tacts (warmup E n D) = [] := by
    simp only [tacts, warmup, List.filterMap_eq_nil_iff, List.mem_append, List.mem_map]
    rintro x (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> rfl
  rw [canon, tacts_append, this, tacts_run, List.nil_append]

/-! ### Legal schedules of interval-locked transactions -/

private theorem exists_last {α : Type} {q : α → Prop} : ∀ {G : List α}, (∃ e ∈ G, q e) →
    ∃ G₁ e G₂, G = G₁ ++ e :: G₂ ∧ q e ∧ ∀ x ∈ G₂, ¬ q x := by
  intro G
  induction G with
  | nil => rintro ⟨e, he, -⟩; simp at he
  | cons a G ih =>
    intro h
    by_cases hG : ∃ e ∈ G, q e
    · obtain ⟨G₁, e, G₂, rfl, he, h₂⟩ := ih hG
      exact ⟨a :: G₁, e, G₂, rfl, he, h₂⟩
    · obtain ⟨e, he, hq⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨[], e, G, rfl, hq, fun x hx hqx => hG ⟨x, hx, hqx⟩⟩
      · exact absurd ⟨e, he, hq⟩ hG

private theorem full_start {E : ℕ} {ps : List (ℕ × Act)} {P R : List Tag} (hi : Inc E 0 ps)
    (h : full E ps = P ++ .lk (0, 0) :: R) : P = [] ∧ R ≠ [] := by
  cases P with
  | nil =>
    simp only [full, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, by rw [← h]; simp⟩
  | cons s P =>
    simp only [full, List.cons_append, List.cons.injEq] at h
    have : Tag.lk (0, 0) ∈ Tag.lk (0, nxt E ps) :: Tag.ul (0, 0) :: chain E 0 ps := by
      rw [h.2]; simp
    simp only [List.mem_cons, Tag.lk.injEq, Prod.mk.injEq, true_and, reduceCtorEq, false_or] at this
    rcases this with h | h
    · exact absurd h hi.lt_nxt.ne
    · exact absurd (lk_mem_chain hi h) (lt_irrefl 0)

private theorem timed_lt {E : ℕ} {ps : List (ℕ × Act)} {Q R : List Tag} (hi : Inc E 0 ps)
    (h : full E ps = Q ++ R) {p q : ℕ} {a b : Act} (hQ : Tag.ac p a ∈ Q) (hR : Tag.ac q b ∈ R) :
    p < q := by
  have ht : ps = timed Q ++ timed R := by
    rw [← timed_full E ps, h]
    exact List.filterMap_append
  have hp := hi.pairwise
  rw [ht] at hp
  exact (List.pairwise_append.mp hp).2.2 _ (mem_timed.mpr hQ) _ (mem_timed.mpr hR)

private theorem Timely.unique {E : ℕ} {lo : ℕ → ℕ} {D : List (ℕ × ℕ × Act)} (h : Timely E lo D)
    {x y : ℕ × ℕ × Act} (hx : x ∈ D) (hy : y ∈ D) (e : x.2.1 = y.2.1) : x = y := by
  have : (D.map fun d => d.2.1).Nodup := List.pairwise_map.mpr (h.sorted.imp fun h => h.ne)
  exact List.inj_on_of_nodup_map this hx hy e

/-- In a legal schedule of interval-locked transactions, some nonempty set of transactions runs
after all others, in the order of the clock. -/
private theorem last_block {E : ℕ} {D : List (ℕ × ℕ × Act)} (hD : Timely E (fun _ => 0) D)
    {G : List (ℕ × Tag)} {τ : ℕ → ℕ} {B : List ℕ} (hB : B ≠ [])
    (hG : ∀ j ∈ B, proj j G = full E (proj (τ j) D))
    (hτ : ∀ i ∈ B, ∀ j ∈ B, τ i = τ j → i = j)
    (hl : ∀ G₁ G₂, G = G₁ ++ G₂ → ∀ i j, i ≠ j → ∀ m m', Holds m (proj i G₁) →
      Holds m' (proj j G₁) → Meet m m') :
    ∃ A : List ℕ, A ≠ [] ∧ A ⊆ B ∧ ∃ X Y,
      (tacts G).filter (fun e => decide (e.1 ∈ B)) = X ++ Y ∧ (∀ e ∈ X, e.1 ∉ A) ∧
        Y.map (fun e => (τ e.1, e.2)) = D.filter fun e => decide (e.1 ∈ A.map τ) := by
  have inc (j : ℕ) : Inc E 0 (proj (τ j) D) := hD.inc (τ j)
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B hB
  have hstart : ∀ j ∈ B, (j, Tag.lk (0, 0)) ∈ G := fun j hj =>
    mem_proj.mp (by rw [hG j hj]; exact List.mem_cons_self)
  obtain ⟨G₁, ⟨u, s⟩, G₂, hG₁, ⟨hu, hs⟩, hlast⟩ := exists_last (G := G)
    (q := fun e => e.1 ∈ B ∧ e.2 = .lk (0, 0)) ⟨_, hstart b hb, hb, rfl⟩
  dsimp only at hu hs
  subst hs
  obtain ⟨G₃, hG₃⟩ : ∃ G₃, G₃ = G₁ ++ [(u, Tag.lk (0, 0))] := ⟨_, rfl⟩
  have hsplit : G = G₃ ++ G₂ := by simp [hG₁, hG₃]
  have hpart : ∀ j ∈ B, full E (proj (τ j) D) = proj j G₃ ++ proj j G₂ := fun j hj => by
    rw [← hG j hj, hsplit, proj_append]
  have hne : ∀ j ∈ B, proj j G₃ ≠ [] := by
    intro j hj h
    have h₁ : Tag.lk (0, 0) ∈ proj j G₂ := by
      have := hpart j hj
      rw [h, List.nil_append] at this
      rw [← this]
      exact List.mem_cons_self
    exact hlast _ (mem_proj.mp h₁) ⟨hj, rfl⟩
  have hu₁ : proj u G₃ = [.lk (0, 0)] ∧ proj u G₂ ≠ [] := by
    have hp : proj u G₃ = proj u G₁ ++ [.lk (0, 0)] := by
      simp [hG₃, proj_append, proj_cons, proj_nil]
    have h := hpart u hu
    rw [hp, List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := full_start (inc u) h
    exact ⟨by rw [hp, h₁]; rfl, h₂⟩
  obtain ⟨A, hA⟩ : ∃ A : List ℕ, A = B.filter fun j => !(proj j G₂).isEmpty := ⟨_, rfl⟩
  have hA' (j : ℕ) : j ∈ A ↔ j ∈ B ∧ proj j G₂ ≠ [] := by simp [hA]
  have hbefore : ∀ j ∈ A, ∀ p a, (j, Tag.ac p a) ∉ G₃ := by
    intro j hj p a hp
    obtain ⟨hjB, hjne⟩ := (hA' j).mp hj
    by_cases hju : j = u
    · have := mem_proj.mpr hp
      rw [hju, hu₁.1] at this
      simp at this
    · obtain ⟨m, hm, h₁, -⟩ := full_state (inc j) (hpart j hjB) (hne j hjB) hjne
      obtain ⟨k, ⟨h₂, -⟩, -, h₃⟩ := hl G₃ G₂ hsplit j u hju m (0, 0) hm (by
        rw [hu₁.1]
        exact holds_cons.mpr (Or.inl ⟨rfl, by simp⟩))
      have h₃ : k ≤ 0 := h₃
      have h₄ := h₁ p a (mem_proj.mpr hp)
      have h₅ : (p, a) ∈ proj (τ j) D := by
        rw [← timed_full E (proj (τ j) D), mem_timed, hpart j hjB]
        exact List.mem_append_left _ (mem_proj.mpr hp)
      have h₆ : 0 < p := (inc j).lt_mem _ h₅
      omega
  have horder : G₂.Pairwise fun e e' => ∀ q b p a, e.2 = .ac q b → e'.2 = .ac p a →
      e.1 ∈ B → e'.1 ∈ B → q < p := by
    refine List.pairwise_iff_forall_sublist.mpr fun {e e'} hee q b p a he he' hj hi => ?_
    obtain ⟨r₁, r₂, hr, her, her'⟩ := List.cons_sublist_iff.mp hee
    obtain ⟨H₁, H₂, rfl⟩ := List.append_of_mem her
    have her' := List.singleton_sublist.mp her'
    obtain ⟨j, s⟩ := e
    obtain ⟨i, s'⟩ := e'
    dsimp only at he he' hj hi
    subst he he'
    obtain ⟨K, hK⟩ : ∃ K, K = G₃ ++ (H₁ ++ [(j, Tag.ac q b)]) := ⟨_, rfl⟩
    have hKs : G = K ++ (H₂ ++ r₂) := by rw [hsplit, hr, hK]; simp
    have hpartK : ∀ l ∈ B, full E (proj (τ l) D) = proj l K ++ proj l (H₂ ++ r₂) := fun l hl => by
      rw [← hG l hl, hKs, proj_append]
    have hqK : Tag.ac q b ∈ proj j K := mem_proj.mpr (by simp [hK])
    have hpR : Tag.ac p a ∈ proj i (H₂ ++ r₂) := mem_proj.mpr (List.mem_append_right _ her')
    by_cases hij : j = i
    · subst hij
      exact timed_lt (inc j) (hpartK j hj) hqK hpR
    · have hjR : proj j (H₂ ++ r₂) ≠ [] := by
        intro h
        have h₁ : proj j K = proj j (G₃ ++ H₁) ++ [Tag.ac q b] := by
          simp [hK, proj_append, proj_cons, proj_nil]
        have := hpartK j hj
        rw [h, List.append_nil, h₁] at this
        obtain ⟨m, hm⟩ := full_last this
        cases hm
      have hKne : ∀ l ∈ B, proj l K ≠ [] := fun l hl h => by
        rw [hK, proj_append] at h
        exact hne l hl (List.append_eq_nil_iff.mp h).1
      obtain ⟨m, hm, h₁, -⟩ := full_state (inc j) (hpartK j hj) (hKne j hj) hjR
      obtain ⟨m', hm', -, h₂⟩ := full_state (inc i) (hpartK i hi) (hKne i hi)
        (List.ne_nil_of_mem hpR)
      obtain ⟨k, ⟨h₃, -⟩, -, h₄⟩ := hl K _ hKs j i hij m m' hm hm'
      have h₅ := h₁ q b hqK
      have hp : (p, a) ∈ proj (τ i) D := by
        rw [← timed_full E (proj (τ i) D), mem_timed, hpartK i hi]
        exact List.mem_append_right _ hpR
      have hq : (q, b) ∈ proj (τ j) D := by
        rw [← timed_full E (proj (τ j) D), mem_timed, hpartK j hj]
        exact List.mem_append_left _ hqK
      have h₆ : m'.2 ≤ p := h₂ (p, a) hp fun h =>
        lt_irrefl p (timed_lt (inc i) (hpartK i hi) h hpR)
      refine lt_of_le_of_ne (by omega) ?_
      rintro rfl
      exact hij (hτ j hj i hi (congrArg Prod.fst
        (hD.unique (mem_proj.mp hq) (mem_proj.mp hp) rfl)))
  refine ⟨A, List.ne_nil_of_mem ((hA' u).mpr ⟨hu, hu₁.2⟩), fun j hj => ((hA' j).mp hj).1,
    (tacts G₃).filter _, (tacts G₂).filter _, by rw [hsplit, tacts_append, List.filter_append],
    ?_, ?_⟩
  · rintro ⟨j, p, a⟩ he hj
    exact hbefore j hj p a (mem_tacts.mp (List.mem_filter.mp he).1)
  · have : Std.Irrefl fun a b : ℕ × ℕ × Act => a.2.1 < b.2.1 := ⟨fun a => lt_irrefl _⟩
    have : Std.Antisymm fun a b : ℕ × ℕ × Act => a.2.1 < b.2.1 :=
      ⟨fun a b h h' => absurd h (lt_asymm h')⟩
    refine List.Pairwise.eq_of_mem_iff (r := fun a b : ℕ × ℕ × Act => a.2.1 < b.2.1) ?_
      (hD.sorted.filter _) ?_
    · rw [List.pairwise_map, List.pairwise_filter]
      unfold tacts
      rw [List.pairwise_filterMap]
      refine horder.imp ?_
      rintro ⟨j, s⟩ ⟨i, s'⟩ h x hx y hy hxB hyB
      cases s <;> simp only [Option.some.injEq, reduceCtorEq] at hx
      cases s' <;> simp only [Option.some.injEq, reduceCtorEq] at hy
      subst hx hy
      exact h _ _ _ _ rfl rfl (by simpa using hxB) (by simpa using hyB)
    · rintro ⟨t, p, a⟩
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨j, p', a'⟩, ⟨he, hjB⟩, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hj := mem_proj.mpr (mem_tacts.mp he)
        refine ⟨mem_proj.mp ?_, j, (hA' j).mpr ⟨hjB, List.ne_nil_of_mem hj⟩, rfl⟩
        rw [← timed_full E (proj (τ j) D), mem_timed, hpart j hjB]
        exact List.mem_append_right _ hj
      · rintro ⟨ht, j, hjA, rfl⟩
        have hjB := ((hA' j).mp hjA).1
        have h : Tag.ac p a ∈ full E (proj (τ j) D) := by
          rw [← mem_timed, timed_full]
          exact mem_proj.mpr ht
        rw [hpart j hjB] at h
        exact ⟨(j, p, a), ⟨mem_tacts.mpr (mem_proj.mp ((List.mem_append.mp h).resolve_left
          fun h => hbefore j hjA p a (mem_proj.mp h))), hjB⟩, rfl⟩

private theorem Out.of_append {v : ℕ} {Y : Schedule} : ∀ {X : Schedule}, (∀ b ∈ X, b.1 ≠ v) →
    Out (X ++ Y) v → Out Y v := by
  intro X
  induction X with
  | nil => exact fun _ h => h
  | cons a X ih =>
    obtain ⟨t, x, w⟩ := a
    intro hX h
    have ih := ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
    have ht : t ≠ v := hX _ List.mem_cons_self
    cases w <;> exact ih (h.resolve_right fun h => ht h.1.symm)

private theorem proj_clocked (t : ℕ) : ∀ (S : Schedule) (p : ℕ),
    (proj t (clocked p S)).map Prod.snd = txn S t := by
  intro S
  induction S with
  | nil => intro p; rfl
  | cons a S ih =>
    intro p
    have := ih (p + 1)
    unfold txn at this ⊢
    rw [clocked, proj_cons]
    by_cases h : a.1 = t <;> simp [h, this]

private theorem proj_eq_nil {α : Type} {n t : ℕ} {G : List (ℕ × α)} (h : ∀ x ∈ G, x.1 < n)
    (ht : ¬ t < n) : proj t G = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hs => ht (h _ (mem_proj.mp hs))

/-- If every nonempty set of transactions has a member without outgoing edges, some safe locking
policy produces the schedule. -/
private theorem exists_safe_policy {n : ℕ} {S : Schedule} (hS : ∀ a ∈ S, a.1 < n)
    (hsink : ∀ A : List ℕ, A ≠ [] → ∃ v ∈ A, ¬ Out (S.filter fun a => decide (a.1 ∈ A)) v) :
    ∃ P : List Act → Set (List (LockedStep Unit (ℕ × ℕ))),
      IsLockingPolicy P ∧ Produces Meet P n S ∧ IsSSRSafe Meet P := by
  obtain ⟨E, hE⟩ : ∃ E, E = S.length + 1 := ⟨_, rfl⟩
  obtain ⟨D, hDS⟩ : ∃ D, D = clocked 1 S := ⟨_, rfl⟩
  have hD : Timely E (fun _ => 0) D := hE ▸ hDS ▸ timely_clocked S
  have hDn : ∀ e ∈ D, e.1 < n := fun e he =>
    hS (e.1, e.2.2) (clocked_mem S 1 e (hDS ▸ he)).2.2
  have hDmap : D.map (fun e => (e.1, e.2.2)) = S := hDS ▸ clocked_map S 1
  let L (t : ℕ) : List (LockedStep Unit (ℕ × ℕ)) := (full E (proj t D)).map Tag.toStep
  have hL (t : ℕ) : actions (L t) = txn S t := by
    rw [actions_toStep, timed_full, hDS, proj_clocked]
  refine ⟨fun T => {l | ∃ t < n, txn S t = T ∧ l = L t}, ?_, ?_, ?_⟩
  · rintro T l ⟨t, -, rfl, rfl⟩
    exact ⟨hL t, wf_full (hD.inc t)⟩
  · let G := (canon E n D).map fun e => (e.1, e.2.toStep)
    have hG (t : ℕ) : proj t G = ((List.range n).map L).getD t [] := by
      rw [proj_map]
      by_cases ht : t < n
      · rw [proj_canon ht]
        simp [List.getD_eq_getElem?_getD, ht, L]
      · rw [proj_eq_nil (canon_lt hDn) ht]
        simp [List.getD_eq_getElem?_getD, ht]
    refine ⟨(List.range n).map L, by simp, fun t ht => ⟨t, ht, rfl, ?_⟩, G.map Prod.fst,
      (isLegal_iff hG).mpr ?_, ?_⟩
    · simp [List.getD_eq_getElem?_getD, ht]
    · intro G₁ G₂ h t t' _ v m m' hm hm'
      obtain ⟨Q, R, hQ, rfl, -⟩ := List.map_eq_append_iff.mp h
      obtain ⟨k, hk⟩ := canon_clock hD hDn hQ
      rw [proj_map] at hm hm'
      exact ⟨k, hk t m hm, hk t' m' hm'⟩
    · rw [deleteLocks_eq hG, acts_toStep, tacts_canon, hDmap]
  · intro Ts hnd hok Ls hlen hP σ hσ
    have hex : ∀ j, ∃ t, j < Ts.length → t < n ∧ txn S t = Ts.getD j [] ∧ Ls.getD j [] = L t := by
      intro j
      by_cases hj : j < Ts.length
      · obtain ⟨t, h⟩ := hP j hj
        exact ⟨t, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose τ hτ using hex
    have hout (j : ℕ) (hj : ¬ j < Ts.length) : Ls.getD j [] = [] := by
      simp [List.getD_eq_getElem?_getD, hlen, Nat.le_of_not_lt hj]
    obtain ⟨G₀, rfl, hG₀⟩ := exists_merge σ
      (fun j => if j < Ts.length then full E (proj (τ j) D) else []) fun j => by
        rw [(isInterleaving_iff _ _).mp hσ.1 j]
        by_cases hj : j < Ts.length
        · rw [(hτ j hj).2.2]; simp [hj, L]
        · rw [hout j hj]; simp [hj]
    let G := G₀.map fun e => (e.1, e.2.toStep)
    have hG (j : ℕ) : proj j G = Ls.getD j [] := by
      rw [proj_map, hG₀]
      by_cases hj : j < Ts.length
      · rw [(hτ j hj).2.2]; simp [hj, L]
      · rw [hout j hj]; simp [hj]
    have hfst : G.map Prod.fst = G₀.map Prod.fst := by simp [G]
    rw [← hfst] at hσ ⊢
    have hleg := (isLegal_iff hG).mp hσ
    have hokW : Ok (acts G) := ok_of_txnOK fun j => by
      rw [txn_acts, hG]
      by_cases hj : j < Ts.length
      · rw [(hτ j hj).2.2, hL, (hτ j hj).2.1, List.getD_eq_getElem _ _ hj]
        exact hok _ (List.getElem_mem hj)
      · rw [hout j hj]
        exact fun i => i.elim0
    have hlt : ∀ x ∈ tacts G₀, x.1 < Ts.length := by
      rintro ⟨j, p, a⟩ hx
      have := mem_proj.mpr (mem_tacts.mp hx)
      rw [hG₀] at this
      by_contra hj
      simp [show ¬ j < Ts.length from hj] at this
    rw [deleteLocks_eq hG]
    rw [acts_toStep] at hokW ⊢
    obtain ⟨π, hπ, he⟩ := serial_of_sinks hokW Ts.length (List.range Ts.length)
      List.length_range List.nodup_range fun B hB hBT => by
        have hB' : ∀ j ∈ B, j < Ts.length := fun j hj => List.mem_range.mp (hBT hj)
        obtain ⟨A, hA, hAB, X, Y, hXY, hX, hY⟩ := last_block hD (G := G₀) (τ := τ) hB
          (fun j hj => by rw [hG₀, ite_eq_left (hB' j hj)])
          (fun i hi j hj hij => by
            have h : Ts.getD i [] = Ts.getD j [] := by
              rw [← (hτ i (hB' i hi)).2.1, ← (hτ j (hB' j hj)).2.1, hij]
            rw [List.getD_eq_getElem _ _ (hB' i hi), List.getD_eq_getElem _ _ (hB' j hj)] at h
            exact (hnd.getElem_inj_iff).mp h)
          (fun G₁ G₂ h i j hij m m' hm hm' =>
            hleg (G₁.map fun e => (e.1, e.2.toStep)) (G₂.map fun e => (e.1, e.2.toStep))
              (by simp only [G, h, List.map_append]) i j hij () m m'
              (by rw [proj_map]; exact hm) (by rw [proj_map]; exact hm'))
        obtain ⟨t, ht, hsk⟩ := hsink (A.map τ) (by simpa using hA)
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        refine ⟨v, hAB hv, fun h => hsk ?_⟩
        have hW : ((tacts G₀).map fun e => (e.1, e.2.2)).filter (fun b => decide (b.1 ∈ B)) =
            X.map (fun e => (e.1, e.2.2)) ++ Y.map fun e => (e.1, e.2.2) := by
          rw [List.filter_map, ← List.map_append, ← hXY]
          rfl
        rw [hW] at h
        have h := Out.of_append (fun b hb => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
          exact fun h => hX e he (h ▸ hv)) h
        have hYB : ∀ a ∈ Y.map (fun e => (e.1, e.2.2)), a.1 ∈ B := by
          intro a ha
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          have : e ∈ (tacts G₀).filter fun e => decide (e.1 ∈ B) :=
            hXY ▸ List.mem_append_right _ he
          simpa using (List.mem_filter.mp this).2
        have h := h.ren (r := τ) fun a ha b hb hab => by
          have ha := hB' _ (hYB a ha)
          have hb := hB' _ (hYB b hb)
          have h : Ts.getD a.1 [] = Ts.getD b.1 [] := by
            rw [← (hτ _ ha).2.1, ← (hτ _ hb).2.1, hab]
          rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
          exact (hnd.getElem_inj_iff).mp h
        have hS' : (Y.map fun e => (e.1, e.2.2)).map (ren τ) =
            S.filter fun a => decide (a.1 ∈ A.map τ) := by
          have := congrArg (List.map fun e : ℕ × ℕ × Act => (e.1, e.2.2)) hY
          rw [← hDmap, List.filter_map]
          rw [List.map_map] at this ⊢
          exact this
        rwa [hS'] at h
    have hall : ((tacts G₀).map fun e => (e.1, e.2.2)).filter
        (fun b => decide (b.1 ∈ List.range Ts.length)) = (tacts G₀).map fun e => (e.1, e.2.2) := by
      refine List.filter_eq_self.mpr fun a ha => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      simpa using hlt e he
    rw [hall] at he
    refine ⟨π, hπ, fun x => ?_⟩
    rw [finalValue_eq, finalValue_eq]
    exact congrFun he x

/-! ### Restricting a legal schedule -/

section Locks

variable {LV M : Type}

private theorem proj_restrict {α : Type} {B : List ℕ} (hB : B.Nodup) {j : ℕ} (hj : j < B.length)
    (G : List (ℕ × α)) :
    proj j ((G.filter fun e => decide (e.1 ∈ B)).map fun e => (B.idxOf e.1, e.2)) =
      proj B[j] G := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    by_cases he : e.1 ∈ B
    · have h : B.idxOf e.1 = j ↔ e.1 = B[j] := by
        constructor
        · rintro rfl
          exact (List.getElem_idxOf hj).symm
        · intro h
          rw [h]
          exact hB.idxOf_getElem j hj
      rw [List.filter_cons_of_pos (by simpa using he), List.map_cons, proj_cons, proj_cons, ih]
      simp only [h]
    · have h : e.1 ≠ B[j] := fun h => he (h ▸ List.getElem_mem hj)
      rw [List.filter_cons_of_neg (by simpa using he), ih, proj_cons, ite_eq_right h]

private theorem proj_restrict_nil {α : Type} {B : List ℕ} {j : ℕ} (hj : ¬ j < B.length)
    (G : List (ℕ × α)) :
    proj j ((G.filter fun e => decide (e.1 ∈ B)).map fun e => (B.idxOf e.1, e.2)) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
  obtain ⟨e, he, h⟩ := List.mem_map.mp (mem_proj.mp hs)
  have he : e.1 ∈ B := by simpa using (List.mem_filter.mp he).2
  have h : B.idxOf e.1 = j := congrArg Prod.fst h
  exact hj (h ▸ List.idxOf_lt_length_iff.mpr he)

private theorem acts_restrict (B : List ℕ) (G : List (ℕ × LockedStep LV M)) :
    acts ((G.filter fun e => decide (e.1 ∈ B)).map fun e => (B.idxOf e.1, e.2)) =
      restrict (acts G) B := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨t, s⟩ := e
    unfold acts restrict at ih ⊢
    by_cases ht : t ∈ B <;> cases s <;> simpa [ht, ren] using ih

/-- A set of transactions each of which has an outgoing edge refutes the safety of every policy
that produces the schedule. -/
private theorem not_safe {n : ℕ} {S : Schedule} (hS : ∀ a ∈ S, a.1 < n)
    (hnd : ((List.range n).map (txn S)).Nodup) (hok : ∀ t < n, TxnOK (txn S t)) {A : List ℕ}
    (hA : A ≠ []) (hout : ∀ v ∈ A, Out (S.filter fun a => decide (a.1 ∈ A)) v)
    {compat : M → M → Prop} {P : List Act → Set (List (LockedStep LV M))}
    (hP : Produces compat P n S) : ¬ IsSSRSafe compat P := by
  intro hsafe
  obtain ⟨Ls, hlen, hLs, σ, hσ, hdel⟩ := hP
  obtain ⟨G, rfl, hG, hleg⟩ := exists_merged hσ
  rw [deleteLocks_eq hG] at hdel
  have hokS : Ok S := ok_of_txnOK fun t => by
    by_cases ht : t < n
    · exact hok t ht
    · have : txn S t = [] := by
        simp only [txn, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
        rintro a ha rfl
        exact ht (hS a ha)
      rw [this]
      exact fun i => i.elim0
  obtain ⟨B, hB, hBS, hns⟩ := exists_not_serializable hokS hA hout
  have hBn : ∀ v ∈ B, v < n := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := hBS v hv
    exact hS a ha
  apply hns
  let G' := (G.filter fun e => decide (e.1 ∈ B)).map fun e => (B.idxOf e.1, e.2)
  have hG' (j : ℕ) : proj j G' = (B.map fun t => Ls.getD t []).getD j [] := by
    by_cases hj : j < B.length
    · rw [proj_restrict hB hj, hG]
      simp [List.getD_eq_getElem?_getD, hj]
    · rw [proj_restrict_nil hj]
      simp [List.getD_eq_getElem?_getD, hj]
  have hleg' : Legal compat G' := by
    intro G₁ G₂ h i j hij v m m' hm hm'
    obtain ⟨Q₀, R₀, hQ₀, rfl, -⟩ := List.map_eq_append_iff.mp h
    obtain ⟨Q, R, hQ, rfl, -⟩ := List.filter_eq_append_iff.mp hQ₀
    by_cases hi : i < B.length
    · by_cases hj : j < B.length
      · rw [proj_restrict hB hi] at hm
        rw [proj_restrict hB hj] at hm'
        exact hleg Q R hQ _ _ (fun h => hij ((hB.getElem_inj_iff).mp h)) v m m' hm hm'
      · rw [proj_restrict_nil hj] at hm'
        exact hm'.elim
    · rw [proj_restrict_nil hi] at hm
      exact hm.elim
  have := hsafe (B.map (txn S))
    (hB.map_on fun x hx y hy h => List.inj_on_of_nodup_map hnd
      (List.mem_range.mpr (hBn x hx)) (List.mem_range.mpr (hBn y hy)) h)
    (fun T hT => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
      exact hok t (hBn t ht))
    (B.map fun t => Ls.getD t []) (by simp)
    (fun j hj => by
      have hj : j < B.length := by simpa using hj
      have := hLs B[j] (hBn _ (List.getElem_mem hj))
      simpa [List.getD_eq_getElem?_getD, hj] using this)
    (G'.map Prod.fst) ((isLegal_iff hG').mpr hleg')
  rw [deleteLocks_eq hG', acts_restrict, hdel, List.length_map] at this
  exact this

end Locks

/-! ### Polynomial-time building blocks -/

section Raw

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

variable {α β δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding δ]

private theorem rawLeft {f : α → β} (hf : PolyRaw f) : PolyRaw fun q : α × δ => f q.1 :=
  PolyRaw.fst.comp hf

private theorem rawRight {f : δ → β} (hf : PolyRaw f) : PolyRaw fun q : α × δ => f q.2 :=
  PolyRaw.snd.comp hf

private theorem rawForall {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have h := PolyRaw.listFlatMap (f := fun a x => if p a x then [] else [false]) hl
    (.ite hp .nil (.const _))
  refine (((h.comp .length).pair (.const 0)).comp .natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  refine forall₂_congr fun x _ => ?_
  cases p a x <;> simp

private theorem rawNeg {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  .boolOp (fun b _ => !b) hp hp

private theorem rawExists {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (l a).any (p a) :=
  (rawNeg (rawForall (p := fun a x => !p a x) hl (rawNeg hp))).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp

private theorem rawSame {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a = y a) := (hx.pair hy).comp .natEq

private theorem rawLess {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a < y a) := (hx.pair hy).comp .natLt

private theorem rawElem {l : α → List ℕ} {x : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw fun a => decide (x a ∈ l a) :=
  (rawExists (p := fun a y => decide (x a = y)) hl (rawSame (rawLeft hx) .snd)).congr
    fun a => by
      rw [Bool.eq_iff_iff]
      simp

private theorem rawSelect {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a x => if p a x then [x] else []) hl
    (.ite hp (.singleton .snd) .nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons x m ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> rfl

/-- A left fold whose step adds a bounded multiple of the size of the item. -/
private theorem rawFold {f : β × δ → β} (hf : PolyRaw f) (K : ℕ)
    (h : ∀ c a, (bitEncode (f (c, a))).length ≤
      (bitEncode c).length + K * ((bitEncode a).length + 1)) :
    PolyRaw fun p : β × List δ => p.2.foldl (fun c a => f (c, a)) p.1 := by
  have hb : ∀ (l : List δ) (c : β), (bitEncode (l.foldl (fun c a => f (c, a)) c)).length ≤
      (bitEncode c).length + K * (bitEncode l).length := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih =>
      intro c
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      have h₁ := ih (f (c, a))
      have h₂ := h c a
      have h₃ : K * ((bitEncode a).length + 1) + K * (bitEncode l).length ≤
          K * (2 * (bitEncode a).length + 1 + (bitEncode l).length) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left K (by omega)
      omega
  refine PolyRaw.foldl hf (Polynomial.C (K + 1) * Polynomial.X) fun c l => (hb l c).trans ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_pair,
    List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
  have : K * (bitEncode l).length ≤ K * (2 * (bitEncode c).length + 1 + (bitEncode l).length) :=
    Nat.mul_le_mul_left K (by omega)
  omega

private theorem rawBackwards : PolyRaw fun l : List δ => l.reverse := by
  have h := rawFold (β := List δ) (δ := δ) (f := fun p => p.2 :: p.1) (.cons .snd .fst) 2
    fun c a => by
      simp only [PolyRaw.encode_cons, List.length_append, length_delimit]
      omega
  refine ((PolyRaw.const []).pair .id |>.comp h).congr fun l => ?_
  have : ∀ (l c : List δ), l.foldl (fun c a => a :: c) c = l.reverse ++ c := by
    intro l
    induction l with
    | nil => intro c; rfl
    | cons a l ih => intro c; rw [List.foldl_cons, ih]; simp
  exact (this l []).trans (List.append_nil _)

private theorem rawDecode (hc : PolyCanonical α) (hd : PolyDecodable α) :
    PolyRaw fun x : List Bool => (bitDecode (α := α) x).toList := by
  have h := PolyRaw.of_bits (PolyRaw.decodeElim hc hd (.singleton .id) ([] : List α))
  exact h.congr fun x => by cases bitDecode (α := α) x <;> rfl

private theorem size_filter_le (l : List δ) (p : δ → Bool) :
    (bitEncode (l.filter p)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split <;> simp only [PolyRaw.encode_cons, List.length_append] <;> omega

end Raw

/-! ### Computing the outgoing edges -/

/-- The scanned suffix, its live entities, its live transactions, and the transactions with an
outgoing edge. -/
private abbrev Scan := Schedule × List ℕ × List ℕ × List ℕ

/-- Extend the scanned suffix by one action at its front. -/
private def extend (s : Scan) (a : Ev) : Scan :=
  (a :: s.1,
    if a.2.2 then s.2.1.filter fun z => !decide (z = a.2.1)
      else if decide (a.1 ∈ s.2.2.1) then a.2.1 :: s.2.1 else s.2.1,
    if a.2.2 && (decide (a.2.1 ∈ s.2.1) || s.1.all fun b => !(decide (b.2.1 = a.2.1) && b.2.2))
      then a.1 :: s.2.2.1 else s.2.2.1,
    if (s.1.any fun b => !decide (b.1 = a.1) && (decide (b.2.1 = a.2.1) && b.2.2)) &&
        (a.2.2 || s.1.any fun b => decide (b.1 = a.1) && b.2.2) ||
          a.2.2 && decide (a.2.1 ∈ s.2.1)
      then a.1 :: s.2.2.2 else s.2.2.2)

/-- The transactions with an outgoing edge. -/
private def outs (Y : Schedule) : List ℕ :=
  (Y.reverse.foldl extend (([], [], [], []) : Scan)).2.2.2

private theorem mem_add {c : Bool} {t u : ℕ} {T : List ℕ} :
    u ∈ (if c then t :: T else T) ↔ u ∈ T ∨ u = t ∧ c = true := by
  cases c <;> simp [or_comm]

private theorem mem_outs (Y : Schedule) (v : ℕ) : v ∈ outs Y ↔ Out Y v := by
  have key : ∀ Y : Schedule, ∃ V T O, Y.foldr (fun a s => extend s a)
      (([], [], [], []) : Scan) = (Y, V, T, O) ∧ (∀ z, z ∈ V ↔ (Live Y).1 z) ∧
        (∀ u, u ∈ T ↔ (Live Y).2 u) ∧ ∀ v, v ∈ O ↔ Out Y v := by
    intro Y
    induction Y with
    | nil => exact ⟨[], [], [], rfl, by simp [Live], by simp [Live], by simp [Out]⟩
    | cons a Y ih =>
      obtain ⟨V, T, O, h, hV, hT, hO⟩ := ih
      obtain ⟨t, x, w⟩ := a
      rw [List.foldr_cons, h]
      have e : (∃ b ∈ Y, ¬ b.1 = t ∧ b.2.1 = x ∧ b.2.2 = true) ↔
          ∃ b ∈ Y, b.1 ≠ t ∧ b.2 = (x, true) := by
        refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [Prod.ext_iff]
      refine ⟨_, _, _, rfl, fun z => ?_, fun u => ?_, fun v => ?_⟩
      · cases w with
        | true => simp [Live, hV, and_comm]
        | false =>
          exact mem_add.trans (or_congr (hV z) (and_congr_right fun _ => by simp [hT]))
      · cases w with
        | true =>
          refine mem_add.trans (or_congr (hT u) (and_congr_right fun _ => ?_))
          have e' : (∀ b ∈ Y, b.2.1 = x → b.2.2 = false) ↔ ∀ b ∈ Y, b.2 ≠ (x, true) := by
            refine forall₂_congr fun b _ => ?_
            obtain ⟨b₁, b₂, b₃⟩ := b
            cases b₃ <;> simp
          rw [← e', ← hV]
          simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.not_eq_true', Bool.and_eq_false_imp]
        | false => exact hT u
      · cases w with
        | true =>
          refine mem_add.trans (or_congr (hO v) (and_congr_right fun _ => ?_))
          rw [← e, ← hV]
          simp only [Bool.true_and, Bool.true_or, Bool.and_true, Bool.or_eq_true, List.any_eq_true,
            Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        | false =>
          refine mem_add.trans (or_congr (hO v) (and_congr_right fun _ => ?_))
          rw [← e]
          simp only [Bool.false_and, Bool.false_or, Bool.or_false, List.any_eq_true,
            Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  obtain ⟨V, T, O, h, -, -, hO⟩ := key Y
  rw [outs, List.foldl_reverse, h]
  exact hO v

section Raw

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

variable {α : Type} [BitstringEncoding α]

private theorem rawExtend : PolyRaw fun q : Scan × Ev => extend q.1 q.2 := by
  have hY : PolyRaw fun q : Scan × Ev => q.1.1 := .comp .fst .fst
  have hV : PolyRaw fun q : Scan × Ev => q.1.2.1 := .comp (.comp .fst .snd) .fst
  have hT : PolyRaw fun q : Scan × Ev => q.1.2.2.1 := .comp (.comp (.comp .fst .snd) .snd) .fst
  have hO : PolyRaw fun q : Scan × Ev => q.1.2.2.2 := .comp (.comp (.comp .fst .snd) .snd) .snd
  have ht : PolyRaw fun q : Scan × Ev => q.2.1 := .comp .snd .fst
  have hx : PolyRaw fun q : Scan × Ev => q.2.2.1 := .comp (.comp .snd .snd) .fst
  have hw : PolyRaw fun q : Scan × Ev => q.2.2.2 := .comp (.comp .snd .snd) .snd
  have bt : PolyRaw fun r : (Scan × Ev) × Ev => r.2.1 := .comp .snd .fst
  have bx : PolyRaw fun r : (Scan × Ev) × Ev => r.2.2.1 := .comp (.comp .snd .snd) .fst
  have bw : PolyRaw fun r : (Scan × Ev) × Ev => r.2.2.2 := .comp (.comp .snd .snd) .snd
  have same : PolyRaw fun r : (Scan × Ev) × Ev => decide (r.2.1 = r.1.2.1) :=
    rawSame bt (rawLeft ht)
  have writes : PolyRaw fun r : (Scan × Ev) × Ev =>
      decide (r.2.2.1 = r.1.2.2.1) && r.2.2.2 :=
    .boolOp and (rawSame bx (rawLeft hx)) bw
  have hlive := rawElem hV hx
  refine .pair (.cons .snd hY) (.pair ?_ (.pair ?_ ?_))
  · exact .ite hw
      (rawSelect (p := fun (q : Scan × Ev) z => !decide (z = q.2.2.1)) hV
        (rawNeg (rawSame .snd (rawLeft hx))))
      (.ite (rawElem hT ht) (.cons hx hV) hV)
  · exact .ite (.boolOp and hw (.boolOp or hlive
      (rawForall (p := fun (q : Scan × Ev) b => !(decide (b.2.1 = q.2.2.1) && b.2.2)) hY
        (rawNeg writes)))) (.cons ht hT) hT
  · exact .ite (.boolOp or (.boolOp and
      (rawExists (p := fun (q : Scan × Ev) b =>
        !decide (b.1 = q.2.1) && (decide (b.2.1 = q.2.2.1) && b.2.2)) hY
          (.boolOp and (rawNeg same) writes))
      (.boolOp or hw (rawExists (p := fun (q : Scan × Ev) b => decide (b.1 = q.2.1) && b.2.2) hY
        (.boolOp and same bw)))) (.boolOp and hw hlive)) (.cons ht hO) hO

private theorem size_extend (s : Scan) (a : Ev) : (bitEncode (extend s a)).length ≤
    (bitEncode s).length + 20 * ((bitEncode a).length + 1) := by
  obtain ⟨Y, V, T, O⟩ := s
  obtain ⟨t, x, w⟩ := a
  have h₁ : ∀ (c : Bool) (l : List ℕ) (y : ℕ), (bitEncode (if c then y :: l else l)).length ≤
      (bitEncode l).length + 2 * (bitEncode y).length + 1 := by
    intro c l y
    cases c <;> simp only [PolyRaw.encode_cons, List.length_append, length_delimit, ite_true,
      Bool.false_eq_true, ite_false] <;> omega
  have hV : (bitEncode (if w then V.filter fun z => !decide (z = x)
      else if decide (t ∈ T) then x :: V else V)).length ≤
        (bitEncode V).length + 2 * (bitEncode x).length + 1 := by
    cases w with
    | true =>
      have := size_filter_le V fun z => !decide (z = x)
      simp only [ite_true]
      omega
    | false => simpa using h₁ (decide (t ∈ T)) V x
  have hT := h₁ (w && (decide (x ∈ V) || Y.all fun b => !(decide (b.2.1 = x) && b.2.2))) T t
  have hO := h₁ ((Y.any fun b => !decide (b.1 = t) && (decide (b.2.1 = x) && b.2.2)) &&
        (w || Y.any fun b => decide (b.1 = t) && b.2.2) || w && decide (x ∈ V)) O t
  simp only [extend, PolyRaw.encode_pair, PolyRaw.encode_cons, List.length_append, length_delimit,
    PolyRaw.encode_bool, List.length_cons, List.length_nil]
  omega

private theorem rawOuts : PolyRaw outs := by
  have h := rawFold (f := fun q : Scan × Ev => extend q.1 q.2) rawExtend 20 size_extend
  exact (((PolyRaw.const (([], [], [], []) : Scan)).pair rawBackwards).comp h).comp
    ((PolyRaw.snd.comp .snd).comp .snd)

/-- The certificate `A` is a nonempty list of transactions each of which has an outgoing edge in
the subschedule of `A`. -/
private def certifies (S : Schedule) (A : List ℕ) : Bool :=
  (A.any fun _ => true) && A.all fun v => decide (v ∈ outs (S.filter fun a => decide (a.1 ∈ A)))

private theorem certifies_iff (S : Schedule) (A : List ℕ) : certifies S A = true ↔
    A ≠ [] ∧ ∀ v ∈ A, Out (S.filter fun a => decide (a.1 ∈ A)) v := by
  simp only [certifies, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
    mem_outs, and_true]
  exact and_congr_left fun _ =>
    ⟨fun ⟨_, h⟩ => List.ne_nil_of_mem h, List.exists_mem_of_ne_nil A⟩

private theorem rawCertifies : PolyRaw fun q : Schedule × List ℕ => certifies q.1 q.2 := by
  have hW : PolyRaw fun q : Schedule × List ℕ => outs (q.1.filter fun a => decide (a.1 ∈ q.2)) :=
    .comp (rawSelect (p := fun (q : Schedule × List ℕ) a => decide (a.1 ∈ q.2)) .fst
      (rawElem (rawLeft .snd) (rawRight .fst))) rawOuts
  exact .boolOp and (rawExists (p := fun _ _ => true) .snd (.const true))
    (rawForall (p := fun (q : Schedule × List ℕ) v =>
      decide (v ∈ outs (q.1.filter fun a => decide (a.1 ∈ q.2)))) .snd
        (rawElem (rawLeft hW) .snd))

/-! ### Checking well-formedness -/

private theorem eq_iff_zip : ∀ l m : List Act,
    l = m ↔ l.length = m.length ∧ ∀ p ∈ l.zip m, p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp
  | cons a l ih =>
    intro m
    cases m with
    | nil => simp
    | cons b m =>
      rw [List.cons.injEq, ih, List.zip_cons_cons, List.forall_mem_cons, Prod.ext_iff]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      tauto

/-- Transactions `t` and `u` have the same actions. -/
private def sameTxn (S : Schedule) (t u : ℕ) : Bool :=
  decide ((txn S t).length = (txn S u).length) &&
    ((txn S t).zip (txn S u)).all fun p => decide (p.1.1 = p.2.1) && (p.1.2 == p.2.2)

private theorem sameTxn_iff (S : Schedule) (t u : ℕ) :
    sameTxn S t u = true ↔ txn S t = txn S u := by
  rw [eq_iff_zip]
  simp [sameTxn]

private theorem rawTxn {S : α → Schedule} {t : α → ℕ} (hS : PolyRaw S) (ht : PolyRaw t) :
    PolyRaw fun a => txn (S a) (t a) :=
  (PolyRaw.listMap (f := fun _ (b : Ev) => (b.2.1, b.2.2))
    (rawSelect (p := fun a (b : Ev) => decide (b.1 = t a)) hS
      (rawSame (rawRight .fst) (rawLeft ht)))
    (.pair (.comp (.comp .snd .snd) .fst) (.comp (.comp .snd .snd) .snd))).congr fun _ => rfl

private theorem rawSameTxn {S : α → Schedule} {t u : α → ℕ} (hS : PolyRaw S) (ht : PolyRaw t)
    (hu : PolyRaw u) : PolyRaw fun a => sameTxn (S a) (t a) (u a) := by
  have h₁ := rawTxn hS ht
  have h₂ := rawTxn hS hu
  refine .boolOp and (rawSame (h₁.comp .length) (h₂.comp .length))
    (rawForall (p := fun _ (p : Act × Act) => decide (p.1.1 = p.2.1) && (p.1.2 == p.2.2))
      ((h₁.pair h₂).comp .zip) (.boolOp and (rawSame ?_ ?_) (.boolOp (· == ·) ?_ ?_)))
  · exact .comp (.comp .snd .fst) .fst
  · exact .comp (.comp .snd .snd) .fst
  · exact .comp (.comp .snd .fst) .snd
  · exact .comp (.comp .snd .snd) .snd

/-- No transaction touches an entity after writing it. -/
private def orderly (S : Schedule) : Bool :=
  S.zipIdx.all fun p => S.zipIdx.all fun q => !(decide (p.2 < q.2) &&
    (decide (p.1.1 = q.1.1) && (p.1.2.2 && decide (q.1.2.1 = p.1.2.1))))

private theorem orderly_iff (S : Schedule) : orderly S = true ↔ Ok S := by
  unfold Ok
  rw [List.pairwise_iff_getElem]
  simp only [orderly, List.all_eq_true, List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h i j hi hj hij he hw hx
    have := h (S[i], i) (by simp [hi]) (S[j], j) (by simp [hj])
    simp [hij, he, hw, hx] at this
  · rintro h ⟨a, i⟩ ha ⟨b, j⟩ hb
    dsimp only at ha hb ⊢
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have := h i j hi hj
    simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
    exact this

private theorem rawOrderly : PolyRaw orderly := by
  have hz : PolyRaw fun S : Schedule => S.zipIdx := .zipIdx
  let R := (Schedule × (Ev × ℕ)) × (Ev × ℕ)
  have hp : PolyRaw fun r : R => r.1.2 := .comp .fst .snd
  have hq : PolyRaw fun r : R => r.2 := .snd
  refine rawForall (p := fun (S : Schedule) p => S.zipIdx.all fun q => !(decide (p.2 < q.2) &&
    (decide (p.1.1 = q.1.1) && (p.1.2.2 && decide (q.1.2.1 = p.1.2.1))))) hz
    (rawForall (p := fun (r : Schedule × (Ev × ℕ)) q => !(decide (r.2.2 < q.2) &&
      (decide (r.2.1.1 = q.1.1) && (r.2.1.2.2 && decide (q.1.2.1 = r.2.1.2.1)))))
      (rawLeft hz) (rawNeg (.boolOp and (rawLess (hp.comp .snd) (hq.comp .snd))
        (.boolOp and (rawSame ?_ ?_) (.boolOp and ?_ (rawSame ?_ ?_))))))
  · exact (hp.comp .fst).comp .fst
  · exact (hq.comp .fst).comp .fst
  · exact ((hp.comp .fst).comp .snd).comp .snd
  · exact ((hq.comp .fst).comp .snd).comp .fst
  · exact ((hp.comp .fst).comp .snd).comp .fst

/-- Decides `WellFormed`; the bound on the number of transactions keeps the ranges short. -/
private def wellFormed (i : MultiversionSerializabilityInstance) : Bool :=
  (i.2.all fun a => decide (a.1 < i.1)) && (decide (i.1 < i.2.length + 2) && (orderly i.2 &&
    (List.range (0 :: i.2.map Prod.fst).length).all fun t =>
      (List.range (0 :: i.2.map Prod.fst).length).all fun u =>
        !(decide (t < i.1) && (decide (u < t) && sameTxn i.2 t u))))

private theorem txn_eq_nil {S : Schedule} {t : ℕ} (h : ∀ a ∈ S, a.1 ≠ t) : txn S t = [] := by
  simpa [txn, List.filter_eq_nil_iff] using h

private theorem txnOK_of_ok {S : Schedule} (h : Ok S) (t : ℕ) : TxnOK (txn S t) := by
  have hp : (txn S t).Pairwise fun c d => c.2 = true → d.1 ≠ c.1 := by
    rw [txn, List.pairwise_map, List.pairwise_filter]
    refine h.imp fun {a b} h ha hb hw => h ?_ hw
    rw [beq_iff_eq] at ha hb
    rw [ha, hb]
  exact fun i j hij => List.pairwise_iff_getElem.mp hp i j i.2 j.2 hij

/-- At most one of pairwise distinct transactions has no action. -/
private theorem card_le {n : ℕ} {S : Schedule} (h : ((List.range n).map (txn S)).Nodup) :
    n ≤ S.length + 1 := by
  by_cases hex : ∃ t < n, ∀ a ∈ S, a.1 ≠ t
  · obtain ⟨t, ht, hS⟩ := hex
    have hsub : List.range n ⊆ t :: S.map Prod.fst := by
      intro u hu
      by_cases hSu : ∀ a ∈ S, a.1 ≠ u
      · have := List.inj_on_of_nodup_map h hu (List.mem_range.mpr ht)
          ((txn_eq_nil hSu).trans (txn_eq_nil hS).symm)
        rw [this]
        exact List.mem_cons_self
      · push Not at hSu
        obtain ⟨a, ha, rfl⟩ := hSu
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)
    simpa using (List.nodup_range.subperm hsub).length_le
  · push Not at hex
    have hsub : List.range n ⊆ S.map Prod.fst := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := hex u (List.mem_range.mp hu)
      exact List.mem_map_of_mem ha
    have := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range, List.length_map] at this
    omega

private theorem wellFormed_iff (i : MultiversionSerializabilityInstance) :
    wellFormed i = true ↔ WellFormed i := by
  obtain ⟨n, S⟩ := i
  simp only [wellFormed, WellFormed, Bool.and_eq_true, orderly_iff, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, List.length_cons, List.length_map, Bool.not_eq_true',
    Bool.and_eq_false_imp]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, ?_, fun t _ => txnOK_of_ok h₃ t⟩
    refine List.Nodup.map_on (fun t ht u hu h => ?_) List.nodup_range
    rw [List.mem_range] at ht hu
    have key : ∀ t u, t < n → u < t → txn S t ≠ txn S u := fun t u ht hut h => by
      have := h₄ t (by omega) u (by omega) ht hut
      rw [(sameTxn_iff S t u).mpr h] at this
      cases this
    rcases lt_trichotomy t u with htu | htu | htu
    · exact absurd h.symm (key u t hu htu)
    · exact htu
    · exact absurd h (key t u ht htu)
  · rintro ⟨h₁, h₂, h₃⟩
    have := card_le h₂
    refine ⟨h₁, by omega, ok_of_txnOK fun t => ?_, fun t _ u _ ht hut => ?_⟩
    · by_cases ht : t < n
      · exact h₃ t ht
      · rw [txn_eq_nil fun a ha h => ht (by simpa [h] using h₁ a ha)]
        exact fun i => i.elim0
    · by_contra h
      have := (sameTxn_iff S t u).mp (by simpa using h)
      exact hut.ne' (List.inj_on_of_nodup_map h₂ (List.mem_range.mpr ht)
        (List.mem_range.mpr (hut.trans ht)) this)

private theorem rawWellFormed : PolyRaw wellFormed := by
  let I := MultiversionSerializabilityInstance
  have hn : PolyRaw fun i : I => i.1 := .fst
  have hS : PolyRaw fun i : I => i.2 := .snd
  have hl : PolyRaw fun i : I => 0 :: i.2.map fun a => a.1 :=
    .cons (.const 0) (PolyRaw.listMap (f := fun _ (a : Ev) => a.1) hS (rawRight .fst))
  have hr : PolyRaw fun i : I => List.range (0 :: i.2.map Prod.fst).length := by
    have := hl.comp .rangeLength
    exact this
  have hm := ((hS.comp .length).comp .succ).comp .succ
  refine .boolOp and (rawForall (p := fun (i : I) a => decide (a.1 < i.1)) hS
    (rawLess (rawRight .fst) (rawLeft hn))) (.boolOp and
      (rawLess hn hm) (.boolOp and
        (.comp hS rawOrderly) (rawForall (p := fun (i : I) t =>
          (List.range (0 :: i.2.map Prod.fst).length).all fun u =>
            !(decide (t < i.1) && (decide (u < t) && sameTxn i.2 t u))) hr
          (rawForall (p := fun (r : I × ℕ) u =>
            !(decide (r.2 < r.1.1) && (decide (u < r.2) && sameTxn r.1.2 r.2 u)))
            (rawLeft hr) (rawNeg (.boolOp and (rawLess ?_ ?_) (.boolOp and (rawLess .snd ?_)
              (rawSameTxn ?_ ?_ .snd))))))))
  · exact rawLeft .snd
  · exact rawLeft (rawLeft hn)
  · exact rawLeft .snd
  · exact rawLeft (rawLeft hS)
  · exact rawLeft .snd

/-- The verifier: decode the instance and a list of transactions, check that the instance is well
formed, and check the certificate. -/
private def verifier (z : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultiversionSerializabilityInstance) z.1).toList.any fun i =>
    (bitDecode (α := List ℕ) z.2).toList.any fun A => wellFormed i && certifies i.2 A

private theorem isPolyTime_verifier : IsPolyTime verifier := by
  let I := MultiversionSerializabilityInstance
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have hi : PolyRaw fun z : List Bool × List Bool => (bitDecode (α := I) z.1).toList :=
    rawLeft (rawDecode
      (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn
        (polyCanonical_prod cn polyCanonical_bool))))
      (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn
        (polyDecodable_prod dn polyDecodable_bool)))))
  have hA : PolyRaw fun z : List Bool × List Bool => (bitDecode (α := List ℕ) z.2).toList :=
    rawRight (rawDecode (polyCanonical_list cn) (polyDecodable_list dn))
  refine PolyRaw.isPolyTime (rawExists (p := fun (z : List Bool × List Bool) (i : I) =>
    (bitDecode (α := List ℕ) z.2).toList.any fun A => wellFormed i && certifies i.2 A) hi
    (rawExists (p := fun (r : (List Bool × List Bool) × I) A =>
      wellFormed r.2 && certifies r.2.2 A) (rawLeft hA) (.boolOp and ?_ ?_)))
  · exact .comp (rawLeft .snd) rawWellFormed
  · have hS : PolyRaw fun r : ((List Bool × List Bool) × I) × List ℕ => r.1.2.2 :=
      rawLeft (rawRight .snd)
    exact (hS.pair .snd).comp rawCertifies

end Raw

/-! ### The certificate -/

private theorem feasible_iff {i : MultiversionSerializabilityInstance} (h : WellFormed i) :
    ScheduleNotOutputBySafeLockingPolicyFeasible i ↔ ∃ A : List ℕ, A ≠ [] ∧
      ∀ v ∈ A, Out (i.2.filter fun a => decide (a.1 ∈ A)) v := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  constructor
  · intro hf
    by_contra hA
    push Not at hA
    obtain ⟨P, hP, hprod, hsafe⟩ := exists_safe_policy h₁ hA
    exact hf Unit (ℕ × ℕ) Meet P hP hprod hsafe
  · rintro ⟨A, hA, hout⟩ LV M compat P - hP
    exact not_safe h₁ h₂ h₃ hA hout hP

open MetaMathlibExt BitstringEncoding in
/-- A certificate without repetitions is polynomially bounded. -/
private theorem size_certificate_le {x : List Bool} {i : MultiversionSerializabilityInstance}
    (hx : bitDecode x = some i) (h : WellFormed i) {A : List ℕ}
    (hout : ∀ v ∈ A, Out (i.2.filter fun a => decide (a.1 ∈ A)) v) :
    (bitEncode A.dedup).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
  have hS : i.2.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  have hn : i.1 ≤ i.2.length + 1 := card_le h.2.1
  have hlt : ∀ v ∈ A.dedup, v < i.1 := by
    intro v hv
    obtain ⟨X, y, w, Y, e, -⟩ := (hout v (List.mem_dedup.mp hv)).split
    have : (v, y, w) ∈ i.2.filter fun a => decide (a.1 ∈ A) := by rw [e]; simp
    exact h.1 _ (List.mem_filter.mp this).1
  refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ _ ?_ fun v hv =>
    (hlt v hv).trans_le (by omega)
  have := (A.nodup_dedup.subperm (l₂ := List.range i.1) fun v hv =>
    List.mem_range.mpr (hlt v hv)).length_le
  rw [List.length_range] at this
  omega

/-- **SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem scheduleNotOutputBySafeLockingPolicy_mem_NP :
    scheduleNotOutputBySafeLockingPolicyDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨(Polynomial.X + 1) * (2 * (Polynomial.X + 1) + 1), verifier, isPolyTime_verifier,
    fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MultiversionSerializabilityInstance) x with
  | none => simp [scheduleNotOutputBySafeLockingPolicyDec, verifier, hx]
  | some i =>
    simp only [scheduleNotOutputBySafeLockingPolicyDec, verifier, hx, decide_eq_true_eq,
      Option.toList_some, List.any_cons, List.any_nil, Bool.or_false]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨A, hA, hout⟩ := (feasible_iff hw).mp hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode A.dedup, ?_, ?_⟩
      · simpa using size_certificate_le hx hw hout
      · rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
        simp only [Option.toList_some, List.any_cons, List.any_nil, Bool.or_false,
          Bool.and_eq_true, wellFormed_iff, certifies_iff, List.mem_dedup]
        refine ⟨hw, fun h => hA ?_, hout⟩
        exact (List.dedup_eq_nil A).mp h
    · rintro ⟨w, -, hv⟩
      obtain ⟨A, -, hA⟩ := List.any_eq_true.mp hv
      rw [Bool.and_eq_true, wellFormed_iff, certifies_iff] at hA
      exact ⟨hA.1, (feasible_iff hA.1).mpr ⟨A, hA.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy
