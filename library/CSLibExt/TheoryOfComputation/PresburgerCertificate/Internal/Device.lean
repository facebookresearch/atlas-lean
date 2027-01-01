/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.Universal.Diagonalization
public import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Device
import CSLibExt.Computability.Complexity.PneqEXP
import Mathlib.Tactic.IntervalCases

/-!
# Loading an input, guessing a certificate and running a machine

For a code `c` of a one-tape machine, the register device with rules `certRules c blk pre` loads the
word `w = input blk pre d` like the device of `PresburgerLowerBound.Internal.Device`, guesses a word
`y`, writes it in its self-delimiting form to the left of `w`, and runs the machine of `c` on the
result. If the machine decides `L`, then the device can reach one of the pairs `certFinals c` from
some starting position exactly when `L` accepts `delimit y ++ w` for some `y`.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerCertificate.Internal

open Cslib.Logic.FischerRabinWanted Cslib.Logic.PresburgerLowerBound.Internal
open Cslib.Turing.Universal
open MetaMathlibExt.BitstringEncoding (delimit)

/- The rule that in state `q` reads `r`, writes `z`, moves the head from `h` to the position `h'`
with `h + u = h' + v` and enters the state `q'`. -/
def moveRule (q r q' z u v : ℕ) : Rule := ⟨q, r, q', z, u, v, 1, 0, 0, 0, 0⟩

/- The rules that write a word in self-delimiting form to the left of the input, from right to
left. State `2` is on the first cell of the input, and state `6` is the initial state of the
machine. -/
def guessRules : List Rule :=
  [moveRule 2 0 3 0 0 1, moveRule 2 1 3 1 0 1, moveRule 2 2 3 2 0 1, moveRule 3 0 4 1 0 1,
    moveRule 4 0 5 1 0 1, moveRule 4 0 5 2 0 1, moveRule 5 0 4 2 0 1, moveRule 4 0 6 0 1 0]

/- The rule for an entry of the table of a code, whose state `q` becomes `q + 6`. -/
def actRule (q a q' : ℕ) : ℕ → Rule
  | 0 => moveRule (q + 6) a (q' + 6) a 0 1
  | 1 => moveRule (q + 6) a (q' + 6) a 1 0
  | b + 2 => moveRule (q + 6) a (q' + 6) b 0 0

/- The rules that simulate the machine of `c`. -/
def codeRules (c : Code) : List Rule :=
  (List.range c.table.length).flatMap fun q =>
    (List.range (c.table.getD q []).length).flatMap fun a =>
      (c.lookup q a).toList.map fun e => actRule q a e.1 e.2

/- All rules of the device. -/
def certRules (c : Code) (blk : Bool → List Bool) (pre : List Bool) : List Rule :=
  loadRules blk pre ++ (guessRules ++ codeRules c)

/- The pairs (state, scanned symbol) at which the machine of `c` halts and accepts. -/
noncomputable def certFinals (c : Code) : List (ℕ × ℕ) :=
  (c.states.toList.filter fun q => (c.lookup q 2).isNone).map fun q => (q + 6, 2)

private theorem mem_codeRules {c : Code} {ρ : Rule} :
    ρ ∈ codeRules c ↔ ∃ q a e, c.lookup q a = some e ∧ ρ = actRule q a e.1 e.2 := by
  simp only [codeRules, List.mem_flatMap, List.mem_range, List.mem_map, Option.mem_toList]
  constructor
  · rintro ⟨q, -, a, -, e, he, rfl⟩
    exact ⟨q, a, e, he, rfl⟩
  · rintro ⟨q, a, e, he, rfl⟩
    have h := he
    rw [Code.lookup, Option.join_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨row, h1, h2⟩ := h
    obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨h4, -⟩ := List.getElem?_eq_some_iff.1 h2
    exact ⟨q, h3, a, by rwa [List.getD_eq_getElem _ _ h3], e, he, rfl⟩

private theorem mem_certFinals {c : Code} {x : ℕ × ℕ} :
    x ∈ certFinals c ↔ ∃ q ∈ c.states, c.lookup q 2 = none ∧ x = (q + 6, 2) := by
  simp only [certFinals, List.mem_map, List.mem_filter, Finset.mem_toList,
    Option.isNone_iff_eq_none]
  exact ⟨fun ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, h1, h2, h3.symm⟩,
    fun ⟨q, h1, h2, h3⟩ => ⟨q, ⟨h1, h2⟩, h3.symm⟩⟩

/-! ### Tapes -/

/- The word `u` is written just to the right of the position `h`; the other cells are blank. -/
private def Word (f : ℕ → ℕ) (h : ℕ) (u : List ℕ) : Prop :=
  (∀ x ≤ h, f x = 0) ∧ ∀ j, f (h + 1 + j) = u.getD j 0

private theorem Word.update {f : ℕ → ℕ} {h : ℕ} {u : List ℕ} (hf : Word f (h + 1) u) (z : ℕ) :
    Word (Function.update f (h + 1) z) h (z :: u) := by
  refine ⟨fun x hx => ?_, fun j => ?_⟩
  · rw [Function.update_of_ne (by omega), hf.1 x (by omega)]
  · cases j with
    | zero => simp
    | succ j =>
      rw [Function.update_of_ne (by omega), show h + 1 + (j + 1) = h + 1 + 1 + j by omega, hf.2]
      simp

private theorem getD_bitSym_le (u : List Bool) (j : ℕ) : (u.map bitSym).getD j 0 ≤ 2 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[j]? with
  | none => simp
  | some b => cases b <;> simp [bitSym]

private theorem Word.le_two {f : ℕ → ℕ} {h : ℕ} {u : List Bool} (hf : Word f h (u.map bitSym))
    (x : ℕ) : f x ≤ 2 := by
  by_cases hx : x ≤ h
  · rw [hf.1 x hx]; omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_le hx)
    rw [show h.succ + j = h + 1 + j from rfl, hf.2]
    exact getD_bitSym_le u j

/-! ### Simulating the machine -/

/- The device configuration `e` represents the machine configuration `k`. -/
private def Rep (e : Cfg) (k : Code.Cfg) : Prop :=
  e.q = k.q + 6 ∧ e.f e.h = k.head ∧ (∀ j, e.f (e.h + 1 + j) = k.right.getD j 0) ∧
    ∀ j < e.h, e.f (e.h - 1 - j) = k.left.getD j 0

private theorem headI_eq (l : List ℕ) : l.headI = l.getD 0 0 := by cases l <;> rfl

private theorem getD_tail (l : List ℕ) (j : ℕ) : l.tail.getD j 0 = l.getD (j + 1) 0 := by
  cases l <;> simp

variable {c : Code} {blk : Bool → List Bool} {pre : List Bool} {D B : ℕ}

private theorem Rep.act {e e' : Cfg} {k : Code.Cfg} (h : Rep e k) {q' s : ℕ} {ρ : Rule} {z : ℕ}
    (hρ : ρ = actRule k.q k.head q' s)
    (h1 : ρ.Applies D e.q (e.f e.h) z e.h e.y e'.q e'.h e'.y)
    (h2 : e'.f = Function.update e.f e.h z) : Rep e' (k.act q' s) := by
  obtain ⟨h3, h4, h5, h6⟩ := h
  match s with
  | 0 =>
    subst hρ
    obtain ⟨-, -, rfl, h7, h8, -⟩ := h1
    simp only [actRule, moveRule] at h7 h8 h2
    have h9 : e.h = e'.h + 1 := by omega
    have h10 : e'.f = e.f := by rw [h2, ← h4, Function.update_eq_self]
    refine ⟨h7, ?_, fun j => ?_, fun j hj => ?_⟩
    · rw [h10, Code.Cfg.act, headI_eq, ← h6 0 (by omega), h9]
      rfl
    · rw [h10]
      cases j with
      | zero => rw [Nat.add_zero, ← h9, h4]; rfl
      | succ j => rw [show e'.h + 1 + (j + 1) = e.h + 1 + j by omega, h5]; rfl
    · rw [h10, Code.Cfg.act, getD_tail, ← h6 (j + 1) (by omega)]
      congr 1
      omega
  | 1 =>
    subst hρ
    obtain ⟨-, -, rfl, h7, h8, -⟩ := h1
    simp only [actRule, moveRule] at h7 h8 h2
    have h9 : e'.h = e.h + 1 := by omega
    have h10 : e'.f = e.f := by rw [h2, ← h4, Function.update_eq_self]
    refine ⟨h7, ?_, fun j => ?_, fun j hj => ?_⟩
    · rw [h10, h9, Code.Cfg.act, headI_eq, ← h5 0]
    · rw [h10, h9, Code.Cfg.act, getD_tail, ← h5 (j + 1),
        show e.h + 1 + 1 + j = e.h + 1 + (j + 1) by omega]
    · rw [h10]
      cases j with
      | zero => rw [h9, show e.h + 1 - 1 - 0 = e.h by omega, h4]; rfl
      | succ j =>
        rw [h9, show e.h + 1 - 1 - (j + 1) = e.h - 1 - j by omega, h6 j (by omega)]
        rfl
  | b + 2 =>
    subst hρ
    obtain ⟨-, -, rfl, h7, h8, -⟩ := h1
    simp only [actRule, moveRule] at h7 h8 h2
    have h9 : e'.h = e.h := by omega
    refine ⟨h7, ?_, fun j => ?_, fun j hj => ?_⟩
    · rw [h2, h9, Function.update_self]
      rfl
    · rw [h2, h9, Function.update_of_ne (by omega), h5]
      rfl
    · rw [h2, h9, Function.update_of_ne (by omega), h6 j (by omega)]
      rfl

private theorem exists_actRule (q a q' s : ℕ) : ∃ z u v,
    actRule q a q' s = moveRule (q + 6) a (q' + 6) z u v ∧ u ≤ 1 ∧ v ≤ 1 ∧ (z = a ∨ z ≤ s) := by
  match s with
  | 0 => exact ⟨a, 0, 1, rfl, by omega, by omega, .inl rfl⟩
  | 1 => exact ⟨a, 1, 0, rfl, by omega, by omega, .inl rfl⟩
  | b + 2 => exact ⟨b, 0, 0, rfl, by omega, by omega, .inr (by omega)⟩

private theorem step_moveRule {R : List Rule} {q r q' z u v h' : ℕ}
    (hR : moveRule q r q' z u v ∈ R) {e : Cfg} (h1 : e.q = q) (h2 : e.f e.h = r)
    (h3 : e.h + u = h' + v) :
    Step D R e ⟨q', h', 0, Function.update e.f e.h z⟩ :=
  ⟨_, hR, z, ⟨h1, h2, rfl, rfl, h3, e.y, by simp [moveRule], by simp [moveRule]⟩, rfl⟩

private theorem mem_guessRules {q r q' z u v : ℕ} (h : moveRule q r q' z u v ∈ guessRules) :
    (q = 2 ∧ q' = 3 ∧ z = r ∧ u = 0 ∧ v = 1) ∨
      (q = 3 ∧ r = 0 ∧ q' = 4 ∧ z = 1 ∧ u = 0 ∧ v = 1) ∨
      (q = 4 ∧ r = 0 ∧ q' = 5 ∧ (z = 1 ∨ z = 2) ∧ u = 0 ∧ v = 1) ∨
      (q = 5 ∧ r = 0 ∧ q' = 4 ∧ z = 2 ∧ u = 0 ∧ v = 1) ∨
      (q = 4 ∧ r = 0 ∧ q' = 6 ∧ z = 0 ∧ u = 1 ∧ v = 0) := by
  simp only [guessRules, moveRule, List.mem_cons, Rule.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h <;>
    simp

/- A step from a state above `1` uses a rule that guesses or a rule of the machine. -/
private theorem exists_rule_of_step {e e' : Cfg} (hs : Step D (certRules c blk pre) e e')
    (hq : 2 ≤ e.q) : ∃ q r q' z u v, (moveRule q r q' z u v ∈ guessRules ∨
      ∃ q₀ a x, c.lookup q₀ a = some x ∧ moveRule q r q' z u v = actRule q₀ a x.1 x.2) ∧
        (moveRule q r q' z u v).Applies D e.q (e.f e.h) z e.h e.y e'.q e'.h e'.y ∧
          e'.f = Function.update e.f e.h z := by
  obtain ⟨ρ, hρ, z, h1, h2⟩ := hs
  rcases List.mem_append.1 hρ with hρ | hρ
  · have := le_one_of_mem_loadRules hρ
    have := h1.1
    omega
  rcases List.mem_append.1 hρ with hρ | hρ
  · have h3 : ∃ q r q' z u v, ρ = moveRule q r q' z u v := by
      simp only [guessRules, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, rfl⟩
    obtain ⟨q, r, q', z', u, v, rfl⟩ := h3
    obtain rfl : z = z' := h1.2.2.1
    exact ⟨q, r, q', z, u, v, .inl hρ, h1, h2⟩
  · obtain ⟨q₀, a, x, h3, rfl⟩ := mem_codeRules.1 hρ
    obtain ⟨z', u, v, h4, -⟩ := exists_actRule q₀ a x.1 x.2
    rw [h4] at h1
    obtain rfl : z = z' := h1.2.2.1
    exact ⟨_, _, _, z, u, v, .inr ⟨q₀, a, x, h3, h4.symm⟩, h1, h2⟩

/- A step from a representing configuration is a step of the machine. -/
private theorem Rep.exists_codeStep {e e' : Cfg} {k : Code.Cfg} (h : Rep e k)
    (hs : Step D (certRules c blk pre) e e') : ∃ k', c.step k = some k' ∧ Rep e' k' := by
  obtain ⟨q, r, q', z, u, v, h1, h2, h3⟩ := exists_rule_of_step hs (by have := h.1; omega)
  have h4 : e.q = q := h2.1
  have h5 : e.f e.h = r := h2.2.1
  have h6 := h.1
  rcases h1 with h1 | ⟨q₀, a, ⟨q₁, s⟩, h1, h7⟩
  · have := mem_guessRules h1
    omega
  obtain ⟨z', u', v', h8, -⟩ := exists_actRule q₀ a q₁ s
  have h9 := h7.trans h8
  simp only [moveRule, Rule.mk.injEq] at h9
  obtain rfl : k.q = q₀ := by omega
  obtain rfl : k.head = a := by rw [← h.2.1]; omega
  rw [h7] at h2
  exact ⟨k.act q₁ s, by rw [Code.step, h1]; rfl, h.act rfl h2 h3⟩

/- A step of the machine is simulated if the head position is positive. -/
private theorem Rep.exists_step {S : ℕ} (hS : ∀ q a x, c.lookup q a = some x → x.1 ≤ S ∧ x.2 ≤ S)
    {e : Cfg} {k k' : Code.Cfg} (h : Rep e k) (hs : c.step k = some k') (h0 : 0 < e.h)
    (hf : ∀ x, e.f x ≤ S) : ∃ e', Step D (certRules c blk pre) e e' ∧ Rep e' k' ∧
      e.h ≤ e'.h + 1 ∧ e'.h ≤ e.h + 1 ∧ e'.y = 0 ∧ e'.q ≤ S + 6 ∧ ∀ x, e'.f x ≤ S := by
  obtain ⟨⟨q', s⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨z, u, v, h2, h3, h4, h5⟩ := exists_actRule k.q k.head q' s
  have h6 : moveRule (k.q + 6) k.head (q' + 6) z u v ∈ certRules c blk pre :=
    List.mem_append_right _ (List.mem_append_right _ (mem_codeRules.2 ⟨_, _, _, h1, h2.symm⟩))
  have h7 := step_moveRule (D := D) h6 (h' := e.h + u - v) h.1 h.2.1 (by omega)
  have h8 := hS _ _ _ h1
  refine ⟨_, h7, h.act (D := D) h2.symm ⟨h.1, h.2.1, rfl, rfl, by simp only [moveRule]; omega,
    e.y, by simp [moveRule], by simp [moveRule]⟩ rfl, by simp only; omega, by simp only; omega, rfl,
    by simp only; omega, fun x => ?_⟩
  by_cases hx : x = e.h
  · subst hx
    simp only [Function.update_self]
    rcases h5 with rfl | h5
    · rw [← h.2.1]; exact hf _
    · exact h5.trans h8.2
  · simpa only [Function.update_of_ne hx] using hf x

/- Every run of the machine is simulated by a bounded run of the device if the head starts far
enough to the right. -/
private theorem Rep.exists_run {S : ℕ} (hS : ∀ q a x, c.lookup q a = some x → x.1 ≤ S ∧ x.2 ≤ S)
    (hB' : S + 6 ≤ B) (T : ℕ) : ∀ {e : Cfg} {k : Code.Cfg}, Rep e k → T ≤ e.h → (∀ x, e.f x ≤ S) →
      e.y = 0 → e.q ≤ S + 6 → e.h + T ≤ B → ∃ n ≤ T, ∃ e',
        Run D (certRules c blk pre) B n e e' ∧ Rep e' (c.stepOrStay^[T] k) := by
  induction T with
  | zero =>
    intro e k h _ hf hy hq hB
    exact ⟨0, le_rfl, e, .refl ⟨by omega, by omega, by omega, fun x => (hf x).trans (by omega)⟩, h⟩
  | succ T ih =>
    intro e k h h0 hf hy hq hB
    rw [Function.iterate_succ_apply]
    cases hs : c.step k with
    | none =>
      rw [Code.stepOrStay, hs, Option.getD_none]
      obtain ⟨n, h1, h2⟩ := ih h (by omega) hf hy hq (by omega)
      exact ⟨n, by omega, h2⟩
    | some k' =>
      rw [Code.stepOrStay, hs, Option.getD_some]
      obtain ⟨e₁, h1, h2, h3, h4, h5, h6, h7⟩ :=
        h.exists_step (D := D) (blk := blk) (pre := pre) hS hs (by omega) hf
      obtain ⟨n, h8, e', h9, h10⟩ := ih h2 (by omega) h7 h5 h6 (by omega)
      exact ⟨n + 1, by omega, e',
        .head ⟨by omega, by omega, by omega, fun x => (hf x).trans (by omega)⟩ h1 h9, h10⟩

private theorem rep_init {f : ℕ → ℕ} {h : ℕ} {x : List Bool} (hf : Word f h (x.map bitSym)) :
    Rep ⟨6, h + 1, 0, f⟩ (Code.init x) := by
  refine ⟨rfl, ?_, fun j => ?_, fun j hj => ?_⟩
  · exact (hf.2 0).trans (headI_eq _).symm
  · refine Eq.trans ?_ ((hf.2 (j + 1)).trans (getD_tail _ j).symm)
    simp only
    congr 1
    omega
  · exact hf.1 _ (by simp only; omega)

/-! ### Loading the input -/

/- A machine that does nothing. -/
private abbrev idle : FRNTM := ⟨0, fun _ _ => [], fun _ => false⟩

private theorem rules_idle : rules idle blk pre = loadRules blk pre := by
  simp [rules, machineRules]

private theorem loading_mono {n : ℕ} {e e' : Cfg} (h : Loading D (rules idle blk pre) B n e e') :
    Loading D (certRules c blk pre) B n e e' := by
  induction h with
  | refl e => exact .refl e
  | head hq hb hs _ ih =>
    obtain ⟨ρ, hρ, h1⟩ := hs
    rw [rules_idle] at hρ
    exact .head hq hb ⟨ρ, List.mem_append_left _ hρ, h1⟩ ih

private theorem two_le_of_mem {ρ : Rule} (h : ρ ∈ guessRules ++ codeRules c) : 2 ≤ ρ.q := by
  rcases List.mem_append.1 h with h | h
  · simp only [guessRules, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [moveRule]
  · obtain ⟨q, a, x, -, rfl⟩ := mem_codeRules.1 h
    obtain ⟨z, u, v, h1, -⟩ := exists_actRule q a x.1 x.2
    rw [h1]
    simp only [moveRule]
    omega

/- A run that starts with the loading phase and ends in a later state goes through the end of the
loading phase. -/
private theorem loading_reach {n : ℕ} {e e' e'' : Cfg}
    (h : Loading D (rules idle blk pre) B n e e')
    (hr : Relation.ReflTransGen (Step D (certRules c blk pre)) e e'') (he : 2 ≤ e''.q) :
    Relation.ReflTransGen (Step D (certRules c blk pre)) e' e'' := by
  induction h with
  | refl _ => exact hr
  | head hq _ hs _ ih =>
    rcases hr.cases_head with rfl | ⟨e₁, ⟨ρ, hρ, h1⟩, h2⟩
    · omega
    · have h3 : ρ ∈ loadRules blk pre := (List.mem_append.1 hρ).resolve_right fun h4 => by
        have := two_le_of_mem h4
        obtain ⟨z, h5, -⟩ := h1
        have := h5.1
        omega
      exact ih (step_unique hq hs ⟨ρ, by rwa [rules_idle], h1⟩ ▸ h2)

private theorem word_of_tapeAt {f : ℕ → ℕ} {h : ℕ} {w : List Bool}
    (hf : TapeAt f (h + 1) (initTape w)) : Word f h (w.map bitSym) := by
  have h0 : ∀ j, sym w[j]? = (w.map bitSym).getD j 0 := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases w[j]? with _ | _ | _ <;> rfl
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x hx => ?_, fun j => ?_⟩
  · have := h3 (h - x) (by omega)
    rw [show h + 1 - 1 - (h - x) = x by omega] at this
    simpa [initTape, sym] using this
  · cases j with
    | zero => rw [← h0, Nat.add_zero, h1, initTape, List.head?_eq_getElem?]
    | succ j =>
      rw [← h0, show h + 1 + (j + 1) = h + 1 + 1 + j by omega, h2]
      exact congrArg sym (by cases h : w[j + 1]? <;> simp [initTape, h])

/-! ### Guessing a certificate -/

/- What holds of the configurations after the loading phase for the input `w`: the device is
guessing, or it has guessed a word `y` and run the machine on `delimit y ++ w`. -/
private def Inv (c : Code) (w : List Bool) (e : Cfg) : Prop :=
  (e.q = 2 ∧ ∃ h, e.h = h + 1 ∧ Word e.f h (w.map bitSym)) ∨
    (e.q = 3 ∧ Word e.f e.h (w.map bitSym)) ∨
    (e.q = 4 ∧ ∃ y, Word e.f e.h ((delimit y ++ w).map bitSym)) ∨
    (e.q = 5 ∧ ∃ b y, Word e.f e.h ((b :: (delimit y ++ w)).map bitSym)) ∨
    ∃ y T, Rep e (c.cfgAfter (delimit y ++ w) T)

private theorem Inv.step {w : List Bool} {e e' : Cfg} (h : Inv c w e)
    (hs : Step D (certRules c blk pre) e e') : Inv c w e' := by
  by_cases hq : 2 ≤ e.q ∧ e.q ≤ 5
  · obtain ⟨q, r, q', z, u, v, h1, h2, h3⟩ := exists_rule_of_step hs hq.1
    obtain ⟨h4, h5, -, h6, h7, -⟩ := h2
    simp only [moveRule] at h4 h5 h6 h7
    replace h1 := h1.resolve_right fun ⟨q₀, a, x, _, h8⟩ => by
      obtain ⟨z', u', v', h9, -⟩ := exists_actRule q₀ a x.1 x.2
      have := congrArg Rule.q (h8.trans h9)
      simp only [moveRule] at this
      omega
    have h8 := mem_guessRules h1
    have hrep : ∀ y T, ¬ Rep e (c.cfgAfter (delimit y ++ w) T) := fun y T h => by
      have := h.1
      omega
    rcases h with ⟨h9, i, h10, h⟩ | ⟨h9, h⟩ | ⟨h9, y, h⟩ | ⟨h9, b, y, h⟩ | ⟨y, T, h⟩
    · obtain rfl : z = r := by omega
      have h11 : e'.f = e.f := by rw [h3, ← h5, Function.update_eq_self]
      exact .inr (.inl ⟨by omega, by rwa [h11, show e'.h = i by omega]⟩)
    · have h10 : e.h = e'.h + 1 := by omega
      obtain rfl : z = 1 := by omega
      rw [h10] at h h3
      exact .inr (.inr (.inl ⟨by omega, [], by rw [h3]; exact h.update 1⟩))
    · by_cases h10 : q' = 5
      · have h11 : e.h = e'.h + 1 := by omega
        obtain ⟨b, rfl⟩ : ∃ b, z = bitSym b := by
          rcases show z = 1 ∨ z = 2 by omega with rfl | rfl
          exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
        rw [h11] at h h3
        exact .inr (.inr (.inr (.inl ⟨by omega, b, y, by rw [h3]; exact h.update _⟩)))
      · obtain rfl : z = r := by omega
        have h11 : e'.f = e.f := by rw [h3, ← h5, Function.update_eq_self]
        obtain ⟨h12, h13, h14, h15⟩ := rep_init h
        refine .inr (.inr (.inr (.inr ⟨y, 0, ?_, ?_, fun j => ?_, fun j hj => ?_⟩)))
        · rw [show e'.q = 6 by omega]; exact h12
        · rw [h11, show e'.h = e.h + 1 by omega]; exact h13
        · rw [h11, show e'.h = e.h + 1 by omega]; exact h14 j
        · rw [h11, show e'.h = e.h + 1 by omega]; exact h15 j (by simp only; omega)
    · have h10 : e.h = e'.h + 1 := by omega
      obtain rfl : z = 2 := by omega
      rw [h10] at h h3
      exact .inr (.inr (.inl ⟨by omega, b :: y, by rw [h3]; exact h.update 2⟩))
    · exact absurd h (hrep y T)
  · rcases h with h | h | h | h | ⟨y, T, h⟩
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨k', h1, h2⟩ := h.exists_codeStep hs
      have h3 : c.cfgAfter (delimit y ++ w) (T + 1) = k' := by
        rw [Code.cfgAfter, Function.iterate_succ_apply']
        change c.stepOrStay (c.cfgAfter _ T) = k'
        rw [Code.stepOrStay, h1, Option.getD_some]
      exact .inr (.inr (.inr (.inr ⟨y, T + 1, by rwa [h3]⟩)))

private theorem Inv.reach {w : List Bool} {e e' : Cfg} (h : Inv c w e)
    (hr : Relation.ReflTransGen (Step D (certRules c blk pre)) e e') : Inv c w e' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact ih.step hs

private theorem eq_of_output {k : Code.Cfg} {b : ℕ} (h : k.output = [b]) : k.head = b := by
  have h1 : [b] <+: k.head :: k.right := h ▸ List.rdropWhile_prefix _ _
  obtain ⟨u, hu⟩ := h1
  exact (List.cons.inj hu).1.symm

/- If the formula of the device holds, then the machine accepts some certificate for the word that
the device loads. -/
theorem exists_certificate_of_holds {L : List Bool → Bool} {t : ℕ → ℕ} (hc : c.DecidesWithin L t)
    {k : ℕ} {d : List Bool} {e : List ℕ}
    (h : (Fm.runF k (certRules c blk pre) (certFinals c)).Holds (reg d :: e)) :
    ∃ y, L (delimit y ++ PresburgerLowerBound.Internal.input blk pre d) = true := by
  obtain ⟨H, e', hr, hF⟩ :=
    exists_run_of_holds_runF h (PresburgerLowerBound.Internal.input blk pre d).length
  obtain ⟨q, -, h2, h3⟩ := mem_certFinals.1 hF
  rw [Prod.mk.injEq] at h3
  obtain ⟨f, n, -, h4, -, h5⟩ := exists_loading (M := idle) (blk := blk) (pre := pre) d H
    (Nat.le_add_right _ (8 ^ ((PresburgerLowerBound.Internal.input blk pre d).length + 1)))
    (Nat.le_add_left _ _)
  have h6 := loading_reach h5 hr (by omega)
  generalize PresburgerLowerBound.Internal.input blk pre d = w at h4 h6 ⊢
  have h7 : Inv c w e' :=
    Inv.reach (.inl ⟨rfl, H, rfl, word_of_tapeAt h4⟩) h6
  rcases h7 with h7 | h7 | h7 | h7 | ⟨y, T, h7⟩
  · omega
  · omega
  · omega
  · omega
  obtain ⟨h8, h9, -⟩ := h7
  refine ⟨y, ?_⟩
  generalize hx : delimit y ++ w = x at h8 h9 ⊢
  have h10 : c.evalSteps x T = some (c.cfgAfter x T).output := by
    refine (Code.evalSteps_eq_some_iff_output c x T _).2 ⟨?_, rfl⟩
    rw [Code.step, show (c.cfgAfter x T).q = q by omega, ← h9, h3.2, h2]
    rfl
  have h11 := Code.evalSteps_mono h10 (le_max_left T (t x.length))
  rw [Code.evalSteps_mono (hc x) (le_max_right T (t x.length)), Option.some_inj] at h11
  have h12 := eq_of_output h11.symm
  rw [← h9, h3.2] at h12
  cases hL : L x with
  | true => rfl
  | false => simp [hL, bitSym] at h12

/- The states and actions in the table of `c` are at most `S`. -/
def Bounds (c : Code) (S : ℕ) : Prop :=
  2 ≤ S ∧ ∀ q a x, c.lookup q a = some x → x.1 ≤ S ∧ x.2 ≤ S

theorem exists_bounds (c : Code) : ∃ S, Bounds c S := by
  have h1 : ∀ l : List (Option (ℕ × ℕ)), ∃ S, ∀ x, some x ∈ l → x.1 ≤ S ∧ x.2 ≤ S := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons o l ih =>
      obtain ⟨S, hS⟩ := ih
      refine ⟨S + (o.elim 0 fun x => x.1 + x.2), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [Option.elim_some]
        omega
      · have := hS x hx
        omega
  obtain ⟨S, hS⟩ := h1 c.table.flatten
  refine ⟨S + 2, by omega, fun q a x hx => ?_⟩
  rw [Code.lookup, Option.join_eq_some_iff, Option.bind_eq_some_iff] at hx
  obtain ⟨row, h2, h3⟩ := hx
  have := hS x (List.mem_flatten.2 ⟨row, List.mem_of_getElem? h2, List.mem_of_getElem? h3⟩)
  omega

private theorem exists_guessRun {w : List Bool} (hB : 5 ≤ B) (l : List Bool) :
    ∀ (y : List Bool) {f : ℕ → ℕ} {h : ℕ},
      Word f (h + 2 * l.length) ((delimit y ++ w).map bitSym) → h + 2 * l.length ≤ B →
      ∃ f', Word f' h ((delimit (l.reverse ++ y) ++ w).map bitSym) ∧
        Run D (certRules c blk pre) B (2 * l.length) ⟨4, h + 2 * l.length, 0, f⟩ ⟨4, h, 0, f'⟩ := by
  have hR : ∀ ρ ∈ guessRules, ρ ∈ certRules c blk pre := fun ρ hρ =>
    List.mem_append_right _ (List.mem_append_left _ hρ)
  induction l with
  | nil =>
    intro y f h hf hh
    exact ⟨f, by simpa using hf, .refl ⟨by simp only; omega, hh, Nat.zero_le _,
      fun x => (hf.le_two x).trans (by omega)⟩⟩
  | cons b l ih =>
    intro y f h hf hh
    have h0 : h + 2 * (b :: l).length = h + 2 * l.length + 1 + 1 := by simp; omega
    rw [h0] at hf hh ⊢
    have h1 := hf.update (bitSym b)
    have h2 := (show Word _ _ ((b :: (delimit y ++ w)).map bitSym) from h1).update 2
    obtain ⟨f', h3, h4⟩ := ih (b :: y) (show Word _ _ ((delimit (b :: y) ++ w).map bitSym) from h2)
      (by omega)
    refine ⟨f', by simpa using h3, ?_⟩
    rw [show 2 * (b :: l).length = 2 * l.length + 1 + 1 by simp; omega]
    refine .head ⟨by simp only; omega, hh, Nat.zero_le _, fun x => (hf.le_two x).trans (by omega)⟩
      (step_moveRule (q := 4) (r := 0) (q' := 5) (z := bitSym b) (u := 0) (v := 1)
        (h' := h + 2 * l.length + 1) (hR _ (by cases b <;> simp [guessRules, bitSym])) rfl
          (hf.1 _ le_rfl) rfl) ?_
    exact .head ⟨by simp only; omega, by simp only; omega, Nat.zero_le _,
      fun x => ((show Word _ _ ((b :: (delimit y ++ w)).map bitSym) from h1).le_two x).trans
        (by omega)⟩
      (step_moveRule (q := 5) (r := 0) (q' := 4) (z := 2) (u := 0) (v := 1)
        (h' := h + 2 * l.length) (hR _ (by simp [guessRules])) rfl (h1.1 _ le_rfl) rfl) h4

/- If the machine accepts a certificate for the word that the device loads, then the formula of the
device holds, provided that there are enough primes up to `bd k`. -/
theorem holds_of_certificate {L : List Bool → Bool} {t : ℕ → ℕ} (hc : c.DecidesWithin L t) {S : ℕ}
    (hS : Bounds c S) {k n : ℕ} {d y : List Bool} {e : List ℕ}
    (hn : (PresburgerLowerBound.Internal.input blk pre d).length = n)
    (hy : L (delimit y ++ PresburgerLowerBound.Internal.input blk pre d) = true)
    (hk : Nat.nth Nat.Prime (8 ^ (n + 1) + 3 * n + 4 * y.length + 3 * t (2 * y.length + 1 + n) +
      S + 14) ≤ bd k) :
    (Fm.runF k (certRules c blk pre) (certFinals c)).Holds (reg d :: e) := by
  have hR : ∀ ρ ∈ guessRules, ρ ∈ certRules c blk pre := fun ρ hρ =>
    List.mem_append_right _ (List.mem_append_left _ hρ)
  have hx : (delimit y ++ PresburgerLowerBound.Internal.input blk pre d).length =
      2 * y.length + 1 + n := by
    rw [List.length_append, MetaMathlibExt.BitstringEncoding.length_delimit, hn]
  have h0 := hc (delimit y ++ PresburgerLowerBound.Internal.input blk pre d)
  rw [hx, hy, Code.evalSteps_eq_some_iff_output] at h0
  generalize t (2 * y.length + 1 + n) = T at hk h0
  generalize hP : 8 ^ (n + 1) = P at hk
  obtain ⟨B, hB⟩ : ∃ B, B = P + n + 2 * y.length + 2 * T + S + 8 := ⟨_, rfl⟩
  -- load the input
  obtain ⟨f, m, h1, h2, h3, h4⟩ := exists_loading (M := idle) (blk := blk) (pre := pre) (B := B) d
    (T + 1 + 2 * y.length + 1) (by omega) (by rw [hn, hP]; omega)
  replace h4 := loading_mono (c := c) h4
  have h5 := word_of_tapeAt h2
  rw [hn] at h1
  generalize PresburgerLowerBound.Internal.input blk pre d = w at h0 h4 h5
  -- move to the left of the input and write the end of the certificate
  have hr : ∀ a ≤ 2, moveRule 2 a 3 a 0 1 ∈ guessRules := fun a ha => by
    interval_cases a <;> simp [guessRules]
  have s1 := step_moveRule (D := reg d) (h' := T + 1 + 2 * y.length + 1)
    (e := ⟨2, T + 1 + 2 * y.length + 1 + 1, 0, f⟩) (hR _ (hr _ (h3 _))) rfl rfl rfl
  simp only [Function.update_eq_self] at s1
  have s2 := step_moveRule (D := reg d) (R := certRules c blk pre) (z := 1)
    (h' := T + 1 + 2 * y.length) (q := 3) (r := 0) (q' := 4) (u := 0) (v := 1)
    (e := ⟨3, T + 1 + 2 * y.length + 1, 0, f⟩) (hR _ (by simp [guessRules])) rfl
      (h5.1 _ le_rfl) rfl
  have h6 : Word _ _ ((delimit [] ++ w).map bitSym) := h5.update 1
  -- guess the certificate
  have h7 := exists_guessRun (D := reg d) (c := c) (blk := blk) (pre := pre) (B := B) (by omega)
    y.reverse [] (by simpa using h6) (by simp; omega)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h7
  obtain ⟨f₁, h8, h9⟩ := h7
  have s3 := step_moveRule (D := reg d) (R := certRules c blk pre) (z := 0) (h' := T + 1 + 1)
    (q := 4) (r := 0) (q' := 6) (u := 1) (v := 0) (e := ⟨4, T + 1, 0, f₁⟩)
    (hR _ (by simp [guessRules])) rfl (h8.1 _ le_rfl) rfl
  rw [Function.update_eq_self_iff.2 (h8.1 _ le_rfl).symm] at s3
  -- run the machine
  obtain ⟨m', h10, e', h11, h12⟩ := (rep_init h8).exists_run (D := reg d) (blk := blk) (pre := pre)
    (B := B) hS.2 (by omega) T (by simp only; omega) (fun x => (h8.le_two x).trans hS.1) rfl
      (by simp only; omega) (by simp only; omega)
  have hb : ∀ x ≤ 2, x ≤ B := fun x hx => by omega
  have hrun := h4.run (.head ⟨hb _ le_rfl, by simp only; omega, Nat.zero_le _,
    fun x => hb _ (h3 x)⟩ s1 (.head ⟨by simp only; omega, by simp only; omega, Nat.zero_le _,
      fun x => hb _ (h3 x)⟩ s2 (h9.trans (.head ⟨by simp only; omega, by simp only; omega,
        Nat.zero_le _, fun x => hb _ (h8.le_two x)⟩ s3 h11))))
  have h13 := eq_of_output h0.2
  refine holds_runF_of_run hrun (mem_certFinals.2 ⟨(c.cfgAfter (delimit y ++ w) T).q, ?_, ?_, ?_⟩)
    (le_trans ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (by omega)) hk)
  · exact MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.cfgAfter_mem_states c _ T
  · have := h0.1
    rw [Code.step, Option.map_eq_none_iff, h13] at this
    exact this
  · rw [h12.1, h12.2.1]
    exact congrArg _ h13

end Cslib.Logic.PresburgerCertificate.Internal
