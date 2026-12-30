/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Runs
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith

/-!
# Loading a self-referential input and running a Turing machine on it

For a nondeterministic one-tape Turing machine `M`, words `pre`, `blk false` and `blk true`, the
register device with rules `rules M blk pre` starts with a number that codes a word `d` in its
register. It writes the word `pre ++ d.flatMap blk ++ d` on its tape, from right to left, and
then runs `M` on it. The two loading passes over `d` are deterministic.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerLowerBound.Internal

open Cslib.Logic.FischerRabinWanted

/- The number that stands for a tape symbol. -/
def sym : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/- The register digit for a bit that is still to be expanded or copied. -/
def raw (b : Bool) : ℕ := sym (some b)

/- The register digit for a bit that is to be written. -/
def out (b : Bool) : ℕ := sym (some b) + 2

/- The register that makes the device write the word `w`, from the last bit to the first. -/
def pack (w : List Bool) : ℕ := Nat.ofDigits 8 (w.reverse.map out)

/- The initial register for the word `d`. -/
def reg (d : List Bool) : ℕ := Nat.ofDigits 8 (d.reverse.map raw ++ [5])

/- The loading rules. The register is a list of digits in base `8`; its lowest digit is treated
first, and the digit `5` ends `reg d`. State `0` copies `d` to the tape, from the last bit to the
first, and then puts `reg d` back into the register. State `1` replaces the digit `raw b` of a bit
`b` of `d` by the digits of `pack (blk b)`, writes a bit for each digit `out b`, replaces the digit
`5` by those of `pack pre`, and starts the machine when the register is empty. -/
def loadRules (blk : Bool → List Bool) (pre : List Bool) : List Rule :=
  [⟨0, 0, 0, sym (some false), 0, 1, 8, raw false, 1, 0, 0⟩,
   ⟨0, 0, 0, sym (some true), 0, 1, 8, raw true, 1, 0, 0⟩,
   ⟨0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 1⟩,
   ⟨1, 0, 1, sym (some false), 0, 1, 8, out false, 1, 0, 0⟩,
   ⟨1, 0, 1, sym (some true), 0, 1, 8, out true, 1, 0, 0⟩,
   ⟨1, 0, 1, 0, 0, 0, 8, raw false, 8 ^ (blk false).length, pack (blk false), 0⟩,
   ⟨1, 0, 1, 0, 0, 0, 8, raw true, 8 ^ (blk true).length, pack (blk true), 0⟩,
   ⟨1, 0, 1, 0, 0, 0, 0, 5, 0, pack pre, 0⟩,
   ⟨1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0⟩]

/- The offset `u` of the head move `h + u = h' + v`. -/
def moveU : FRDir → ℕ
  | .left => 0
  | .stay => 0
  | .right => 1

/- The offset `v` of the head move `h + u = h' + v`. -/
def moveV : FRDir → ℕ
  | .left => 1
  | .stay => 0
  | .right => 0

/- The rules that simulate `M`, whose state `s` becomes `s + 2`. -/
def machineRules (M : FRNTM) : List Rule :=
  (List.finRange (M.n + 1)).flatMap fun s => [none, some false, some true].flatMap fun a =>
    (M.tr s a).map fun p =>
      ⟨s + 2, sym a, p.1 + 2, sym p.2.1, moveU p.2.2, moveV p.2.2, 1, 0, 0, 0, 0⟩

/- All rules of the device for `M`. -/
def rules (M : FRNTM) (blk : Bool → List Bool) (pre : List Bool) : List Rule :=
  loadRules blk pre ++ machineRules M

/- The pairs (state, scanned symbol) at which `M` halts and accepts. -/
def finals (M : FRNTM) : List (ℕ × ℕ) :=
  (List.finRange (M.n + 1)).flatMap fun s => [none, some false, some true].flatMap fun a =>
    if (M.tr s a).isEmpty && M.accept s then [((s : ℕ) + 2, sym a)] else []

private theorem mem_symbols (a : Option Bool) : a ∈ [none, some false, some true] := by
  rcases a with _ | _ | _ <;> simp

private theorem sym_injective : Function.Injective sym := by
  rintro (_ | _ | _) (_ | _ | _) <;> simp [sym]

private theorem sym_le (a : Option Bool) : sym a ≤ 2 := by
  rcases a with _ | _ | _ <;> simp [sym]

private theorem mem_machineRules {M : FRNTM} {ρ : Rule} :
    ρ ∈ machineRules M ↔ ∃ s a, ∃ p ∈ M.tr s a,
      ρ = ⟨s + 2, sym a, p.1 + 2, sym p.2.1, moveU p.2.2, moveV p.2.2, 1, 0, 0, 0, 0⟩ := by
  simp only [machineRules, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨s, a, -, p, hp, rfl⟩
    exact ⟨s, a, p, hp, rfl⟩
  · rintro ⟨s, a, p, hp, rfl⟩
    exact ⟨s, a, mem_symbols a, p, hp, rfl⟩

private theorem mem_finals {M : FRNTM} {x : ℕ × ℕ} :
    x ∈ finals M ↔ ∃ s a, M.tr s a = [] ∧ M.accept s = true ∧ x = ((s : ℕ) + 2, sym a) := by
  simp only [finals, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨s, a, -, h⟩
    split_ifs at h with h1
    · rw [Bool.and_eq_true, List.isEmpty_iff] at h1
      exact ⟨s, a, h1.1, h1.2, by simpa using h⟩
    · simp at h
  · rintro ⟨s, a, h1, h2, rfl⟩
    exact ⟨s, a, mem_symbols a, by simp [h1, h2]⟩

/-! ### Simulating the machine -/

/- The tape function `f` with head position `h` holds the machine tape `t`. -/
def TapeAt (f : ℕ → ℕ) (h : ℕ) (t : FRTape) : Prop :=
  f h = sym t.head ∧ (∀ j, f (h + 1 + j) = sym (t.right.getD j none)) ∧
    ∀ j < h, f (h - 1 - j) = sym (t.left.getD j none)

/- The device configuration `e` represents the machine configuration `c`. -/
def Rep {n : ℕ} (e : Cfg) (c : FRCfg n) : Prop := e.q = c.state + 2 ∧ TapeAt e.f e.h c.tape

private theorem head?_getD {α : Type*} (l : List α) (x : α) : l.head?.getD x = l.getD 0 x := by
  cases l <;> rfl

private theorem getD_tail {α : Type*} (l : List α) (j : ℕ) (x : α) :
    l.tail.getD j x = l.getD (j + 1) x := by
  cases l <;> simp

private theorem TapeAt.writeMove {f : ℕ → ℕ} {h h' : ℕ} {t : FRTape} (ht : TapeAt f h t)
    (w : Option Bool) (d : FRDir) (hd : h + moveU d = h' + moveV d) :
    TapeAt (Function.update f h (sym w)) h' (t.writeMove w d) := by
  obtain ⟨h1, h2, h3⟩ := ht
  cases d with
  | stay =>
    obtain rfl : h = h' := by simpa [moveU, moveV] using hd
    refine ⟨by simp [FRTape.writeMove], fun j => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), h2]; rfl
    · rw [Function.update_of_ne (by omega), h3 j hj]; rfl
  | left =>
    obtain rfl : h = h' + 1 := by simpa [moveU, moveV] using hd
    refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega)]
      simpa [FRTape.writeMove, head?_getD] using h3 0 (by omega)
    · cases j with
      | zero => simp [FRTape.writeMove]
      | succ j =>
        rw [Function.update_of_ne (by omega), show h' + 1 + (j + 1) = h' + 1 + 1 + j by omega, h2]
        simp [FRTape.writeMove]
    · rw [Function.update_of_ne (by omega)]
      have := h3 (j + 1) (by omega)
      rw [show h' + 1 - 1 - (j + 1) = h' - 1 - j by omega] at this
      simpa only [FRTape.writeMove, getD_tail] using this
  | right =>
    obtain rfl : h' = h + 1 := by simpa [moveU, moveV] using hd.symm
    refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega)]
      simpa [FRTape.writeMove, head?_getD] using h2 0
    · rw [Function.update_of_ne (by omega)]
      have := h2 (j + 1)
      rw [show h + 1 + (j + 1) = h + 1 + 1 + j by omega] at this
      simpa only [FRTape.writeMove, getD_tail] using this
    · cases j with
      | zero => simp [FRTape.writeMove]
      | succ j =>
        rw [Function.update_of_ne (by omega), show h + 1 - 1 - (j + 1) = h - 1 - j by omega,
          h3 j (by omega)]
        simp [FRTape.writeMove]

private theorem getD_tail_map_some {α : Type*} (l : List α) (j : ℕ) :
    (l.tail.map some).getD j none = l[j + 1]? := by
  cases l with
  | nil => simp
  | cons a l => cases h : l[j]? <;> simp [h]

variable {M : FRNTM} {blk : Bool → List Bool} {pre : List Bool} {D B : ℕ}

private theorem two_le_of_mem_machineRules {ρ : Rule} (h : ρ ∈ machineRules M) : 2 ≤ ρ.q := by
  obtain ⟨s, a, p, -, rfl⟩ := mem_machineRules.1 h
  simp

/-- The state in which a rule of `loadRules blk pre` applies is at most `1`. -/
theorem le_one_of_mem_loadRules {ρ : Rule} (h : ρ ∈ loadRules blk pre) : ρ.q ≤ 1 := by
  simp only [loadRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/- A step from a representing configuration is a step of the machine. -/
private theorem Rep.exists_ndStep {e e' : Cfg} {c : FRCfg M.n} (h : Rep e c)
    (hs : Step D (rules M blk pre) e e') : ∃ c' ∈ ndStep M c, Rep e' c' := by
  obtain ⟨ρ, hρ, z, ⟨h1, h2, rfl, h4, h5, -⟩, h6⟩ := hs
  rcases List.mem_append.1 hρ with hρ | hρ
  · have h7 := le_one_of_mem_loadRules hρ
    have h8 := h.1
    omega
  obtain ⟨s, a, p, hp, rfl⟩ := mem_machineRules.1 hρ
  obtain rfl : c.state = s := by ext; have := h.1; simp only at h1; omega
  obtain rfl : c.tape.head = a := sym_injective (h.2.1.symm.trans h2)
  refine ⟨⟨p.1, c.tape.writeMove p.2.1 p.2.2⟩, List.mem_map_of_mem hp, h4, ?_⟩
  rw [h6]
  exact h.2.writeMove _ _ h5

/- A step of the machine is simulated if the head position is positive. -/
private theorem Rep.exists_step {e : Cfg} {c c' : FRCfg M.n} (h : Rep e c)
    (hs : c' ∈ ndStep M c) (h0 : 0 < e.h) (hf : ∀ x, e.f x ≤ 2) :
    ∃ e', Step D (rules M blk pre) e e' ∧ Rep e' c' ∧ e.h ≤ e'.h + 1 ∧ e'.h ≤ e.h + 1 ∧
      e'.y = 0 ∧ ∀ x, e'.f x ≤ 2 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  have h5 : e.h + moveU p.2.2 = e.h + moveU p.2.2 - moveV p.2.2 + moveV p.2.2 := by
    rcases p.2.2 <;> simp [moveU, moveV]; omega
  have h6 : moveU p.2.2 ≤ 1 ∧ moveV p.2.2 ≤ 1 := by rcases p.2.2 <;> simp [moveU, moveV]
  refine ⟨⟨p.1 + 2, e.h + moveU p.2.2 - moveV p.2.2, 0, Function.update e.f e.h (sym p.2.1)⟩,
    ⟨_, List.mem_append_right _ (mem_machineRules.2 ⟨c.state, c.tape.head, p, hp, rfl⟩),
      sym p.2.1, ⟨h.1, h.2.1, rfl, rfl, h5, e.y, by simp, by simp⟩, rfl⟩,
    ⟨rfl, h.2.writeMove _ _ h5⟩, by simp only; omega, by simp only; omega, rfl, fun x => ?_⟩
  by_cases hx : x = e.h
  · subst hx
    simpa using sym_le p.2.1
  · simpa [Function.update_of_ne hx] using hf x

/- Every run from a representing configuration is a run of the machine. -/
private theorem Rep.exists_ndRun {e e' : Cfg} {c : FRCfg M.n} (h : Rep e c)
    (hs : Relation.ReflTransGen (Step D (rules M blk pre)) e e') :
    ∃ K, ∃ c' ∈ ndRun M c K, Rep e' c' := by
  induction hs using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl => exact ⟨0, c, by simp [ndRun], h⟩
  | head h1 _ ih =>
    obtain ⟨c₁, hc₁, h2⟩ := h.exists_ndStep h1
    obtain ⟨K, c', hc', h3⟩ := ih h2
    exact ⟨K + 1, c', List.mem_flatMap.2 ⟨c₁, hc₁, hc'⟩, h3⟩

/- Every run of the machine is simulated by a bounded run of the device if the head starts far
enough to the right. -/
private theorem Rep.exists_run {K : ℕ} {e : Cfg} {c c' : FRCfg M.n} (h : Rep e c)
    (hs : c' ∈ ndRun M c K) (h0 : K ≤ e.h) (hf : ∀ x, e.f x ≤ 2) (hy : e.y = 0)
    (hB : e.h + K ≤ B) (hn : M.n + 2 ≤ B) :
    ∃ e', Run D (rules M blk pre) B K e e' ∧ Rep e' c' := by
  have hb : e.Bounded B := by
    refine ⟨?_, by omega, by omega, fun x => (hf x).trans (by omega)⟩
    have := h.1
    have := c.state.is_lt
    omega
  induction K generalizing e c with
  | zero =>
    obtain rfl : c' = c := by simpa [ndRun] using hs
    exact ⟨e, .refl hb, h⟩
  | succ K ih =>
    obtain ⟨c₁, hc₁, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨e₁, h1, h2, h3, h4, h5, h6⟩ :=
      h.exists_step (D := D) (blk := blk) (pre := pre) hc₁ (by omega) hf
    have hb₁ : e₁.Bounded B := by
      refine ⟨?_, by omega, by omega, fun x => (h6 x).trans (by omega)⟩
      have := h2.1
      have := c₁.state.is_lt
      omega
    obtain ⟨e', h7, h8⟩ := ih h2 hs (by omega) h6 h5 (by omega) hb₁
    exact ⟨e', .head hb h1 h7, h8⟩

/-! ### Loading the input -/

/- The word `l` is written just to the right of the position `h`; the other cells are blank. -/
private def Written (f : ℕ → ℕ) (h : ℕ) (l : List Bool) : Prop :=
  (∀ x ≤ h, f x = 0) ∧ ∀ j, f (h + 1 + j) = sym l[j]?

private theorem Written.cons {f : ℕ → ℕ} {h : ℕ} {l : List Bool} (hf : Written f (h + 1) l)
    (b : Bool) : Written (Function.update f (h + 1) (sym (some b))) h (b :: l) := by
  refine ⟨fun x hx => ?_, fun j => ?_⟩
  · rw [Function.update_of_ne (by omega), hf.1 x (by omega)]
  · cases j with
    | zero => simp
    | succ j =>
      rw [Function.update_of_ne (by omega), show h + 1 + (j + 1) = h + 1 + 1 + j by omega, hf.2]
      simp

private theorem Written.le_two {f : ℕ → ℕ} {h : ℕ} {l : List Bool} (hf : Written f h l) (x : ℕ) :
    f x ≤ 2 := by
  by_cases hx : x ≤ h
  · rw [hf.1 x hx]; omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_le hx)
    rw [show h.succ + j = h + 1 + j from rfl, hf.2]
    exact sym_le _

private theorem Written.update_zero {f : ℕ → ℕ} {h : ℕ} {l : List Bool} (hf : Written f h l) :
    Function.update f h 0 = f :=
  Function.update_eq_self_iff.2 (hf.1 h le_rfl).symm

/-- `Loading D R B n c c'` says that `n` steps `Step D R` lead from `c` to `c'`, and that every
configuration before the last one is bounded by `B` and has the state `0` or `1`. -/
inductive Loading (D : ℕ) (R : List Rule) (B : ℕ) : ℕ → Cfg → Cfg → Prop
  | refl (c : Cfg) : Loading D R B 0 c c
  | head {n : ℕ} {c c' c'' : Cfg} (hq : c.q ≤ 1) (hb : c.Bounded B) (hs : Step D R c c')
      (ht : Loading D R B n c' c'') : Loading D R B (n + 1) c c''

private theorem Loading.trans {R : List Rule} {m n : ℕ} {c c' c'' : Cfg}
    (h : Loading D R B m c c') (h' : Loading D R B n c' c'') : Loading D R B (m + n) c c'' := by
  induction h with
  | refl _ => simpa using h'
  | head hq hb hs _ ih =>
    rw [Nat.add_right_comm]
    exact .head hq hb hs (ih h')

/-- A loading run of `m` steps followed by a run of `n` steps bounded by `B` is a run of `m + n`
steps bounded by `B`. -/
theorem Loading.run {R : List Rule} {m n : ℕ} {c c' c'' : Cfg}
    (h : Loading D R B m c c') (h' : Run D R B n c' c'') : Run D R B (m + n) c c'' := by
  induction h with
  | refl _ => simpa using h'
  | head _ hb hs _ ih =>
    rw [Nat.add_right_comm]
    exact .head hb hs (ih h')

/-- From a configuration with state `0` or `1`, the rules `rules M blk pre` lead to at most one next
configuration. -/
theorem step_unique {e e₁ e₂ : Cfg} (hq : e.q ≤ 1)
    (h₁ : Step D (rules M blk pre) e e₁) (h₂ : Step D (rules M blk pre) e e₂) : e₁ = e₂ := by
  have key : ∀ ρ ∈ loadRules blk pre, ρ.b < 8 ∧ (ρ.a = 0 ∧ ρ.c = 0 ∨ ρ.a = 8) := by
    intro ρ hρ
    simp only [loadRules, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [raw, out, sym]
  have uniq : ∀ ρ₁ ∈ loadRules blk pre, ∀ ρ₂ ∈ loadRules blk pre, ρ₁.q = ρ₂.q → ρ₁.b = ρ₂.b →
      ρ₁ = ρ₂ := by
    intro ρ₁ h₁ ρ₂ h₂
    simp only [loadRules, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [raw, out, sym]
  have load : ∀ ρ ∈ rules M blk pre, e.q = ρ.q → ρ ∈ loadRules blk pre := by
    intro ρ hρ h
    refine (List.mem_append.1 hρ).resolve_right fun h' => ?_
    have := two_le_of_mem_machineRules h'
    omega
  obtain ⟨ρ, hρ, z, ⟨a1, a2, rfl, a4, a5, t, a6, a7⟩, a8⟩ := h₁
  obtain ⟨ρ', hρ', z, ⟨b1, b2, rfl, b4, b5, t', b6, b7⟩, b8⟩ := h₂
  replace hρ := load ρ hρ a1
  replace hρ' := load ρ' hρ' b1
  obtain ⟨h1, h2⟩ := key ρ hρ
  obtain ⟨h3, h4⟩ := key ρ' hρ'
  have hb : ρ.b = ρ'.b := by rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;>
    simp only [h2, h4, Nat.zero_mul] at a6 b6 <;> omega
  obtain rfl := uniq ρ hρ ρ' hρ' (a1.symm.trans b1) hb
  have ht : ρ.c * t = ρ.c * t' := by
    rcases h2 with h2 | h2
    · simp [h2.2]
    · rw [h2] at a6 b6
      rw [show t = t' by omega]
  obtain ⟨q₁, x₁, y₁, f₁⟩ := e₁
  obtain ⟨q₂, x₂, y₂, f₂⟩ := e₂
  simp only at *
  rw [Cfg.mk.injEq]
  exact ⟨by omega, by omega, by omega, by rw [a8, b8]⟩

/- A run that starts with a loading phase and ends in a machine state goes through the end of the
loading phase. -/
private theorem Loading.reach {n : ℕ} {c c' e : Cfg} (h : Loading D (rules M blk pre) B n c c')
    (hr : Relation.ReflTransGen (Step D (rules M blk pre)) c e) (he : 2 ≤ e.q) :
    Relation.ReflTransGen (Step D (rules M blk pre)) c' e := by
  induction h with
  | refl _ => exact hr
  | head hq _ hs _ ih =>
    rcases hr.cases_head with rfl | ⟨c₁, h1, h2⟩
    · omega
    · exact ih (step_unique hq hs h1 ▸ h2)

private theorem ofDigits_lt {l : List ℕ} (hl : ∀ a ∈ l, a < 8) (hB : 8 ^ l.length ≤ B) :
    Nat.ofDigits 8 l ≤ B :=
  ((Nat.ofDigits_lt_base_pow_length (by norm_num) hl).trans_le hB).le

/- Writing the bits recorded in the register. -/
private theorem Loading.emit {R : List Rule} {q : ℕ} {g : Bool → ℕ} (hq : q ≤ 1)
    (hg : ∀ b, g b < 8) (hR : ∀ b, ⟨q, 0, q, sym (some b), 0, 1, 8, g b, 1, 0, 0⟩ ∈ R)
    (l : List Bool) {r : List ℕ} (hr : ∀ a ∈ r, a < 8) :
    ∀ {f : ℕ → ℕ} {h : ℕ} {x : List Bool}, Written f (h + l.length) x → h + l.length ≤ B →
      8 ^ (l.length + r.length) ≤ B → ∃ f', Written f' h (l.reverse ++ x) ∧
        Loading D R B l.length ⟨q, h + l.length, Nat.ofDigits 8 (l.map g ++ r), f⟩
          ⟨q, h, Nat.ofDigits 8 r, f'⟩ := by
  induction l with
  | nil => intro f h x hf _ _; exact ⟨f, by simpa using hf, .refl _⟩
  | cons b l ih =>
    intro f h x hf hB hB'
    have h8 : 8 ≤ B := by
      refine le_trans ?_ hB'
      calc 8 = 8 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by simp; omega)
    simp only [List.length_cons, ← Nat.add_assoc] at hf hB
    obtain ⟨f', h1, h2⟩ := ih (hf.cons b) (by omega)
      ((Nat.pow_le_pow_right (by norm_num) (by simp)).trans hB')
    refine ⟨f', by simpa using h1, .head hq ⟨by simp only; omega,
      by simp only [List.length_cons]; omega, ?_, fun y => (hf.le_two y).trans (by omega)⟩
      ⟨_, hR b, _, ⟨rfl, hf.1 _ le_rfl, rfl, rfl, rfl, Nat.ofDigits 8 (l.map g ++ r), ?_, by simp⟩,
        rfl⟩ h2⟩
    · refine ofDigits_lt (fun a ha => ?_)
        ((Nat.pow_le_pow_right (by norm_num) (by simp)).trans hB')
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨b', -, rfl⟩ := List.mem_map.1 ha
        exact hg b'
      · exact hr a ha
    · simp [Nat.ofDigits_cons, Nat.add_comm]

private theorem raw_lt (b : Bool) : raw b < 8 := (sym_le _).trans_lt (by norm_num)

private theorem out_lt (b : Bool) : out b < 8 :=
  (Nat.add_le_add_right (sym_le _) 2).trans_lt (by norm_num)

private theorem lt_of_mem_raw {l : List Bool} : ∀ a ∈ l.map raw ++ [5], a < 8 := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact raw_lt b
  · rw [List.mem_singleton.1 ha]
    norm_num

/- Writing the images under `blk` of the bits recorded in the register. -/
private theorem Loading.expand (l : List Bool) :
    ∀ {f : ℕ → ℕ} {h : ℕ} {x : List Bool},
      Written f (h + (l.reverse.flatMap blk).length) x →
      h + (l.reverse.flatMap blk).length ≤ B →
      8 ^ ((l.reverse.flatMap blk).length + l.length + 1) ≤ B →
      ∃ f', Written f' h (l.reverse.flatMap blk ++ x) ∧
        Loading D (rules M blk pre) B (l.length + (l.reverse.flatMap blk).length)
          ⟨1, h + (l.reverse.flatMap blk).length, Nat.ofDigits 8 (l.map raw ++ [5]), f⟩
          ⟨1, h, 5, f'⟩ := by
  induction l with
  | nil =>
    intro f h x hf _ _
    exact ⟨f, by simpa using hf, by simpa [Nat.ofDigits] using Loading.refl _⟩
  | cons b l ih =>
    intro f h x hf hB hB'
    have h8 : 8 ≤ B := by
      refine le_trans ?_ hB'
      calc 8 = 8 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl : ((b :: l).reverse.flatMap blk).length =
        (l.reverse.flatMap blk).length + (blk b).reverse.length := by simp
    rw [hl, ← Nat.add_assoc] at hf hB
    rw [hl] at hB'
    rw [hl, ← Nat.add_assoc h]
    obtain ⟨f₁, h1, h2⟩ := Loading.emit (D := D) (R := rules M blk pre) (q := 1) (g := out)
      le_rfl out_lt (by
        intro b
        refine List.mem_append_left _ ?_
        cases b <;> simp [loadRules]) (blk b).reverse (r := l.map raw ++ [5]) lt_of_mem_raw hf hB
      ((Nat.pow_le_pow_right (by norm_num) (by simp; omega)).trans hB')
    rw [List.reverse_reverse] at h1
    obtain ⟨f₂, h3, h4⟩ := ih h1 (by omega)
      ((Nat.pow_le_pow_right (by norm_num) (by simp; omega)).trans hB')
    refine ⟨f₂, by simpa using h3, ?_⟩
    rw [show (b :: l).length + ((l.reverse.flatMap blk).length + (blk b).reverse.length) =
      (blk b).reverse.length + (l.length + (l.reverse.flatMap blk).length) + 1 by simp; omega]
    refine .head le_rfl ⟨by simp only; omega, hB, ?_, fun y => (hf.le_two y).trans (by omega)⟩
      ?_ (h2.trans h4)
    · exact ofDigits_lt lt_of_mem_raw
        ((Nat.pow_le_pow_right (by norm_num) (by simp)).trans hB')
    · refine ⟨⟨1, 0, 1, 0, 0, 0, 8, raw b, 8 ^ (blk b).length, pack (blk b), 0⟩,
        List.mem_append_left _ (by cases b <;> simp [loadRules]), 0,
        ⟨rfl, hf.1 _ le_rfl, rfl, rfl, rfl, Nat.ofDigits 8 (l.map raw ++ [5]), ?_, ?_⟩,
        hf.update_zero.symm⟩
      · simp [Nat.ofDigits_cons, Nat.add_comm]
      · simp only [Nat.ofDigits_append (l1 := (blk b).reverse.map out), pack, List.length_map,
          List.length_reverse]
        omega

/- The word that the device writes for the initial register `reg d`. -/
def input (blk : Bool → List Bool) (pre d : List Bool) : List Bool := pre ++ (d.flatMap blk ++ d)

/-- If `B` is at least `h + w.length` and at least `8 ^ (w.length + 1)` for the word
`w = input blk pre d`, then at most `2 * w.length + 3` loading steps lead from the state `0` at the
position `h + w.length` of a blank tape, with `reg d` in the register, to the state `2` at the
position `h + 1`, with `0` in the register and with `w` written from this position on, on a tape
whose symbols are at most `2`. -/
theorem exists_loading (d : List Bool) (h : ℕ) (hB : h + (input blk pre d).length ≤ B)
    (hB' : 8 ^ ((input blk pre d).length + 1) ≤ B) :
    ∃ f n, n ≤ 2 * (input blk pre d).length + 3 ∧
      TapeAt f (h + 1) (initTape (input blk pre d)) ∧ (∀ x, f x ≤ 2) ∧
        Loading (reg d) (rules M blk pre) B n
          ⟨0, h + (input blk pre d).length, reg d, fun _ => 0⟩ ⟨2, h + 1, 0, f⟩ := by
  have hw : (input blk pre d).length = pre.length + (d.flatMap blk).length + d.length := by
    simp [input, Nat.add_assoc]
  have hp : ∀ m ≤ (input blk pre d).length + 1, 8 ^ m ≤ B := fun m hm =>
    (Nat.pow_le_pow_right (by norm_num) hm).trans hB'
  have h8 : 8 ≤ B := by simpa using hp 1 (by omega)
  obtain ⟨f₁, h1, l1⟩ := Loading.emit (D := reg d) (B := B) (R := rules M blk pre) (q := 0)
    (g := raw) (by omega) raw_lt (by
      intro b
      refine List.mem_append_left _ ?_
      cases b <;> simp [loadRules]) d.reverse (r := [5]) (by simp) (f := fun _ => 0)
    (h := h + pre.length + (d.flatMap blk).length) (x := []) ⟨by simp, by simp [sym]⟩
    (by simp [-List.length_flatMap]; omega) (hp _ (by simp [-List.length_flatMap]; omega))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.ofDigits_singleton]
    at h1 l1
  obtain ⟨f₂, h2, l2⟩ := Loading.expand (M := M) (blk := blk) (pre := pre) (D := reg d) (B := B)
    d.reverse (h := h + pre.length) (x := d) (f := f₁) (by simpa using h1)
    (by simp only [List.reverse_reverse]; omega) (hp _ (by simp [-List.length_flatMap]; omega))
  simp only [List.reverse_reverse, List.length_reverse] at h2 l2
  obtain ⟨f₃, h3, l3⟩ := Loading.emit (D := reg d) (B := B) (R := rules M blk pre) (q := 1)
    (g := out) le_rfl out_lt (by
      intro b
      refine List.mem_append_left _ ?_
      cases b <;> simp [loadRules]) pre.reverse (r := []) (by simp) (h := h)
    (by simpa using h2) (by simp; omega) (hp _ (by simp; omega))
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, Nat.ofDigits_nil]
    at h3 l3
  have s1 : Step (reg d) (rules M blk pre)
      ⟨0, h + pre.length + (d.flatMap blk).length, 5, f₁⟩
      ⟨1, h + pre.length + (d.flatMap blk).length, reg d, f₁⟩ :=
    ⟨⟨0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 1⟩, List.mem_append_left _ (by simp [loadRules]), 0,
      ⟨rfl, h1.1 _ le_rfl, rfl, rfl, rfl, 0, by simp, by simp⟩, h1.update_zero.symm⟩
  have s2 : Step (reg d) (rules M blk pre) ⟨1, h + pre.length, 5, f₂⟩
      ⟨1, h + pre.length, pack pre, f₂⟩ :=
    ⟨⟨1, 0, 1, 0, 0, 0, 0, 5, 0, pack pre, 0⟩, List.mem_append_left _ (by simp [loadRules]), 0,
      ⟨rfl, h2.1 _ le_rfl, rfl, rfl, rfl, 0, by simp, by simp⟩, h2.update_zero.symm⟩
  have s3 : Step (reg d) (rules M blk pre) ⟨1, h, 0, f₃⟩ ⟨2, h + 1, 0, f₃⟩ :=
    ⟨⟨1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0⟩, List.mem_append_left _ (by simp [loadRules]), 0,
      ⟨rfl, h3.1 _ le_rfl, rfl, rfl, rfl, 0, by simp, by simp⟩, h3.update_zero.symm⟩
  have hl := l1.trans (.head (by simp) ⟨by simp only; omega, by simp only; omega,
    by simp only; omega, fun x => (h1.le_two x).trans (by omega)⟩ s1 (l2.trans (.head le_rfl
      ⟨by simp only; omega, by simp only; omega, by simp only; omega,
        fun x => (h2.le_two x).trans (by omega)⟩ s2 (l3.trans (.head le_rfl ⟨by simp only; omega,
          by simp only; omega, Nat.zero_le _, fun x => (h3.le_two x).trans (by omega)⟩ s3
            (.refl _))))))
  refine ⟨f₃, _, ?_, ?_, h3.le_two, by rw [hw, ← Nat.add_assoc, ← Nat.add_assoc]; exact hl⟩
  · omega
  · refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
    · have := h3.2 0
      simpa [initTape, input, List.head?_eq_getElem?] using this
    · have := h3.2 (j + 1)
      rw [show h + 1 + (j + 1) = h + 1 + 1 + j by omega] at this
      rw [this]
      exact congrArg sym (getD_tail_map_some _ j).symm
    · rw [h3.1 _ (by omega)]
      simp [initTape, sym]

/- If the formula of the device for `M` holds, then `M` accepts the word that the device loads. -/
theorem accepts_of_holds {k : ℕ} {d : List Bool} {e : List ℕ}
    (h : (Fm.runF k (rules M blk pre) (finals M)).Holds (reg d :: e)) :
    ∃ K, ∃ c ∈ ndRun M (ndInit M (input blk pre d)) K,
      ndStep M c = [] ∧ M.accept c.state = true := by
  obtain ⟨H, c, hr, hF⟩ := exists_run_of_holds_runF h (input blk pre d).length
  obtain ⟨s, a, h1, h2, h3⟩ := mem_finals.1 hF
  rw [Prod.mk.injEq] at h3
  obtain ⟨f, n, -, h4, -, h5⟩ := exists_loading (M := M) (blk := blk) (pre := pre) d H
    (Nat.le_add_right _ (8 ^ ((input blk pre d).length + 1))) (Nat.le_add_left _ _)
  have h6 := h5.reach hr (by omega)
  have h7 : Rep (⟨2, H + 1, 0, f⟩ : Cfg) (ndInit M (input blk pre d)) := ⟨rfl, h4⟩
  obtain ⟨K, c', hc', h8, h9⟩ := h7.exists_ndRun h6
  have h10 : c'.state = s := by ext; omega
  have h11 : c'.tape.head = a := sym_injective (h9.1.symm.trans h3.2)
  exact ⟨K, c', hc', by simp [ndStep, h10, h11, h1], by rw [h10, h2]⟩

/- If `M` accepts the word that the device loads within `K` steps, then the formula of the device
for `M` holds, provided that there are enough primes up to `bd k`. -/
theorem holds_of_accepts {k K : ℕ} {d : List Bool} {e : List ℕ} {c : FRCfg M.n}
    (hc : c ∈ ndRun M (ndInit M (input blk pre d)) K) (hs : ndStep M c = [])
    (ha : M.accept c.state = true)
    (hk : Nat.nth Nat.Prime (8 ^ ((input blk pre d).length + 1) + 3 * (input blk pre d).length +
      3 * K + M.n + 5) ≤ bd k) :
    (Fm.runF k (rules M blk pre) (finals M)).Holds (reg d :: e) := by
  generalize hw : (input blk pre d).length = n at hk
  generalize hP : 8 ^ (n + 1) = P at hk
  obtain ⟨f, m, h1, h2, h3, h4⟩ := exists_loading (M := M) (blk := blk) (pre := pre)
    (B := P + n + 2 * K + M.n + 2) d K (by omega) (by rw [hw, hP]; omega)
  have h5 : Rep (⟨2, K + 1, 0, f⟩ : Cfg) (ndInit M (input blk pre d)) := ⟨rfl, h2⟩
  obtain ⟨e', h6, h7⟩ := h5.exists_run (D := reg d) (blk := blk) (pre := pre)
    (B := P + n + 2 * K + M.n + 2) hc (by simp only; omega) h3 rfl
    (by have := Nat.one_le_pow (n + 1) 8 (by norm_num); simp only; omega) (by omega)
  refine holds_runF_of_run (h4.run h6) (mem_finals.2 ⟨c.state, c.tape.head, ?_, ha, ?_⟩)
    (le_trans ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (by omega)) hk)
  · simpa [ndStep] using hs
  · rw [h7.1, h7.2.1]

end Cslib.Logic.PresburgerLowerBound.Internal
