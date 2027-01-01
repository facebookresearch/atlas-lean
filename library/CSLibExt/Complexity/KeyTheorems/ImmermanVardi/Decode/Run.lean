/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Decode.Machine
import Mathlib.Tactic.Linarith

/-!
# Immerman-Vardi: running the layout decoder

The runs of the layout decoder `LayoutDecoder.prog` after parsing, and the whole run.

* `hloop_run`, `horner_phase`: the block, held most significant bit first on `R`, is evaluated
  into the counter `V`, giving `decodeNat` of the block (`decodeNat_of_reverse`), unless the
  value overtakes the table length `m`, in which case the machine stops with `O` empty.
* `mul_phase`: the value `n ≤ m` is squared and compared with `m`.
* `emit_phase`: the layout `1^n 0 t` is written on `O`.
* `run`: from `blk` with `x` on `X` and the other stacks empty, the machine reaches `done` with
  `layoutOf x` on `O` within `30 (|x| + 1)²` steps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.LayoutDecoder

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
  Computability

private theorem run_stk {n : ℕ} {l l' : Option Lab} {v v' : Bool} {S S₁ S₂ : ∀ k, List (Γ k)}
    (h : Run prog n ⟨l, v, S⟩ ⟨l', v', S₁⟩) (e : S₁ = S₂) : Run prog n ⟨l, v, S⟩ ⟨l', v', S₂⟩ :=
  e ▸ h

/-! ### Evaluating the number block -/

private theorem cap_run (m a : ℕ) (v : Bool) (s : Stk) (hV : s.v = cnt true a)
    (hM : s.mc = cnt true m) (h1 : s.w1 = []) (h2 : s.w2 = []) :
    RunLe prog (3 * m + 4) ⟨some .hCap, v, s.get⟩
      ⟨some (if a ≤ m then .hLoop else .done), false, s.get⟩ := by
  have hc := cmp_run (M := prog) (a := .V) (b := .Mc) (ta := .W1) (tb := .W2) (ua := true)
    (ub := true) (uta := true) (utb := true) (self := .hCap) (r := Lab.hR) (rB := Lab.hRB)
    (out := fun o => if o = .gt then .done else .hLoop) rfl (fun _ => rfl) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a m v s.get hV hM
    h1 h2
  have hout : (if compare a m = .gt then Lab.done else .hLoop) =
      if a ≤ m then .hLoop else .done := by
    rcases lt_trichotomy a m with h | h | h
    · rw [Nat.compare_eq_lt.2 h]; simp [show a ≤ m by omega]
    · rw [Nat.compare_eq_eq.2 h]; simp [show a ≤ m by omega]
    · rw [Nat.compare_eq_gt.2 h]; simp [show ¬ a ≤ m by omega]
  rw [hout] at hc
  exact hc.le (by split_ifs <;> omega)

private theorem dbl_run (b : Bool) (a : ℕ) (v : Bool) (s : Stk) (hV : s.v = cnt true a)
    (h1 : s.w1 = []) (h2 : s.w2 = []) :
    ∃ v', Run prog (3 * a + 3 + b.toNat) ⟨some (.dA b), v, s.get⟩
      ⟨some .hCap, v', { s with v := cnt true (2 * a + b.toNat) }.get⟩ := by
  have r₁ : Run prog (a + 1) ⟨some (.dA b), v, s.get⟩
      ⟨some (.dB b), false, { s with v := [], w1 := cnt true a, w2 := cnt true a }.get⟩ :=
    run_stk (xfer_run (M := prog) (self := .dA b) (next := .dB b) rfl
      (pair_nodupKeys _ _ (by decide)) (by decide) true a v s.get hV) (by
        rw [addU_two (by decide)]
        simp [Stk.update_get, Stk.set, Stk.get, h1, h2])
  have r₂ : Run prog (a + 1)
      ⟨some (.dB b), false, { s with v := [], w1 := cnt true a, w2 := cnt true a }.get⟩
      ⟨some (.dC b), false, { s with v := cnt true a, w1 := [], w2 := cnt true a }.get⟩ :=
    run_stk (xfer_run (M := prog) (self := .dB b) (next := .dC b) rfl (single_nodupKeys _)
      (by decide) true a false _ rfl) (by
        rw [addU_one]
        simp [Stk.update_get, Stk.set, Stk.get])
  have r₃ : Run prog (a + 1)
      ⟨some (.dC b), false, { s with v := cnt true a, w1 := [], w2 := cnt true a }.get⟩
      ⟨some (if b then .hInc else .hCap), false,
        { s with v := cnt true (a + a), w1 := [], w2 := [] }.get⟩ :=
    run_stk (xfer_run (M := prog) (self := .dC b) (next := if b then .hInc else .hCap) rfl
      (single_nodupKeys _) (by decide) true a false _ rfl) (by
        rw [addU_one]
        simp [Stk.update_get, Stk.set, Stk.get])
  have e : ∀ l : List Bool, ({ s with v := l, w1 := [], w2 := [] } : Stk) = { s with v := l } :=
    fun l => Stk.ext rfl rfl rfl rfl rfl rfl h1.symm h2.symm rfl rfl rfl
  cases b
  · refine ⟨false, run_stk (((r₁.trans r₂).trans r₃).of_eq ?_) ?_⟩
    · rw [Bool.toNat_false]
      omega
    · rw [e, Bool.toNat_false, Nat.add_zero, Nat.two_mul]
  · have r₄ : Run prog 1
        ⟨some .hInc, false, { s with v := cnt true (a + a), w1 := [], w2 := [] }.get⟩
        ⟨some .hCap, false, { s with v := cnt true (2 * a + 1), w1 := [], w2 := [] }.get⟩ :=
      run_stk (incr_run (M := prog) (self := .hInc) (next := .hCap) rfl false _) (by
        rw [Stk.update_get]
        simp only [Stk.set, Stk.get]
        rw [show 2 * a + 1 = a + a + 1 by omega]
        rfl)
    refine ⟨false, run_stk ((((r₁.trans r₂).trans r₃).trans r₄).of_eq ?_) ?_⟩
    · rw [Bool.toNat_true]
      omega
    · rw [e, Bool.toNat_true]

private theorem hloop_run (m : ℕ) : ∀ (rest : List Bool) (a : ℕ) (v : Bool) (s : Stk),
    s.r = rest → s.v = cnt true a → s.mc = cnt true m → s.w1 = [] → s.w2 = [] →
    ∃ v' S, RunLe prog ((rest.length + 1) * (6 * m + 10)) ⟨some .hCap, v, s.get⟩
      ⟨some (if horner a rest ≤ m then .cp1 else .done), v', S⟩ ∧ S .O = s.o ∧
      (horner a rest ≤ m → S = { s with r := [], v := cnt true (horner a rest) }.get) := by
  intro rest
  induction rest with
  | nil =>
    intro a v s hR hV hM h1 h2
    have r₁ := cap_run m a v s hV hM h1 h2
    rw [show horner a [] = a from rfl]
    by_cases ham : a ≤ m
    · rw [ite_eq_left ham] at r₁
      have r₂ : Run prog 1 ⟨some .hLoop, false, s.get⟩ ⟨some .cp1, true, s.get⟩ :=
        Run.single (by simp [prog, TM2.stepAux, Stk.get, hR])
      rw [ite_eq_left ham]
      refine ⟨true, s.get, (r₁.trans (r₂.le le_rfl)).mono
        (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega), rfl, fun _ => ?_⟩
      congr 1
      exact Stk.ext rfl rfl hR rfl rfl hV rfl rfl rfl rfl rfl
    · rw [ite_eq_right ham] at r₁
      rw [ite_eq_right ham]
      exact ⟨false, s.get, r₁.mono
        (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega), rfl,
        fun h => absurd h ham⟩
  | cons c rest ih =>
    intro a v s hR hV hM h1 h2
    have r₁ := cap_run m a v s hV hM h1 h2
    have hh : horner a (c :: rest) = horner (2 * a + c.toNat) rest := rfl
    have hlen : ((c :: rest).length + 1) * (6 * m + 10) =
        (rest.length + 1) * (6 * m + 10) + (6 * m + 10) := by
      simp only [List.length_cons]; ring
    rw [hh, hlen]
    by_cases ham : a ≤ m
    · rw [ite_eq_left ham] at r₁
      have r₂ : Run prog 1 ⟨some .hLoop, false, s.get⟩
          ⟨some (.dA c), c, { s with r := rest }.get⟩ :=
        Run.single (by simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hR])
      obtain ⟨v₃, r₃⟩ := dbl_run c a c { s with r := rest } hV h1 h2
      obtain ⟨v', S, r₄, hO, hS⟩ := ih (2 * a + c.toNat) v₃
        { s with r := rest, v := cnt true (2 * a + c.toNat) } rfl rfl hM h1 h2
      have hc := Bool.toNat_le c
      refine ⟨v', S, (((r₁.trans (r₂.le le_rfl)).trans (r₃.le le_rfl)).trans r₄).mono
        (by omega), hO, fun h => ?_⟩
      rw [hS h]
    · rw [ite_eq_right ham] at r₁
      have hn : ¬ horner (2 * a + c.toNat) rest ≤ m := by
        have := le_horner (2 * a + c.toNat) rest
        omega
      rw [ite_eq_right hn]
      exact ⟨false, s.get, r₁.mono (by omega), rfl, fun h => absurd h hn⟩

private theorem horner_phase (m : ℕ) (b : List Bool) (v : Bool) (s : Stk) (hR : s.r = b.reverse)
    (hV : s.v = []) (hM : s.mc = cnt true m) (h1 : s.w1 = []) (h2 : s.w2 = []) :
    ∃ v' S, RunLe prog ((b.length + 1) * (6 * m + 10) + 1) ⟨some .hInit, v, s.get⟩
      ⟨some (if decodeNat b ≤ m then .cp1 else .done), v', S⟩ ∧ S .O = s.o ∧
      (decodeNat b ≤ m → S = { s with r := [], v := cnt true (decodeNat b) }.get) := by
  rcases hb : b.reverse with _ | ⟨c, rest⟩
  · obtain rfl : b = [] := List.reverse_eq_nil_iff.1 hb
    rw [decodeNat_nil, ite_eq_left (Nat.zero_le m)]
    have r₁ : Run prog 1 ⟨some .hInit, v, s.get⟩ ⟨some .cp1, true, s.get⟩ :=
      Run.single (by simp [prog, TM2.stepAux, Stk.get, hR])
    refine ⟨true, s.get, r₁.le (by simp), rfl, fun _ => ?_⟩
    congr 1
    exact Stk.ext rfl rfl hR rfl rfl hV rfl rfl rfl rfl rfl
  · rw [hb] at hR
    have hn := decodeNat_of_reverse hb
    have hbl : b.length = rest.length + 1 := by
      rw [← List.length_reverse, hb, List.length_cons]
    have r₁ : Run prog 1 ⟨some .hInit, v, s.get⟩
        ⟨some .hCap, c, { s with r := rest, v := cnt true (if c then 1 else 2) }.get⟩ := by
      cases c
      · exact Run.single (by
          simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hR, hV, cnt, List.replicate])
      · exact Run.single (by
          simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hR, hV, cnt])
    obtain ⟨v', S, r₂, hO, hS⟩ := hloop_run m rest (if c then 1 else 2) c
      { s with r := rest, v := cnt true (if c then 1 else 2) } rfl rfl hM h1 h2
    rw [hn]
    refine ⟨v', S, (r₁.le le_rfl).trans r₂ |>.mono ?_, hO, fun h => ?_⟩
    · rw [hbl]
      have := Nat.mul_le_mul_right (6 * m + 10)
        (show rest.length + 1 ≤ rest.length + 1 + 1 by omega)
      omega
    · rw [hS h]

/-! ### Squaring and comparing -/

private theorem mul_phase (n m : ℕ) (v : Bool) (s : Stk) (hV : s.v = cnt true n)
    (hM : s.mc = cnt true m) (h1 : s.w1 = []) (h2 : s.w2 = []) (hN : s.n2 = []) (hA : s.ad = [])
    (hP : s.p = []) :
    RunLe prog (2 * n * n + 6 * n + 3 * m + 8) ⟨some .cp1, v, s.get⟩
      ⟨some (if n * n = m then .eT else .done), false,
        { s with n2 := cnt true n, p := cnt true (n * n) }.get⟩ := by
  have r₁ : Run prog (2 * n + 2) ⟨some .cp1, v, s.get⟩
      ⟨some .mHead, false, { s with n2 := cnt true n }.get⟩ :=
    run_stk (copy_run (M := prog) (l₁ := .cp1) (l₂ := .cp2) (next := .mHead) rfl rfl
      (by decide) (by decide) (by decide) n 0 v s.get hV hN h1) (by
        simp [Stk.update_get, Stk.set])
  have r₂ : Run prog (n * (2 * n + 3) + n + 2)
      ⟨some .mHead, false, { s with n2 := cnt true n }.get⟩
      ⟨some .fCmp, false, { s with n2 := cnt true n, p := cnt true (n * n) }.get⟩ :=
    run_stk (mul_run (M := prog) (head := .mHead) (body := .mBody) (l₂ := .mL2)
      (rest := .mRest) (next := .fCmp) rfl rfl rfl rfl (by decide) n n 0 false _ hV hA rfl hP
      h1) (by simp [Stk.update_get, Stk.set])
  have r₃ := cmp_run (M := prog) (a := .P) (b := .Mc) (ta := .W1) (tb := .W2) (ua := true)
    (ub := true) (uta := true) (utb := true) (self := .fCmp) (r := Lab.fR) (rB := Lab.fRB)
    (out := fun o => if o = .eq then .eT else .done) rfl (fun _ => rfl) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n * n) m false
    { s with n2 := cnt true n, p := cnt true (n * n) }.get rfl hM h1 h2
  have hout : (if compare (n * n) m = .eq then Lab.eT else .done) =
      if n * n = m then .eT else .done := by
    by_cases h : n * n = m <;> simp [h]
  rw [hout] at r₃
  have hm : n * (2 * n + 3) = 2 * n * n + 3 * n := by ring
  exact ((r₁.trans r₂).trans r₃).le (by split_ifs <;> omega)

/-! ### Writing the layout -/

private theorem emit_phase (n : ℕ) (tl : List Bool) (v : Bool) (s : Stk) (hT : s.t = tl.reverse)
    (hV : s.v = cnt true n) (hO : s.o = []) :
    ∃ v' S, RunLe prog (tl.length + n + 3) ⟨some .eT, v, s.get⟩ ⟨some .done, v', S⟩ ∧
      S .O = layout n tl := by
  obtain ⟨v₁, S₁, r₁, -, hO₁, hk₁⟩ := moveB_run (M := prog) (self := .eT) (next := .eF)
    (a := .T) (b := .O) (d := some) (g := id) rfl (by decide) tl.reverse tl.reverse [] v s.get
    (by simp [Stk.get, hT]) rfl rfl
  have r₂ : Run prog 1 ⟨some .eF, v₁, S₁⟩ ⟨some .eN, v₁, update S₁ .O (false :: S₁ .O)⟩ :=
    Run.single rfl
  have hV₂ : update S₁ .O (false :: S₁ .O) .V = cnt true n := by
    rw [update_of_ne (by decide), hk₁ _ (by decide) (by decide)]
    exact hV
  have r₃ := xfer_run (M := prog) (self := .eN) (next := .done) rfl (single_nodupKeys _)
    (by decide) true n v₁ _ hV₂
  refine ⟨_, _, ((r₁.trans r₂).trans r₃).le
    (by simp only [List.length_reverse]; omega), ?_⟩
  rw [addU_one]
  simp [hO₁, Stk.get, hO, layout]

/-! ### The whole run -/

theorem run (x : List Bool) :
    ∃ v S, RunLe prog (30 * (x.length + 1) ^ 2) ⟨some .blk, false, update (fun _ => []) .X x⟩
      ⟨some .done, v, S⟩ ∧ S .O = layoutOf x := by
  have h₀ : (update (fun _ => []) K.X x : ∀ k, List (Γ k)) =
      (⟨x, [], [], [], [], [], [], [], [], [], []⟩ : Stk).get := by
    funext k; cases k <;> rfl
  rw [h₀]
  have hsq : x.length + 1 ≤ 30 * (x.length + 1) ^ 2 := by nlinarith
  obtain ⟨v₁, S₁, r₁, hO₁, hS₁⟩ :=
    blk_run x false ⟨x, [], [], [], [], [], [], [], [], [], []⟩ rfl
  rcases hu : undelimit x with _ | ⟨b, rest⟩
  · rw [hu] at r₁
    exact ⟨v₁, S₁, r₁.mono hsq, by rw [hO₁, layoutOf_of_undelimit_none hu]⟩
  rw [hu] at r₁
  rw [hS₁ b rest hu] at r₁
  have hl₁ := undelimit_length hu
  obtain ⟨v₂, S₂, r₂, hO₂, hS₂⟩ :=
    tab_run rest v₁ ⟨rest, [], b.reverse ++ [], [], [], [], [], [], [], [], []⟩ rfl
  rcases hp : parseTab rest with _ | tl
  · rw [hp] at r₂
    exact ⟨v₂, S₂, (r₁.trans r₂).mono (by nlinarith), by
      rw [hO₂, layoutOf_of_parseTab_none hu hp]⟩
  rw [hp] at r₂
  rw [hS₂ tl hp] at r₂
  have hl₂ := parseTab_length hp
  obtain ⟨v₃, S₃, r₃, hO₃, hS₃⟩ := horner_phase tl.length b v₂
    ⟨[], [], b.reverse ++ [], tl.reverse ++ [], cnt true tl.length ++ [], [], [], [], [], [], []⟩
    (by simp) rfl (by simp) rfl rfl
  have hB : (b.length + 1) * (6 * tl.length + 10) ≤ (x.length + 1) * (6 * x.length + 10) :=
    Nat.mul_le_mul (by omega) (by omega)
  by_cases hnm : decodeNat b ≤ tl.length
  swap
  · rw [ite_eq_right hnm] at r₃
    refine ⟨v₃, S₃, ((r₁.trans r₂).trans r₃).mono (by nlinarith), ?_⟩
    rw [hO₃, layoutOf_of_some hu hp, ite_eq_right]
    intro h
    have : decodeNat b ≤ decodeNat b * decodeNat b := Nat.le_mul_self _
    omega
  rw [ite_eq_left hnm] at r₃
  rw [hS₃ hnm] at r₃
  have r₄ := mul_phase (decodeNat b) tl.length v₃
    ⟨[], [], [], tl.reverse ++ [], cnt true tl.length ++ [], cnt true (decodeNat b), [], [], [],
      [], []⟩
    rfl (by simp) rfl rfl rfl rfl rfl
  have hN : decodeNat b * decodeNat b ≤ x.length * x.length :=
    Nat.mul_le_mul (by omega) (by omega)
  by_cases hsq' : decodeNat b * decodeNat b = tl.length
  swap
  · rw [ite_eq_right hsq'] at r₄
    refine ⟨false, _, (((r₁.trans r₂).trans r₃).trans r₄).mono (by nlinarith), ?_⟩
    rw [layoutOf_of_some hu hp, ite_eq_right (Ne.symm hsq')]
    rfl
  rw [ite_eq_left hsq'] at r₄
  obtain ⟨v₅, S₅, r₅, hO₅⟩ := emit_phase (decodeNat b) tl false
    ⟨[], [], [], tl.reverse ++ [], cnt true tl.length ++ [], cnt true (decodeNat b), [], [],
      cnt true (decodeNat b), [], cnt true (decodeNat b * decodeNat b)⟩ (by simp) rfl rfl
  refine ⟨v₅, S₅, ((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).mono (by nlinarith), ?_⟩
  rw [hO₅, layoutOf_of_some hu hp, ite_eq_left hsq'.symm]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.LayoutDecoder
