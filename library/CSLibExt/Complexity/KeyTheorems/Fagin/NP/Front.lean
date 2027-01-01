/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Decode
public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Machine

/-!
# The front end of the Fagin verifier

Before evaluating the formula, the verifier parses its two inputs: the unary prefix `m` of the
certificate `w` onto the counter `N` (the rest `w'` of `w` stays on `W`), checks that the first
block of the input `x` decodes to `m` (`readNat`), parses the rest of `x` as an edge table `t`
(`readBits`) onto `T` with bit `0` on top, and checks `|t| = m * m`. It then exits to `zero` if
`m = 0` and to `go` otherwise, with the evaluator's stacks still empty; any failed check exits to
`no` (`front_run`, specified by `frontOut`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- **Outcome of the front end.** For an input $x$ and a certificate $w$: the number $m$ of
vertices, the edge table $t$ and the relation table $w'$, when $w$ has unary prefix $m$ with
rest $w'$, the first block of $x$ decodes to $m$, the rest of $x$ is an edge table $t$, and
$|t| = m^2$; nothing otherwise. -/
def frontOut (x w : List Bool) : Option (ℕ × List Bool × List Bool) :=
  match unaryPrefix w with
  | none => none
  | some (m, w') =>
    match readNat x m with
    | none => none
    | some rest =>
      match readBits rest with
      | none => none
      | some t => if t.length = m * m then some (m, t, w') else none

/-- **Evaluator stacks.** The stacks the formula evaluator uses as scratch or counters: $Z$,
$T_A$, $T_B$, $P$, $Q$, $A_D$, $T_T$, $H$ and the counters $V_i$. The front end leaves them
empty. -/
def IsEvalStack {D : ℕ} : K D → Prop
  | .Z | .TA | .TB | .P | .Q | .AD | .TT | .H | .V _ => True
  | _ => False

-- Labels of the front end. One label per instruction of the front end; the labels with a bit
-- argument remember the payload bit being read (`ra`, `ra2`, `mv`, `fin`) and, while halving, the
-- next payload bit (`hl`).
inductive FrL
  | start | cpN1 | cpN2 | rn0 | z0 | rn1
  | ra (b : Bool) | ra2 (b : Bool) | hl (b b' : Bool) | mv (b : Bool) | fin (b : Bool)
  | rb0 | rb1 | rb2 | mvT | cp1 | cp2 | mh | mb | ml2 | mr | cl | fz
  deriving DecidableEq, Fintype

-- Code of the front end. With its labels embedded by $\iota$, exit labels $\mathit{go}$ ($m >
-- 0$), $\mathit{zero}$ ($m = 0$) and $\mathit{no}$ (a failed check). It reads the unary prefix of
-- $W$ onto $N$ (`start`), copies $N$ to $C$ (`cpN1`, `cpN2`), reads the first block of $X$ while
-- halving $C$ once per payload bit and checking its parity (`rn0` to `fin`), moves the bits of the
-- edge table from $X$ onto $T_0$ while counting them on $L_c$ (`rb0`, `rb1`, `rb2`), reverses $T_0$
-- onto $T$ (`mvT`), computes $m^2$ on $N_2$ (`cp1` to `mr`), compares it with $L_c$ (`cl`) and
-- tests whether $m = 0$ (`fz`).
def frontProg {D : ℕ} {L : Type} (ι : FrL → L) (go zero no : L) : FrL → Stmt D L
  | .start => .peek .W (fun _ o => o.isSome) <| .branch id
      (.pop .W (fun _ o => o.getD false) <| .branch id
        (.push .N (fun _ => true) <| .goto fun _ => ι .start)
        (.goto fun _ => ι .cpN1))
      (.goto fun _ => no)
  | .cpN1 => xfer .N [⟨.C, true⟩, ⟨.E, true⟩] (ι .cpN1) (ι .cpN2)
  | .cpN2 => xfer .E [⟨.N, true⟩] (ι .cpN2) (ι .rn0)
  | .rn0 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => ι .rn1) (.goto fun _ => ι .z0))
      (.goto fun _ => no)
  | .z0 => .peek .C (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => no) (.goto fun _ => ι .rb0)
  | .rn1 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => ι (.ra true)) (.goto fun _ => ι (.ra false)))
      (.goto fun _ => no)
  | .ra b => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => ι (.ra2 b)) (.goto fun _ => ι (.fin b)))
      (.goto fun _ => no)
  | .ra2 b => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => ι (.hl b true)) (.goto fun _ => ι (.hl b false)))
      (.goto fun _ => no)
  | .hl b b' => .pop .C (fun _ o => o.isSome) <| .branch id
      (.pop .C (fun _ o => o.isSome) <| .branch id
        (.push .E (fun _ => true) <| .goto fun _ => ι (.hl b b'))
        (.goto fun _ => if b then ι (.mv b') else no))
      (.goto fun _ => if b then no else ι (.mv b'))
  | .mv b => xfer .E [⟨.C, true⟩] (ι (.mv b)) (ι (.ra b))
  | .fin true => .pop .C (fun _ o => o.isSome) <| .branch id
      (.pop .C (fun _ o => o.isSome) <| .branch id (.goto fun _ => no) (.goto fun _ => ι .rb0))
      (.goto fun _ => no)
  | .fin false => .pop .C (fun _ o => o.isSome) <| .branch id
      (.pop .C (fun _ o => o.isSome) <| .branch id
        (.pop .C (fun _ o => o.isSome) <| .branch id (.goto fun _ => no) (.goto fun _ => ι .rb0))
        (.goto fun _ => no))
      (.goto fun _ => no)
  | .rb0 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => ι .rb1) (.goto fun _ => no))
      (.goto fun _ => ι .mvT)
  | .rb1 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .push .T0 id <| .push .Lc (fun _ => true) <|
        .goto fun _ => ι .rb2)
      (.goto fun _ => no)
  | .rb2 => .pop .X (fun _ o => decide (o = some false)) <| .branch id
      (.goto fun _ => ι .rb0) (.goto fun _ => no)
  | .mvT => moveB .T0 .T some id (ι .mvT) (ι .cp1)
  | .cp1 => xfer .N [⟨.Q0, true⟩, ⟨.A0, true⟩] (ι .cp1) (ι .cp2)
  | .cp2 => xfer .A0 [⟨.N, true⟩] (ι .cp2) (ι .mh)
  | .mh => forHead .N .A0 true (ι .mb) (ι .mr)
  | .mb => xfer .Q0 [⟨.N2, true⟩, ⟨.B0, true⟩] (ι .mb) (ι .ml2)
  | .ml2 => xfer .B0 [⟨.Q0, true⟩] (ι .ml2) (ι .mh)
  | .mr => xfer .A0 [⟨.N, true⟩] (ι .mr) (ι .cl)
  | .cl => .pop .Lc (fun _ o => o.isSome) <| .branch id
      (.pop .N2 (fun _ o => o.isSome) <| .branch id (.goto fun _ => ι .cl) (.goto fun _ => no))
      (.pop .N2 (fun _ o => o.isSome) <| .branch id (.goto fun _ => no) (.goto fun _ => ι .fz))
  | .fz => .peek .N (fun _ o => o.isSome) <| .branch id (.goto fun _ => go) (.goto fun _ => zero)

/-- **Step bound of the front end.** The polynomial $20 (X + 1)^2$. -/
noncomputable def frontPoly : Polynomial ℕ := Polynomial.C 20 * (Polynomial.X + 1) ^ 2

section Runs

variable {D : ℕ} {L : Type} {M : L → Stmt D L} {ι : FrL → L} {go zero no : L}

-- One step, described by its label and stacks.
theorem step_exists {l l' : L} {v : Bool} {S : Stk D} (P : Stk D → Prop)
    (h1 : (TM2.stepAux (M l) v S).l = some l') (h2 : P (TM2.stepAux (M l) v S).stk) :
    ∃ v' S', Run M 1 ⟨some l, v, S⟩ ⟨some l', v', S'⟩ ∧ P S' := by
  refine ⟨(TM2.stepAux (M l) v S).var, (TM2.stepAux (M l) v S).stk, Run.single ?_, h2⟩
  rw [← h1]

private lemma peek_empty_step {l empty : L} {k : K D} {p : Stmt D L}
    (hl : M l = .peek k (fun _ o => o.isSome) (.branch id p (.goto fun _ => empty)))
    (v : Bool) {S : Stk D} (hk : S k = []) :
    Run M 1 ⟨some l, v, S⟩ ⟨some empty, false, S⟩ :=
  Run.single (by simp [hl, TM2.stepAux, hk])

-- The input instruction shared by the marker and binary payload readers.
private def inputReader (one zero empty : L) : Stmt D L :=
  .peek .X (fun _ o => o.isSome) <| .branch id
    (.pop .X (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => one) (.goto fun _ => zero))
    (.goto fun _ => empty)

private lemma readBit_step {l one zero empty : L} (hl : M l = inputReader one zero empty)
    (v : Bool) {S : Stk D} {b : Bool} {xs : List Bool} (hX : S .X = b :: xs) :
    Run M 1 ⟨some l, v, S⟩ ⟨some (if b then one else zero), b, update S .X xs⟩ :=
  Run.single (by cases b <;> simp [hl, inputReader, TM2.stepAux, hX])

private lemma missing_payload {l mid stop empty reject : L} {p : Stmt D L}
    (hl : M l = inputReader mid stop empty)
    (hm : M mid = .peek .X (fun _ o => o.isSome) (.branch id p (.goto fun _ => reject)))
    (v : Bool) {S : Stk D} (hX : S .X = [true]) :
    Run M 2 ⟨some l, v, S⟩ ⟨some reject, false, update S .X []⟩ :=
  (readBit_step hl v hX).trans (peek_empty_step hm true (update_self ..))

private lemma read_payload {l mid stop empty reject : L} (next : Bool → L)
    (hl : M l = inputReader mid stop empty)
    (hm : M mid = inputReader (next true) (next false) reject)
    (v : Bool) {S : Stk D} {b : Bool} {xs : List Bool} (hX : S .X = true :: b :: xs) :
    Run M 2 ⟨some l, v, S⟩ ⟨some (next b), b, update S .X xs⟩ := by
  have hr := (readBit_step hl v hX).trans (readBit_step hm true (update_self ..))
  cases b <;> simpa using hr

variable (hM : ∀ l, M (ι l) = frontProg ι go zero no l)
include hM

theorem start_run : ∀ (w : List Bool) (k : ℕ) (v : Bool) (S : Stk D), S .W = w →
    S .N = cnt true k →
    ∃ v' S', RunLe M (w.length + 1) ⟨some (ι .start), v, S⟩
        ⟨some ((unaryPrefix w).elim no fun _ => ι .cpN1), v', S'⟩ ∧
      (∀ m w', unaryPrefix w = some (m, w') → S' .W = w' ∧ S' .N = cnt true (k + m)) ∧
      ∀ j, j ≠ .W → j ≠ .N → S' j = S j
  | [], k, v, S, hW, hN => by
      exact ⟨_, _, (peek_empty_step (hM .start) v hW).le le_rfl, by simp [unaryPrefix],
        fun _ _ _ => rfl⟩
  | false :: r, k, v, S, hW, hN => by
      obtain ⟨v', S', hr, hP⟩ := step_exists (M := M) (l := ι .start) (l' := ι .cpN1) (v := v)
        (S := S) (fun S' => S' .W = r ∧ S' .N = cnt true k ∧ ∀ j, j ≠ .W → j ≠ .N → S' j = S j)
        (by simp [hM, frontProg, TM2.stepAux, hW])
        (by
          refine ⟨by simp [hM, frontProg, TM2.stepAux, hW], ?_, fun j h1 h2 => ?_⟩
          · simp [hM, frontProg, TM2.stepAux, hW, hN]
          · simp [hM, frontProg, TM2.stepAux, hW, update_of_ne h1])
      refine ⟨v', S', hr.le (by simp), ?_, hP.2.2⟩
      intro m w' h
      simp only [unaryPrefix, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hP.1, hP.2.1⟩
  | true :: r, k, v, S, hW, hN => by
      obtain ⟨v₁, S₁, hr₁, hW₁, hN₁, hF₁⟩ := step_exists (M := M) (l := ι .start)
        (l' := ι .start) (v := v) (S := S)
        (fun S' => S' .W = r ∧ S' .N = cnt true (k + 1) ∧ ∀ j, j ≠ .W → j ≠ .N → S' j = S j)
        (by simp [hM, frontProg, TM2.stepAux, hW])
        (by
          refine ⟨by simp [hM, frontProg, TM2.stepAux, hW], ?_, fun j h1 h2 => ?_⟩
          · simp [hM, frontProg, TM2.stepAux, hW, hN, cnt_succ]
          · simp [hM, frontProg, TM2.stepAux, hW, update_of_ne h1, update_of_ne h2])
      obtain ⟨v', S', hr, hP, hF⟩ := start_run r (k + 1) v₁ S₁ hW₁ hN₁
      refine ⟨v', S', ?_, ?_, fun j h1 h2 => by rw [hF j h1 h2, hF₁ j h1 h2]⟩
      · have := (hr₁.le le_rfl).trans hr
        cases hu : unaryPrefix r with
        | none => simpa [unaryPrefix, hu, add_comm] using this
        | some p => simpa [unaryPrefix, hu, add_comm] using this
      · intro m w' h
        cases hu : unaryPrefix r with
        | none => simp [unaryPrefix, hu] at h
        | some p =>
            obtain ⟨m', w''⟩ := p
            simp only [unaryPrefix, hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h1, h2⟩ := hP m' w'' hu
            exact ⟨h1, by rw [h2]; congr 1; omega⟩

theorem hl_run (b b' : Bool) : ∀ (r e : ℕ) (v : Bool) (S : Stk D), S .C = cnt true r →
    S .E = cnt true e →
    ∃ v' S', Run M (r / 2 + 1) ⟨some (ι (.hl b b')), v, S⟩
        ⟨some (if r % 2 = (if b then 1 else 0) then ι (.mv b') else no), v', S'⟩ ∧
      S' .C = [] ∧ S' .E = cnt true (e + r / 2) ∧ ∀ j, j ≠ .C → j ≠ .E → S' j = S j
  | 0, e, v, S, hC, hE => by
      refine step_exists (M := M) _ ?_ ?_
      · cases b <;> simp [hM, frontProg, TM2.stepAux, hC]
      · refine ⟨by simp [hM, frontProg, TM2.stepAux, hC], ?_, fun j h1 h2 => ?_⟩
        · cases b <;> simp [hM, frontProg, TM2.stepAux, hC, hE]
        · cases b <;> simp [hM, frontProg, TM2.stepAux, hC, update_of_ne h1]
  | 1, e, v, S, hC, hE => by
      refine step_exists (M := M) _ ?_ ?_
      · cases b <;> simp [hM, frontProg, TM2.stepAux, hC]
      · refine ⟨by cases b <;> simp [hM, frontProg, TM2.stepAux, hC], ?_, fun j h1 h2 => ?_⟩
        · cases b <;> simp [hM, frontProg, TM2.stepAux, hC, hE]
        · cases b <;> simp [hM, frontProg, TM2.stepAux, hC, update_of_ne h1]
  | r + 2, e, v, S, hC, hE => by
      obtain ⟨v₁, S₁, hr₁, hC₁, hE₁, hF₁⟩ := step_exists (M := M) (l := ι (.hl b b'))
        (l' := ι (.hl b b')) (v := v) (S := S)
        (fun S' => S' .C = cnt true r ∧ S' .E = cnt true (e + 1) ∧
          ∀ j, j ≠ .C → j ≠ .E → S' j = S j)
        (by simp [hM, frontProg, TM2.stepAux, hC, List.replicate_succ])
        (by
          refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
          · simp [hM, frontProg, TM2.stepAux, hC, List.replicate_succ]
          · simp [hM, frontProg, TM2.stepAux, hC, hE, List.replicate_succ]
          · simp [hM, frontProg, TM2.stepAux, hC, List.replicate_succ, update_of_ne h1,
              update_of_ne h2])
      obtain ⟨v', S', hr, hC', hE', hF⟩ := hl_run b b' r (e + 1) v₁ S₁ hC₁ hE₁
      have hmod : (r + 2) % 2 = r % 2 := by omega
      refine ⟨v', S', ?_, hC', ?_, fun j h1 h2 => by rw [hF j h1 h2, hF₁ j h1 h2]⟩
      · rw [hmod]; exact (hr₁.trans hr).of_eq (by omega)
      · rw [hE']; congr 1; omega

theorem fin_run (b : Bool) (r : ℕ) (v : Bool) (S : Stk D) (hC : S .C = cnt true r) :
    ∃ v' S', Run M 1 ⟨some (ι (.fin b)), v, S⟩
        ⟨some (if r = (if b then 1 else 2) then ι .rb0 else no), v', S'⟩ ∧
      ∀ j, j ≠ .C → S' j = S j := by
  refine step_exists (M := M) _ ?_ ?_
  · cases b <;> rcases r with _ | _ | _ | r <;>
      simp [hM, frontProg, TM2.stepAux, hC, List.replicate_succ]
  · intro j h
    cases b <;> rcases r with _ | _ | _ | r <;>
      simp [hM, frontProg, TM2.stepAux, hC, List.replicate_succ, update_of_ne h]

theorem ra_run (m : ℕ) : ∀ (b : Bool) (xs : List Bool) (r : ℕ) (v : Bool) (S : Stk D),
    S .X = xs → S .C = cnt true r → S .E = [] → r ≤ m →
    ∃ v' S', RunLe M (xs.length * (m + 4) + 1) ⟨some (ι (.ra b)), v, S⟩
        ⟨some ((readAfter b xs r).elim no fun _ => ι .rb0), v', S'⟩ ∧
      (∀ rest, readAfter b xs r = some rest → S' .X = rest) ∧
      ∀ j, j ≠ .X → j ≠ .C → j ≠ .E → S' j = S j
  | b, [], r, v, S, hX, hC, hE, hr => by
      exact ⟨_, _, (peek_empty_step (hM (.ra b)) v hX).le (by simp), by simp [readAfter],
        fun _ _ _ _ => rfl⟩
  | b, false :: rest, r, v, S, hX, hC, hE, hr => by
      have hr₁ := readBit_step (hM (.ra b)) v hX
      obtain ⟨v', S', hr', hF⟩ := fin_run hM b r false (update S .X rest) (by simp [hC])
      refine ⟨v', S', ?_, ?_, fun j h1 h2 _ => by rw [hF j h2, update_of_ne h1]⟩
      · have h := (hr₁.trans hr').le (show 1 + 1 ≤ (false :: rest).length * (m + 4) + 1 by
          simp only [List.length_cons]; nlinarith)
        by_cases hc : r = (if b then 1 else 2) <;> simpa [readAfter, hc] using h
      · rw [hF .X (by simp), update_self]
        by_cases hc : r = (if b then 1 else 2) <;> simp [readAfter, hc]
  | b, [true], r, v, S, hX, hC, hE, hr => by
      have h := missing_payload (hM (.ra b)) (hM (.ra2 b)) v hX
      exact ⟨_, _, h.le (by simp), by simp [readAfter], fun j hj _ _ => update_of_ne hj ..⟩
  | b, true :: b' :: xs, r, v, S, hX, hC, hE, hr => by
      have hr₂ := read_payload (fun bit => ι (.hl b bit)) (hM (.ra b)) (hM (.ra2 b)) v hX
      obtain ⟨v₃, S₃, hr₃, hC₃, hE₃, hF₃⟩ := hl_run hM b b' r 0 b' (update S .X xs)
        (by simp [hC]) (by simp [hE])
      have hra : readAfter b (true :: b' :: xs) r =
          if r % 2 = (if b then 1 else 0) then readAfter b' xs (r / 2) else none := by
        simp only [readAfter]
      by_cases hpar : r % 2 = (if b then 1 else 0)
      · simp only [hpar, ↓reduceIte] at hr₃
        have hx := xfer_run (hM (.mv b')) (single_nodupKeys (Γ := fun _ : K D => Bool) true)
          (by simp) true (r / 2) v₃ S₃ (by rw [hE₃]; simp)
        set S₄ := addU [(⟨.C, true⟩ : Σ _ : K D, Bool)] (r / 2) (update S₃ .E [])
        have hX₄ : S₄ .X = xs := by
          simp only [S₄]
          rw [addU_single_ne _ _ _ (by simp), update_of_ne (by simp), hF₃ .X (by simp)
            (by simp), update_self]
        have hC₄ : S₄ .C = cnt true (r / 2) := by
          simp only [S₄]
          rw [addU_single_self, update_of_ne (by simp), hC₃, List.append_nil]
        have hE₄ : S₄ .E = [] := by
          simp only [S₄]
          rw [addU_single_ne _ _ _ (by simp), update_self]
        obtain ⟨v', S', hr', hP, hF⟩ := ra_run m b' xs (r / 2) (Flag.tag false) S₄ hX₄ hC₄ hE₄
          (by omega)
        refine ⟨v', S', ?_, ?_, ?_⟩
        · simp only [hra, hpar, ↓reduceIte]
          refine ((hr₂.trans (hr₃.trans hx)).le le_rfl).trans hr' |>.mono ?_
          have h2 : r / 2 ≤ m := by omega
          simp only [List.length_cons]
          nlinarith
        · intro rest h
          simp only [hra, hpar, ↓reduceIte] at h
          exact hP rest h
        · intro j h1 h2 h3
          rw [hF j h1 h2 h3]
          simp only [S₄]
          rw [addU_single_ne _ _ _ h2, update_of_ne h3, hF₃ j h2 h3, update_of_ne h1]
      · simp only [hpar, ↓reduceIte] at hr₃
        refine ⟨v₃, S₃, ?_, ?_, ?_⟩
        · simp only [hra, hpar, ↓reduceIte]
          refine (hr₂.trans hr₃).le ?_
          have h2 : r / 2 ≤ m := by omega
          simp only [List.length_cons]
          nlinarith
        · intro rest h
          simp only [hra, hpar, ↓reduceIte] at h
          cases h
        · intro j h1 h2 h3
          rw [hF₃ j h2 h3, update_of_ne h1]

theorem rn_run (m : ℕ) (x : List Bool) (v : Bool) (S : Stk D) (hX : S .X = x)
    (hC : S .C = cnt true m) (hE : S .E = []) :
    ∃ v' S', RunLe M (x.length * (m + 4) + 3) ⟨some (ι .rn0), v, S⟩
        ⟨some ((readNat x m).elim no fun _ => ι .rb0), v', S'⟩ ∧
      (∀ rest, readNat x m = some rest → S' .X = rest) ∧
      ∀ j, j ≠ .X → j ≠ .C → j ≠ .E → S' j = S j := by
  match x, hX with
  | [], hX =>
      exact ⟨_, _, (peek_empty_step (hM .rn0) v hX).le (by simp), by simp [readNat],
        fun _ _ _ _ => rfl⟩
  | false :: rest, hX =>
      have hr₁ := readBit_step (hM .rn0) v hX
      have hr₂ : Run M 1 ⟨some (ι .z0), false, update S .X rest⟩
          ⟨some (if m = 0 then ι .rb0 else no), decide (m ≠ 0), update S .X rest⟩ :=
        Run.single (by cases m <;> simp [hM, frontProg, TM2.stepAux, hC, List.replicate_succ])
      refine ⟨decide (m ≠ 0), update S .X rest, ?_, ?_, fun j hj _ _ => update_of_ne hj ..⟩
      · have h := (hr₁.trans hr₂).le (show 1 + 1 ≤ (false :: rest).length * (m + 4) + 3 by omega)
        by_cases hm : m = 0 <;> simpa [readNat, hm] using h
      · by_cases hm : m = 0 <;> simp [readNat, hm]
  | [true], hX =>
      have h := missing_payload (hM .rn0) (hM .rn1) v hX
      exact ⟨_, _, h.le (by omega), by simp [readNat], fun j hj _ _ => update_of_ne hj ..⟩
  | true :: b :: xs, hX =>
      have hr₂ := read_payload (fun bit => ι (.ra bit)) (hM .rn0) (hM .rn1) v hX
      obtain ⟨v', S', hr', hP, hF⟩ := ra_run hM m b xs m b (update S .X xs) (update_self ..)
        (by simp [hC]) (by simp [hE]) le_rfl
      refine ⟨v', S', ?_, hP, fun j h1 h2 h3 => by rw [hF j h1 h2 h3, update_of_ne h1]⟩
      refine (hr₂.le le_rfl).trans hr' |>.mono ?_
      simp only [List.length_cons]; nlinarith

-- The payload is pushed and counted before the machine checks for a terminating zero.
private lemma rb_block (v : Bool) {S : Stk D} {b : Bool} {xs acc : List Bool} {k : ℕ}
    (hX : S .X = true :: b :: xs) (hT : S .T0 = acc) (hL : S .Lc = cnt true k) :
    ∃ v' S', Run M 3 ⟨some (ι .rb0), v, S⟩
        ⟨some (if xs.head? = some false then ι .rb0 else no), v', S'⟩ ∧
      S' .X = xs.tail ∧ S' .T0 = b :: acc ∧ S' .Lc = cnt true (k + 1) ∧
      ∀ j, j ≠ .X → j ≠ .T0 → j ≠ .Lc → S' j = S j := by
  have hr₁ := readBit_step (hM .rb0) v hX
  let S₂ := update (update (update S .X xs) .T0 (b :: acc)) .Lc (cnt true (k + 1))
  have hr₂ : Run M 1 ⟨some (ι .rb1), true, update S .X (b :: xs)⟩ ⟨some (ι .rb2), b, S₂⟩ :=
    Run.single (by simp [hM, frontProg, TM2.stepAux, S₂, hT, hL, cnt_succ])
  have hX₂ : S₂ .X = xs := by simp [S₂]
  refine ⟨decide (xs.head? = some false), update S₂ .X xs.tail,
    hr₁.trans (hr₂.trans (Run.single ?_)), update_self .., ?_, ?_, fun j h1 h2 h3 => ?_⟩
  · by_cases h : xs.head? = some false <;> simp [hM, frontProg, TM2.stepAux, hX₂, h]
  · simp [S₂]
  · simp [S₂]
  · simp [S₂, update_of_ne h1, update_of_ne h2, update_of_ne h3]

theorem rb_run : ∀ (xs acc : List Bool) (k : ℕ) (v : Bool) (S : Stk D), S .X = xs →
    S .T0 = acc → S .Lc = cnt true k →
    ∃ v' S', RunLe M (xs.length + 1) ⟨some (ι .rb0), v, S⟩
        ⟨some ((readBits xs).elim no fun _ => ι .mvT), v', S'⟩ ∧
      (∀ t, readBits xs = some t →
        S' .X = [] ∧ S' .T0 = t.reverse ++ acc ∧ S' .Lc = cnt true (k + t.length)) ∧
      ∀ j, j ≠ .X → j ≠ .T0 → j ≠ .Lc → S' j = S j
  | [], acc, k, v, S, hX, hT, hL => by
      refine ⟨_, _, (peek_empty_step (hM .rb0) v hX).le le_rfl, ?_, fun _ _ _ _ => rfl⟩
      intro t h
      simp only [readBits, Option.some.injEq] at h
      subst h
      simp [hX, hT, hL]
  | true :: b :: false :: r, acc, k, v, S, hX, hT, hL => by
      obtain ⟨v₃, S₃, hr₃, hX₃, hT₃, hL₃, hF₃⟩ := rb_block hM v hX hT hL
      obtain ⟨v', S', hr', hP, hF⟩ := rb_run r (b :: acc) (k + 1) v₃ S₃ hX₃ hT₃ hL₃
      refine ⟨v', S', ?_, ?_, fun j h1 h2 h3 => ?_⟩
      · have := (hr₃.le le_rfl).trans hr'
        cases hb : readBits r with
        | none => simpa [readBits, hb, add_comm, add_left_comm, add_assoc] using this
        | some t => simpa [readBits, hb, add_comm, add_left_comm, add_assoc] using this
      · intro t h
        cases hb : readBits r with
        | none => simp [readBits, hb] at h
        | some t' =>
            simp only [readBits, hb, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨h1, h2, h3⟩ := hP t' hb
            refine ⟨h1, by rw [h2]; simp, by rw [h3]; simp; omega⟩
      · rw [hF j h1 h2 h3, hF₃ j h1 h2 h3]
  | false :: r, acc, k, v, S, hX, hT, hL => by
      exact ⟨_, _, (readBit_step (hM .rb0) v hX).le (by simp), by simp [readBits],
        fun j hj _ _ => update_of_ne hj ..⟩
  | [true], acc, k, v, S, hX, hT, hL => by
      have h := missing_payload (hM .rb0) (hM .rb1) v hX
      exact ⟨_, _, h.le le_rfl, by simp [readBits], fun j hj _ _ => update_of_ne hj ..⟩
  | [true, b], acc, k, v, S, hX, hT, hL => by
      obtain ⟨v', S', hr, -, -, -, hF⟩ := rb_block hM v hX hT hL
      exact ⟨v', S', hr.le le_rfl, by simp [readBits], hF⟩
  | true :: b :: true :: r, acc, k, v, S, hX, hT, hL => by
      obtain ⟨v', S', hr, -, -, -, hF⟩ := rb_block hM v hX hT hL
      exact ⟨v', S', hr.le (by simp only [List.length_cons]; omega), by simp [readBits], hF⟩

private lemma cl_done {a b : ℕ} (v : Bool) {S : Stk D} (hL : S .Lc = cnt true a)
    (hN : S .N2 = cnt true b) (h : a = 0 ∨ b = 0) :
    ∃ v' S', RunLe M (a + 1) ⟨some (ι .cl), v, S⟩
        ⟨some (if a = b then ι .fz else no), v', S'⟩ ∧
      ∀ j, j ≠ .Lc → j ≠ .N2 → S' j = S j := by
  refine ⟨decide (b ≠ 0), update (update S .Lc (S .Lc).tail) .N2 (S .N2).tail,
    (Run.single ?_).le (by omega), fun j h1 h2 => ?_⟩
  · cases a <;> cases b <;> simp_all [frontProg, TM2.stepAux, List.replicate_succ]
  · simp [update_of_ne h1, update_of_ne h2]

theorem cl_run : ∀ (a b : ℕ) (v : Bool) (S : Stk D), S .Lc = cnt true a → S .N2 = cnt true b →
    ∃ v' S', RunLe M (a + 1) ⟨some (ι .cl), v, S⟩
        ⟨some (if a = b then ι .fz else no), v', S'⟩ ∧
      ∀ j, j ≠ .Lc → j ≠ .N2 → S' j = S j
  | 0, b, v, S, hL, hN => cl_done hM v hL hN (Or.inl rfl)
  | a + 1, 0, v, S, hL, hN => cl_done hM v hL hN (Or.inr rfl)
  | a + 1, b + 1, v, S, hL, hN => by
      obtain ⟨v₁, S₁, hr₁, hL₁, hN₁, hF₁⟩ := step_exists (M := M) (l := ι .cl) (l' := ι .cl)
        (v := v) (S := S)
        (fun S' => S' .Lc = cnt true a ∧ S' .N2 = cnt true b ∧
          ∀ j, j ≠ .Lc → j ≠ .N2 → S' j = S j)
        (by simp [hM, frontProg, TM2.stepAux, hL, hN, List.replicate_succ])
        (by
          refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
          · simp [hM, frontProg, TM2.stepAux, hL, hN, List.replicate_succ]
          · simp [hM, frontProg, TM2.stepAux, hL, hN, List.replicate_succ]
          · simp [hM, frontProg, TM2.stepAux, hL, hN, List.replicate_succ, update_of_ne h1,
              update_of_ne h2])
      obtain ⟨v', S', hr', hF⟩ := cl_run a b v₁ S₁ hL₁ hN₁
      refine ⟨v', S', ?_, fun j h1 h2 => by rw [hF j h1 h2, hF₁ j h1 h2]⟩
      have := (hr₁.le le_rfl).trans hr'
      simpa [add_comm] using this

theorem fz_run (m : ℕ) (v : Bool) (S : Stk D) (hN : S .N = cnt true m) :
    ∃ v', Run M 1 ⟨some (ι .fz), v, S⟩ ⟨some (if m = 0 then zero else go), v', S⟩ := by
  obtain ⟨v', S', hr, hS⟩ := step_exists (M := M) (l := ι .fz)
    (l' := if m = 0 then zero else go) (v := v) (S := S) (fun S' => S' = S)
    (by rcases m with _ | m <;> simp [hM, frontProg, TM2.stepAux, hN, List.replicate_succ])
    (by rcases m with _ | m <;> simp [hM, frontProg, TM2.stepAux, hN, List.replicate_succ])
  exact ⟨v', hS ▸ hr⟩

end Runs

/-- **Runs of the front end.** Started at its entry label with an input $x$ on the input stack
(first bit on top), a certificate $w$ on the certificate stack and every other stack empty, the
front end stops within $q(|x| + |w|)$ steps for the polynomial $q(X) = 20 (X + 1)^2$. If the outcome
of the front end on $(x, w)$ is nothing, it stops at its rejecting exit. Otherwise, for the outcome
$(m, t, w')$ (the number of vertices, the edge table and the rest of the certificate), it stops at
its exit for $m = 0$ or for $m > 0$ with $m$ in unary on the counter stack, $t$ on the table stack
(bit $0$ on top), $w'$ on the certificate stack and every stack of the formula evaluator empty. -/
theorem front_run {D : ℕ} {L : Type} {M : L → Stmt D L} {ι : FrL → L} {go zero no : L}
    (hM : ∀ l, M (ι l) = frontProg ι go zero no l) (x w : List Bool) (v : Bool) :
    match frontOut x w with
    | none => ∃ (v' : Bool) (S' : Stk D), RunLe M (frontPoly.eval (x.length + w.length))
        ⟨some (ι .start), v, update (update (fun _ => []) .X x) .W w⟩ ⟨some no, v', S'⟩
    | some (m, t, w') => ∃ (v' : Bool) (S' : Stk D), RunLe M (frontPoly.eval (x.length + w.length))
        ⟨some (ι .start), v, update (update (fun _ => []) .X x) .W w⟩
        ⟨some (if m = 0 then zero else go), v', S'⟩ ∧
        S' .N = cnt true m ∧ S' .T = t ∧ S' .W = w' ∧ ∀ k, IsEvalStack k → S' k = [] := by
  have hP : frontPoly.eval (x.length + w.length) = 20 * (x.length + w.length + 1) ^ 2 := by
    simp [frontPoly]
  rw [hP]
  have hsq : (x.length + w.length + 1) ^ 2 =
      (x.length + w.length) * (x.length + w.length) + 2 * (x.length + w.length) + 1 := by ring
  set S0 : Stk D := update (update (fun _ => []) .X x) .W w with hS0
  have h0 : ∀ j, j ≠ .X → j ≠ .W → S0 j = [] := by
    intro j h1 h2; simp [S0, update_of_ne h1, update_of_ne h2]
  obtain ⟨v1, S1, r1, p1, f1⟩ := start_run hM w 0 v S0 (by simp [S0]) (by simp [S0])
  cases hu : unaryPrefix w with
  | none =>
      have hf : frontOut x w = none := by simp [frontOut, hu]
      rw [hf]
      rw [hu, Option.elim_none] at r1
      exact ⟨v1, S1, r1.mono (by nlinarith [hsq])⟩
  | some p =>
      obtain ⟨m, w'⟩ := p
      obtain ⟨hW1, hN1⟩ := p1 m w' hu
      rw [hu, Option.elim_some] at r1
      have hwl : m + 1 ≤ w.length := by rw [eq_of_unaryPrefix hu]; simp
      have hC1 : S1 .C = [] := by rw [f1 .C (by simp) (by simp), h0 .C (by simp) (by simp)]
      have hE1 : S1 .E = [] := by rw [f1 .E (by simp) (by simp), h0 .E (by simp) (by simp)]
      have r2 := copy_run (hM .cpN1) (hM .cpN2) (by simp) (by simp) (by simp) m 0 v1 S1
        (by rw [hN1, zero_add]) (by rw [hC1]; rfl) hE1
      set S2 := update S1 .C (cnt true (m + 0)) with hS2
      have e2 : ∀ j, j ≠ .C → j ≠ .W → j ≠ .N → S2 j = S0 j := by
        intro j h1 h2 h3; rw [hS2, update_of_ne h1, f1 j h2 h3]
      obtain ⟨v3, S3, r3, p3, f3⟩ := rn_run hM m x (Flag.tag false) S2
        (by rw [e2 .X (by simp) (by simp) (by simp)]; simp [S0])
        (by rw [hS2, update_self]; rfl)
        (by rw [e2 .E (by simp) (by simp) (by simp), h0 .E (by simp) (by simp)])
      cases hr : readNat x m with
      | none =>
          have hf : frontOut x w = none := by simp [frontOut, hu, hr]
          rw [hf]
          rw [hr, Option.elim_none] at r3
          have hx : x.length * (m + 4) ≤ (x.length + w.length) * (x.length + w.length + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          exact ⟨_, _, ((r1.trans (r2.le le_rfl)).trans r3).mono (by nlinarith [hsq])⟩
      | some rest =>
          have hX3 := p3 rest hr
          rw [hr, Option.elim_some] at r3
          have hrl : rest.length < x.length := by
            obtain ⟨q, hq, -⟩ := (readNat_eq_some_iff x m rest).1 hr
            have := length_le_of_undelimit hq
            omega
          have e3 : ∀ j, j ≠ .X → j ≠ .C → j ≠ .E → j ≠ .W → j ≠ .N → S3 j = S0 j := by
            intro j h1 h2 h3 h4 h5; rw [f3 j h1 h2 h3, e2 j h2 h4 h5]
          obtain ⟨v4, S4, r4, p4, f4⟩ := rb_run hM rest [] 0 v3 S3 hX3
            (by rw [e3 .T0 (by simp) (by simp) (by simp) (by simp) (by simp),
              h0 .T0 (by simp) (by simp)])
            (by rw [e3 .Lc (by simp) (by simp) (by simp) (by simp) (by simp),
              h0 .Lc (by simp) (by simp)]; rfl)
          have hx : x.length * (m + 4) ≤ (x.length + w.length) * (x.length + w.length + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          cases hb : readBits rest with
          | none =>
              have hf : frontOut x w = none := by simp [frontOut, hu, hr, hb]
              rw [hf]
              rw [hb, Option.elim_none] at r4
              exact ⟨_, _, (((r1.trans (r2.le le_rfl)).trans r3).trans r4).mono
                (by nlinarith [hsq])⟩
          | some t =>
              obtain ⟨hX4, hT04, hLc4⟩ := p4 t hb
              rw [hb, Option.elim_some] at r4
              have htl := length_of_readBits hb
              have e4 : ∀ j, j ≠ .X → j ≠ .C → j ≠ .E → j ≠ .W → j ≠ .N → j ≠ .T0 → j ≠ .Lc →
                  S4 j = S0 j := by
                intro j h1 h2 h3 h4 h5 h6 h7; rw [f4 j h1 h6 h7, e3 j h1 h2 h3 h4 h5]
              obtain ⟨v5, S5, r5, hT05, hT5, f5⟩ := moveB_run (hM .mvT) (by simp) t.reverse
                t.reverse [] v4 S4 hT04 rfl rfl
              have hT4 : S4 .T = [] := by
                rw [e4 .T (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
                  h0 .T (by simp) (by simp)]
              rw [hT4] at hT5
              have e5 : ∀ j, j ≠ .X → j ≠ .C → j ≠ .E → j ≠ .W → j ≠ .N → j ≠ .T0 → j ≠ .Lc →
                  j ≠ .T → S5 j = S0 j := by
                intro j h1 h2 h3 h4 h5 h6 h7 h8; rw [f5 j h6 h8, e4 j h1 h2 h3 h4 h5 h6 h7]
              have hN5 : S5 .N = cnt true m := by
                rw [f5 .N (by simp) (by simp), f4 .N (by simp) (by simp) (by simp),
                  f3 .N (by simp) (by simp) (by simp), hS2, update_of_ne (by simp), hN1, zero_add]
              have r6 := copy_run (hM .cp1) (hM .cp2) (by simp) (by simp) (by simp) m 0 v5 S5 hN5
                (by rw [e5 .Q0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
                  (by simp) (by simp), h0 .Q0 (by simp) (by simp)]; rfl)
                (by rw [e5 .A0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
                  (by simp) (by simp), h0 .A0 (by simp) (by simp)])
              set S6 := update S5 .Q0 (cnt true (m + 0)) with hS6
              have r7 := mul_run (hM .mh) (hM .mb) (hM .ml2) (hM .mr)
                (by simp : [(K.N : K D), .A0, .Q0, .N2, .B0].Nodup) m m 0 (Flag.tag false) S6
                (by rw [hS6, update_of_ne (by simp), hN5])
                (by rw [hS6, update_of_ne (by simp), e5 .A0 (by simp) (by simp) (by simp)
                  (by simp) (by simp) (by simp) (by simp) (by simp), h0 .A0 (by simp) (by simp)])
                (by rw [hS6, update_self]; rfl)
                (by rw [hS6, update_of_ne (by simp), e5 .N2 (by simp) (by simp) (by simp)
                  (by simp) (by simp) (by simp) (by simp) (by simp), h0 .N2 (by simp) (by simp),
                  cnt_zero])
                (by rw [hS6, update_of_ne (by simp), e5 .B0 (by simp) (by simp) (by simp)
                  (by simp) (by simp) (by simp) (by simp) (by simp), h0 .B0 (by simp) (by simp)])
              set S7 := update S6 .N2 (cnt true (m * m + 0)) with hS7
              have hLc7 : S7 .Lc = cnt true t.length := by
                rw [hS7, update_of_ne (by simp), hS6, update_of_ne (by simp),
                  f5 .Lc (by simp) (by simp), hLc4, zero_add]
              obtain ⟨v8, S8, r8, f8⟩ := cl_run hM t.length (m * m) (Flag.tag false) S7 hLc7
                (by rw [hS7, update_self, add_zero])
              have hmm :
                  m * (2 * m + 3) ≤ (x.length + w.length) * (2 * (x.length + w.length) + 3) :=
                Nat.mul_le_mul (by omega) (by omega)
              by_cases hl : t.length = m * m
              · have hf : frontOut x w = some (m, t, w') := by simp [frontOut, hu, hr, hb, hl]
                rw [hf]
                have hite : (if t.length = m * m then ι .fz else no) = ι .fz := by simp [hl]
                rw [hite] at r8
                have e8 : ∀ j, j ≠ .Lc → j ≠ .N2 → j ≠ .Q0 → S8 j = S5 j := by
                  intro j h1 h2 h3
                  rw [f8 j h1 h2, hS7, update_of_ne h2, hS6, update_of_ne h3]
                obtain ⟨v9, r9⟩ := fz_run hM m v8 S8
                  (by rw [e8 .N (by simp) (by simp) (by simp), hN5])
                refine ⟨v9, S8, ?_, ?_, ?_, ?_, ?_⟩
                · refine ((((((((r1.trans (r2.le le_rfl)).trans r3).trans r4).trans
                    (r5.le le_rfl)).trans (r6.le le_rfl)).trans (r7.le le_rfl)).trans r8).trans
                    (r9.le le_rfl)).mono ?_
                  simp only [List.length_reverse]
                  nlinarith [hsq]
                · rw [e8 .N (by simp) (by simp) (by simp), hN5]
                · rw [e8 .T (by simp) (by simp) (by simp), hT5]; simp
                · rw [e8 .W (by simp) (by simp) (by simp), f5 .W (by simp) (by simp),
                    f4 .W (by simp) (by simp) (by simp), f3 .W (by simp) (by simp) (by simp),
                    hS2, update_of_ne (by simp), hW1]
                · intro k hk
                  have hne : ∀ j : K D, ¬ IsEvalStack j → k ≠ j := by
                    rintro j hj rfl; exact hj hk
                  rw [e8 k (hne _ id) (hne _ id) (hne _ id), e5 k (hne _ id) (hne _ id) (hne _ id)
                    (hne _ id) (hne _ id) (hne _ id) (hne _ id) (hne _ id),
                    h0 k (hne _ id) (hne _ id)]
              · have hf : frontOut x w = none := by simp [frontOut, hu, hr, hb, hl]
                rw [hf]
                have hite : (if t.length = m * m then ι .fz else no) = no := by simp [hl]
                rw [hite] at r8
                refine ⟨v8, S8, ?_⟩
                refine (((((((r1.trans (r2.le le_rfl)).trans r3).trans r4).trans
                  (r5.le le_rfl)).trans (r6.le le_rfl)).trans (r7.le le_rfl)).trans r8).mono ?_
                simp only [List.length_reverse]
                nlinarith [hsq]

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
