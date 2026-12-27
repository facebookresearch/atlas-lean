/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.Host
import Mathlib.Tactic.FinCases

/-!
# Lockstep scans of two bit strings in polynomial time

Schoolbook binary arithmetic reads two numbers digit by digit, least significant digit first,
carrying a bounded amount of state. This module proves that every such lockstep scan is
polynomial-time (`polyZipScan`): `zipScan step finish q₀ a b` runs a finite-state transducer over
the bit strings `a` and `b` side by side, feeding it `none` for a string that has run out, and
emits `finish q` from the final state `q`. It also proves that reversing a bit string is
polynomial-time (`isPolyTime_reverse`).

The work is done by component machines run by the reduction host
(`Cslib.Complexity.Host.isPolyTime_reduction`). The lockstep machine reads the raw bit string
`delimit a ++ b`: it moves the payload `a` of the first self-delimited block to a third stack in
its order, then pops that stack and the input stack together, one transducer step per machine
step, pushing the output reversed onto a scratch stack, and finally moves the output to the
output stack.

Source: derived here; the machines and their step counts are constructed in this module.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.BinaryNatArith

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program Function
open _root_.Turing Cslib.Complexity ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.ZipXor (splitDelim length_splitDelim_le readTag readBit
  read_run zst zst_update0 zst_update1 zst_update2 zst_update3)

/-! ### Lockstep scans -/

/-- **Scan of a single remaining bit string.** The part of a lockstep scan after the first string
has run out: each remaining bit $b$ of the second string is fed to the transition map together
with a marker for the missing bit of the first string, and the final state is closed by the closing
map. -/
@[expose] def zipScanRight {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
    (finish : Q → List Bool) : Q → List Bool → List Bool
  | q, [] => finish q
  | q, b :: bs => (step q none (some b)).2 ++ zipScanRight step finish (step q none (some b)).1 bs

/-- **Lockstep scan of two bit strings.** Given a transition map that reads, in a state $q$, an
optional bit from each of two strings and returns a new state and output bits, and a closing map
from states to bit strings, the lockstep scan from state $q$ reads both strings from the front in
step, feeding a missing-bit marker for a string that has already run out, concatenates the outputs
of the transitions, and ends with the closing map applied to the state reached once both strings
are used up. -/
@[expose] def zipScan {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
    (finish : Q → List Bool) : Q → List Bool → List Bool → List Bool
  | q, [], bs => zipScanRight step finish q bs
  | q, a :: as, [] => (step q (some a) none).2 ++ zipScan step finish (step q (some a) none).1 as []
  | q, a :: as, b :: bs =>
    (step q (some a) (some b)).2 ++ zipScan step finish (step q (some a) (some b)).1 as bs

/-! ### The lockstep machine -/

-- Phase labels of the lockstep machine; the scan itself runs at labels `Sum.inl q`.
private inductive Phase | tag | bit | turn | out | done
  deriving DecidableEq

private instance : Fintype Phase where
  elems := ⟨↑[Phase.tag, .bit, .turn, .out, .done], by decide⟩
  complete := fun x => by cases x <;> decide

section Machine

variable {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
  (finish : Q → List Bool)

-- After the bit `oa` of the first string has been read in state `q`: read the second string.
private def zipHalf (q : Q) (oa : Option Bool) :
    TM2.Stmt (fun _ : Fin 4 => Bool) (Q ⊕ Phase) Bool :=
  .peek 0 (fun _ o => o.isSome) <| .branch id
    (.pop 0 (fun _ o => o.getD false) <| .branch id
      (emit 1 (step q oa (some true)).2 (.inl (step q oa (some true)).1))
      (emit 1 (step q oa (some false)).2 (.inl (step q oa (some false)).1)))
    (match oa with
      | none => emit 1 (finish q) (.inr .out)
      | some a => emit 1 (step q (some a) none).2 (.inl (step q (some a) none).1))

-- The lockstep machine: stack 0 holds the input and then the second string, stack 1 is scratch
-- (first the reversed first block, then the reversed output), stack 2 holds the first string in
-- order, stack 3 receives the output.
private def zipProg (q₀ : Q) : Q ⊕ Phase → TM2.Stmt (fun _ : Fin 4 => Bool) (Q ⊕ Phase) Bool
  | .inr .tag => readTag (.inr .bit) (.inr .turn)
  | .inr .bit => readBit (.inr .tag) (.inr .turn)
  | .inr .turn => .peek 1 (fun _ o => o.isSome) <| .branch id
      (.pop 1 (fun _ o => o.getD false) <| .push 2 id <| .goto fun _ => .inr .turn)
      (.goto fun _ => .inl q₀)
  | .inl q => .peek 2 (fun _ o => o.isSome) <| .branch id
      (.pop 2 (fun _ o => o.getD false) <|
        .branch id (zipHalf step finish q (some true)) (zipHalf step finish q (some false)))
      (zipHalf step finish q none)
  | .inr .out => .peek 1 (fun _ o => o.isSome) <| .branch id
      (.pop 1 (fun _ o => o.getD false) <| .push 3 id <| .goto fun _ => .inr .out)
      (.goto fun _ => .inr .done)
  | .inr .done => .halt

end Machine

section Runs

variable {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
  (finish : Q → List Bool) (q₀ : Q)

private theorem turn_run (s0 s3 : List Bool) : ∀ (l s2 : List Bool) (v : Bool),
    Run (zipProg step finish q₀) (l.length + 1) ⟨some (.inr .turn), v, zst s0 l s2 s3⟩
      ⟨some (.inl q₀), false, zst s0 [] (l.reverse ++ s2) s3⟩
  | [], s2, v => Run.single (by simp [zipProg, zst])
  | c :: l, s2, v => by
    have h := turn_run s0 s3 l (c :: s2) c
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons] at h ⊢
    exact Run.head (by simp [TM2.step, zipProg, zst, zst_update1, zst_update2]) h

private theorem out_run (s0 s2 : List Bool) : ∀ (r s3 : List Bool) (v : Bool),
    Run (zipProg step finish q₀) (r.length + 1) ⟨some (.inr .out), v, zst s0 r s2 s3⟩
      ⟨some (.inr .done), false, zst s0 [] s2 (r.reverse ++ s3)⟩
  | [], s3, v => Run.single (by simp [zipProg, zst])
  | c :: r, s3, v => by
    have h := out_run s0 s2 r (c :: s3) c
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons] at h ⊢
    exact Run.head (by simp [TM2.step, zipProg, zst, zst_update1, zst_update3]) h

private theorem zipR_run (s3 : List Bool) : ∀ (d acc : List Bool) (q : Q) (v : Bool), ∃ v',
    RunLe (zipProg step finish q₀) (d.length + 1) ⟨some (.inl q), v, zst d acc [] s3⟩
      ⟨some (.inr .out), v', zst [] ((zipScanRight step finish q d).reverse ++ acc) [] s3⟩
  | [], acc, q, v => ⟨false, Run.le (Run.single (by
      simp [zipProg, zipHalf, zst, zipScanRight, emit, stepAux_pushList, zst_update1]))
      (by simp)⟩
  | y :: d, acc, q, v => by
    obtain ⟨v', h⟩ := zipR_run s3 d ((step q none (some y)).2.reverse ++ acc)
      (step q none (some y)).1 y
    refine ⟨v', ?_⟩
    have h₁ : Run (zipProg step finish q₀) 1 ⟨some (.inl q), v, zst (y :: d) acc [] s3⟩
        ⟨some (.inl (step q none (some y)).1), y,
          zst d ((step q none (some y)).2.reverse ++ acc) [] s3⟩ := by
      apply Run.single
      cases y <;> simp [zipProg, zipHalf, zst, emit, stepAux_pushList, zst_update0, zst_update1]
    have h₂ := ((h₁.le le_rfl).trans h).mono (show 1 + (d.length + 1) ≤ (y :: d).length + 1 by
      simp; omega)
    simpa [zipScanRight, List.reverse_append, List.append_assoc] using h₂

private theorem zip_run (s3 : List Bool) : ∀ (a d acc : List Bool) (q : Q) (v : Bool), ∃ v',
    RunLe (zipProg step finish q₀) (a.length + d.length + 1) ⟨some (.inl q), v, zst d acc a s3⟩
      ⟨some (.inr .out), v', zst [] ((zipScan step finish q a d).reverse ++ acc) [] s3⟩
  | [], d, acc, q, v => by
    obtain ⟨v', h⟩ := zipR_run step finish q₀ s3 d acc q v
    exact ⟨v', by simpa [zipScan] using h⟩
  | x :: a, [], acc, q, v => by
    obtain ⟨v', h⟩ := zip_run s3 a [] ((step q (some x) none).2.reverse ++ acc)
      (step q (some x) none).1 false
    refine ⟨v', ?_⟩
    have h₁ : Run (zipProg step finish q₀) 1 ⟨some (.inl q), v, zst [] acc (x :: a) s3⟩
        ⟨some (.inl (step q (some x) none).1), false,
          zst [] ((step q (some x) none).2.reverse ++ acc) a s3⟩ := by
      apply Run.single
      cases x <;> simp [zipProg, zipHalf, zst, emit, stepAux_pushList, zst_update1, zst_update2]
    have h₂ := ((h₁.le le_rfl).trans h).mono
      (show 1 + (a.length + ([] : List Bool).length + 1) ≤
        (x :: a).length + ([] : List Bool).length + 1 by simp; omega)
    simpa [zipScan, List.reverse_append, List.append_assoc] using h₂
  | x :: a, y :: d, acc, q, v => by
    obtain ⟨v', h⟩ := zip_run s3 a d ((step q (some x) (some y)).2.reverse ++ acc)
      (step q (some x) (some y)).1 y
    refine ⟨v', ?_⟩
    have h₁ : Run (zipProg step finish q₀) 1 ⟨some (.inl q), v, zst (y :: d) acc (x :: a) s3⟩
        ⟨some (.inl (step q (some x) (some y)).1), y,
          zst d ((step q (some x) (some y)).2.reverse ++ acc) a s3⟩ := by
      apply Run.single
      cases x <;> cases y <;>
        simp [zipProg, zipHalf, zst, emit, stepAux_pushList, zst_update0, zst_update1,
          zst_update2]
    have h₂ := ((h₁.le le_rfl).trans h).mono
      (show 1 + (a.length + d.length + 1) ≤ (x :: a).length + (y :: d).length + 1 by simp; omega)
    simpa [zipScan, List.reverse_append, List.append_assoc] using h₂

end Runs

/-! ### Output length -/

section Length

variable {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
  (finish : Q → List Bool) (B : ℕ)

private theorem length_zipScanRight_le (hs : ∀ q oa ob, (step q oa ob).2.length ≤ B)
    (hf : ∀ q, (finish q).length ≤ B) :
    ∀ (q : Q) (d : List Bool), (zipScanRight step finish q d).length ≤ (d.length + 1) * B
  | q, [] => by simpa [zipScanRight] using hf q
  | q, y :: d => by
    have h₁ := hs q none (some y)
    have h₂ := length_zipScanRight_le hs hf (step q none (some y)).1 d
    simp only [zipScanRight, List.length_append, List.length_cons] at h₂ ⊢
    nlinarith

private theorem length_zipScan_le (hs : ∀ q oa ob, (step q oa ob).2.length ≤ B)
    (hf : ∀ q, (finish q).length ≤ B) :
    ∀ (q : Q) (a d : List Bool),
      (zipScan step finish q a d).length ≤ (a.length + d.length + 1) * B
  | q, [], d => by simpa [zipScan] using length_zipScanRight_le step finish B hs hf q d
  | q, x :: a, [] => by
    have h₁ := hs q (some x) none
    have h₂ := length_zipScan_le hs hf (step q (some x) none).1 a []
    simp only [zipScan, List.length_append, List.length_cons, List.length_nil] at h₂ ⊢
    nlinarith
  | q, x :: a, y :: d => by
    have h₁ := hs q (some x) (some y)
    have h₂ := length_zipScan_le hs hf (step q (some x) (some y)).1 a d
    simp only [zipScan, List.length_append, List.length_cons] at h₂ ⊢
    nlinarith

end Length

/-! ### Polynomial time -/

/-- **Lockstep scans are polynomial-time.** Let $Q$ be a finite set of states, with a transition
map that reads an optional bit from each of two strings and a closing map for the final state.
Write $\delta(a)$ for the self-delimiting form of a bit string $a$. The map that sends the raw bit
string $\delta(a)\,b$ to the lockstep scan of $a$ and $b$ from a state $q_0$ (and any other bit
string to the scan of its split at its first self-delimited block) is polynomial-time computable.
The component machine takes at most $(B + 4)(n + 1)$ steps on an input of length $n$, where $B$
bounds the lengths of the outputs of the transition and closing maps.

Source: derived here. -/
theorem polyZipScan {Q : Type} [Finite Q]
    (step : Q → Option Bool → Option Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    IsPolyTime fun x => zipScan step finish q₀ (splitDelim x).1 (splitDelim x).2 := by
  classical
  let := Fintype.ofFinite Q
  let B := Finset.univ.sup (fun t : Q × Option Bool × Option Bool =>
    (step t.1 t.2.1 t.2.2).2.length) + Finset.univ.sup (fun q : Q => (finish q).length)
  have hs : ∀ q oa ob, (step q oa ob).2.length ≤ B := fun q oa ob =>
    (Finset.le_sup (f := fun t : Q × Option Bool × Option Bool =>
      (step t.1 t.2.1 t.2.2).2.length) (Finset.mem_univ (q, oa, ob))).trans (Nat.le_add_right _ _)
  have hf : ∀ q, (finish q).length ≤ B := fun q =>
    (Finset.le_sup (f := fun q : Q => (finish q).length) (Finset.mem_univ q)).trans
      (Nat.le_add_left _ _)
  let comp : Host.Comp := {
    K := Fin 4, Γ := fun _ => Bool, L := Q ⊕ Phase, prog := zipProg step finish q₀,
    ks := [0, 1, 2, 3], ks_nodup := by decide, mem_ks := by decide }
  refine Host.isPolyTime_reduction (c := comp) (cX := (0 : Fin 4)) (cO := (3 : Fin 4))
    (gX := id) (start := Sum.inr Phase.tag) (done := Sum.inr Phase.done) (Equiv.refl Bool) _
    (Polynomial.C (B + 4) * (Polynomial.X + 1)) rfl ?_
  intro x
  have hl := length_splitDelim_le x
  set c := (splitDelim x).1 with hc
  set d := (splitDelim x).2 with hd
  set z := zipScan step finish q₀ c d with hz
  obtain ⟨v₁, h₁⟩ := read_run (M := zipProg step finish q₀) (tag := Sum.inr Phase.tag)
    (bit := .inr .bit) (next := .inr .turn) rfl rfl [] [] x [] false
  have h₂ := turn_run step finish q₀ d [] c.reverse [] v₁
  obtain ⟨v₃, h₃⟩ := zip_run step finish q₀ [] c d [] q₀ false
  have h₄ := out_run step finish q₀ [] [] z.reverse [] v₃
  refine ⟨false, zst [] [] [] z, ?_, ?_⟩
  · have hi : update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id) = zst x [] [] [] := by
      funext k
      fin_cases k <;> simp [zst]
    change RunLe (zipProg step finish q₀)
      ((Polynomial.C (B + 4) * (Polynomial.X + 1)).eval x.length)
      ⟨some (.inr .tag), false, update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id)⟩ _
    rw [hi]
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
    have hzl := (length_zipScan_le step finish B hs hf q₀ c d).trans
      (Nat.mul_le_mul_right B (show c.length + d.length + 1 ≤ x.length + 1 by omega))
    refine ((((h₁.trans (h₂.le le_rfl)).trans h₃).trans (h₄.le le_rfl))).mono ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [← hz] at hzl
    nlinarith [hzl, hl]
  · simp only [zst]
    exact (List.map_id _).symm

/-! ### Reversal -/

-- Pop stack 0 onto stack 1 until stack 0 is empty, then exit at label `true`.
private def revProg : Bool → TM2.Stmt (fun _ : Fin 2 => Bool) Bool Bool
  | false => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.pop 0 (fun _ o => o.getD false) <| .push 1 id <| .goto fun _ => false)
      (.goto fun _ => true)
  | true => .halt

private def rst (a b : List Bool) : Fin 2 → List Bool
  | 0 => a
  | 1 => b

private theorem rst_update0 (a b l : List Bool) : update (rst a b) 0 l = rst l b := by
  funext k
  fin_cases k <;> rfl

private theorem rst_update1 (a b l : List Bool) : update (rst a b) 1 l = rst a l := by
  funext k
  fin_cases k <;> rfl

private theorem revProg_run : ∀ (a b : List Bool) (v : Bool),
    Run revProg (a.length + 1) ⟨some false, v, rst a b⟩ ⟨some true, false, rst [] (a.reverse ++ b)⟩
  | [], b, v => Run.single (by simp [revProg, rst])
  | c :: a, b, v => by
    have h := revProg_run a (c :: b) c
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons] at h ⊢
    exact Run.head (by simp [TM2.step, revProg, rst, rst_update0, rst_update1]) h

/-- **Reversal is polynomial-time.** Reversing a bit string is polynomial-time computable: a
machine pops the input onto a second stack in $n + 1$ steps on an input of length $n$.

Source: derived here. -/
theorem isPolyTime_reverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  let comp : Host.Comp := {
    K := Fin 2, Γ := fun _ => Bool, L := Bool, prog := revProg,
    ks := [0, 1], ks_nodup := by decide, mem_ks := by decide }
  refine Host.isPolyTime_reduction (c := comp) (cX := (0 : Fin 2)) (cO := (1 : Fin 2))
    (gX := id) (start := false) (done := true) (Equiv.refl Bool) _
    (Polynomial.X + 1) rfl ?_
  intro x
  refine ⟨false, rst [] x.reverse, ?_, (List.map_id _).symm⟩
  have hi : update (fun _ : Fin 2 => ([] : List Bool)) 0 (x.map id) = rst x [] := by
    funext k
    fin_cases k <;> simp [rst]
  change RunLe revProg ((Polynomial.X + 1 : Polynomial ℕ).eval x.length)
    ⟨some false, false, update (fun _ : Fin 2 => ([] : List Bool)) 0 (x.map id)⟩ _
  rw [hi]
  have h := revProg_run x [] false
  rw [List.append_nil] at h
  exact h.le (by simp)

end Cslib.Complexity.PolynomialEncoding.BinaryNatArith
