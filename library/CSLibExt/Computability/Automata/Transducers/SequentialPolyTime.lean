/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Computability.TuringMachine.Computable
import MathlibExt.Computability.TuringMachine.Program
import Mathlib.Data.Set.Finite.Lattice

/-!
# Functions computed by sequential transducers are polynomial-time

A function whose encoded values a sequential transducer with finitely many states translates from
its encoded arguments is computable in polynomial time by a multi-stack machine
(`Cslib.Automata.SequentialTransducer.nonempty_computable`). The input and output alphabets are
arbitrary finite types, so this covers conversions between encodings over different alphabets.
-/

public section

namespace Cslib.Automata.SequentialTransducer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

variable {Q A B : Type}

-- The stacks of the machine: the input, the output in reverse order and the output.
private abbrev SΓ (A B : Type) : Option Bool → Type
  | none => A
  | some _ => B

private def stk (x : List A) (r o : List B) : ∀ k, List (SΓ A B k)
  | none => x
  | some false => r
  | some true => o

private theorem update_stk_input (x x' : List A) (r o : List B) :
    update (stk x r o) none x' = stk x' r o := by
  funext k; rcases k with _ | _ | _ <;> rfl

private theorem update_stk_reverse (x : List A) (r r' o : List B) :
    update (stk x r o) (some false) r' = stk x r' o := by
  funext k; rcases k with _ | _ | _ <;> rfl

private theorem update_stk_output (x : List A) (r o o' : List B) :
    update (stk x r o) (some true) o' = stk x r o' := by
  funext k; rcases k with _ | _ | _ <;> rfl

-- The labels: write the initial output, read a letter in state `q`, write the output of a letter
-- read in state `q`, pop the reversed output, and push a letter of it.
private abbrev Lab (Q A B : Type) := Option ((Q × Option A) ⊕ Option B)

private def prog (S : SequentialTransducer Q A B) :
    Lab Q A B → TM2.Stmt (SΓ A B) (Lab Q A B) (Option A × Option B)
  | none => pushList (some false) S.initOut (.goto fun _ => some (.inl (S.start, none)))
  | some (.inl (q, none)) => .pop none (fun _ a => (a, none)) <| .branch (fun s => s.1.isSome)
      (.goto fun s => some (.inl (q, s.1)))
      (pushList (some false) (S.finalOut q) (.goto fun _ => some (.inr none)))
  | some (.inl (q, some a)) => pushList (some false) (S.step q a).2
      (.goto fun _ => some (.inl ((S.step q a).1, none)))
  | some (.inr none) => .pop (some false) (fun _ b => (none, b)) <|
      .branch (fun s => s.2.isSome) (.goto fun s => some (.inr s.2)) .halt
  | some (.inr (some b)) => .push (some true) (fun _ => b) (.goto fun _ => some (.inr none))

variable (S : SequentialTransducer Q A B)

private theorem read_run (x : List A) (q : Q) (v : Option A × Option B) (r : List B) :
    Run (prog S) (2 * x.length + 1) ⟨some (some (.inl (q, none))), v, stk x r []⟩
      ⟨some (some (.inr none)), (none, none),
        stk [] ((S.runOut q x ++ S.finalOut (S.runState q x)).reverse ++ r) []⟩ := by
  induction x generalizing q v r with
  | nil =>
    refine Run.single ?_
    simp [prog, TM2.stepAux, stk, stepAux_pushList, update_stk_input, update_stk_reverse,
      runOut_nil, runState_nil]
  | cons a x ih =>
    have h := ih (S.step q a).1 (some a, none) ((S.step q a).2.reverse ++ r)
    rw [runOut_cons, runState_cons, List.append_assoc, List.reverse_append, List.append_assoc]
    refine Run.of_eq (Run.head (d := ⟨some (some (.inl (q, some a))), (some a, none), stk x r []⟩)
      ?_ (Run.head ?_ h)) (by simp only [List.length_cons]; omega)
    · simp [TM2.step, prog, TM2.stepAux, stk, update_stk_input]
    · simp [TM2.step, prog, TM2.stepAux, stk, stepAux_pushList, update_stk_reverse]

private theorem flush_run (r : List B) (v : Option A × Option B) (o : List B) :
    Run (prog S) (2 * r.length + 1) ⟨some (some (.inr none)), v, stk [] r o⟩
      ⟨none, (none, none), stk [] [] (r.reverse ++ o)⟩ := by
  induction r generalizing v o with
  | nil =>
    refine Run.single ?_
    simp [prog, TM2.stepAux, stk, update_stk_reverse]
  | cons b r ih =>
    have h := ih (none, some b) (b :: o)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Run.of_eq (Run.head (d := ⟨some (some (.inr (some b))), (none, some b), stk [] r o⟩) ?_
      (Run.head ?_ h)) (by simp only [List.length_cons]; omega)
    · simp [TM2.step, prog, TM2.stepAux, stk, update_stk_reverse]
    · simp [TM2.step, prog, TM2.stepAux, stk, update_stk_output]

/-- **Functions computed by sequential transducers are polynomial-time.** Let $S$ be a sequential
transducer with finitely many states, a finite input alphabet $A$ and a finite output alphabet
$B$. Let $e_\alpha$ and $e_\beta$ write the elements of $\alpha$ and $\beta$ as words over $A$
and $B$, and let $f : \alpha \to \beta$. If $S$ translates $e_\alpha(a)$ to $e_\beta(f(a))$ for
every $a \in \alpha$, then $f$ is computable in polynomial time by a multi-stack machine with
respect to $e_\alpha$ and $e_\beta$.

Source: derived here. -/
theorem nonempty_computable [Finite Q] [Finite A] [Finite B] {α β : Type} {eα : α → List A}
    {eβ : β → List B} {f : α → β} (hS : ∀ a, S.Translates (eα a) (eβ (f a))) :
    Nonempty (TM2ComputableInPolyTime eα eβ f) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  -- One bound for the lengths of all words emitted.
  obtain ⟨N, hN⟩ : ∃ N, ∀ q, (S.finalOut q).length ≤ N ∧ ∀ a, (S.step q a).2.length ≤ N := by
    obtain ⟨N₁, h₁⟩ := (Set.finite_range fun q => (S.finalOut q).length).bddAbove
    obtain ⟨N₂, h₂⟩ := (Set.finite_range fun p : Q × A => (S.step p.1 p.2).2.length).bddAbove
    exact ⟨max N₁ N₂, fun q => ⟨le_max_of_le_left (h₁ ⟨q, rfl⟩),
      fun a => le_max_of_le_right (h₂ ⟨(q, a), rfl⟩)⟩⟩
  have hlen (x : List A) (q : Q) :
      (S.runOut q x ++ S.finalOut (S.runState q x)).length ≤ (x.length + 1) * N := by
    induction x generalizing q with
    | nil => simpa [runOut_nil, runState_nil] using (hN q).1
    | cons a x ih =>
      have h₁ := (hN q).2 a
      have h₂ := ih (S.step q a).1
      rw [runOut_cons, runState_cons, List.append_assoc, List.length_append, List.length_cons,
        Nat.add_one_mul (x.length + 1)]
      omega
  let M : FinTM2 :=
    { K := Option Bool
      k₀ := none
      k₁ := some true
      Γ := SΓ A B
      Λ := Lab Q A B
      main := none
      σ := Option A × Option B
      initialState := (none, none)
      Γk₀Fin := inferInstanceAs (Fintype A)
      m := prog S }
  have hi (x : List A) : initList M x = ⟨some none, (none, none), stk x [] []⟩ := by
    simp only [initList]
    congr 1
    funext k
    rcases k with _ | _ | _ <;> rfl
  have ho (y : List B) : haltList M y = ⟨none, (none, none), stk [] [] y⟩ := by
    simp only [haltList]
    congr 1
    funext k
    rcases k with _ | _ | _ <;> rfl
  refine ⟨{ tm := M
            inputAlphabet := Equiv.refl A
            outputAlphabet := Equiv.refl B
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3 +
              Polynomial.C 2 * (Polynomial.C S.initOut.length +
                (Polynomial.X + 1) * Polynomial.C N)
            outputsFun := fun a => ?_ }⟩
  obtain ⟨-, hy⟩ := hS a
  rw [List.append_assoc] at hy
  have h₀ : Run (prog S) 1 ⟨some none, (none, none), stk (eα a) [] []⟩
      ⟨some (some (.inl (S.start, none))), (none, none), stk (eα a) S.initOut.reverse []⟩ :=
    Run.single (by simp [prog, TM2.stepAux, stepAux_pushList, stk, update_stk_reverse])
  have h := (h₀.trans (read_run S (eα a) S.start (none, none) S.initOut.reverse)).trans
    (flush_run S _ (none, none) [])
  rw [← List.reverse_append, List.reverse_reverse, List.append_nil, List.length_reverse, hy] at h
  refine ⟨⟨1 + (2 * (eα a).length + 1) + (2 * (eβ (f a)).length + 1), ?_⟩, ?_⟩
  · change Run (prog S) _ (initList M ((eα a).map id)) (haltList M ((eβ (f a)).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact h
  · have hl := congrArg List.length hy
    rw [List.length_append] at hl
    have := hlen (eα a) S.start
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

end Cslib.Automata.SequentialTransducer
