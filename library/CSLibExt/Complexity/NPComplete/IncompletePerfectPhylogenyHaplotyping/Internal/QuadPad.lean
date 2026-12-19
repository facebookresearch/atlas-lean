/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Host
import Mathlib.Tactic.FinCases

/-!
Internal quadratic-length padding map for polynomial-time matrix generation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal

open MetaMathlibExt ComplexityTheory Turing Function TM2Program Cslib.Complexity

-- Map a bit string `x` to `|x| * |x|` copies of `false`.
def quadPad (x : List Bool) : List Bool :=
  List.replicate (x.length * x.length) false

private def quadProg : Fin 5 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 5) Bool
  | 0 =>
      .pop 0 (fun _ o => o.isSome) <| .branch id
        (.push 1 (fun _ => false) (.push 2 (fun _ => false) (.goto fun _ => 0)))
        (.goto fun _ => 1)
  | 1 =>
      .pop 2 (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => 2)
        (.goto fun _ => 4)
  | 2 =>
      .pop 1 (fun _ o => o.isSome) <| .branch id
        (.push 0 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 2)))
        (.goto fun _ => 3)
  | 3 =>
      .pop 0 (fun _ o => o.isSome) <| .branch id
        (.push 1 (fun _ => false) (.goto fun _ => 3))
        (.goto fun _ => 1)
  | 4 => .halt

private def quadSt (a b c o : List Bool) : Fin 4 → List Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => o

private theorem quadSt_up0 (a b c o l : List Bool) :
    update (quadSt a b c o) 0 l = quadSt l b c o := by
  funext k; fin_cases k <;> rfl

private theorem quadSt_up1 (a b c o l : List Bool) :
    update (quadSt a b c o) 1 l = quadSt a l c o := by
  funext k; fin_cases k <;> rfl

private theorem quadSt_up2 (a b c o l : List Bool) :
    update (quadSt a b c o) 2 l = quadSt a b l o := by
  funext k; fin_cases k <;> rfl

private theorem quadSt_up3 (a b c o l : List Bool) :
    update (quadSt a b c o) 3 l = quadSt a b c l := by
  funext k; fin_cases k <;> rfl

private theorem run_dup (a b c o : List Bool) (v : Bool) :
    Run quadProg (a.length + 1) ⟨some 0, v, quadSt a b c o⟩
      ⟨some 1, false, quadSt [] (List.replicate a.length false ++ b)
        (List.replicate a.length false ++ c) o⟩ := by
  induction a generalizing b c v with
  | nil =>
    apply Run.single
    simp [quadProg, TM2.stepAux, quadSt]
  | cons x a ih =>
    have hstep : TM2.step quadProg ⟨some 0, v, quadSt (x :: a) b c o⟩ =
        some ⟨some 0, true, quadSt a (false :: b) (false :: c) o⟩ := by
      simp [TM2.step, quadProg, TM2.stepAux, quadSt, quadSt_up0, quadSt_up1, quadSt_up2]
    have hr := Run.head hstep (ih (false :: b) (false :: c) true)
    simpa [List.length_cons, List.replicate_succ', List.append_assoc] using hr

private theorem run_emit (a b c o : List Bool) (v : Bool) :
    Run quadProg (b.length + 1) ⟨some 2, v, quadSt a b c o⟩
      ⟨some 3, false, quadSt (List.replicate b.length false ++ a) [] c
        (List.replicate b.length false ++ o)⟩ := by
  induction b generalizing a o v with
  | nil =>
    apply Run.single
    simp [quadProg, TM2.stepAux, quadSt]
  | cons x b ih =>
    have hstep : TM2.step quadProg ⟨some 2, v, quadSt a (x :: b) c o⟩ =
        some ⟨some 2, true, quadSt (false :: a) b c (false :: o)⟩ := by
      simp [TM2.step, quadProg, TM2.stepAux, quadSt, quadSt_up0, quadSt_up1, quadSt_up3]
    have hr := Run.head hstep (ih (false :: a) (false :: o) true)
    simpa [List.length_cons, List.replicate_succ', List.append_assoc] using hr

private theorem run_back (a b c o : List Bool) (v : Bool) :
    Run quadProg (a.length + 1) ⟨some 3, v, quadSt a b c o⟩
      ⟨some 1, false, quadSt [] (List.replicate a.length false ++ b) c o⟩ := by
  induction a generalizing b v with
  | nil =>
    apply Run.single
    simp [quadProg, TM2.stepAux, quadSt]
  | cons x a ih =>
    have hstep : TM2.step quadProg ⟨some 3, v, quadSt (x :: a) b c o⟩ =
        some ⟨some 3, true, quadSt a (false :: b) c o⟩ := by
      simp [TM2.step, quadProg, TM2.stepAux, quadSt, quadSt_up0, quadSt_up1]
    have hr := Run.head hstep (ih (false :: b) true)
    simpa [List.length_cons, List.replicate_succ', List.append_assoc] using hr

private theorem run_outer (n k : ℕ) (o : List Bool) (v : Bool) :
    Run quadProg (k * (2 * n + 3) + 1)
      ⟨some 1, v, quadSt [] (List.replicate n false) (List.replicate k false) o⟩
      ⟨some 4, false, quadSt [] (List.replicate n false) []
        (List.replicate (k * n) false ++ o)⟩ := by
  induction k generalizing o v with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    apply Run.single
    simp [quadProg, TM2.stepAux, quadSt]
  | succ k ih =>
    have h1 : TM2.step quadProg
        ⟨some 1, v, quadSt [] (List.replicate n false) (false :: List.replicate k false) o⟩ =
        some ⟨some 2, true, quadSt [] (List.replicate n false) (List.replicate k false) o⟩ := by
      simp [TM2.step, quadProg, TM2.stepAux, quadSt, quadSt_up2]
    have h2 := run_emit [] (List.replicate n false) (List.replicate k false) o true
    simp only [List.length_replicate, List.append_nil] at h2
    have h3 := run_back (List.replicate n false) [] (List.replicate k false)
      (List.replicate n false ++ o) false
    simp only [List.length_replicate, List.append_nil] at h3
    have h4 := ih (List.replicate n false ++ o) false
    have hr := Run.head h1 ((h2.trans h3).trans h4)
    have hsteps :
        (n + 1 + (n + 1) + (k * (2 * n + 3) + 1)) + 1 = (k + 1) * (2 * n + 3) + 1 := by ring
    have hout :
        List.replicate (k * n) false ++ (List.replicate n false ++ o) =
          List.replicate ((k + 1) * n) false ++ o := by
      rw [← List.append_assoc, ← List.replicate_add, show k * n + n = (k + 1) * n by ring]
    rw [hsteps, hout] at hr
    exact hr

theorem isPolyTime_quadPad : IsPolyTime quadPad := by
  let comp : Host.Comp := {
    K := Fin 4
    Γ := fun _ => Bool
    L := Fin 5
    prog := quadProg
    ks := [0, 1, 2, 3]
    ks_nodup := by decide
    mem_ks := by decide
  }
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 3)
    (gX := id) (start := 0) (done := 4) (Equiv.refl Bool) quadPad
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 2) rfl
  intro x
  have hi : update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id) = quadSt x [] [] [] := by
    funext k
    fin_cases k <;> simp [quadSt]
  have h1 := run_dup x [] [] [] false
  simp only [List.append_nil] at h1
  have h2 := run_outer x.length x.length [] false
  simp only [List.append_nil] at h2
  refine ⟨false, quadSt [] (List.replicate x.length false) []
    (List.replicate (x.length * x.length) false), ?_, ?_⟩
  · rw [hi]
    refine (h1.trans h2).le ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    ring_nf
    omega
  · simp only [quadSt, quadPad]
    exact (List.map_id _).symm

end MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal
