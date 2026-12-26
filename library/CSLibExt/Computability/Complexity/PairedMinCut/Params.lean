/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-!
# Physical paired-cut gadget parameters

Preserved unary counters for the graph size, target size and edge count determine the conflict
weight, decision bound, forcing weight and total pair count. Every arithmetic operation is a
finite-control counter loop with a proved physical step bound.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Params

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

/-- Three inputs, four outputs and three scratch counters. -/
inductive K | n | k | m | M | B | P | C | work | temp | kwork
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.n, .k, .m, .M, .B, .P, .C, .work, .temp, .kwork]
  (by intro j; cases j <;> decide)

/-- All stacks carry unary symbols. -/
@[reducible] def Γ : K → Type := fun _ => Sym

/-- Copy, truncated subtraction, multiplication and addition phases. -/
inductive Lab
  | cpM | rsM | incM | cpB | rsB | cpK | rsK | subK | subB
  | mulHead | mulBody | mulL2 | mulRest | cpP | rsP | incP
  | addN | rsN | addM | rsMm | incC | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.cpM, .rsM, .incM, .cpB, .rsB, .cpK, .rsK, .subK, .subB, .mulHead, .mulBody, .mulL2,
    .mulRest, .cpP, .rsP, .incP, .addN, .rsN, .addM, .rsMm, .incC, .done]
  (by intro l; cases l <;> decide)

/-- Compute `M=n+1`, `B=M*m+(n-k)`, `P=B+1` and `C=n+1+m`, preserving the inputs. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .cpM => xfer .n [⟨.M, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpM .rsM
  | .rsM => xfer .temp [⟨.n, EmitSS.U⟩] .rsM .incM
  | .incM => incr .M EmitSS.U .cpB
  | .cpB => xfer .n [⟨.B, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpB .rsB
  | .rsB => xfer .temp [⟨.n, EmitSS.U⟩] .rsB .cpK
  | .cpK => xfer .k [⟨.kwork, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpK .rsK
  | .rsK => xfer .temp [⟨.k, EmitSS.U⟩] .rsK .subK
  | .subK => decr .kwork .mulHead .subB
  | .subB => decr .B .subK .subK
  | .mulHead => forHead .m .work EmitSS.U .mulBody .mulRest
  | .mulBody => xfer .M [⟨.B, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .mulBody .mulL2
  | .mulL2 => xfer .temp [⟨.M, EmitSS.U⟩] .mulL2 .mulHead
  | .mulRest => xfer .work [⟨.m, EmitSS.U⟩] .mulRest .cpP
  | .cpP => xfer .B [⟨.P, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpP .rsP
  | .rsP => xfer .temp [⟨.B, EmitSS.U⟩] .rsP .incP
  | .incP => incr .P EmitSS.U .addN
  | .addN => xfer .n [⟨.C, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .addN .rsN
  | .rsN => xfer .temp [⟨.n, EmitSS.U⟩] .rsN .addM
  | .addM => xfer .m [⟨.C, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .addM .rsMm
  | .rsMm => xfer .temp [⟨.m, EmitSS.U⟩] .rsMm .incC
  | .incC => incr .C EmitSS.U .done
  | .done => .halt

/-- Exact phase-boundary layout, with multiplication and copy scratch empty. -/
def st (n k m M B P C kw : ℕ) : (j : K) → List (Γ j)
  | .n => cnt EmitSS.U n
  | .k => cnt EmitSS.U k
  | .m => cnt EmitSS.U m
  | .M => cnt EmitSS.U M
  | .B => cnt EmitSS.U B
  | .P => cnt EmitSS.U P
  | .C => cnt EmitSS.U C
  | .kwork => cnt EmitSS.U kw
  | .work | .temp => []

private theorem upd_M (n k m M B P C kw x : ℕ) :
    update (st n k m M B P C kw) .M (cnt EmitSS.U x) = st n k m x B P C kw := by
  funext j
  cases j <;> rfl

private theorem upd_B (n k m M B P C kw x : ℕ) :
    update (st n k m M B P C kw) .B (cnt EmitSS.U x) = st n k m M x P C kw := by
  funext j
  cases j <;> rfl

private theorem upd_P (n k m M B P C kw x : ℕ) :
    update (st n k m M B P C kw) .P (cnt EmitSS.U x) = st n k m M B x C kw := by
  funext j
  cases j <;> rfl

private theorem upd_C (n k m M B P C kw x : ℕ) :
    update (st n k m M B P C kw) .C (cnt EmitSS.U x) = st n k m M B P x kw := by
  funext j
  cases j <;> rfl

private theorem upd_kw (n k m M B P C kw x : ℕ) :
    update (st n k m M B P C kw) .kwork (cnt EmitSS.U x) = st n k m M B P C x := by
  funext j
  cases j <;> rfl

/-- Drain the subtrahend, decreasing the bound counter until zero if necessary. -/
theorem sub_run (n k m M P C : ℕ) : ∀ (a b : ℕ) (v : Bool),
    Run prog (2 * a + 1) ⟨some .subK, v, st n k m M b P C a⟩
      ⟨some .mulHead, false, st n k m M (b - a) P C 0⟩ := by
  intro a
  induction a with
  | zero =>
    intro b v
    rw [Nat.sub_zero]
    exact decr_run_zero (M := prog) (self := .subK) rfl v (S := st n k m M b P C 0) rfl
  | succ a ih =>
    intro b v
    have r₁ := decr_run_cnt (M := prog) (self := .subK) (u := EmitSS.U) rfl v
      (S := st n k m M b P C (a + 1)) (n := a) rfl
    rw [upd_kw] at r₁
    cases b with
    | zero =>
      have r₂ := decr_run_zero (M := prog) (self := .subB) rfl (Flag.tag true)
        (S := st n k m M 0 P C a) rfl
      have r₃ := ih 0 (Flag.tag false)
      rw [Nat.zero_sub] at r₃
      rw [Nat.zero_sub]
      exact ((r₁.trans r₂).trans r₃).of_eq (by omega)
    | succ b =>
      have r₂ := decr_run_cnt (M := prog) (self := .subB) (u := EmitSS.U) rfl (Flag.tag true)
        (S := st n k m M (b + 1) P C a) (n := b) rfl
      rw [upd_B] at r₂
      have r₃ := ih b (Flag.tag true)
      rw [Nat.add_sub_add_right]
      exact ((r₁.trans r₂).trans r₃).of_eq (by omega)

/-- Produce the four exact gadget parameters in quadratic physical time, with inputs preserved. -/
theorem run (n k m : ℕ) (v : Bool) :
    ∃ w, RunLe prog (20 * (n + k + m + 1) ^ 2) ⟨some .cpM, v, st n k m 0 0 0 0 0⟩
      ⟨some .done, w, st n k m (n + 1) ((n + 1) * m + (n - k))
        ((n + 1) * m + (n - k) + 1) (n + 1 + m) 0⟩ := by
  have r₁ := copy_run (M := prog) (l₁ := .cpM) (l₂ := .rsM) (next := .incM) rfl rfl
    (by decide) (by decide) (by decide) n 0 v (st n k m 0 0 0 0 0) rfl rfl rfl
  rw [Nat.add_zero, upd_M] at r₁
  have r₂ := incr_run_cnt (M := prog) (self := .incM) rfl (Flag.tag false)
    (S := st n k m n 0 0 0 0) (n := n) rfl
  rw [upd_M] at r₂
  have r₃ := copy_run (M := prog) (l₁ := .cpB) (l₂ := .rsB) (next := .cpK) rfl rfl
    (by decide) (by decide) (by decide) n 0 (Flag.tag false) (st n k m (n + 1) 0 0 0 0)
    rfl rfl rfl
  rw [Nat.add_zero, upd_B] at r₃
  have r₄ := copy_run (M := prog) (l₁ := .cpK) (l₂ := .rsK) (next := .subK) rfl rfl
    (by decide) (by decide) (by decide) k 0 (Flag.tag false) (st n k m (n + 1) n 0 0 0)
    rfl rfl rfl
  rw [Nat.add_zero, upd_kw] at r₄
  have r₅ := sub_run n k m (n + 1) 0 0 k n (Flag.tag false)
  have r₆ := mul_run (M := prog) (head := .mulHead) (body := .mulBody) (l₂ := .mulL2)
    (rest := .mulRest) (next := .cpP) rfl rfl rfl rfl (by decide) m (n + 1) (n - k) false
    (st n k m (n + 1) (n - k) 0 0 0) rfl rfl rfl rfl rfl
  rw [upd_B, Nat.mul_comm m (n + 1)] at r₆
  have r₇ := copy_run (M := prog) (l₁ := .cpP) (l₂ := .rsP) (next := .incP) rfl rfl
    (by decide) (by decide) (by decide) ((n + 1) * m + (n - k)) 0 (Flag.tag false)
    (st n k m (n + 1) ((n + 1) * m + (n - k)) 0 0 0) rfl rfl rfl
  rw [Nat.add_zero, upd_P] at r₇
  have r₈ := incr_run_cnt (M := prog) (self := .incP) rfl (Flag.tag false)
    (S := st n k m (n + 1) ((n + 1) * m + (n - k)) ((n + 1) * m + (n - k)) 0 0)
    (n := (n + 1) * m + (n - k)) rfl
  rw [upd_P] at r₈
  have r₉ := add_run (M := prog) (l₁ := .addN) (l₂ := .rsN) (l₃ := .addM) (l₄ := .rsMm)
    (next := .incC) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) n m 0 (Flag.tag false)
    (st n k m (n + 1) ((n + 1) * m + (n - k)) ((n + 1) * m + (n - k) + 1) 0 0)
    rfl rfl rfl rfl
  rw [Nat.add_zero, upd_C] at r₉
  have r₁₀ := incr_run_cnt (M := prog) (self := .incC) rfl (Flag.tag false)
    (S := st n k m (n + 1) ((n + 1) * m + (n - k)) ((n + 1) * m + (n - k) + 1) (n + m) 0)
    (n := n + m) rfl
  rw [upd_C, show n + m + 1 = n + 1 + m by omega] at r₁₀
  have hr := r₁.trans r₂ |>.trans r₃ |>.trans r₄ |>.trans r₅ |>.trans r₆ |>.trans r₇
    |>.trans r₈ |>.trans r₉ |>.trans r₁₀
  refine ⟨_, hr.le ?_⟩
  have hd : n - k ≤ n := Nat.sub_le n k
  generalize n - k = d at hd ⊢
  nlinarith [Nat.zero_le n, Nat.zero_le k, Nat.zero_le m, Nat.zero_le d]

/-- The finite physical parameter calculator as a host component. -/
abbrev component : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  finΓ _ := inferInstanceAs (Fintype Sym)
  L := Lab
  prog := prog
  ks := [.n, .k, .m, .M, .B, .P, .C, .work, .temp, .kwork]
  ks_nodup := by decide
  mem_ks j := by cases j <;> decide

end CSLibExt.Complexity.NPComplete.PairedMinCut.Params
