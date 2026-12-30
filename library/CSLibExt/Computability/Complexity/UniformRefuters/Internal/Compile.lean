/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CSLibExt.Computability.Machines.Turing.MultiTape.BinaryStackCompiler
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.ExactStackEmbedding
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-! Polynomial-time maps of bit strings as finite-state binary multi-tape machines. -/

namespace Cslib.UniformRefutersWanted.Internal

open _root_.Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.TM2Recursive Cslib.Turing.MultiTapeTM.BinaryStackCompiler

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

-- The encoded halting stacks hold the raw output word on the output stack.
private theorem pack_halt (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    (hne : tm.k₁ ≠ tm.k₀) (l : List Bool) :
    pack tm (stackCode tm ein eout) (haltList tm (l.map eout.symm)).stk tm.k₁ = l := by
  simp only [pack, stackCode, haltList, hne, bitCode, dite_false, dite_true]
  induction l <;> simp_all

-- A polynomial-time computation of a map of raw bit strings with distinct input and output
-- stacks is simulated by a finite-state binary multi-tape machine with constant overhead per
-- step and linear input and output costs, as `compileBitDecider` does for one-bit outputs.
private theorem exists_machine_of_computable {f : List Bool → List Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hne : m.tm.k₁ ≠ m.tm.k₀) :
    ∃ (k N A : ℕ) (T : Turing.MultiTapeTM k Bool (Fin N)), ∀ w,
      T.Computes w (f w) ∧
        T.RunsInTime w (A * m.time.eval w.length + 2 * (w.length + (f w).length) + 4) := by
  let e := Fintype.equivFin m.tm.K
  let E : SEmb (fun _ : m.tm.K => Bool) (fun _ : Fin (Fintype.card m.tm.K) => Bool) :=
    ⟨e, e.injective, fun _ => Equiv.refl _⟩
  let C := stackCode m.tm m.inputAlphabet m.outputAlphabet
  let M := binProgram m.tm C
  let M' := fun l => mapS E id (M l)
  let i := e m.tm.k₀
  let o := e m.tm.k₁
  obtain ⟨N, A, T, ht⟩ := Cslib.Complexity.TM2ToMultiTape.exists_finMachine M'
    (m.tm.main, m.tm.initialState) false i o
  refine ⟨_, N, A, T, fun w => ?_⟩
  let h := m.outputsFun w
  let S := initList m.tm (w.map m.inputAlphabet.symm)
  let U := haltList m.tm ((f w).map m.outputAlphabet.symm)
  have hr : Run m.tm.m h.steps S U := h.evals_in_steps
  have hb := binRun m.tm C (fun _ _ hx => stackCode_ok m.tm m.inputAlphabet m.outputAlphabet hx)
    (relevant_initList m.tm _) hr
  have ha : Agree E (pack m.tm C S.stk) (Cslib.Complexity.TM2ToMultiTape.loaded i w) := by
    rw [show pack m.tm C S.stk = _ from pack_start m.tm m.inputAlphabet m.outputAlphabet w]
    intro k
    by_cases hk : k = m.tm.k₀
    · subst k; simp [E, Cslib.Complexity.TM2ToMultiTape.loaded, i]
    · have hn := e.injective.ne hk
      simp [E, Cslib.Complexity.TM2ToMultiTape.loaded, i, hk, hn]
  obtain ⟨W, hrun, hout, _⟩ := run_embed_exact E id (M' := M') (fun _ => rfl)
    (h := hb) ha
  let d : Cslib.Complexity.TM2ToMultiTape.StackCfg (Fintype.card m.tm.K) (m.tm.Λ × m.tm.σ) Bool :=
    ⟨none, false, W⟩
  have hw : d.stk o = f w := by
    have hW := hout m.tm.k₁
    change W o = List.map id ((pack m.tm C U.stk) m.tm.k₁) at hW
    simpa [d, U, C, pack_halt m.tm m.inputAlphabet m.outputAlphabet hne] using hW
  have ht' := ht w (m.time.eval w.length) d ⟨h.steps, h.steps_le_m, hrun⟩ rfl
  rw [hw, Cslib.Complexity.TM2ToMultiTape.ioCost_eq] at ht'
  exact ⟨ht'.2, ht'.1⟩

-- Every polynomial-time map of bit strings is computed by a finite-state binary multi-tape
-- machine within a polynomial time bound that also bounds the length of the output.
public theorem exists_machine_of_isPolyTime {f : List Bool → List Bool}
    (hf : ComplexityTheory.IsPolyTime f) :
    ∃ (k N : ℕ) (T : Turing.MultiTapeTM k Bool (Fin N)) (q : Polynomial ℕ), ∀ w,
      T.Computes w (f w) ∧ T.RunsInTime w (q.eval w.length) ∧ (f w).length ≤ q.eval w.length := by
  obtain ⟨mach⟩ := hf
  let M₁ := TM2Composition.compComputable Cslib.Complexity.DenseSAT.EncodeBits.computable mach
  let M₂ := TM2Composition.compComputable M₁ Cslib.Complexity.DenseSAT.DecodeBits.computable
  obtain ⟨k, N, A, T, hT⟩ := exists_machine_of_computable (f := f) M₂ (by intro h; cases h)
  obtain ⟨p, hp⟩ := ComplexityTheory.IsPolyTime.length_bound ⟨mach⟩
  refine ⟨k, N, T, Polynomial.C A * M₂.time + 2 * (Polynomial.X + p) + 4 + p, fun w => ?_⟩
  have hl := hp w
  refine ⟨(hT w).1, (hT w).2.mono ?_, ?_⟩ <;>
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat] <;> omega

end Cslib.UniformRefutersWanted.Internal
