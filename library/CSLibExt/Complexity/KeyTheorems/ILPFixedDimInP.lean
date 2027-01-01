/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension is in P (Lenstra)

Source:
H. W. Lenstra Jr., "Integer programming with a fixed number of variables", Mathematics of
Operations Research 8 (1983), 538-548.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInPDefs
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.Branching
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices

/-!
# Integer linear programming in fixed dimension is in P (Lenstra)

For every fixed dimension `d`, integer linear-program feasibility in dimension `d` is in `P`
(`ilp_fixed_dim_in_p`), by Lenstra's algorithm (geometry of numbers). The decision problem is
`ilpFixedDec`, in `ILPFixedDimInPDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory.PolyTime Cslib.Complexity.PolyTimeKit

/-! ### Validity -/

-- Validity in dimension `d` as a Boolean test.
private def validB (d : ℕ) (i : Inst) : Bool :=
  i.1.all (fun row => decide (row.length = d)) && decide (i.2.length = i.1.length)

private theorem validB_iff (d : ℕ) (i : Inst) : validB d i = true ↔ Valid d i := by
  simp [validB, Valid]

private theorem isPolyTime_validB (d : ℕ) : IsPolyTime (validB d) :=
  polyAnd (polyListAll (g := fun p : Bool × List (ℕ × Bool) => decide (p.2.length = d))
      (const true) fst (polyEqNat (polyListLength snd) (const d)))
    (polyEqNat (polyListLength snd) (polyListLength fst))

/-! ### Dimension zero -/

-- In dimension `0`, a valid instance is feasible exactly when its right-hand sides are nonnegative.
private def core0 (i : Inst) : Bool := i.2.all fun e => decide (0 ≤ decodeIntILP e)

private theorem core0_iff (i : Inst) (hi : Valid 0 i) : core0 i = true ↔ Feas 0 i := by
  obtain ⟨-, hlen⟩ := hi
  simp only [core0, List.all_eq_true, decide_eq_true_eq, Feas, Sat, Finset.range_zero,
    Finset.sum_empty, rhs]
  constructor
  · intro h
    refine ⟨[], rfl, fun r hr => ?_⟩
    have hr' : r < i.2.length := hlen ▸ hr
    rw [List.getD_eq_getElem _ _ hr']
    exact h _ (List.getElem_mem hr')
  · rintro ⟨x, -, hx⟩ e he
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
    have h := hx r (hlen ▸ hr)
    rwa [List.getD_eq_getElem _ _ hr] at h

private theorem isPolyTime_core0 : IsPolyTime core0 :=
  polyListAll (g := fun p : Bool × (ℕ × Bool) => decide (0 ≤ decodeIntILP p.2)) (const true) snd
    (polyLeInt (const 0) (snd.comp isPolyTime_decodeIntILP))

/-! ### Every dimension -/

-- For every dimension there is a polynomial-time decider of feasibility on valid instances.
private theorem exists_core (d : ℕ) : ∃ core : Inst → Bool, IsPolyTime core ∧
    ∀ i, Valid d i → (core i = true ↔ Feas d i) := by
  induction d with
  | zero => exact ⟨core0, isPolyTime_core0, core0_iff⟩
  | succ n ih =>
    obtain ⟨core, hcore, hspec⟩ := ih
    obtain ⟨br, hbr, hbrspec⟩ := exists_branch n
    refine ⟨fun i => (br i).any core, polyListAny (g := fun p : Bool × Inst => core p.2)
      (const true) hbr (snd.comp hcore), fun i hi => ?_⟩
    obtain ⟨hv, hf⟩ := hbrspec i hi
    rw [hf, List.any_eq_true]
    exact exists_congr fun j => and_congr_right fun hj => hspec j (hv j hj)

/-- **Integer linear programming in fixed dimension is in P (Lenstra).** For every natural number
$d$, integer linear-programming feasibility in dimension $d$ is in the complexity class P.

Source: H. W. Lenstra
Jr., "Integer programming with a fixed number of variables", Mathematics of Operations
Research 8 (1983), 538-548. -/
public theorem ilp_fixed_dim_in_p :
    ∀ d : ℕ, ilpFixedDec d ∈ MetaMathlibExt.ComplexityTheory.P := by
  intro d
  obtain ⟨core, hcore, hspec⟩ := exists_core d
  refine mem_P_of_decode (α := Inst) (polyAnd (isPolyTime_validB d) hcore) fun x => ?_
  rw [Bool.eq_iff_iff, ilpFixedDec_eq_true_iff]
  cases bitDecode (α := Inst) x with
  | none => simp
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', Option.elim_some, Bool.and_eq_true, validB_iff]
    exact and_congr_right fun hv => (hspec i hv).symm

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
