/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.SpeculativeNoninterference.SpeculativeSemantics

/-! Tests for prediction, nested speculation, resolution and projection in μASM. -/

namespace Cslib.Security.MuASM.Tests

private def fallThrough (w : ℕ) : PredictionOracle Empty where
  predict _ _ n _ := (some (n + 1), w)
  valid _ _ _ _ _ _ := Or.inl rfl

private def demo : Program Empty where
  lookup
    | 0 | 1 => some (.beqz .pc none)
    | 2 => some .spbarr
    | 3 => some (.store .pc (.lit (some 7)))
    | _ => none
  finite := by
    apply ((((Set.finite_singleton 3).insert 2).insert 1).insert 0).subset
    rintro (_ | _ | _ | _ | n) h
    · simp
    · simp
    · simp
    · simp
    · exact (h rfl).elim
  entry := by simp
  branch := by rintro (_ | _ | _ | _ | n) x <;> simp

private def atPc (pc : Value) : Config Empty := ⟨fun _ => none, Empty.elim, pc⟩

private def outer (w : ℕ) : Transaction Empty := ⟨atPc (some 0), 0, w, some 1⟩
private def inner (w : ℕ) : Transaction Empty := ⟨atPc (some 1), 1, w, some 2⟩

example (w : ℕ) : (fallThrough w).WindowAtMost w := fun _ _ _ _ => le_rfl

example : ¬ (fallThrough 1).WindowAtMost 0 := by
  intro bound
  exact Nat.not_succ_le_zero 0 (bound demo [] 0 ⟨.pc, none, rfl⟩)

example : decr [outer 0, inner 2] = [outer 0, inner 1] := rfl
example : ¬ Enabled [outer 0, inner 1] := fun h => h (outer 0) (by simp) rfl

private def first : ExtConfig Empty := ⟨1, atPc (some 1), [outer 1], [(0, 0, some 1)]⟩
private def second : ExtConfig Empty :=
  ⟨2, atPc (some 2), [outer 0, inner 1], [(0, 0, some 1), (1, 1, some 2)]⟩

private def wrongPath : List ExtObservation :=
  [.start 0, .ordinary (.pc (some 1)), .start 1, .ordinary (.pc (some 2)),
    .rollback 0, .ordinary (.pc none)]

-- The second prediction consumes the outer step. The outer rollback discards the live inner
-- transaction, but neither rewinds the counter nor erases the prediction history.
private theorem nested_run :
    (atPc (some 0), wrongPath, atPc none) ∈ demo.specRuns (fallThrough 1) := by
  refine ⟨rfl, rfl, 2, second.history ++ [(0, 0, none)],
    [[.start 0, .ordinary (.pc (some 1))], [.start 1, .ordinary (.pc (some 2))],
      [.rollback 0, .ordinary (.pc none)]], ?_, rfl⟩
  refine .stepL (s2 := first) ?_ (.stepL (s2 := second) ?_ (.stepL ?_ .refl))
  · exact Program.SpecStep.branch (n := 0) (x := .pc) (t := none) (w := 1)
      (by simp [Enabled]) rfl rfl rfl
  · exact Program.SpecStep.branch (n := 1) (x := .pc) (t := none) (w := 1)
      (by simp [Enabled, outer]) rfl rfl rfl
  · exact Program.SpecStep.rollback (p := demo) (O := fallThrough 1) (s := []) (u := [inner 1])
      (n := 0) (l := some 1) (σ₀ := atPc (some 0)) (σ' := atPc none) (o := some (.pc none))
      (σ := atPc (some 2)) (h := second.history) (c := 2) (i := 0)
      (by simp [Enabled, inner]) rfl rfl (by decide)

example : (atPc (some 0), nonSpecProjection wrongPath, atPc none) ∈ demo.runs :=
  ⟨rfl, rfl, [some (.pc none)], .stepL rfl .refl, rfl⟩

example : (demo.specTrace (fallThrough 1) (atPc (some 0))).isSome := by
  have h : ∃ τ σ', (atPc (some 0), τ, σ') ∈ demo.specRuns (fallThrough 1) :=
    ⟨_, _, nested_run⟩
  simp [Program.specTrace, h]

example : demo.specTrace (fallThrough 1) (atPc none) = none := by
  simp [Program.specTrace, Program.specRuns, Config.Initial, atPc]

-- A zero window still starts a transaction and emits a prediction.
example : demo.SpecStep (fallThrough 0) ⟨0, atPc (some 0), [], []⟩
    [.start 0, .ordinary (.pc (some 1))] ⟨1, atPc (some 1), [outer 0], [(0, 0, some 1)]⟩ :=
  .branch (n := 0) (x := .pc) (t := none) (w := 0) (by simp [Enabled]) rfl rfl rfl

-- Ordinary execution keeps observable stores and silent termination at a missing label.
example : demo.SpecStep (fallThrough 3) ⟨1, atPc (some 3), [outer 2], []⟩
    [.ordinary (.store 7)]
    ⟨1, { atPc (some 4) with mem := Function.update (fun _ => none) 7 (some 3) }, [outer 1], []⟩ :=
  .nonBranch (n := 3) (o := some (.store 7)) (by simp [Enabled, outer]) rfl (by simp [demo]) rfl

example : demo.SpecStep (fallThrough 0) ⟨0, atPc (some 4), [], []⟩ [] ⟨0, atPc none, [], []⟩ :=
  .nonBranch (n := 4) (o := none) (by simp [Enabled]) rfl (by simp [demo]) rfl

-- A barrier expires every active transaction, not just the innermost.
example : demo.SpecStep (fallThrough 3) ⟨2, atPc (some 2), [outer 2, inner 3], []⟩ []
    ⟨2, atPc (some 3), [outer 0, inner 0], []⟩ := by
  exact .nonBranch (n := 2) (o := none) (by simp [Enabled, outer, inner]) rfl
    (by simp [demo]) rfl

-- A correct prediction can commit under a younger transaction; the live state stays put.
example : demo.SpecStep (fallThrough 1) ⟨3, atPc (some 3), [inner 0, ⟨atPc (some 0), 2, 1, some 1⟩],
    []⟩ [.commit 1] ⟨3, atPc (some 3), [⟨atPc (some 0), 2, 1, some 1⟩], [(1, 1, some 2)]⟩ := by
  exact .commit (s := []) (u := [⟨atPc (some 0), 2, 1, some 1⟩]) (n := 1)
    (σ₀ := atPc (some 1)) (σ' := atPc (some 2)) (o := some (.pc (some 2))) (l := some 2)
    (by simp [Enabled]) rfl rfl rfl

example : nonSpecProjection [.ordinary (.load 4), .start 0, .ordinary (.pc (some 1)),
    .start 1, .ordinary (.store 1), .rollback 1, .ordinary (.pc (some 3)), .rollback 0,
    .ordinary (.pc (some 7)), .start 2, .ordinary (.pc none), .commit 2] =
    [.load 4, .pc (some 7), .pc none] := rfl

end Cslib.Security.MuASM.Tests
