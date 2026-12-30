/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebrasMemNP

/-!
# MATCHING FOR FINITELY PRESENTED ALGEBRAS NP membership tests

Direct accepting and rejecting tests of both the decoded verifier `Internal.check` and the raw
bit-string verifier `verify` on concrete certificates, together with end-to-end checks on
`matchingForFinitelyPresentedAlgebras_mem_NP`:

- an accepting certificate for `yesInst` (binary operator, reversed orientation with `e` ground and
  `f` repeating `v₀`, merging generators `0` and `1` via the defining relation `0 = 1`);
- rejecting certificates for `yesInst` that omit the merge of `0` and `1`, assign inconsistent DAG
  nodes to the repeated variable `v₀`, perform an unjustified merge step, or start from non-distinct
  initial classes;
- direct bit-string rejections of malformed instances (both sides ground, zero generators with empty
  target) and undecodable instance or certificate bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebrasMemNP

open FirstOrder FirstOrder.Language
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebras
  (UnificationForFinitelyPresentedAlgebrasInstance UnificationForFinitelyPresentedAlgebrasFeasible
    lang tokens Congruent DefiningRelations symbolArities)
open MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras

-- Two generators `0, 1` and one binary operator `2`.
private abbrev ar2 : List ℕ := [0, 0, 2]

private abbrev sym0 : (lang ar2).Functions 0 := ⟨⟨0, by decide⟩, rfl⟩
private abbrev sym1 : (lang ar2).Functions 0 := ⟨⟨1, by decide⟩, rfl⟩
private abbrev symOp : (lang ar2).Functions 2 := ⟨⟨2, by decide⟩, rfl⟩

private abbrev tm0 {α : Type} : (lang ar2).Term α := Term.func sym0 Fin.elim0
private abbrev tm1 {α : Type} : (lang ar2).Term α := Term.func sym1 Fin.elim0
private abbrev tmOp {α : Type} (s t : (lang ar2).Term α) : (lang ar2).Term α :=
  Term.func symOp fun i => if i.val = 0 then s else t

-- Reversed orientation: `e = op(1, 1)` is ground, `f = op(v₀, v₀)` repeats `v₀`, and `Γ = [0 = 1]`.
private abbrev yesInst : UnificationForFinitelyPresentedAlgebrasInstance :=
  (2, [2], [([(1, 0)], [(1, 1)])], 1, [(1, 2), (1, 1), (1, 1)], [(1, 2), (0, 0), (0, 0)])

-- Both sides are ground with zero variables and zero operators.
private abbrev bothGroundInst : UnificationForFinitelyPresentedAlgebrasInstance :=
  (2, [], [], 0, [(1, 0)], [(1, 0)])

-- Zero generators and an empty target token list.
private abbrev zeroGenInst : UnificationForFinitelyPresentedAlgebrasInstance :=
  (0, [], [], 1, [(0, 0)], [])

-- Concrete DAG, parses and certificates for `yesInst`.
private abbrev yesDag : List Internal.DagNode :=
  [(0, 0, 0, []), (1, 1, 0, []), (2, 2, 0, [1, 1])]

private abbrev yesRelParses : List (List Internal.ParseEntry × List Internal.ParseEntry) :=
  [([(0, 1, [], 0)], [(0, 1, [], 1)])]

private abbrev yesTgtParse : List Internal.ParseEntry :=
  [(0, 3, [1, 2], 2), (1, 2, [], 1), (2, 3, [], 1)]

private abbrev yesPatParse : List Internal.ParseEntry :=
  [(0, 3, [1, 2], 2), (1, 2, [], 0), (2, 3, [], 0)]

-- Valid certificate: merges nodes `0` and `1` via axiom `0 = 1` from `[3, 2, 1]` to `[3, 3, 1]`.
private abbrev yesCert : Internal.Cert :=
  ((3, yesDag), yesRelParses, yesTgtParse, yesPatParse, [([3, 2, 1], (0, 1))], [3, 3, 1])

-- Omits the merge of `0` and `1`: `cFinal[0] ≠ cFinal[1]`, so operator congruence fails.
private abbrev noMergeCert : Internal.Cert :=
  ((3, yesDag), yesRelParses, yesTgtParse, yesPatParse, [], [3, 2, 1])

-- Assigns the repeated variable `v₀` to node `0` at pos 1 and node `1` at pos 2.
private abbrev inconsistentVarCert : Internal.Cert :=
  ((3, yesDag), yesRelParses, yesTgtParse,
    [(0, 3, [1, 2], 2), (1, 2, [], 0), (2, 3, [], 1)],
    [([3, 2, 1], (0, 1))], [3, 3, 1])

-- Attempts an unjustified merge step `(0, 2)` not backed by an axiom or congruence.
private abbrev badStepCert : Internal.Cert :=
  ((3, yesDag), yesRelParses, yesTgtParse, yesPatParse, [([3, 2, 1], (0, 2))], [3, 2, 3])

-- Starts from non-distinct initial classes `[3, 3, 1]`.
private abbrev nonDistinctInitCert : Internal.Cert :=
  ((3, yesDag), yesRelParses, yesTgtParse, yesPatParse, [], [3, 3, 1])

-- Minimal one-generator match `v₀ = 0` for direct kernel evaluation of `verify`.
private abbrev tinyYesInst : UnificationForFinitelyPresentedAlgebrasInstance :=
  (1, [], [], 1, [(0, 0)], [(1, 0)])

private abbrev tinyYesCert : Internal.Cert :=
  ((1, [(0, 0, 0, [])]), [], [(0, 1, [], 0)], [(0, 1, [], 0)], [], [1])

private abbrev tinyBadCert : Internal.Cert :=
  ((1, [(0, 0, 0, [])]), [], [(0, 1, [], 0)], [(0, 1, [], 0)], [], [0])

-- Direct tests of the decoded verifier `Internal.check`.
example : Internal.check yesInst yesCert = true := by decide
example : Internal.check yesInst noMergeCert = false := by decide
example : Internal.check yesInst inconsistentVarCert = false := by decide
example : Internal.check yesInst badStepCert = false := by decide
example : Internal.check yesInst nonDistinctInitCert = false := by decide
example : Internal.check bothGroundInst yesCert = false := by decide
example : Internal.check zeroGenInst yesCert = false := by decide

-- Direct kernel tests of the raw bit-string verifier `verify`.
example : verify (bitEncode tinyYesInst, bitEncode tinyYesCert) = true := by decide
example : verify (bitEncode tinyYesInst, bitEncode tinyBadCert) = false := by decide
example : verify (bitEncode bothGroundInst, bitEncode yesCert) = false := by decide
example : verify (bitEncode yesInst, [true]) = false := by decide
example : verify ([true, true], bitEncode yesCert) = false := by decide

-- Direct tests of `verify` on `yesInst` and its concrete accepting/rejecting certificates.
example : verify (bitEncode yesInst, bitEncode yesCert) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode yesInst, bitEncode noMergeCert) = false := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode yesInst, bitEncode inconsistentVarCert) = false := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode yesInst, bitEncode badStepCert) = false := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode yesInst, bitEncode nonDistinctInitCert) = false := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode zeroGenInst, bitEncode yesCert) = false := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

private theorem yesInst_accepted :
    matchingForFinitelyPresentedAlgebrasDec (bitEncode yesInst) = true := by
  classical
  simp only [matchingForFinitelyPresentedAlgebrasDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hΓ : DefiningRelations yesInst [(tm0, tm1)] := rfl
  have hx : tokens Fin.val (tmOp tm1 tm1 : (lang ar2).Term (Fin 1)) =
      [(1, 2), (1, 1), (1, 1)] := rfl
  have hy : tokens Fin.val (tmOp (Term.var (0 : Fin 1)) (Term.var 0) : (lang ar2).Term (Fin 1)) =
      [(1, 2), (0, 0), (0, 0)] := rfl
  refine ⟨⟨⟨⟨_, hΓ⟩, ⟨_, hx⟩, ⟨_, hy⟩⟩, Or.inr ⟨by simp [HasVariable], by simp [HasVariable]⟩⟩,
    _, hΓ, _, _, hx, hy, fun _ => tm0, ?_⟩
  intro R hEq hR hCong
  have h01 : R tm0 tm1 := hR _ List.mem_cons_self
  have h10 : R tm1 tm0 := hEq.symm h01
  have hsubX : (tmOp tm1 tm1 : (lang ar2).Term (Fin 1)).subst
      (fun _ => (tm0 : (lang ar2).Term Empty)) = tmOp tm1 tm1 := by
    simp only [tmOp, tm1, Term.subst]
    congr 1
    funext i
    split_ifs <;> · simp only [Term.subst]; congr 1; funext j; exact j.elim0
  have hsubY : (tmOp (Term.var (0 : Fin 1)) (Term.var 0)).subst
      (fun _ => (tm0 : (lang ar2).Term Empty)) = tmOp tm0 tm0 := by
    simp only [tmOp, Term.subst]
    congr 1
    funext i
    split_ifs <;> rfl
  change R ((tmOp tm1 tm1 : (lang ar2).Term (Fin 1)).subst (fun _ => tm0))
    ((tmOp (Term.var (0 : Fin 1)) (Term.var 0)).subst (fun _ => tm0))
  rw [hsubX, hsubY]
  exact hCong symOp _ _ fun i => by split_ifs <;> exact h10

private theorem bothGroundInst_rejected :
    matchingForFinitelyPresentedAlgebrasDec (bitEncode bothGroundInst) = false := by
  have hw : ¬ WellFormed bothGroundInst := by
    rintro ⟨-, h⟩
    rcases h with ⟨hx, _⟩ | ⟨hy, _⟩
    · simp [HasVariable] at hx
    · simp [HasVariable] at hy
  simp [matchingForFinitelyPresentedAlgebrasDec, bitDecode_bitEncode, hw]

private theorem zeroGenInst_rejected :
    matchingForFinitelyPresentedAlgebrasDec (bitEncode zeroGenInst) = false := by
  have hw : ¬ WellFormed zeroGenInst := by
    rintro ⟨⟨_, _, ⟨t, ht⟩⟩, -⟩
    cases t <;> simp [tokens, Term.listEncode, zeroGenInst] at ht
  simp [matchingForFinitelyPresentedAlgebrasDec, bitDecode_bitEncode, hw]

private theorem badBits_rejected :
    matchingForFinitelyPresentedAlgebrasDec [true, true] = false := by
  have h : bitDecode (α := UnificationForFinitelyPresentedAlgebrasInstance) [true, true] = none :=
    rfl
  simp [matchingForFinitelyPresentedAlgebrasDec, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode yesInst).length ∧ R (bitEncode yesInst, w) = true) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode bothGroundInst).length →
      R (bitEncode bothGroundInst, w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode zeroGenInst).length → R (bitEncode zeroGenInst, w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval ([true, true] : List Bool).length → R ([true, true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := matchingForFinitelyPresentedAlgebras_mem_NP
  refine ⟨p, R, hR, (h _).mp yesInst_accepted, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode bothGroundInst, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [bothGroundInst_rejected] at ha
      contradiction
  · cases hr : R (bitEncode zeroGenInst, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [zeroGenInst_rejected] at ha
      contradiction
  · cases hr : R ([true, true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [badBits_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebrasMemNP
