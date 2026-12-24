/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Front
public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Eval
public import CSLibExt.Computability.Complexity.Host

/-!
# The Fagin verifier is a polynomial-time machine

The verifier component runs the front end (`frontProg`) and then the code of the formula
(`cprog`) at depth `0`; the generic verifier host (`Cslib.Complexity.Host.isPolyTime_verifier`)
turns it into a polynomial-time machine for `spec` on the canonical pair encoding
(`isPolyTime_spec`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.Complexity.KeyTheorems.Fagin

-- The stacks of the Fagin verifier, listed.
def allK (D : ℕ) : List (K D) :=
  [.X, .W, .N, .C, .E, .T0, .T, .Lc, .N2, .Q0, .A0, .B0, .F1, .F2, .F3, .F4,
    .Z, .TA, .TB, .P, .Q, .AD, .TT, .H] ++ (List.finRange D).map K.V

theorem allK_nodup (D : ℕ) : (allK D).Nodup := by
  rw [allK, List.nodup_append]
  refine ⟨by simp, (List.nodup_finRange D).map fun _ _ h => K.V.inj h, ?_⟩
  intro a ha b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem_allK (D : ℕ) (k : K D) : k ∈ allK D := by
  cases k <;> simp [allK]

-- The stacks of the Fagin verifier are finite.
instance (D : ℕ) : Fintype (K D) := Fintype.ofList (allK D) (mem_allK D)

/-- **Labels of the Fagin verifier.** Front-end labels, the labels of the code of the formula,
and the two answer labels (true for accept, false for reject). -/
abbrev VLab (A : ℕ) (φ : FaginFO) := FrL ⊕ FL (A + 2) φ ⊕ Bool

/-- **Program of the Fagin verifier.** The front end exits to the code of $\varphi$ at depth $0$
when the graph is nonempty, to the answer $e$ when it is empty, and to reject on malformed
inputs; the code of $\varphi$ exits to accept or reject. -/
def vprog (D A k : ℕ) (φ : FaginFO) (e : Bool) : VLab A φ → Stmt D (VLab A φ)
  | .inl l => frontProg (fun l => .inl l) (.inr (.inl (entry _ φ))) (.inr (.inr e))
      (.inr (.inr false)) l
  | .inr (.inl l) => cprog D A k φ 0 (fun l => .inr (.inl l)) (.inr (.inr true))
      (.inr (.inr false)) l
  | .inr (.inr _) => .halt

-- The Fagin verifier as a host component.
def vcomp (D A k : ℕ) (φ : FaginFO) (e : Bool) : Cslib.Complexity.Host.Comp where
  K := K D
  Γ := fun _ => Bool
  L := VLab A φ
  prog := vprog D A k φ e
  ks := allK D
  ks_nodup := allK_nodup D
  mem_ks := mem_allK D

open Classical in
-- The verifier's answer through the front end.
theorem spec_eq (k : ℕ) (φ : FaginFO) (e : Bool) (A : ℕ) (x w : List Bool) :
    spec k φ e A x w = match frontOut x w with
      | none => false
      | some (m, t, w') => if h : 0 < m then
          decide (faginEval ((m, t) : FaginGraph) (fun _ => ⟨0, h⟩)
            (faginBase (m, t) (tableRel (m, t) A k w')) φ)
        else e := by
  unfold spec frontOut
  cases unaryPrefix w with
  | none => rfl
  | some p =>
      obtain ⟨m, w'⟩ := p
      dsimp only
      cases readNat x m with
      | none => rfl
      | some rest =>
          dsimp only
          cases readBits rest with
          | none => rfl
          | some t =>
              dsimp only
              by_cases hl : t.length = m * m
              · simp only [hl, decide_true, Bool.true_and, ite_true]
              · simp only [hl, decide_false, Bool.false_and, ite_false]

theorem unaryPrefix_of_frontOut {x w t w' : List Bool} {m : ℕ}
    (h : frontOut x w = some (m, t, w')) : unaryPrefix w = some (m, w') := by
  unfold frontOut at h
  split at h
  · simp at h
  rename_i m' w'' hu
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact hu
  · simp at h

/-- **Running the verifier.** For $D$ at least the quantifier depth of $\varphi$ and $A$ at least
its largest arity, on an input $x$ and a certificate $w$, the verifier reaches its accepting label
if `spec` holds and its rejecting label otherwise, within `frontPoly + bndP A k φ` evaluated at
$|x| + |w|$ steps. -/
private theorem vrun (D A k : ℕ) (φ : FaginFO) (e : Bool) (hD : qdepth φ ≤ D) (hA : maxArity φ ≤ A)
    (x w : List Bool) :
    ∃ (v : Bool) (S' : Stk D), RunLe (vprog D A k φ e)
      ((frontPoly + bndP A k φ).eval (x.length + w.length))
      ⟨some (.inl .start), false, update (update (fun _ => []) .X (x.map id)) .W (w.map id)⟩
      ⟨some (if spec k φ e A x w then .inr (.inr true) else .inr (.inr false)), v, S'⟩ := by
  have hf := front_run (D := D) (M := vprog D A k φ e) (ι := Sum.inl)
    (go := .inr (.inl (entry _ φ))) (zero := .inr (.inr e)) (no := .inr (.inr false))
    (fun _ => rfl) x w false
  rw [List.map_id, List.map_id, spec_eq]
  have hle : frontPoly.eval (x.length + w.length) ≤
      (frontPoly + bndP A k φ).eval (x.length + w.length) := by
    rw [Polynomial.eval_add]; omega
  cases hfo : frontOut x w with
  | none =>
      rw [hfo] at hf
      obtain ⟨v', S', h⟩ := hf
      exact ⟨v', S', h.mono hle⟩
  | some r =>
      obtain ⟨m, t, w'⟩ := r
      rw [hfo] at hf
      obtain ⟨v', S', h, hN, hT, hW, hE⟩ := hf
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl] at h
        refine ⟨v', S', ?_⟩
        simp only [lt_irrefl, dite_false]
        cases e <;> exact h.mono hle
      · have hm' : 0 < m := Nat.pos_of_ne_zero hm
        rw [ite_eq_right hm] at h
        have hI : Inv m t w' S' := ⟨hN, hT, hW, hE .Z trivial, hE .TA trivial, hE .TB trivial,
          hE .P trivial, hE .Q trivial, hE .AD trivial, hE .TT trivial, hE .H trivial⟩
        obtain ⟨v'', hev⟩ := eval_run (D := D) A k m hm' t w' φ 0 (vprog D A k φ e)
          (fun l => .inr (.inl l)) (.inr (.inr true)) (.inr (.inr false)) (fun _ => rfl)
          (by omega) hA (fun _ => ⟨0, hm'⟩) S' v' hI
          (fun j => by
            have : vs D 0 j = .Z := by unfold vs; rw [dite_eq_right (by omega)]
            rw [this, hE .Z trivial]; rfl)
          (fun i _ => hE (.V i) trivial)
        refine ⟨v'', S', ?_⟩
        simp only [hm', ↓reduceDIte]
        have hmw : m ≤ x.length + w.length := by
          have := eq_of_unaryPrefix (unaryPrefix_of_frontOut hfo)
          have := congrArg List.length this
          simp at this
          omega
        have hb : frontPoly.eval (x.length + w.length) + (bndP A k φ).eval m ≤
            (frontPoly + bndP A k φ).eval (x.length + w.length) := by
          rw [Polynomial.eval_add]
          have := TM2Composition.eval_mono (bndP A k φ) hmw
          omega
        convert (h.trans hev).mono hb using 4
        simp

/-- **The verifier is polynomial-time.** For every existential second-order sentence $(k, \varphi)$
and boolean $e$ (the answer on the empty graph), the verifier's check of a pair $(x, w)$ of bit
strings is polynomial-time computable with respect to the canonical encoding of pairs. -/
theorem isPolyTime_spec (k : ℕ) (φ : FaginFO) (e : Bool) :
    ComplexityTheory.IsPolyTime
      (fun q : List Bool × List Bool => spec k φ e (maxArity φ) q.1 q.2) :=
  Cslib.Complexity.Host.isPolyTime_verifier (c := vcomp (qdepth φ) (maxArity φ) k φ e)
    (cX := K.X) (cW := K.W) (gX := id) (gW := id) (start := .inl .start)
    (yes := .inr (.inr true)) (no := .inr (.inr false))
    (fun x w => spec k φ e (maxArity φ) x w) (frontPoly + bndP (maxArity φ) k φ)
    (show (K.X : K (qdepth φ)) ≠ K.W by simp)
    (show (Sum.inr (Sum.inr true) : VLab (maxArity φ) φ) ≠ Sum.inr (Sum.inr false) by simp) rfl rfl
    (fun x w => vrun (qdepth φ) (maxArity φ) k φ e le_rfl le_rfl x w)

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
