/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SmallDNF.Switch
public import CSLibExt.Computability.Complexity.ACGateBridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting the levels of a circuit

At each level, consider only wires up to that depth. The circuit depth puts no
constraint on unused gates. For the last restriction only the output matters.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.SmallDNF

open Finset Cslib.Circuits Cslib.Logic.LegacyPL.ResK

variable {n g d w k r : ℕ} {C : Circuit acSignature n 1}

/-- Every gate is a NOT gate or an AND or OR gate of positive fan-in. -/
def Allowed (C : Circuit acSignature n 1) : Prop :=
  ∀ j : Fin C.size, match (C.program.lines j).op with
    | .not => True
    | .and k | .or k => 0 < k
    | _ => False

private lemma op_side (op : ACOp)
    (h : match op with | .not => True | .and k | .or k => 0 < k | _ => False) :
    ∃ b a : Bool, ∀ v : Fin (acSignature.Arity op) → Bool,
      acInterpretation op v = b ↔ ∃ i, v i = a := by
  cases op with
  | const | mod => exact h.elim
  | not =>
    refine ⟨true, false, fun v => ?_⟩
    change (!v 0) = true ↔ ∃ i : Fin 1, v i = false
    simp
  | and k =>
    refine ⟨false, false, fun v => ?_⟩
    simp [acInterpretation_and]
  | or k =>
    refine ⟨true, true, fun v => ?_⟩
    simp [acInterpretation_or]

private lemma line_bound (p : Program acSignature n g) (i : Fin g) :
    (p.lines i).depth p.wireDepths ≤ p.depths i := by
  induction p with
  | empty => exact i.elim0
  | @gate g p l ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Program.lines_gate_last, Program.depths_gate_last]
      simp only [Line.depth, Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc, le_refl]
    · rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc]
      simpa only [Line.depth, Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc] using ih j

private def value (C : Circuit acSignature n 1) (u : Wire n C.size) (x : Fin n → Bool) :=
  C.program.trace acInterpretation x u

private lemma depth_zero (u : Wire n C.size) (hu : C.program.wireDepths u ≤ 0) :
    ∃ i, u = .input i := by
  cases u with
  | input i => exact ⟨i, rfl⟩
  | gate j =>
    have hp := ((C.program.lines j).depth_pos _).trans_le (line_bound C.program j)
    exact (not_lt_of_ge hu hp).elim

private lemma children (hC : Allowed C) (u : Wire n C.size) (hu : C.program.wireDepths u ≤ d + 1) :
    ∃ (a b : Bool) (T : Finset (Wire n C.size)),
      (∀ t ∈ T, C.program.wireDepths t ≤ d) ∧
      ∀ x, value C u x = b ↔ ∃ t ∈ T, value C t x = a := by
  classical
  cases u with
  | input i => exact ⟨true, true, {.input i}, by simp, fun _ => by simp⟩
  | gate j =>
    let l := C.program.lines j
    obtain ⟨b, a, h⟩ := op_side l.op (hC j)
    refine ⟨a, b, univ.image l.wires, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact (l.depth_le_add_one_iff _).mp ((line_bound _ j).trans hu) i
    · intro x
      change C.program.eval acInterpretation x j = b ↔ _
      rw [← Program.lines_eval, Line.eval, h]
      simp only [mem_image, mem_univ, true_and, exists_exists_eq_and, Function.comp_apply]
      rfl

private def Ready (C : Circuit acSignature n 1) (V : Finset (Fin n → Bool)) (d w : ℕ) :=
  ∀ u, C.program.wireDepths u ≤ d → Easy V (value C u) w

private lemma initial (C : Circuit acSignature n 1) (V : Finset (Fin n → Bool)) :
    Ready C V 0 1 := by
  intro u hu b x _ hb
  obtain ⟨i, rfl⟩ := depth_zero u hu
  exact ⟨{i}, by simp, fun y _ hy => (hy i (by simp)).trans hb⟩

private lemma next_side {V : Finset (Fin n → Bool)} (hC : Allowed C) (h : Ready C V d w)
    (u : Wire n C.size) (hu : C.program.wireDepths u ≤ d + 1) :
    ∃ b, Side V (value C u) w b := by
  obtain ⟨a, b, T, ht, he⟩ := children hC u hu
  refine ⟨b, fun x hx hb => ?_⟩
  obtain ⟨t, hm, ha⟩ := (he x).mp hb
  obtain ⟨A, hc, hA⟩ := h t (ht t hm) a x hx ha
  exact ⟨A, hc, fun y hy hy' => (he y).mpr ⟨t, hm, hA y hy hy'⟩⟩

private lemma literals (a b : Bool) (T : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (h : ∀ x, f x = b ↔ ∃ i ∈ T, x i = a) : Cover f univ (n + 1) := by
  cases b with
  | true =>
    refine ⟨T.image (fun i => {(i.val, a)}), card_image_le.trans ?_, ?_, ?_⟩
    · exact (card_le_univ T).trans (by simp)
    · intro t ht l hl
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      rw [mem_singleton.mp hl]
      exact i.isLt
    · intro x
      have ht (i : Fin n) : Term.Satisfies x {(i.val, a)} ↔ x i = a := by
        simp only [Term.Satisfies, mem_singleton, forall_eq,
          Cslib.Logic.LegacyPL.CNFLiteral.Satisfies]
      simp only [DNF.Satisfies, mem_image, exists_exists_and_eq_and, ht, mem_univ, true_and, h]
  | false =>
    refine ⟨{T.image fun i => (i.val, !a)}, by simp, ?_, ?_⟩
    · intro t ht l hl
      rw [mem_singleton.mp ht] at hl
      obtain ⟨i, _, rfl⟩ := mem_image.mp hl
      exact i.isLt
    · intro x
      have he := not_congr (h fun i => x i)
      simp only [Bool.not_eq_false] at he
      simp only [DNF.Satisfies, mem_singleton, exists_eq_left, mem_univ, true_and, he]
      cases a <;> simp [Term.Satisfies, Cslib.Logic.LegacyPL.CNFLiteral.Satisfies]

/-- An allowed circuit on `n` inputs of depth at most one has an equivalent DNF on the
same variables with at most `n + 1` terms. -/
theorem cover_one (hC : Allowed C) (hd : C.depth ≤ 1) :
    Cover (fun x => C.eval acInterpretation x 0) univ (n + 1) := by
  classical
  obtain ⟨a, b, T, ht, he⟩ := children (d := 0) hC (C.outputs 0)
    ((C.outputDepths_le_depth 0).trans hd)
  apply literals a b (univ.filter fun i => Wire.input i ∈ T)
  intro x
  rw [show C.eval acInterpretation x 0 = value C (C.outputs 0) x from rfl, he]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨i, rfl⟩ := depth_zero u (ht _ hu)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hu⟩, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨.input i, (mem_filter.mp hi).2, he⟩

private lemma last_level {U : Finset (Fin n)} {x : Fin n → Bool}
    (hC : Allowed C) (hd : C.depth ≤ d + 1) (hw : 0 < w) (hr : 0 < r)
    (hu : #U = 2 ^ 33 * w * r) (h : Ready C (cube U x) d w) :
    Cover (value C (C.outputs 0)) (cube U x) (2 ^ (#U - r) * 2) := by
  apply switch (k := 0) (L := 1) (fun _ _ => value C (C.outputs 0)) hw hu
  · exact fun _ _ => next_side hC h _ ((C.outputDepths_le_depth 0).trans hd)
  intro T y _ _ he
  apply cover_constant
  intro z hz
  obtain ⟨A, hc, ha⟩ := he 0 (by omega) 0 _ y self_mem_cube rfl
  have ha' : A = ∅ := card_eq_zero.mp (by omega)
  exact ha z hz (by simp [ha'])

private lemma layer {V : Finset (Fin n → Bool)} {b : ℕ}
    (hC : Allowed C) (h : Ready C V d w) (hs : n + C.size ≤ 2 * b * 2 ^ k) :
    ∃ F : ℕ → Fin (2 ^ k) → (Fin n → Bool) → Bool,
      (∀ j i, ∃ c, Side V (F j i) w c) ∧
      ∀ W, (∀ j < 2 * b, ∀ i, Easy W (F j i) k) → Ready C W (d + 1) k := by
  let e := Fintype.equivFinOfCardEq (Wire.card (inputCount := n) (gateCount := C.size))
  let fn (u : Wire n C.size) :=
    if C.program.wireDepths u ≤ d + 1 then value C u else fun _ => false
  let lookup (l : ℕ) := if hl : l < n + C.size then fn (e.symm ⟨l, hl⟩) else fun _ => false
  refine ⟨fun j i => lookup (j * 2 ^ k + i.val), ?_, ?_⟩
  · intro j i
    have hc : ∃ c, Side V (fun _ => false) w c := ⟨true, fun _ _ he => by contradiction⟩
    change ∃ c, Side V (lookup (j * 2 ^ k + i.val)) w c
    unfold lookup
    split
    · unfold fn
      split
      · exact next_side hC h _ (by assumption)
      · exact hc
    · exact hc
  · intro W he u hu
    let l := (e u).val
    have hk : 0 < 2 ^ k := by positivity
    have hj : l / 2 ^ k < 2 * b := (Nat.div_lt_iff_lt_mul hk).mpr ((e u).isLt.trans_le hs)
    have hg := he (l / 2 ^ k) hj ⟨l % 2 ^ k, Nat.mod_lt _ hk⟩
    have hl : l / 2 ^ k * 2 ^ k + l % 2 ^ k = l := by
      rw [mul_comm, add_comm, Nat.mod_add_div]
    change Easy W (lookup (l / 2 ^ k * 2 ^ k + l % 2 ^ k)) k at hg
    rw [hl] at hg
    simpa [lookup, l, (e u).isLt, fn, hu] using hg

private lemma iterate {t : ℕ} (hC : Allowed C) (hk : 0 < k) (hr : 0 < r)
    (hs : n + C.size ≤ 2 * r * 2 ^ k) (hd : C.depth ≤ d + (t + 1))
    (hw : 0 < w) {U : Finset (Fin n)} {x : Fin n → Bool}
    (hu : #U = 2 ^ 33 * w * ((2 ^ 33 * k) ^ t * r)) (h : Ready C (cube U x) d w) :
    Cover (value C (C.outputs 0)) (cube U x) (2 ^ (#U - r) * (t + 2)) := by
  induction t generalizing d w U x with
  | zero =>
    rw [pow_zero, one_mul] at hu
    exact last_level hC hd hw hr hu h
  | succ t ih =>
    let b := (2 ^ 33 * k) ^ (t + 1) * r
    have hb : r ≤ b := Nat.le_mul_of_pos_left _ (by positivity)
    have hbU : b ≤ #U := by rw [hu]; exact Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨F, hF, he⟩ := layer (b := b) hC h (hs.trans (by gcongr))
    have step : Cover (value C (C.outputs 0)) (cube U x)
        (2 ^ (#U - b) * (2 ^ (b - r) * (t + 2) + 1)) := by
      apply switch F hw hu hF
      intro T y ht _ hready
      have hT : #T = 2 ^ 33 * k * ((2 ^ 33 * k) ^ t * r) := by
        rw [ht, pow_succ', mul_assoc]
      rw [← show #T = b from ht]
      exact ih (d := d + 1) (by omega) hk hT (he _ hready)
    apply step.mono
    rw [mul_add, mul_one, ← mul_assoc, ← pow_add, show #U - b + (b - r) = #U - r by omega,
      show t.succ + 2 = (t + 2) + 1 by omega, mul_add _ (t + 2) 1, mul_one]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _

/-- Let `C` be an allowed circuit on `n` inputs of depth at most `t + 1`. Suppose `k > 0`,
`2^33 * ((2^33 * k)^t * r) ≤ n` and, if `r > 0`, `n + C.size ≤ 2 * r * 2^k`. Then `C` has
an equivalent DNF on the same variables with at most `2 ^ (n - r) * (t + 2)` terms. -/
theorem cover_levels {t : ℕ} (hC : Allowed C) (hd : C.depth ≤ t + 1) (hk : 0 < k)
    (hn : 2 ^ 33 * ((2 ^ 33 * k) ^ t * r) ≤ n)
    (hs : 0 < r → n + C.size ≤ 2 * r * 2 ^ k) :
    Cover (fun x => C.eval acInterpretation x 0) univ (2 ^ (n - r) * (t + 2)) := by
  by_cases hr : 0 < r
  · let N := 2 ^ 33 * ((2 ^ 33 * k) ^ t * r)
    have hrN : r ≤ N := (Nat.le_mul_of_pos_left _
      (by positivity : 0 < (2 ^ 33 * k) ^ t)).trans (Nat.le_mul_of_pos_left _ (by decide))
    have he : cube univ (fun _ : Fin n => false) = univ := by ext; simp
    rw [← he, show n - r = n - N + (N - r) by omega, pow_add, mul_assoc]
    have hall : #(univ : Finset (Fin n)) = n := by simp
    have hN : N ≤ #(univ : Finset (Fin n)) := hall.symm ▸ hn
    have hb := cover_dimension (f := value C (C.outputs 0)) (x := fun _ => false)
      (L := 2 ^ (N - r) * (t + 2)) hN
    rw [hall] at hb
    apply hb
    intro T y ht _
    rw [← ht]
    exact iterate (d := 0) hC hk hr (hs hr) (by omega) (by decide : 0 < 1)
      (by rw [ht, mul_one]) (initial _ _)
  · have ht := cover_table (value C (C.outputs 0)) univ (fun _ => false)
    rw [show cube univ (fun _ : Fin n => false) = univ by ext; simp, card_univ,
      Fintype.card_fin] at ht
    exact ht.mono (by rw [show n - r = n by omega]; exact Nat.le_mul_of_pos_right _ (by omega))

end Cslib.Complexity.Classes.SmallDNF
