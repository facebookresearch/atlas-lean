/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace InformationTheory
namespace PathChannel

private def Step {L : ℕ} (x y : Fin L) : Prop :=
  y.val = x.val ∨ y.val = x.val + 1

private def Plan (L : ℕ) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ T => Fin L × (Fin L → T))

private def Possible {L : ℕ} : (n : ℕ) → Plan L n → (Fin n → Fin L) → Prop :=
  Nat.rec (motive := fun n => Plan L n → (Fin n → Fin L) → Prop) (fun _ _ => True)
    (fun _ rec s y => Step s.1 (y 0) ∧ rec (s.2 (y 0)) (fun i => y i.succ))

private def WithFeedback (L n M : ℕ) : Prop :=
  ∃ (enc : Fin M → Plan L n) (dec : (Fin n → Fin L) → Fin M),
    ∀ m y, Possible n (enc m) y → dec y = m

private def WithoutFeedback (L n M : ℕ) : Prop :=
  ∃ (enc : Fin M → Fin n → Fin L) (dec : (Fin n → Fin L) → Fin M),
    ∀ m y, (∀ i, Step (enc m i) (y i)) → dec y = m

private abbrev blocks (L : ℕ) : ℕ := (L + 1) / 2

private def label {L : ℕ} (x : Fin L) : Fin (blocks L) :=
  ⟨x.val / 2, by
    have hx := x.isLt
    change x.val / 2 < (L + 1) / 2
    omega⟩

-- Within a pair use its larger symbol. For a final singleton use that
-- symbol itself, not a nonexistent successor.
private def representative {L : ℕ} (j : Fin (blocks L)) : Fin L :=
  ⟨min (2 * j.val + 1) (L - 1), by
    have hj : j.val < (L + 1) / 2 := j.isLt
    have hL : 0 < L := by omega
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

private theorem step_representative {L : ℕ} (x : Fin L) :
    Step x (representative (L := L) (label x)) := by
  have hx := x.isLt
  change min (2 * (x.val / 2) + 1) (L - 1) = x.val ∨
    min (2 * (x.val / 2) + 1) (L - 1) = x.val + 1
  rcases le_total (2 * (x.val / 2) + 1) (L - 1) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

-- Walk down the actual feedback tree, recording the labels of the
-- chosen inputs and feeding the representative outputs back to it.
private def labelWord {L : ℕ} :
    (n : ℕ) → Plan L n → Fin n → Fin (blocks L)
  | 0, _ => Fin.elim0
  | n + 1, s =>
    Fin.cons (label s.1)
      (labelWord n (s.2 (representative (L := L) (label s.1))))

private theorem representative_possible {L : ℕ} :
    ∀ (n : ℕ) (s : Plan L n),
      Possible n s (fun i => representative (L := L) (labelWord n s i))
  | 0, _ => trivial
  | n + 1, s => by
    simp only [Possible, labelWord, Fin.cons_zero, Fin.cons_succ]
    exact ⟨step_representative s.1,
      representative_possible n (s.2 (representative (L := L) (label s.1)))⟩

private theorem feedback_upper {L n M : ℕ} (h : WithFeedback L n M) :
    M ≤ blocks L ^ n := by
  classical
  obtain ⟨enc, dec, hd⟩ := h
  let f : Fin M → Fin n → Fin (blocks L) := fun m => labelWord n (enc m)
  let read : (Fin n → Fin (blocks L)) → Fin M :=
    fun u => dec (fun i => representative (L := L) (u i))
  have hread (m : Fin M) : read (f m) = m :=
    hd m _ (representative_possible n (enc m))
  have hinj : Function.Injective f := by
    intro a b hab
    exact (hread a).symm.trans ((congrArg read hab).trans (hread b))
  simpa only [Fintype.card_fin, Fintype.card_fun] using
    Fintype.card_le_of_injective f hinj

-- A feedback encoder can ignore the observed outputs.
private def fixedPlan {L : ℕ} : (n : ℕ) → (Fin n → Fin L) → Plan L n
  | 0, _ => ()
  | n + 1, w => (w 0, fun _ => fixedPlan n (fun i => w i.succ))

private theorem fixed_step {L : ℕ} :
    ∀ (n : ℕ) (w y : Fin n → Fin L),
      Possible n (fixedPlan n w) y → ∀ i, Step (w i) (y i)
  | 0, _, _, _, i => i.elim0
  | n + 1, w, y, h, i =>
    Fin.cases (motive := fun j => Step (w j) (y j)) h.1
      (fun j => fixed_step n (fun k => w k.succ) (fun k => y k.succ) h.2 j) i

private theorem feedback_of_fixed {L n M : ℕ} (h : WithoutFeedback L n M) :
    WithFeedback L n M := by
  obtain ⟨enc, dec, hd⟩ := h
  exact ⟨fun m => fixedPlan n (enc m), dec,
    fun m y hy => hd m y (fixed_step n (enc m) y hy)⟩

private def evenInput {L : ℕ} (j : Fin (blocks L)) : Fin L :=
  ⟨2 * j.val, by
    have hj : j.val < (L + 1) / 2 := j.isLt
    omega⟩

private theorem label_of_even_step {L : ℕ} (j : Fin (blocks L)) (y : Fin L)
    (h : Step (evenInput (L := L) j) y) : label y = j := by
  apply Fin.ext
  change y.val / 2 = j.val
  change y.val = 2 * j.val ∨ y.val = 2 * j.val + 1 at h
  rcases h with h | h <;> omega

private theorem fixed_attains (L n : ℕ) :
    WithoutFeedback L n (blocks L ^ n) := by
  classical
  let e : Fin (blocks L ^ n) ≃ (Fin n → Fin (blocks L)) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨fun m i => evenInput (L := L) (e m i),
    fun y => e.symm (fun i => label (y i)), ?_⟩
  intro m y h
  have he : (fun i => label (y i)) = e m := by
    funext i
    exact label_of_even_step (e m i) (y i) (h i)
  exact (congrArg e.symm he).trans (e.symm_apply_apply m)

end PathChannel

/-- **Zero-error message counts for the noncyclic path channel.**
On the alphabet of $L$ consecutive symbols, an output is the input or its successor
when that successor exists. In $n$ uses the largest number of messages that
can be decoded with zero error is $\lceil L/2\rceil^n$, both with noiseless
causal feedback and with a fixed input word for each message. The formula
includes zero uses (one message); for the empty alphabet at positive
blocklength it gives zero messages.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.36(c), p. 471, asks to show the no-feedback
capacity and asks what the feedback capacity is. The finite-blocklength converse, matching
fixed code, and empty-alphabet convention are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem path_channel_feedback_count (L n : ℕ) :
    let step := fun (x y : Fin L) => y.val = x.val ∨ y.val = x.val + 1
    let plan := Nat.rec (motive := fun _ => Type) Unit (fun _ T => Fin L × (Fin L → T))
    let possible := Nat.rec (motive := fun n => plan n → (Fin n → Fin L) → Prop) (fun _ _ => True)
      (fun _ rec s y => step s.1 (y 0) ∧ rec (s.2 (y 0)) (fun i => y i.succ))
    let feedback := fun M => ∃ (enc : Fin M → plan n) (dec : (Fin n → Fin L) → Fin M),
      ∀ m y, possible n (enc m) y → dec y = m
    let fixed := fun M => ∃ (enc : Fin M → Fin n → Fin L) (dec : (Fin n → Fin L) → Fin M),
      ∀ m y, (∀ i, step (enc m i) (y i)) → dec y = m
    IsGreatest {M : ℕ | feedback M} (((L + 1) / 2) ^ n) ∧
      IsGreatest {M : ℕ | fixed M} (((L + 1) / 2) ^ n) := by
  change IsGreatest {M | PathChannel.WithFeedback L n M} _ ∧
    IsGreatest {M | PathChannel.WithoutFeedback L n M} _
  have hs := PathChannel.fixed_attains L n
  exact ⟨⟨PathChannel.feedback_of_fixed hs, fun _ h => PathChannel.feedback_upper h⟩,
    ⟨hs, fun _ h => PathChannel.feedback_upper (PathChannel.feedback_of_fixed h)⟩⟩

end InformationTheory
