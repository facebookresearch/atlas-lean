/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Counts
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Signed arithmetic by pairs of unary counters

Keep the two parts unnormalized during an arithmetic expression. When emitting a
coordinate, truncated subtraction gives its canonical nonnegative parts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X Y : Type} {c : X → Word} {d : Y → Word} {f g : X → ℤ}

/-- An integer computed as the difference of two available counts. -/
def Signed (c : X → Word) (f : X → ℤ) :=
  ∃ a b : X → ℕ, Counts c a ∧ Counts c b ∧ ∀ x, f x = (a x : ℤ) - b x

/-- Lift a unary count to an integer. -/
theorem Counts.int {a : X → ℕ} (h : Counts c a) : Signed c (fun x => (a x : ℤ)) :=
  ⟨_,_,h,num c 0,by simp⟩

/-- Every constant integer is available. -/
theorem int (c : X → Word) (a : ℤ) : Signed c (fun _ => a) :=
  ⟨_,_,num c a.toNat,num c (-a).toNat,fun _ => (Int.toNat_sub_toNat_neg a).symm⟩

/-- Replace an integer expression by a pointwise equal one. -/
theorem Signed.congr (h : Signed c f) (e : ∀ x, f x = g x) : Signed c g := funext e ▸ h

/-- Transport an integer expression when the old input is recoverable. -/
theorem Signed.pull (h : Signed c f) {u : Y → X} (e : Writes d (fun y => c (u y))) :
    Signed d (fun y => f (u y)) := by
  obtain ⟨_,_,ha,hb,he⟩ := h
  exact ⟨_,_,ha.pull e,hb.pull e,fun y => he (u y)⟩

/-- Add represented integers. -/
theorem Signed.add (h : Signed c f) (k : Signed c g) : Signed c (fun x => f x + g x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h
  obtain ⟨_,_,hu,hv,hk⟩ := k
  exact ⟨_,_,ha.add hu,hb.add hv,fun x => by simp only [he,hk,Nat.cast_add]; ring⟩

/-- Negate a represented integer by swapping its two counters. -/
theorem Signed.neg (h : Signed c f) : Signed c (fun x => -f x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h
  exact ⟨_,_,hb,ha,fun x => by simp only [he,neg_sub]⟩

/-- Subtract represented integers. -/
theorem Signed.sub (h : Signed c f) (k : Signed c g) : Signed c (fun x => f x - g x) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg _ _).symm

/-- Multiply represented integers by distributing the two differences. -/
theorem Signed.mul (h : Signed c f) (k : Signed c g) : Signed c (fun x => f x * g x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h
  obtain ⟨_,_,hu,hv,hk⟩ := k
  exact ⟨_,_,(ha.mul hu).add (hb.mul hv),(ha.mul hv).add (hb.mul hu),
    fun _ => by simp only [he,hk,Nat.cast_add,Nat.cast_mul]; ring⟩

/-- Fixed natural powers of a represented integer. -/
theorem Signed.pow (h : Signed c f) (k : ℕ) : Signed c (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using int c 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

/-- The nonnegative part of a represented integer, by `Int.toNat_sub`. -/
theorem Signed.toNat (h : Signed c f) : Counts c (fun x => (f x).toNat) := by
  obtain ⟨_,_,ha,hb,he⟩ := h
  exact (ha.sub hb).congr fun x => by rw [he,Int.toNat_sub]

/-- Equality test for signed integers. -/
theorem Signed.eq (h : Signed c f) (k : Signed c g) : Checks c (fun x => f x = g x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h.sub k
  exact (ha.eq hb).congr fun x => by
    have hh := he x
    dsimp only at hh ⊢
    omega

/-- Strict comparison of signed integers. -/
theorem Signed.lt (h : Signed c f) (k : Signed c g) : Checks c (fun x => f x < g x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h.sub k
  exact (ha.lt hb).congr fun x => by
    have hh := he x
    dsimp only at hh ⊢
    omega

/-- Select a signed value using an available test. -/
theorem Checks.int {p : X → Prop} [DecidablePred p] (hp : Checks c p) (h : Signed c f)
    (k : Signed c g) : Signed c (fun x => if p x then f x else g x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h
  obtain ⟨_,_,hu,hv,hk⟩ := k
  refine ⟨_,_,hp.count ha hu,hp.count hb hv,?_⟩
  intro x
  by_cases hx : p x <;> simp only [hx,↓reduceIte,he,hk]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
