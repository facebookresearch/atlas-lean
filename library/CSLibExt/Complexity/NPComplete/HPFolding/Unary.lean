/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic

/-!
# Polynomial-time operations on unary numbers and lists of unary numbers
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

abbrev Bits := List Bool

def ones (n : ℕ) := List.replicate n true

def Unary (f : α → ℕ) : Prop := PolyRaw fun x => ones (f x)

def Lengths (f : α → List ℕ) : Prop := PolyRaw fun x => (f x).map ones

variable {f g : α → ℕ} {l r : α → List ℕ}

theorem Unary.replicate (hf : Unary f) {g : α → β} (hg : PolyRaw g) :
    PolyRaw (fun x => List.replicate (f x) (g x)) := by
  unfold Unary at hf
  apply (hf.listMap (f := fun x _ => g x) (PolyRaw.fst.comp hg)).congr
  intro x
  simp only [List.map_const', ones, List.length_replicate]

theorem Unary.length {h : α → List β} (hh : PolyRaw h) : Unary (fun x => (h x).length) := by
  exact (hh.listMap (f := fun _ _ => true) (PolyRaw.const true)).congr fun x => List.map_const'

theorem Unary.num (hf : Unary f) : PolyRaw f := by
  unfold Unary at hf
  exact (hf.comp PolyRaw.length).congr fun x => List.length_replicate

theorem Unary.C (k : ℕ) : Unary (fun _ : α => k) := PolyRaw.const _

theorem Unary.lift (hf : Unary f) {h : β → α} (hh : PolyRaw h) : Unary (fun x => f (h x)) :=
  hh.comp hf

theorem Unary.add (hf : Unary f) (hg : Unary g) : Unary (fun x => f x + g x) := by
  unfold Unary at *
  exact (hf.append hg).congr fun x => (List.replicate_add ..).symm

theorem Unary.mul (hf : Unary f) (hg : Unary g) : Unary (fun x => f x * g x) := by
  have h := (hf.replicate (show PolyRaw (fun x => ones (g x)) from hg)).comp PolyRaw.flatten
  apply h.congr
  intro x
  change (List.replicate (f x) (ones (g x))).flatten = ones (f x * g x)
  generalize f x = n
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]
    exact (List.replicate_add ..).symm

theorem Unary.bounded (hf : PolyRaw f) (hg : Unary g) (h : ∀ x, f x ≤ g x) : Unary f := by
  have hle : PolyRaw (fun p : α × ℕ => decide (p.2 < f p.1)) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp hf)).comp PolyRaw.natLt
  have hL : PolyRaw (fun x => List.range (g x)) := by
    unfold Unary at hg
    exact (hg.comp PolyRaw.rangeLength).congr fun x => by simp [ones]
  apply (hL.listFlatMap (f := fun x i => if i < f x then [true] else [])
    ((hle.ite (PolyRaw.const [true]) PolyRaw.nil).congr fun p => by simp)).congr
  intro x
  have key (n : ℕ) : ((List.range n).flatMap fun i => if i < f x then [true] else []) =
      ones (min n (f x)) := by
    induction n with
    | zero => simp [ones]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      split_ifs with hn
      · rw [min_eq_left hn.le, min_eq_left hn, ones, ones, List.replicate_add]; rfl
      · rw [min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
  rw [key, min_eq_right (h x)]

theorem Unary.sub (hf : Unary f) (hg : PolyRaw g) : Unary (fun x => f x - g x) :=
  bounded (hf.num.natSub hg) hf (fun _ => Nat.sub_le ..)

theorem Unary.mod (hf : Unary f) (hg : PolyRaw g) : Unary (fun x => f x % g x) :=
  bounded ((hf.num.pair hg).comp BinaryNatArith.natMod_raw) hf (fun _ => Nat.mod_le ..)

theorem Unary.choose {p : α → Prop} [DecidablePred p] (hp : PolyRaw (fun x => decide (p x)))
    (hf : Unary f) (hg : Unary g) : Unary (fun x => if p x then f x else g x) := by
  unfold Unary at *
  exact (hp.ite hf hg).congr fun x => by by_cases h : p x <;> simp [h]

theorem Unary.range (hf : Unary f) : Lengths (fun x => List.range (f x)) := by
  have hl : PolyRaw (fun x => List.range (f x)) := by
    unfold Unary at hf
    exact (hf.comp PolyRaw.rangeLength).congr fun x => by simp [ones]
  have hi : Unary (fun p : α × ℕ => f p.1 - (f p.1 - p.2)) :=
    (hf.lift PolyRaw.fst).sub ((PolyRaw.fst.comp hf.num).natSub PolyRaw.snd)
  apply (hl.listMap (f := fun x i => ones (f x - (f x - i))) hi).congr
  intro x
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [show f x - (f x - i) = i by omega]

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
