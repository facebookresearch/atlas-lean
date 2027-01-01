/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.Layout
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time operations on encoded binary trees
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DenseSAT
open Construction.Tree

namespace Raw

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def bits (x : α) := (bitEncode x).length

@[simp] theorem bits_nil : bits ([] : List α) = 0 := rfl

@[simp] theorem bits_cons (x : α) (l : List α) : bits (x :: l) = 2 * bits x + 1 + bits l := by
  simp [bits, PolyRaw.encode_cons, length_delimit]

@[simp] theorem bits_pair (a : α) (b : β) : bits (a, b) = 2 * bits a + 1 + bits b := by
  simp [bits, PolyRaw.encode_pair, length_delimit]

@[simp] theorem bits_bool (b : Bool) : bits b = 1 := rfl

@[simp] theorem bits_nat (n : ℕ) : bits n = n.size := BinaryNatEncoding.length_encodeNat n

@[simp] theorem bits_append (l l' : List α) : bits (l ++ l') = bits l + bits l' := by
  simp [bits, PolyRaw.encode_append]

theorem len_le (l : List α) : l.length ≤ bits l := PolyRaw.length_le_encode_list l

theorem fold {f : α × β → α} (hf : PolyRaw f) (weight : α → ℕ)
    (hw : ∀ a, weight a ≤ bits a)
    (hs : ∀ a b, weight (f (a, b)) ≤ weight a + 10 * (bits b + 1) ∧
      bits (f (a, b)) ≤ bits a + 100 * (weight a + bits b + 1)) :
    PolyRaw (fun x : α × List β => x.2.foldl (fun a b => f (a, b)) x.1) := by
  refine PolyRaw.foldl hf (Polynomial.X + Polynomial.C 2000 * Polynomial.X ^ 2) ?_
  intro a bs
  have bound (l : List β) (x : α) :
      bits (l.foldl (fun a b => f (a, b)) x) ≤
        bits x + l.length * (100 * (weight x + 10 * bits l)) := by
    induction l generalizing x with
    | nil => simp
    | cons y l ih =>
      obtain ⟨h₁, h₂⟩ := hs x y
      have hh := Nat.mul_le_mul_left l.length (Nat.mul_le_mul_left 100
        (show weight (f (x, y)) + 10 * bits l ≤ weight x + 10 * bits (y :: l) by
          rw [bits_cons]; omega))
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul l.length]
      apply (ih _).trans
      rw [bits_cons] at *; omega
  change bits _ ≤ Polynomial.eval (bits (a, bs)) _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, bits_pair]
  have h := Nat.mul_le_mul (show bs.length ≤ 2 * bits a + 1 + bits bs by
    have := len_le bs; omega) (show 100 * (weight a + 10 * bits bs) ≤
      2000 * (2 * bits a + 1 + bits bs) by have := hw a; omega)
  apply (bound bs a).trans
  rw [pow_two, ← Nat.mul_assoc 2000]
  rw [Nat.mul_comm (2 * bits a + 1 + bits bs) (2000 * _)] at h
  omega

theorem rev : PolyRaw (fun l : List α => l.reverse) := by
  have hf : PolyRaw (fun x : List α × α => x.2 :: x.1) := PolyRaw.cons PolyRaw.snd PolyRaw.fst
  have h := fold hf (fun _ => 0) (by simp) (by intros; simp only [bits_cons]; omega)
  apply ((PolyRaw.pair PolyRaw.nil PolyRaw.id).comp h).congr
  intro a
  simp

theorem map {l : α → List β} (hl : PolyRaw l) {g : α → β → γ}
    (hg : PolyRaw (fun x : α × β => g x.1 x.2)) : PolyRaw (fun x => (l x).map (g x)) :=
  PolyRaw.listMap (f := g) hl hg

theorem index {l : α → List β} (hl : PolyRaw l) {g : α → β × ℕ → γ}
    (hg : PolyRaw (fun x : α × β × ℕ => g x.1 x.2)) :
    PolyRaw (fun x => (l x).zipIdx.map (g x)) := PolyRaw.listMapIdx (f := g) hl hg

theorem repeats {l : α → List β} (hl : PolyRaw l) (x : γ) :
    PolyRaw (fun a => List.replicate (l a).length x) := by
  refine (map hl (g := fun _ _ => x) (PolyRaw.const _)).congr ?_
  intro a; simp

theorem branch {f g : α → ℕ} {l r : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun x => if f x = g x then l x else r x) :=
  (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natEq) hl hr).congr (by intro x; simp)

theorem head (d : α) : PolyRaw (fun l : List α => l.headD d) := by
  have h := fold (f := fun x : α × α => x.2) PolyRaw.snd (fun _ => 0) (by simp)
    (by intros; dsimp only; omega)
  refine ((PolyRaw.pair (PolyRaw.const d) rev).comp h).congr ?_
  intro l; cases l <;> simp

theorem lookup (d : α) : PolyRaw (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  refine (PolyRaw.dropTakeOne.comp (head d)).congr ?_
  rintro ⟨l, i⟩
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-! ### Decoding -/

abbrev Slot := Bool × Bool
abbrev Line := List Slot
abbrev Form := List Line

def slot : Option Bool → Slot
  | none => (false, false)
  | some b => (true, b)

def form (cs : CNF) : Form := cs.map (List.map slot)

abbrev Parser := Bool × Bool × Line × Form

def parse (x : Parser × Bool) : Parser :=
  if x.1.1 then
    if !x.1.2.1 && !x.2 then (false, false, [], x.1.2.2.2 ++ [x.1.2.2.1])
    else (false, false, x.1.2.2.1 ++ [(x.1.2.1, !x.2)], x.1.2.2.2)
  else (true, x.2, x.1.2.2.1, x.1.2.2.2)

theorem parse_eq (w : List Bool) (c : Clause) (z : Form) :
    (w.foldl (fun s b => parse (s, b)) (false, false, c.reverse.map slot, z)).2.2.2 =
      z ++ form (decodeAux w c) := by
  induction w, c using decodeAux.induct generalizing z with
  | case1 w c ih =>
    change (w.foldl (fun s b => parse (s, b))
      (false, false, [], z ++ [c.reverse.map slot])).2.2.2 = _
    simp only [List.reverse_nil, List.map_nil] at ih
    rw [ih (z ++ [c.reverse.map slot])]
    simp [form, decodeAux]
  | case2 w c ih =>
    rw [decodeAux, ← ih]
    simp [slot, parse]
  | case3 b w c ih =>
    rw [decodeAux, ← ih]
    simp [slot, parse]
  | case4 w c h1 h2 h3 =>
    rw [decodeAux.eq_4 w c h1 h2 h3]
    cases w with
    | nil => simp [form]
    | cons a w =>
      cases w with
      | nil => simp [form, parse]
      | cons b w => cases a <;> cases b <;> simp_all

theorem poly_form : PolyRaw (fun w => form (decodeCNF w)) := by
  have hf : PolyRaw parse := by
    have a : PolyRaw (fun x : Parser × Bool => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
    have b : PolyRaw (fun x : Parser × Bool => x.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
    have c : PolyRaw (fun x : Parser × Bool => x.1.2.2.1) :=
      (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd_fst
    have z : PolyRaw (fun x : Parser × Bool => x.1.2.2.2) :=
      (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd_snd
    have t : PolyRaw (fun x : Parser × Bool => x.2) := PolyRaw.snd
    have nb := PolyRaw.boolOp (fun _ y => !y) t t
    have ff : PolyRaw (fun _ : Parser × Bool => false) := PolyRaw.const _
    exact PolyRaw.ite a (PolyRaw.ite (PolyRaw.boolOp (fun x y => !x && !y) b t)
      (ff.pair (ff.pair (PolyRaw.nil.pair (z.append c.singleton))))
      (ff.pair (ff.pair ((c.append (b.pair nb).singleton).pair z))))
      ((PolyRaw.const true).pair (t.pair (c.pair z)))
  have h := fold hf (fun _ => 0) (by simp) (by
    rintro ⟨a, b, c, z⟩ t
    simp only [parse, bits_pair, bits_bool]
    split_ifs <;> simp <;> omega)
  let init : Parser := (false, false, [], [])
  have hh : PolyRaw (fun w : List Bool => (w.foldl (fun s b => parse (s, b)) init).2.2.2) :=
    (((PolyRaw.const init).pair PolyRaw.id).comp h).comp (PolyRaw.snd.comp PolyRaw.snd_snd)
  exact hh.congr fun w => parse_eq w [] []

theorem poly_occ : PolyRaw (fun p : Line × ℕ × Bool =>
    let x := p.1[p.2.1]?.getD (false, false)
    x.1 && (x.2 == p.2.2)) := by
  have h : PolyRaw (fun p : Line × ℕ × Bool => p.1[p.2.1]?.getD (false, false)) :=
    (PolyRaw.fst.pair PolyRaw.snd_fst).comp (lookup _)
  exact PolyRaw.boolOp (· && ·) (h.comp PolyRaw.fst)
    (PolyRaw.boolOp (· == ·) (h.comp PolyRaw.snd) PolyRaw.snd_snd)

theorem occ_eq (c : Clause) (i : ℕ) (b : Bool) :
    (let x := (c.map slot)[i]?.getD (false, false); x.1 && (x.2 == b)) = occ c i b := by
  rw [List.getElem?_map]
  unfold occ
  cases c[i]? with
  | none => simp
  | some a => cases a <;> simp [slot, Bool.beq_eq_decide_eq]

end Raw
end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction
