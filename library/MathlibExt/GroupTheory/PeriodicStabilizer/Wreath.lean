/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Short reduced words in finite groups without involutions

In the regular wreath product with a cyclic group of order thirteen,
send one chosen generator to a shift and the remaining generators to
functions. Reading a word in one coordinate deletes the chosen generator
and indexes every other letter by the current position. In a reduced
word, a consecutive run of the deleted generator has constant sign.
At length at most twelve, a nonempty run cannot return to the same
position, so the new word is reduced. This gives induction on length.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open FreeGroup RegularWreathProduct

variable {G Q X : Type} [Group G] [Group Q]

/-- If neither group has an involution, their regular wreath product
has none either. -/
theorem wreath_square (left : ∀ x : G, x * x = 1 → x = 1)
    (right : ∀ x : Q, x * x = 1 → x = 1) (x : G ≀ᵣ Q) (h : x * x = 1) : x = 1 := by
  have e := right x.right (congrArg RegularWreathProduct.right h)
  have eq := congrArg RegularWreathProduct.left h
  refine RegularWreathProduct.ext ?_ e
  funext a
  apply left
  simpa [e] using congrFun eq a

/-- Every nonempty reduced word of length at most `n` over any alphabet has an
assignment in `G` with nonidentity product. The assignment can depend on the word.
-/
def Separates (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ (X : Type) (l : List (X × Bool)), l ≠ [] → l.length ≤ n → IsReduced l →
    ∃ f : X → G, Lift.aux f l ≠ 1

private abbrev Z := Multiplicative (ZMod 13)

private def step (b : Bool) : Z := cond b (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹

private theorem move {n : ℕ} (b : Bool) (pos : n ≠ 0) (lim : n ≤ 12) : step b ^ n ≠ 1 := by
  have test : ∀ b, ∀ k : Fin 13, k.val ≠ 0 → step b ^ k.val ≠ 1 := by decide
  exact test b ⟨n, by omega⟩ pos

private theorem prefix_run (a : X) (l : List (X × Bool)) (red : IsReduced l) :
    ∃ (n : ℕ) (b : Bool) (u : List (X × Bool)), l = List.replicate n (a, b) ++ u ∧
      ∀ x c v, u = (x, c) :: v → x ≠ a := by
  induction l with
  | nil => exact ⟨0, true, [], rfl, by simp⟩
  | cons d l ih =>
    obtain ⟨x, c⟩ := d
    by_cases e : x = a
    · subst x
      obtain ⟨_ | n, b, u, rfl, h⟩ := ih red.tail
      · exact ⟨1, c, _, rfl, h⟩
      rw [List.replicate_succ, List.cons_append] at red
      have eq : c = b := (isReduced_cons_cons.mp red).1 rfl
      exact ⟨n + 2, b, u, by simp [eq, List.replicate_succ], h⟩
    exact ⟨0, c, (x, c) :: l, rfl, by
      rintro y s v eq
      exact (Prod.mk.inj (List.cons.inj eq).1).1 ▸ e⟩

variable [DecidableEq X]

private def scan (a : X) (p : Z) : List (X × Bool) → List ((Z × X) × Bool)
  | [] => []
  | (x, b) :: l =>
    if x = a then scan a ((step b)⁻¹ * p) l else ((p, x), b) :: scan a p l

private theorem scan_le (a : X) (p : Z) (l : List (X × Bool)) :
    (scan a p l).length ≤ l.length := by
  induction l generalizing p with
  | nil => simp [scan]
  | cons d l ih =>
    obtain ⟨x, b⟩ := d
    rw [scan, List.length_cons]
    split
    · exact (ih _).trans (Nat.le_succ _)
    exact Nat.succ_le_succ (ih _)

private theorem scan_run (a : X) (p : Z) (n : ℕ) (b : Bool) (l : List (X × Bool)) :
    scan a p (List.replicate n (a, b) ++ l) = scan a ((step b ^ n)⁻¹ * p) l := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, scan, ih, pow_succ', mul_assoc]

private theorem scan_first (a : X) (p : Z) {l : List (X × Bool)} (red : IsReduced l)
    (len : l.length ≤ 12) {x : X} {b : Bool} {u}
    (eq : scan a p l = ((p, x), b) :: u) : ∃ v, l = (x, b) :: v := by
  obtain ⟨n, c, _ | ⟨⟨y, d⟩, v⟩, rfl, h⟩ := prefix_run a l red
  · rw [scan_run, scan] at eq
    contradiction
  rw [scan_run, scan, ite_eq_right (h _ _ _ rfl)] at eq
  obtain ⟨e, hd⟩ := Prod.mk.inj (List.cons.inj eq).1
  obtain ⟨ep, hy⟩ := Prod.mk.inj e
  have zero : n = 0 := by
    by_contra ne
    have le : n ≤ 12 := by
      simp only [List.length_append, List.length_replicate] at len
      omega
    exact move c ne le (inv_eq_one.mp (mul_right_cancel (ep.trans (one_mul _).symm)))
  exact ⟨v, by simp [zero, hy, hd]⟩

private theorem scan_reduced (a : X) (p : Z) (l : List (X × Bool))
    (red : IsReduced l) (len : l.length ≤ 12) : IsReduced (scan a p l) := by
  induction l generalizing p with
  | nil => simp [scan]
  | cons d l ih =>
    obtain ⟨x, b⟩ := d
    have le : l.length ≤ 12 := (Nat.le_succ _).trans len
    rw [scan]
    split
    · exact ih _ red.tail le
    have h := ih p red.tail le
    cases e : scan a p l with
    | nil => exact IsReduced.singleton
    | cons d u =>
      obtain ⟨⟨q, y⟩, c⟩ := d
      refine isReduced_cons_cons.mpr ⟨?_, e ▸ h⟩
      intro eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (p, x) = (q, y) from eq)
      obtain ⟨v, rfl⟩ := scan_first a _ red.tail le e
      exact (isReduced_cons_cons.mp red).1 rfl

private def assign (a : X) (f : Z × X → G) (x : X) : G ≀ᵣ Z :=
  if x = a then inl (step true) else ⟨fun p => f (p, x), 1⟩

private theorem scan_eval (a : X) (f : Z × X → G) (p : Z) (l : List (X × Bool)) :
    (Lift.aux (assign a f) l).left p = Lift.aux f (scan a p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨x, b⟩ := d
    by_cases e : x = a
    · subst x
      have r := ih ((step b)⁻¹ * p)
      cases b <;> simpa [Lift.aux, scan, assign, step, Pi.mul_apply] using r
    have r := ih p
    cases b <;> simpa [Lift.aux, scan, assign, step, e, Pi.mul_apply] using r

private theorem grow {n : ℕ} (bound : n + 1 ≤ 12) (h : Separates G n) :
    Separates (G ≀ᵣ Z) (n + 1) := by
  classical
  rintro X (_ | ⟨⟨a, b⟩, l⟩) ne len red
  · exact (ne rfl).elim
  by_cases empty : scan a 1 ((a, b) :: l) = []
  · obtain ⟨m, c, u, eq, next⟩ := prefix_run a _ red
    rw [eq, scan_run] at empty
    cases u with
    | cons d u =>
      obtain ⟨x, i⟩ := d
      rw [scan, ite_eq_right (next _ _ _ rfl)] at empty
      contradiction
    | nil =>
      rw [List.append_nil] at eq
      rw [eq, List.length_replicate] at len
      have pos : m ≠ 0 := fun e => by simp [e] at eq
      refine ⟨fun _ => inl (step true), ?_⟩
      rw [eq, Lift.aux, List.map_replicate, List.prod_replicate]
      intro bad
      have r := congrArg (rightHom : G ≀ᵣ Z →* Z) bad
      rw [map_pow] at r
      apply move c pos (len.trans bound)
      cases c <;> simpa [step] using r
  have le : (scan a 1 ((a, b) :: l)).length ≤ n := by
    rw [scan, ite_eq_left rfl]
    exact (scan_le _ _ _).trans (Nat.le_of_succ_le_succ len)
  obtain ⟨f, hf⟩ := h _ _ empty le (scan_reduced a 1 _ red (len.trans bound))
  exact ⟨assign a f, fun e => hf (by rw [← scan_eval, e]; rfl)⟩

/-- For lengths up to twelve there is a finite group with no nonidentity
square root of one separating all nonempty reduced words at those lengths
over arbitrary alphabets. The assignment can depend on the word. -/
theorem short_separation (n : ℕ) (bound : n ≤ 12) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), (∀ x : G, x * x = 1 → x = 1) ∧ Separates G n := by
  have odd : ∀ x : Z, x * x = 1 → x = 1 := by decide
  induction n with
  | zero =>
    refine ⟨Z, inferInstance, inferInstance, odd, ?_⟩
    intro X l ne len _
    simp_all
  | succ n ih =>
    obtain ⟨G, _, _, sq, h⟩ := ih (by omega)
    exact ⟨G ≀ᵣ Z, inferInstance, inferInstance, wreath_square sq odd, grow bound h⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
