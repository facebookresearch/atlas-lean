/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignedWordPacking

/-!
# Coding runs as individual letters
-/

@[expose] public section

set_option autoImplicit false

namespace SignedWordSystem.Run

variable {A : Type}

abbrev R (A : Type) := Word (A × ℕ)

def tok (x : A × Bool) (n : ℕ) : (A × ℕ) × Bool := ((x.1,n),x.2)

def inv (x : A × Bool) : A × Bool := (x.1,!x.2)

theorem inv_inj : Function.Injective (inv (A := A)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [inv] using h

inductive Glue : R A → R A → R A → Prop where
  | nilL (r) : Glue [] r r
  | nilR (l) : Glue l [] l
  | apart (l r x y n m) (h : x ≠ y) :
      Glue (l ++ [tok x n]) (tok y m :: r) (l ++ tok x n :: tok y m :: r)
  | join (l r x n m) : Glue (l ++ [tok x n]) (tok x m :: r) (l ++ tok x (n+m) :: r)

open FreeGroup

theorem Glue.rev {u v w : R A} (h : Glue u v w) :
    Glue (invRev v) (invRev u) (invRev w) := by
  cases h with
  | nilL => exact .nilR _
  | nilR => exact .nilL _
  | apart l r x y n m h =>
    simpa only [invRev_cons,invRev_append,List.append_assoc,List.cons_append,List.nil_append,
      show invRev [tok x n] = [tok (inv x) n] from rfl,
      show invRev [tok y m] = [tok (inv y) m] from rfl] using
        Glue.apart (invRev r) (invRev l) (inv y) (inv x) m n (fun he => h (inv_inj he.symm))
  | join l r x n m =>
    simpa only [invRev_cons,invRev_append,List.append_assoc,List.singleton_append, Nat.add_comm m n,
      show ∀ k, invRev [tok x k] = [tok (inv x) k] from fun _ => rfl] using
        Glue.join (invRev r) (invRev l) (inv x) m n

variable [DecidableEq A]

def push (x : A × Bool) : R A → R A
  | [] => [tok x 1]
  | ((a,n),b) :: w => if x = (a,b) then tok x (n+1) :: w else tok x 1 :: tok (a,b) n :: w

theorem push_tok (x y : A × Bool) (n : ℕ) (w : R A) : push x (tok y n :: w) =
    if x = y then tok x (n+1) :: w else tok x 1 :: tok y n :: w := by
  cases y; rfl

theorem push_app (x : A × Bool) (a : (A × ℕ) × Bool) (l r : R A) :
    push x ((a :: l) ++ r) = push x (a :: l) ++ r := by
  obtain ⟨⟨a,n⟩,b⟩ := a
  simp only [List.cons_append,push]; split <;> rfl

theorem Glue.push_left {u v w : R A} (h : Glue u v w) (z : A × Bool) :
    Glue (push z u) v (push z w) := by
  cases h with
  | nilR => exact .nilR _
  | nilL v =>
    cases v with
    | nil => exact .nilR _
    | cons a v =>
      obtain ⟨⟨a,n⟩,b⟩ := a
      by_cases h : z = (a,b)
      · subst z
        rw [push,push,ite_eq_left rfl,Nat.add_comm n 1]
        exact .join [] v (a,b) 1 n
      · rw [push,push,ite_eq_right h]
        exact .apart [] v z (a,b) 1 n h
  | apart l r x y n m h =>
    cases l with
    | cons a l => rw [push_app,push_app]; exact .apart _ r x y n m h
    | nil =>
      rw [List.nil_append,List.nil_append,push_tok,push_tok]
      by_cases hz : z = x
      · subst z; rw [ite_eq_left rfl,ite_eq_left rfl]; exact .apart [] r x y (n+1) m h
      · rw [ite_eq_right hz,ite_eq_right hz]; exact .apart [tok z 1] r x y n m h
  | join l r x n m =>
    cases l with
    | cons a l => rw [push_app,push_app]; exact .join _ r x n m
    | nil =>
      rw [List.nil_append,List.nil_append,push_tok,push_tok]
      by_cases hz : z = x
      · subst z; rw [ite_eq_left rfl,ite_eq_left rfl, Nat.add_right_comm n m 1]
        exact .join [] r x (n+1) m
      · rw [ite_eq_right hz,ite_eq_right hz]; exact .join [tok z 1] r x n m

theorem Glue.single {u v w : R A} (h : Glue u v w) {z : A × Bool} (hu : u = [tok z 1]) :
    w = push z v := by
  cases h with
  | nilL => contradiction
  | nilR => exact hu
  | apart l r x y n m h =>
    obtain ⟨rfl,he⟩ := List.append_singleton_inj.mp
      (show l ++ [tok x n] = [] ++ [tok z 1] from hu)
    obtain ⟨rfl,rfl⟩ : x = z ∧ n = 1 := by
      obtain ⟨a,b⟩ := x; obtain ⟨c,d⟩ := z; simpa [tok,and_assoc,and_comm,and_left_comm] using he
    rw [push_tok,ite_eq_right h]; rfl
  | join l r x n m =>
    obtain ⟨rfl,he⟩ := List.append_singleton_inj.mp
      (show l ++ [tok x n] = [] ++ [tok z 1] from hu)
    obtain ⟨rfl,rfl⟩ : x = z ∧ n = 1 := by
      obtain ⟨a,b⟩ := x; obtain ⟨c,d⟩ := z; simpa [tok,and_assoc,and_comm,and_left_comm] using he
    rw [push_tok,ite_eq_left rfl,Nat.add_comm 1 m]; rfl

def code (w : Word A) : R A := w.foldr push []

theorem glue (u v : Word A) : Glue (code u) (code v) (code (u ++ v)) := by
  induction u with
  | nil => exact .nilL _
  | cons a u ih => exact ih.push_left a

theorem reverse (u : Word A) : code (invRev u) = invRev (code u) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have h := (glue u [a]).rev.single (z := inv a) rfl
    rw [invRev_append,h,← ih]
    rfl

theorem length_le (u : Word A) : (code u).length ≤ u.length := by
  induction u with
  | nil => exact le_rfl
  | cons x u ih =>
    change (push x (code u)).length ≤ _
    cases h : code u with
    | nil => simp [push]
    | cons a w =>
      obtain ⟨⟨a,n⟩,b⟩ := a
      rw [h,List.length_cons] at ih
      simp only [push,List.length_cons]; split <;> simp only [List.length_cons] <;> omega

theorem head (x : A × Bool) (u : Word A) : ∃ n w, code (x :: u) = tok x n :: w := by
  change ∃ n w, push x (code u) = _
  cases code u with
  | nil => exact ⟨1,[],rfl⟩
  | cons a v =>
    obtain ⟨⟨a,n⟩,b⟩ := a
    rw [push]; split <;> exact ⟨_,_,rfl⟩

theorem sep (u : Word A) (hu : IsReduced u) :
    (code u).IsChain (fun x y => x.1.1 ≠ y.1.1) := by
  induction u with
  | nil => exact List.isChain_nil
  | cons x u ih =>
    cases u with
    | nil => exact List.isChain_singleton _
    | cons y u =>
      obtain ⟨hxy,hu⟩ := isReduced_cons_cons.mp hu
      specialize ih hu
      obtain ⟨n,w,hw⟩ := head y u
      change (push x (code (y :: u))).IsChain _
      rw [hw,push_tok]
      rw [hw] at ih
      split
      · rename_i he
        subst x
        cases w with
        | nil => exact List.isChain_singleton _
        | cons => exact List.isChain_cons_cons.mpr (List.isChain_cons_cons.mp ih)
      · rename_i he
        exact List.isChain_cons_cons.mpr ⟨fun h => he (Prod.ext h (hxy h)),ih⟩

def decode (f : ℕ → ℕ) (a : A × ℕ) : Word A := List.replicate (f a.2) (a.1,true)

omit [DecidableEq A] in
theorem decode_tok (f : ℕ → ℕ) (x : A × Bool) (n : ℕ) :
    expand (decode f) [tok x n] = List.replicate (f n) x := by
  obtain ⟨a,_|_⟩ := x <;> simp [expand, orient, decode, tok, invRev]

theorem junction (u v : Word A) : Junction decode (code u) (code v) (code (u ++ v)) := by
  generalize h : code (u ++ v) = w
  have hgl := glue u v
  rw [h] at hgl
  generalize code u = s, code v = t at hgl ⊢
  cases hgl with
  | nilL => exact .inl rfl
  | nilR => exact .inl (List.append_nil _).symm
  | apart => exact .inl (by simp)
  | join l r x n m =>
    refine .inr ⟨l,tok x n,tok x m,r,tok x (n+m),[n,m,n+m],rfl,rfl,rfl,le_rfl,?_⟩
    intro f hf
    rw [show [tok x n,tok x m] = [tok x n] ++ [tok x m] from rfl,expand_append,
      decode_tok,decode_tok,decode_tok,hf.2 n (by simp) m (by simp) (by simp),List.replicate_add]

def packing (A : Type) [DecidableEq A] : Packing A (A × ℕ) where
  code := code
  decode := decode
  empty := rfl
  len := length_le
  rev := reverse
  atom := fun x f hf => by
    change expand (decode f) [tok x 1] = [x]
    rw [decode_tok,hf]; rfl
  join := junction

end SignedWordSystem.Run
