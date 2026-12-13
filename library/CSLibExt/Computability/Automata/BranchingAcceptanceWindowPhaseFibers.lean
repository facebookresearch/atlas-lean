/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import CSLibExt.Computability.Automata.PeriodicDfaBlockTollDrift
import Mathlib.Tactic

/-! # Window observations on branching state runs -/

@[expose] public section
namespace WindowPhase
open Finset

/-- **A word consumes a reward at its departure state at every step.**
Rewards can be signed, so this also compares two state markings by taking their
difference. The final state after the last symbol receives no extra charge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The departure tally abbreviates `BlockDrift.toll`. -/
abbrev tally {I A : Type*} (f : I → A → I) (h : I → ℤ) (x : I) : List A → ℤ :=
  BlockDrift.toll { step := f, start := x, accept := ∅ } (fun i _ => h i) x

private theorem tally_nil {I A : Type*} (f : I → A → I) (h : I → ℤ) (x : I) :
    tally f h x [] = 0 := rfl

private theorem tally_cons {I A : Type*} (f : I → A → I) (h : I → ℤ) (x : I) (a : A)
    (w : List A) : tally f h x (a :: w) = h x + tally f h (f x a) w := by
  have start_irrel (y : I) :
      BlockDrift.toll { step := f, start := x, accept := ∅ } (fun i _ => h i) y w =
      BlockDrift.toll { step := f, start := f x a, accept := ∅ } (fun i _ => h i) y w := by
    induction w generalizing y with
    | nil => rfl
    | cons b v ih => simp only [BlockDrift.toll, ih]
  exact congrArg (h x + ·) (start_irrel (f x a))

/-- **Equal-length observations on all branches leave only a periodic phase discrepancy.**
Fix a root from which every state is reachable. A prefix of every length must
reach the root, not necessarily from a fixed initial state. All signed window tallies vanish at two
positive widths exactly when a single zero-sum periodic phase word, of period
their greatest common divisor, gives the discrepancy on every run from the root.
In particular a state reached at different times forces those phases to agree.
This does not require any letter to act by a bijection.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
deterministic runs. The branching phase characterization is local. Proved here. -/
theorem phases {I A : Type*} (f : I → A → I) (letter : A) (root : I) (h : I → ℤ)
    (reach : ∀ x, ∃ w : List A, w.foldl f root = x)
    (pad : ∀ n, ∃ x, ∃ w : List A, w.length = n ∧ w.foldl f x = root) (m n : Nat) (hm : 0 < m) :
    let silent := fun l => ∀ x,∀ w : List A,w.length=l → tally f h x w=0
    let k:=m.gcd n
    (silent m ∧ silent n) ↔ ∃ D : Nat → ℤ,(∀ t,D (t+k)=D t) ∧ (∑ t ∈ range k,D t)=0 ∧
      ∀ w : List A,h (w.foldl f root)=D w.length := by
  intro silent k
  have append x (a b : List A) : tally f h x (a++b)=tally f h x a+tally f h (a.foldl f x) b := by
    induction a generalizing x <;> simp_all [tally_nil, tally_cons, add_assoc]
  have add a b (hb : silent b) : silent (a+b) ↔ silent a := by
    constructor
    · intro both x w len; have z := both x (w++List.replicate b letter) (by simp [len])
      rw [append] at z
      simpa [hb _ _ (List.length_replicate ..)] using z
    · intro ha x w len; rw [←List.take_append_drop a w,append,ha _ _ (by simp [len]),
        hb _ _ (by simp [len])]; simp
  have mult a b (ok : silent b) : silent (b*a) := by
    induction a with | zero => rintro x w len; obtain rfl := List.eq_nil_of_length_eq_zero len; rfl
                     | succ a ih => rw [Nat.mul_succ]; exact (add _ _ ok).2 ih
  have gcd a b (ha : silent a) (hb : silent b) : silent (a.gcd b) := by
    induction a using Nat.strong_induction_on generalizing b with
    | ind a ih => cases a with
      | zero => simpa using hb
      | succ a => rw [Nat.gcd_rec]; apply ih _ (Nat.mod_lt _ (by omega)) _ _ ha
                  apply (add _ _ (mult (b/(a+1)) (a+1) ha)).1; rwa [Nat.mod_add_div]
  have recover : (silent m ∧ silent n) ↔ silent k := by
    constructor; · rintro ⟨a,b⟩; exact gcd _ _ a b
    intro s; obtain ⟨i,hi⟩ := Nat.gcd_dvd_left m n; obtain ⟨j,hj⟩ := Nat.gcd_dvd_right m n
    exact ⟨hi ▸ mult i k s,hj ▸ mult j k s⟩
  rw [recover]; have kp : 0<k := Nat.gcd_pos_of_pos_left _ hm
  have pathSum (D : Nat → ℤ) (eq : ∀ w : List A,h (w.foldl f root)=D w.length) (u w : List A) :
      tally f h (u.foldl f root) w=∑ j ∈ range w.length,D (u.length+j) := by
    induction w generalizing u with
    | nil => simp [tally_nil, tally_cons]
    | cons a w ih =>
      rw [tally_cons,eq,List.length_cons,sum_range_succ']
      have t : tally f h (f (u.foldl f root) a) w=∑ j ∈ range w.length,D (u.length+1+j) := by
        simpa using ih (u++[a])
      rw [t]; simp only [Nat.add_zero]; rw [add_comm]; congr 1; apply sum_congr rfl; intro i _
      congr 1; omega
  constructor
  · intro s
    have jump x (w : List A) (len : w.length=k) : h (w.foldl f x)=h x := by
      rcases w with _|⟨a,w⟩; · simp at len; omega
      have ext := s (f x a) (w++[letter]) (by simpa [Nat.add_comm] using len)
      have base := s x (a::w) len; rw [append] at ext; simp [tally_nil, tally_cons] at ext base ⊢; omega
    have jumps d x (w : List A) (len : w.length=k*d) : h (w.foldl f x)=h x := by
      induction d generalizing x w with
      | zero => simp at len; subst w; rfl
      | succ d ih => have cap : k*d≤w.length := by rw [len,Nat.mul_succ]; omega
                     rw [←List.take_append_drop (k*d) w,List.foldl_append,jump,ih]
                     · simp [List.length_take,cap]
                     · simp [List.length_drop,len,Nat.mul_succ]
    let D := fun t => h ((List.replicate t letter).foldl f root)
    have factor (w : List A) : h (w.foldl f root)=D w.length := by
      obtain ⟨z,u,lu,er⟩ := pad ((k-1)*w.length)
      have len : (k-1)*w.length+w.length=k*w.length := by
        rw [←Nat.succ_mul,show (k-1).succ=k by omega]
      have a:=jumps w.length z (u++w) (by simpa [lu] using len)
      have b:=jumps w.length z (u++List.replicate w.length letter) (by simpa [lu] using len)
      simpa [List.foldl_append,er,D] using a.trans b.symm
    refine ⟨D,?_,?_,factor⟩
    · intro t; dsimp [D]
      rw [List.replicate_add,List.foldl_append,jump _ _ (List.length_replicate ..)]
    · simpa [s _ _ (List.length_replicate ..)] using
        (pathSum D factor [] (List.replicate k letter)).symm
  · rintro ⟨D,per,zero,eq⟩ x w len; obtain ⟨v,rfl⟩ := reach x; rw [pathSum D eq v w,len]
    have shifted t : (∑ j ∈ range k,D (t+j))=0 := by
      induction t with
      | zero => simpa using zero
      | succ t ih =>
        have L:=sum_range_succ' (fun j => D (t+j)) k; rw [sum_range_succ,ih,per] at L
        simp only [Nat.add_zero,zero_add] at L
        convert (by linarith : (∑ j ∈ range k,D (t+(j+1)))=0) using 2; congr 1; omega
    exact shifted _

/-- **One root loop coprime to the measuring width makes even a single panel identifying.**
Assume every state is reachable from the root, the loop is nonempty and the
width is positive. The loop need not repeat a single letter. Repeating it supplies
arbitrarily long prefixes ending at its root. At a coprime width no nonzero
state-reward discrepancy can stay invisible on all branches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
runs of finite words. The root-loop rigidity criterion is local. Proved here. -/
theorem loop {I A : Type*} (f : I → A → I) (letter : A) (root : I) (h : I → ℤ)
    (reach : ∀ x, ∃ w : List A, w.foldl f root = x) (w : List A) (closed : w.foldl f root = root)
    (nonempty : 0 < w.length) (k : Nat) (pos : 0 < k) (cop : k.Coprime w.length)
    (hidden : ∀ x, ∀ v : List A, v.length = k → tally f h x v = 0) : ∀ x,h x=0 := by
  have long n : ∃ p : List A,n≤p.length ∧ p.foldl f root=root := by
    induction n with
    | zero => exact ⟨[],le_rfl,rfl⟩
    | succ n ih => obtain ⟨p,len,run⟩:=ih; exact ⟨p++w,by simp; omega,by simp [run,closed]⟩
  have pad n : ∃ x,∃ p : List A,p.length=n ∧ p.foldl f x=root := by
    obtain ⟨p,len,run⟩:=long n; let j:=p.length-n
    refine ⟨(p.take j).foldl f root,p.drop j,by simp [j]; omega,?_⟩
    rwa [←List.foldl_append,List.take_append_drop]
  obtain ⟨D,period,zero,eq⟩ := (phases f letter root h reach pad k k pos).1 ⟨hidden,hidden⟩
  simp only [Nat.gcd_self] at period zero
  let good := fun d : Nat => ∀ n,D (n+d)=D n
  have both : good w.length := by
    intro n; have a:=eq (w++List.replicate n letter); have b:=eq (List.replicate n letter)
    simpa [List.foldl_append,closed,Nat.add_comm] using a.symm.trans (by simpa [closed] using b)
  have mult v (p : good v) n : good (v*n) := by
    induction n with
    | zero => simp [good]
    | succ n ih => intro i; rw [Nat.mul_succ,←Nat.add_assoc,p,ih]
  have gcd a b (u : good a) (v : good b) : good (a.gcd b) := by
    induction a using Nat.strong_induction_on generalizing b with
    | ind a ih => cases a with
      | zero => simpa using v
      | succ a => rw [Nat.gcd_rec]; refine ih _ (Nat.mod_lt _ (by omega)) _ ?_ u
                  intro i; rw [←mult _ u (b/(a+1)) (i+b%(a+1)),Nat.add_assoc,Nat.mod_add_div,v]
  have step := gcd k w.length period both; rw [cop.gcd_eq_one] at step
  have flat i : D i=D 0 := by induction i with | zero => rfl | succ i ih => exact (step i).trans ih
  have s : (k:ℤ)*D 0=0 := by simpa [flat] using zero
  have z := (mul_eq_zero.mp s).resolve_left (by exact_mod_cast pos.ne' : (k:ℤ)≠0)
  intro x; obtain ⟨v,rfl⟩:=reach x; exact (eq v).trans ((flat _).trans z)

end WindowPhase
