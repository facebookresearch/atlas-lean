/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # A two-symbol single-tape copier with a stationary middle gap -/

@[expose] public section
namespace UnaryCopyGap

/-- **Finite controls of the two-symbol copier.**
The initial sweep finds the right edge of the input. Each iteration erases one input tally
temporarily, crosses the middle blank, appends a tally to the copy, comes back to the hole,
restores the input tally and proceeds to its left neighbor. The final sweep locates the gap.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.9, p. 155,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the finite
program supplied here for the exercise's two-symbol tape. -/
inductive Phase where
  | init | check | middle | append | crossBack | restore | finish | halt
  deriving Repr, DecidableEq

private def code : Phase → Bool → Phase × Bool × Int
  | .init,true => (.init,true,1) | .init,false => (.check,false,-1)
  | .check,true => (.middle,false,1) | .check,false => (.finish,false,1)
  | .middle,true => (.middle,true,1) | .middle,false => (.append,false,1)
  | .append,true => (.append,true,1) | .append,false => (.crossBack,true,-1)
  | .crossBack,true => (.crossBack,true,-1) | .crossBack,false => (.restore,false,-1)
  | .restore,true => (.restore,true,-1) | .restore,false => (.check,true,-1)
  | .finish,true => (.finish,true,1) | .finish,false => (.halt,false,0)
  | .halt,b => (.halt,b,0)

/-- **One physical tape transition.**
A configuration contains a phase, an integer head position and a Boolean tape. True is the
only tally and false is the blank. Each tick reads and writes only the scanned cell and
moves at most one position; the halting phase is absorbing.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.9, p. 155,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This table realizes
the required single-tape interface with no auxiliary tape marks. -/
@[no_expose] def tick (x : Phase × Int × (Int → Bool)) : Phase × Int × (Int → Bool) :=
  let (q,b,d) := code x.1 (x.2.2 x.2.1)
  (q,x.2.1+d,Function.update x.2.2 x.2.1 b)

private abbrev reaches := Relation.ReflTransGen (fun x y => tick x = y)
private theorem go (p q : Phase) (i d : Int) (t : Int → Bool) (b v : Bool)
    (h : t i = b) (c : code p b = (q, v, d)) :
    reaches (p,i,t) (q,i + d,Function.update t i v) := .single (by simp [tick,h,c])
private theorem pass (p q : Phase) (i d : Int) (t : Int → Bool) (b : Bool)
    (h : t i = b) (c : code p b = (q, b, d)) : reaches (p,i,t) (q,i + d,t) := by
  simpa [←h] using go p q i d t b b h c

private theorem sweep (p : Phase) (t : Int → Bool) (i d : Int) (k : Nat)
    (act : code p true = (p, true, d)) (h : ∀ j : Nat, j < k → t (i + j*d) = true) :
    reaches (p,i,t) (p,i+k*d,t) := by
  induction k with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero]; exact .refl
  | succ k ih =>
    have a := ih (fun j hj => h j (by omega))
    have z := pass p p (i+k*d) d t true (h k (by omega)) act
    convert a.trans z using 2; push_cast; ring_nf

private def tape (n k j : Int) := decide ((0 ≤ j ∧ j < n) ∨ (n < j ∧ j ≤ n+k))

private theorem copy_one (n k : Nat) (hk : k < n) :
    let i : Int := (n:Int)-k-1
    reaches (.check,i,tape n k) (.check,i-1,tape n (k+1)) := by
  intro i; let t := tape n k; let u := Function.update t i false
  let e : Int := (n:Int)+k+1; let v := Function.update u e true
  have here : t i = true := by simp [t,tape,i]; omega
  have first : reaches (.check,i,t) (.middle,i+1,u) := go _ _ _ _ _ _ _ here rfl
  have a : reaches (.middle,i+1,u) (.middle,n,u) := by
    convert sweep .middle u (i+1) 1 k rfl ?_ using 2 <;> (dsimp [i]; ring_nf)
    intro j hj; simp [u,Function.update,t,tape,i]; omega
  have gap : u n = false := by simp [u,Function.update,t,tape,i]
  have b := pass .middle .append n 1 u false gap rfl
  have c : reaches (.append,(n:Int)+1,u) (.append,e,u) := by
    convert sweep .append u ((n:Int)+1) 1 k rfl ?_ using 2 <;> try (dsimp [e]; ring_nf)
    intro j hj; simp [u,Function.update,t,tape,i]; omega
  have endBlank : u e = false := by simp [u,Function.update,t,tape,e,i]; omega
  have d : reaches (.append,e,u) (.crossBack,e-1,v) := go _ _ _ (-1) _ _ _ endBlank rfl
  have f : reaches (.crossBack,e-1,v) (.crossBack,n,v) := by
    convert sweep .crossBack v (e-1) (-1) k rfl ?_ using 2 <;> (dsimp [e]; ring_nf)
    intro j h; simp [v,u,Function.update,t,tape,e,i]; omega
  have gap' : v n = false := by simp [v,Function.update,e,gap]; omega
  have g := pass .crossBack .restore n (-1) v false gap' rfl
  have z : reaches (.restore,(n:Int)-1,v) (.restore,i,v) := by
    convert sweep .restore v ((n:Int)-1) (-1) k rfl ?_ using 2 <;> try (dsimp [i]; ring_nf)
    intro j h; simp [v,u,Function.update,t,tape,e,i]; omega
  have hole : v i = false := by simp [v,u,Function.update,e,i]; omega
  have last := go .restore .check i (-1) v false true hole rfl
  have eq : Function.update v i true = tape n (k+1) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp [v,u,t,Function.update,tape,i,e]; omega
  rw [eq] at last
  exact first.trans (a.trans (b.trans (c.trans (d.trans (f.trans (g.trans (z.trans last)))))))

/-- **An actual unary tape is copied and the head stops on the single middle blank.**
Initially the only tallies occupy positions zero through $n-1$, with the head at zero. For
every natural $n$, finitely many physical transitions leave tallies exactly on those same
positions and on $n+1$ through $2n$. The halted head is at $n$, on a blank. For empty input
the final tape is still all blank and the head returns to zero.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.9, p. 155,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The requested
input/output layouts are those of the exercise. The two-symbol transition table and its
correctness proof are supplied here. -/
theorem copies (n : Nat) : Relation.ReflTransGen (fun x y => tick x = y)
    (.init,0,fun j => decide (0 ≤ j ∧ j < (n:Int)))
    (.halt,(n:Int),fun j => decide ((0 ≤ j ∧ j < (n:Int)) ∨ ((n:Int) < j ∧ j ≤ 2*n))) := by
  have rounds (k : Nat) (h : k ≤ n) :
      reaches (.check,(n:Int)-1,tape n 0) (.check,(n:Int)-k-1,tape n k) := by
    induction k with
    | zero => simp only [Nat.cast_zero,sub_zero]; exact .refl
    | succ k ih =>
      have z := (ih (by omega)).trans (copy_one n k (by omega))
      convert z using 2; push_cast; ring_nf
  have init := sweep .init (tape n 0) 0 1 n rfl (by intro j hj; simp [tape]; omega)
  have mid := pass .init .check n (-1) (tape n 0) false (by simp [tape]) rfl
  have r := rounds n le_rfl
  have f := pass .check .finish (-1) 1 (tape n n) false (by simp [tape]) rfl
  have endScan := sweep .finish (tape n n) 0 1 n rfl (by intro j hj; simp [tape]; omega)
  have stop := pass .finish .halt n 0 (tape n n) false (by simp [tape]) rfl
  simp only [Int.sub_self,Int.zero_sub,Int.reduceNeg,Int.add_zero,neg_add_cancel,
    Int.mul_one,Int.zero_add] at init r f endScan stop
  have beginEq : tape n 0 = fun j => decide (0 ≤ j ∧ j < (n:Int)) := by
    funext j; simp [tape]
  have endEq : tape n n = fun j => decide ((0 ≤ j ∧ j < (n:Int)) ∨ ((n:Int)<j ∧ j≤2*n)) := by
    funext j; simp [tape,two_mul]
  rw [←beginEq,←endEq]; exact init.trans (mid.trans (r.trans (f.trans (endScan.trans stop))))

end UnaryCopyGap
