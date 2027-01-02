/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! # Final mean positions identify a random adjacent-swap sweep -/

@[expose] public section
namespace SweepMean

/-- **A pass visits successive edges once, independently swapping each with its specified rate.**
The result is the mean final coordinate of the tag initially at position $j$ when
the first available edge has left endpoint $a$. Skipped and swapped histories carry
their respective weights. Tags outside both endpoints stay put at that step.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random steps. The
independent adjacent-swap pass is local. Defined here. -/
def mean (a j : Nat) : List ℚ → ℚ
  | [] => j
  | p::ps => (1-p)*mean (a+1) j ps+p*mean (a+1) (if j=a then a+1 else if j=a+1 then a else j) ps

/-- **Only tags strictly to the right of the first cell supply a reported final mean.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
paths. The tagged means are local. Defined here. -/
def report (a : Nat) (ps : List ℚ) := List.ofFn (fun i : Fin ps.length => mean a (a+1+i.val) ps)

/-- **The omitted left-edge mean is recovered by conservation of position sums on the tail.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies weighted choices.
This suffix statistic is local. Defined here. -/
def front (a : Nat) : List ℚ → ℚ
  | [] => a | u::us => a+front (a+1) us-u

/-- **The backwards scan returns the rates or rejects an unattainable mean vector.**
At each edge its right-hand tag must have a reported mean between the left endpoint
and the previously determined mean for a tag starting at the right endpoint in the
tail pass. The latter bound is strictly greater than the former for valid tails.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random branches.
The reconstruction procedure is local. Defined here. -/
def decode (a : Nat) : List ℚ → Option (List ℚ)
  | [] => some []
  | u::us => do
    let ps ← decode (a+1) us
    let v := front (a+1) us
    if (a:ℚ)≤u ∧ u≤v then return (v-u)/(v-a)::ps else none

/-- **Decoding succeeds exactly for the independent swap rates producing the supplied means.**
Every rate may lie anywhere in the closed unit interval. No joint tag readings,
second sweep or final mean for the first tag are needed. The empty pass also fits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random computation
paths. The exact one-pass inverse is local. Proved here. -/
theorem inverse (a : Nat) (us ps : List ℚ) :
    decode a us=some ps ↔ (∀ p ∈ ps,0≤p ∧ p≤1) ∧ report a ps=us := by
  have left (ps : List ℚ) a j (h : j<a) : mean a j ps=j := by
    induction ps generalizing a j with
    | nil => rfl
    | cons p ps ih => simp [mean,h.ne,show j≠a+1 by omega,ih _ j (show j<a+1 by omega)]; ring
  have obs a p ps : report a (p::ps)=((1-p)*mean (a+1) (a+1) ps+p*a)::report (a+1) ps := by
    unfold report; rw [List.ofFn_succ]; congr 1
    · simp [mean,left ps (a+1) a (by omega)]
    · apply congrArg List.ofFn; funext i; simp only [Fin.val_succ];
      rw [show a+1+(i.val+1)=a+1+1+i.val by omega]; rw [mean]
      simp [show a+1+1+i.val≠a by omega,show a+1+1+i.val≠a+1 by omega]; ring
  have val a ps : front a (report a ps)=mean a a ps := by
    induction ps generalizing a with
    | nil => rfl
    | cons p ps ih => rw [obs,front,ih,mean]; simp [left ps (a+1) a (by omega)]; ring
  have lower (a : Nat) (ps : List ℚ) (ok : ∀ p ∈ ps,0≤p ∧ p≤1) : (a:ℚ)≤mean a a ps := by
    induction ps generalizing a with
    | nil => rfl
    | cons p ps ih =>
      have hp := (ok p (by simp)).1; have h := ih (a+1) (fun q m => ok q (by simp [m]))
      rw [mean]; simp [left ps (a+1) a (by omega)]; push_cast at h; nlinarith
  induction us generalizing a ps with
  | nil => cases ps <;> simp [decode,report]
  | cons u us ih =>
    constructor
    · intro d; cases g : decode (a+1) us with
      | none => simp [decode,g] at d
      | some q =>
        obtain ⟨v,hm⟩ := (ih _ _).1 g; have l := lower (a+1) q v
        have eq : front (a+1) us=mean (a+1) (a+1) q := by rw [←hm,val]
        simp only [decode,g,bind,pure,Option.bind] at d; split_ifs at d with range
        · obtain rfl := Option.some.inj d; rw [eq] at *; push_cast at l
          have pos : 0<mean (a+1) (a+1) q-a := by linarith
          refine ⟨List.forall_mem_cons.mpr ⟨⟨div_nonneg (by linarith) pos.le,
            (div_le_one pos).2 (by linarith)⟩,v⟩,?_⟩
          rw [obs,hm]; congr 1; field_simp; ring
    · rintro ⟨ok,rep⟩; cases ps with
      | nil => simp [report] at rep
      | cons p ps =>
        rw [obs] at rep; obtain ⟨rfl,hm⟩ := List.cons.inj rep
        have hp := ok p (by simp); have tail := fun q (m : q ∈ ps) => ok q (by simp [m])
        have gd := (ih (a+1) ps).2 ⟨tail,hm⟩; have l := lower (a+1) ps tail
        simp only [decode,gd,bind,pure,Option.bind]; rw [←hm,val]; push_cast at l
        have pos : 0<mean (a+1) (a+1) ps-a := by linarith
        have bounds : (a:ℚ)≤(1-p)*mean (a+1) (a+1) ps+p*a ∧
            (1-p)*mean (a+1) (a+1) ps+p*a≤mean (a+1) (a+1) ps := by
          constructor <;> nlinarith [mul_nonneg hp.1 pos.le,
            mul_nonneg (sub_nonneg.mpr hp.2) pos.le]
        simp only [ite_eq_left bounds,Option.some.injEq,List.cons.injEq,
          and_true]
        apply (div_eq_iff pos.ne').2; ring

end SweepMean
