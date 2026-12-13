/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Rooted odd return length gives the sharp log-error price of pair-sign calibration.**
Edges are undirected. A pair reading multiplies two positive site gains, with independent sign
draws at its two ends even on a loop, so its log error is the sum of two site log errors. Compare
two profiles whose log readings differ by at most $e>0$ on every edge. At a root with a shortest
odd closed walk of length $k$, the largest difference of their root log gains is exactly $ke/2$.
This bound is attained by two strictly negative log profiles, hence strictly interior positive
gains. It can grow with the distance to the odd cycle even if every measured edge is precise.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent sign law giving each
measured parity mean. The sharp stability radius for pair-sign calibration is proved here. -/
theorem odd_walk_calibration_radius {I : Type*} (E : I → I → Prop) (sym : ∀ {i j}, E i j → E j i)
    (o : I) (k : ℕ) (e : ℝ) (pe : 0 < e) :
    let W := Nat.rec (motive := fun _ => I → Prop) (fun i => i=o)
      (fun _ prev i => ∃ j,prev j ∧ E j i)
    k%2=1 → W k o → (∀ n<k,n%2=1 → ¬W n o) →
      IsGreatest {r : ℝ | ∃ a b : I → ℝ,(∀ i,a i<0 ∧ b i<0) ∧
        (∀ i j,E i j → |a i+a j-(b i+b j)|≤e) ∧ r=|a o-b o|} (k*e/2) := by
  classical
  intro W odd walk short
  let d := fun i (b : Bool) => Nat.find (show
    ∃ n : ℕ,n=k ∨ (decide (n%2=1)=b ∧ W n i) from ⟨k,Or.inl rfl⟩)
  have prop i b : d i b=k ∨ (decide (d i b%2=1)=b ∧ W (d i b) i) := by
    exact Nat.find_spec (p := fun n => n=k ∨ (decide (n%2=1)=b ∧ W n i)) ⟨k,Or.inl rfl⟩
  have least i b n (ok : n=k ∨ (decide (n%2=1)=b ∧ W n i)) : d i b≤n := by
    dsimp only [d]; exact Nat.find_min' _ ok
  have cap i b : d i b≤k := least _ _ _ (Or.inl rfl)
  have step i j (adj : E i j) b : d j (!b)≤d i b+1 := by
    rcases prop i b with h|⟨par,path⟩
    · rw [h]; exact (cap _ _).trans (Nat.le_succ _)
    · apply least; right; refine ⟨?_,⟨i,path,adj⟩⟩
      cases b <;> simp_all <;> omega
  have first : d o false=0 := Nat.eq_zero_of_le_zero (least _ _ 0 (Or.inr ⟨by decide,rfl⟩))
  have far : d o true=k := le_antisymm (cap ..) (by
    by_contra! lt; rcases prop o true with h|⟨h,w⟩
    · omega
    · exact short _ lt (of_decide_eq_true h) w)
  let f := fun i => ((d i true:ℝ)-(d i false:ℝ))/2
  have bound i j (adj : E i j) : |f i+f j|≤1 := by
    have u : (d i true:ℝ)≤d j false+1 := by exact_mod_cast step j i (sym adj) false
    have v : (d j true:ℝ)≤d i false+1 := by exact_mod_cast step i j adj false
    have U : (d i false:ℝ)≤d j true+1 := by exact_mod_cast step j i (sym adj) true
    have V : (d j false:ℝ)≤d i true+1 := by exact_mod_cast step i j adj true
    rw [abs_le]; dsimp only [f]; constructor <;> linarith only [u,v,U,V]
  constructor
  · let b := fun _ : I => -((k:ℝ)+1)*e
    let a := fun i => b i+e*f i
    refine ⟨a,b,?_,?_,?_⟩
    · intro i; have h : (d i true:ℝ)≤k := by exact_mod_cast cap i true
      have l : 0≤(d i false:ℝ) := Nat.cast_nonneg _
      have neg : f i<(k:ℝ)+1 := by dsimp only [f]; linarith only [h,l,Nat.cast_nonneg (α := ℝ) k]
      dsimp only [a,b]
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_left neg pe],
        mul_neg_of_neg_of_pos (by have := Nat.cast_nonneg (α := ℝ) k; linarith) pe⟩
    · intro i j adj; have id : a i+a j-(b i+b j)=e*(f i+f j) := by dsimp only [a]; ring
      rw [id,abs_mul,abs_of_pos pe]; exact mul_le_of_le_one_right pe.le (bound _ _ adj)
    · dsimp only [a]; rw [add_sub_cancel_left,abs_mul,abs_of_pos pe]
      dsimp only [f]; rw [first,far]; push_cast
      rw [sub_zero,abs_of_nonneg (by positivity : 0≤(k:ℝ)/2)]; ring
  · rintro r ⟨a,b,_,obs,rfl⟩; let v := fun i => a i-b i
    have edge i j (adj : E i j) : |v j+v i|≤e := by
      dsimp only [v]; rw [show a j-b j+(a i-b i)=a i+a j-(b i+b j) by ring]; exact obs i j adj
    have path n i (w : W n i) : |v i-(-1:ℝ)^n*v o|≤n*e := by
      induction n generalizing i with
      | zero => change i=o at w; subst i; simp
      | succ n ih =>
        obtain ⟨j,w,adj⟩ := w; have h := ih j w; rw [pow_succ,Nat.cast_succ]
        rw [show v i-(-1:ℝ)^n*(-1)*v o=(v i+v j)-(v j-(-1:ℝ)^n*v o) by ring]
        exact (abs_sub ..).trans (by linarith only [edge j i adj,h])
    have h := path k o walk; have pow : (-1:ℝ)^k= -1 := by
      have z : Odd k := Nat.odd_iff.mpr odd; exact z.neg_one_pow
    rw [pow,neg_one_mul,sub_neg_eq_add,←two_mul,abs_mul] at h; norm_num at h
    change |v o|≤_; linarith only [h]

end MathlibExt.Probability
