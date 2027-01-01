/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Function

/-- **Two circular folds identify all positive histograms exactly at gcd one or two.**
Write the two reflections of the integer cycle of period $n>0$ as $x\mapsto-x$ and
$x\mapsto k-x$ (the algebraic equivalences also allow $n=0$). Each view reports the sum
of a label weight and its reflection (twice
the weight at fixed labels). Both folded histograms are indexed by the same known cycle
labels; no paired samples are needed. Two periodic histograms have the same readings exactly
when their difference is odd and periodic with period $\gcd(n,k)$. On a finite cycle,
every positive histogram is identifiable precisely when that gcd divides two. When it
does not, reflection gives distinct positive aliases with the same total weight, so
normalization does not resolve them.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.56, p. 228, introduces characters on residues modulo an
integer of at least two. The exact ambiguity of two separately observed reflection-folded cyclic
histograms is proved here. -/
theorem two_axis_circle_folds (n k : ℕ) :
    let d : ℤ := Nat.gcd n k
    let obs := fun (p : ℤ → ℝ) (a x : ℤ) => p x+p (a-x)
    let same := fun p q => obs p 0=obs q 0 ∧ obs p k=obs q k
    (∀ p q : ℤ → ℝ,Periodic p (n:ℤ) → Periodic q (n:ℤ) →
      (same p q ↔ (∀ x,p (-x)-q (-x)= -(p x-q x)) ∧ Periodic (fun x => p x-q x) d)) ∧
      ((∀ p q : ℤ → ℝ,Periodic p (n:ℤ) → Periodic q (n:ℤ) → (∀ x,0<p x) → (∀ x,0<q x) →
        same p q → p=q) ↔ d∣(2:ℤ)) := by
  intro d obs same
  have nd : d∣(n:ℤ) := by dsimp only [d]; exact_mod_cast Nat.gcd_dvd_left n k
  have kd : d∣(k:ℤ) := by dsimp only [d]; exact_mod_cast Nat.gcd_dvd_right n k
  have scale {f : ℤ → ℝ} (h : Periodic f d) {z : ℤ} (div : d∣z) : Periodic f z := by
    obtain ⟨t,rfl⟩ := div; simpa only [Int.cast_id,mul_comm d t] using h.int_mul t
  have cls p q (pn : Periodic p (n:ℤ)) (qn : Periodic q (n:ℤ)) : same p q ↔
      (∀ x,p (-x)-q (-x)= -(p x-q x)) ∧ Periodic (fun x => p x-q x) d := by
    let f := fun x => p x-q x
    have per : Periodic f (n:ℤ) := fun x => by dsimp only [f]; rw [pn x,qn x]
    constructor
    · rintro ⟨a,b⟩; have odd x : f (-x)= -f x := by
        have z := congrFun a x; dsimp only [obs,f] at z ⊢; rw [zero_sub] at z; linarith only [z]
      have step : Periodic f (k:ℤ) := by
        intro x; have z := congrFun b (-x); dsimp only [obs] at z
        rw [sub_neg_eq_add,add_comm (k:ℤ) x] at z; have v := odd x
        dsimp only [f] at v ⊢; linarith only [v,z]
      refine ⟨odd,?_⟩; change Periodic f (Nat.gcd n k:ℤ)
      rw [Nat.gcd_eq_gcd_ab,mul_comm (n:ℤ),mul_comm (k:ℤ)]
      exact (per.int_mul _).add_period (step.int_mul _)
    · rintro ⟨odd,pd⟩; have step := scale pd kd
      constructor <;> funext x <;> dsimp only [obs]
      · rw [zero_sub]; linarith only [odd x]
      · have v := step (-x); dsimp only at v
        rw [show -x+(k:ℤ)=k-x by ring] at v; linarith only [v,odd x]
  refine ⟨cls,⟨fun uniq => ?_,?_⟩⟩
  · by_contra bad
    let p := fun x : ℤ => if d∣x-1 then (2:ℝ) else 1
    let q := fun x : ℤ => p (-x)
    have per : Periodic p d := by
      intro x; dsimp only [p]; rw [show x+d-1=(x-1)+d by ring]; simp
    have qr : Periodic q d := by intro x; dsimp only [q]; rw [neg_add,←sub_eq_add_neg,per.sub_eq]
    have odd x : p (-x)-q (-x)= -(p x-q x) := by simp [q]
    have diff : Periodic (fun x => p x-q x) d := fun x => by dsimp only; rw [per x,qr x]
    have same' := (cls _ _ (scale per nd) (scale qr nd)).mpr ⟨odd,diff⟩
    have equal := uniq p q (scale per nd) (scale qr nd)
      (fun x => by dsimp [p]; split_ifs <;> norm_num)
      (fun x => by dsimp [q,p]; split_ifs <;> norm_num) same'
    have e := congrFun equal 1; have v : ¬d∣(-1:ℤ)-1 := by simpa using bad
    norm_num [p,q,v,bad] at e
  · intro div p q pn qn _ _ o; obtain ⟨odd,pd⟩ := (cls _ _ pn qn).mp o
    funext x; have h := (scale pd (dvd_mul_of_dvd_left div x)) (-x)
    rw [show -x+2*x=x by ring] at h; linarith only [odd x,h]

end MathlibExt.Probability
