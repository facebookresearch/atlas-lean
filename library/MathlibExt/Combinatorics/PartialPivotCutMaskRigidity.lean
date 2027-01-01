/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Imperfect column suppression in squared cut contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan evaluates the expected score of a random cut. These
row-pair interaction contrasts and their blind calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PartialPivotCutMaskRigidity
open Finset

/-- **Row interaction before and after an imperfect suppression at a named column.**
For a finite signed bipartite cut table, pin two distinct rows and assign independent fair
signs to all unpinned vertices. The change in the second moment between aligned and opposite
row pins is proportional to the inner product of the two rows. Independently deleting the
entire column $k$ with probability $h_k\in[0,1]$ subtracts just that fraction of its
contribution. The common fixed units of the contrast are omitted. The experiment never
observes a whole-column norm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan uses random vertex signs to score a cut. This pair
interaction and the imperfect column suppression are defined here. -/
def scans {I : Type*} [Fintype I] (w : I → I → ℝ) (h : I → ℝ) (i j k : I) :=
  let v := ∑ l,w i l*w j l
  (v,v-h k*w i k*w j k)

private theorem factor {I : Type*} (x X : I → ℝ) (a b c : I) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (h H : ℝ) (nz : h ≠ 0) (live : ∀ i, x i ≠ 0)
    (obs : ∀ i j, i ≠ j → h * x i * x j = H * X i * X j) :
    ∃ s : ℝ, s ≠ 0 ∧ (∀ i, X i = s * x i) ∧ H * s^2 = h := by
  have eq i j (ne : i≠a) (nj : j≠a) : X i*x j=X j*x i := by
    apply mul_left_cancel₀ (mul_ne_zero nz (live a))
    linear_combination X i*(obs a j (Ne.symm nj))-X j*(obs a i (Ne.symm ne))
  have all : ∀ i, X i*x b=X b*x i := by
    intro i; by_cases atA : i=a
    · subst i; apply mul_left_cancel₀ (mul_ne_zero nz (live c))
      linear_combination X a*(obs b c bc)-X b*(obs a c ac)
    · exact eq i b atA (Ne.symm ab)
  let s := X b/x b; have f i : X i=s*x i := by
    dsimp only [s]; field_simp [live b]; linear_combination all i
  have e := obs a b ab; rw [f a,f b] at e
  have height : H*s^2=h := by
    apply mul_right_cancel₀ (mul_ne_zero (live a) (live b))
    linear_combination -e
  have ns : s≠0 := by intro z; rw [z] at height; simp at height; exact nz height.symm
  exact ⟨s,ns,f,height⟩

/-- **Orthonormal rows collapse independent column calibration errors to one scale.**
The reference table is finite, square and orthogonal with every entry nonzero, and has at least
three rows. Column suppression rates are positive; no orthogonality is assumed for the rival.
All off-diagonal scans agree exactly when each rival column is a signed rescaling of its
reference column, all factors have the same squared magnitude, and each rival suppression rate
compensates that magnitude. Thus a single independently known suppression rate fixes all
magnitudes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan derives a mean cut score from random signs. This inverse
uses second-moment contrasts under partial pivot suppression, not the original mean bound. -/
theorem fibers {I : Type*} [Fintype I] [DecidableEq I] (w W : I → I → ℝ) (h H : I → ℝ)
    (a b c : I) (three : a ≠ b ∧ a ≠ c ∧ b ≠ c) (full : ∀ i j, w i j ≠ 0)
    (prob : ∀ j, 0 < h j ∧ 0 < H j)
    (row : ∀ i j, (∑ k, w i k * w j k) = if i = j then 1 else 0)
    (col : ∀ j k, (∑ i, w i j * w i k) = if j = k then 1 else 0) :
    (∀ i j k,i≠j → scans w h i j k=scans W H i j k) ↔
      ∃ s : I → ℝ,(∀ j,(s j)^2=(s a)^2 ∧ H j*(s j)^2=h j) ∧ ∀ i j,W i j=s j*w i j := by
  classical
  constructor
  · intro obs; have prod i j k (ne : i≠j) : h k*w i k*w j k=H k*W i k*W j k := by
      have e := obs i j k ne; have u := congrArg Prod.fst e; have v := congrArg Prod.snd e
      dsimp only [scans] at u v; linear_combination u-v
    have f k := factor (fun i ↦ w i k) (fun i ↦ W i k) a b c three.1 three.2.1 three.2.2
      (h k) (H k) (prob k).1.ne' (fun i ↦ full i k) (fun i j ne ↦ prod i j k ne)
    choose s _ scale comp using f
    let d := ∑ j,(W a j)^2
    have ortho i : (∑ j,(s j)^2*w a j*w i j)=if a=i then d else 0 := by
      have ex : (∑ j,(s j)^2*w a j*w i j)=∑ j,W a j*W i j := by
        apply sum_congr rfl; intro j _; rw [scale,scale]; ring
      rw [ex]; split_ifs with e
      · subst i; simp [d,pow_two]
      · have z := congrArg Prod.fst (obs a i a e); dsimp only [scans] at z
        rw [←z,row,ite_eq_right e]
    have recover k : (s k)^2=d := by
      let f := fun j i ↦ (s j)^2*w a j*(w i j*w i k)
      have one i : (∑ j,f j i)=(if a=i then d else 0)*w i k := by
        rw [←ortho, sum_mul]; apply sum_congr rfl; intro j _; dsimp only [f]; ring
      have two j : (∑ i,f j i)=(s j)^2*w a j*(if j=k then 1 else 0) := by rw [←col, mul_sum]
      have eq := sum_comm (s:=univ) (t:=univ) (f:=fun i j ↦ f j i)
      simp only [one,two] at eq; simp [ite_mul,mul_ite] at eq
      exact (eq.resolve_right (full a k)).symm
    exact ⟨s,fun j ↦ ⟨(recover j).trans (recover a).symm,comp j⟩,fun i j ↦ scale j i⟩
  · rintro ⟨s,data,form⟩ i j k ne; have z : (∑ l,W i l*W j l)=0 := by
      calc _ = ∑ l,(s a)^2*(w i l*w j l) := by
             apply sum_congr rfl; intro l _; rw [form,form,←(data l).1]; ring
           _ = 0 := by rw [←mul_sum,row,ite_eq_right ne,mul_zero]
    dsimp only [scans]; rw [z,row,ite_eq_right ne,form,form]; apply Prod.ext
    · rfl
    · dsimp only; linear_combination w i k*w j k*(data k).2

end MathlibExt.Combinatorics.PartialPivotCutMaskRigidity
