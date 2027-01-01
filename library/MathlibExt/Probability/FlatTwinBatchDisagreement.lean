/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Flat disagreement across duplicate two-draw batches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent trials. Here a label is
reported for presence in exactly one of two independent batches, regardless of the other labels.
-/

@[expose] public section
namespace MathlibExt.Probability.FlatTwinBatchDisagreement
open Finset

/-- **A named label occurs in just one of two independent batches.**
Each batch consists of two independent draws from the same law. For a label with
probability $p$, one batch misses it with probability $(1-p)^2$.
The two possible directions of disagreement have equal mass; the meter
below uses one direction, or half the probability when both are counted.
A common nonzero gain on every named label does not affect flatness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independent repeated trials. The response
here compares two separate pairs of draws for the same named label. -/
noncomputable def badge (p : ℝ) := (1-p)^2*(1-(1-p)^2)

/-- **A flat two-batch discrepancy histogram has at most one heavy label.**
On a finite roster of size $n\ge4$ assume every named source mass is strictly
between zero and one and their sum is one. Equal disagreement readings on
all names are equivalent to uniform masses or to one heavy name with mass
$(n-2)^2/((n-1)^2+1)$ and every other name of mass $2/((n-1)^2+1)$.
Thus the position of the possible exceptional mass is not determined; all
positions preserve the same reading. This concerns equality across names,
not equality of the raw constant between the uniform and exceptional laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan analyzes iid repetitions. The occupancy
comparison of two batches is used here to classify the complete positive normalized source under
a flat report. -/
theorem classify {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (o : I)
    (interior : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (unit : ∑ i, p i = 1) (many : 4 ≤ Fintype.card I) :
    let n : ℝ := Fintype.card I; let D := (n-1)^2+1
    (∀ i,badge (p i)=badge (p o)) ↔ (∀ i,p i=1/n) ∨
      ∃ j,∀ i,p i=if i=j then (n-2)^2/D else 2/D := by
  classical
  intro n D; have nr : 4≤n := by dsimp [n]; exact_mod_cast many
  have posD : 0<D := by dsimp [D]; positivity
  constructor
  · intro flat
    obtain ⟨j,_,high⟩ := exists_max_image univ p (univ_nonempty_iff.mpr ⟨o⟩)
    obtain ⟨i,_,low⟩ := exists_min_image univ p (univ_nonempty_iff.mpr ⟨o⟩)
    let h := p j; let l := p i
    have sym (x y : ℝ) : badge x-badge y=((1-x)^2-(1-y)^2)*(1-(1-x)^2-(1-y)^2) := by
      unfold badge
      ring
    have pair (a b : I) (ne : p a≠p b) : (1-p a)^2+(1-p b)^2=1 := by
      have e := sym (p a) (p b); rw [flat a,flat b,sub_self] at e
      have nz : (1-p a)^2-(1-p b)^2≠0 := by
        intro z
        apply ne
        nlinarith only [z,(interior a).2,(interior b).2]
      have z := (mul_eq_zero.mp e.symm).resolve_left nz; linarith only [z]
    by_cases eq : h=l
    · left
      have const (k : I) : p k=l := by
        have a := high k (mem_univ _)
        have b := low k (mem_univ _)
        change p k≤h at a
        change l≤p k at b
        linarith
      have z := unit; simp only [const,sum_const,card_univ,nsmul_eq_mul] at z
      intro k
      rw [const]
      apply (eq_div_iff (by linarith only [nr] : n≠0)).mpr
      exact (mul_comm _ _).trans z
    · have hl : l<h := lt_of_le_of_ne (high i (mem_univ _)) (Ne.symm eq)
      have circle : (1-h)^2+(1-l)^2=1 := pair j i eq
      have binary (x : I) : p x=h ∨ p x=l := by
        by_cases e : p x=h
        · exact Or.inl e
        · right; have v := pair j x (Ne.symm e); change (1-h)^2+(1-p x)^2=1 at v
          nlinarith only [circle,v,(interior i).2,(interior x).2,show l=p i by rfl]
      let S := univ.filter (fun x ↦ p x=h); let k : ℕ := S.card; let m : ℕ := Fintype.card I-k
      have km : k+m=Fintype.card I := by dsimp [m,k]; have z := card_le_univ S; omega
      have pj : j∈S := by simp [S,h]
      have ni : i∈Sᶜ := by simpa [S] using Ne.symm eq
      have pk : 0<k := card_pos.mpr ⟨j,pj⟩
      have pm : 0<m := by have z := card_pos.mpr ⟨i,ni⟩; rwa [card_compl] at z
      have counts : ∑ x,p x=(k:ℝ)*h+m*l := by
        have f x : p x=(if x∈S then h else 0)+(if x∈Sᶜ then l else 0) := by
          rcases binary x with a|a <;> simp [S,a,hl.ne]
        have part (A : Finset I) (v : ℝ) : (∑ x : I,if x∈A then v else 0)=(A.card:ℝ)*v := by simp
        simp only [f,sum_add_distrib]; rw [part,part,card_compl]
      have mass : (k:ℝ)*h+m*l=1 := counts.symm.trans unit
      have N : (k:ℝ)+m=n := by dsimp [n]; exact_mod_cast km
      have dot : (k:ℝ)*(1-h)+m*(1-l)=n-1 := by linear_combination N-mass
      have cs : (n-1)^2≤(k:ℝ)^2+(m:ℝ)^2 := by
        rw [←dot]
        nlinarith only [sq_nonneg ((k:ℝ)*(1-l)-m*(1-h)),congrArg (fun v : ℝ ↦
            ((k:ℝ)^2+(m:ℝ)^2)*v) circle]
      have one : k=1 := by
        by_contra neg; have kk : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
        by_cases mm : 2≤m
        · have lm : (2:ℝ)≤m := by exact_mod_cast mm
          nlinarith only [cs,N,mul_nonneg (sub_nonneg.mpr kk) (sub_nonneg.mpr lm),congrArg
              (·^2) N,nr]
        · have m1 : m=1 := by omega
          rw [m1] at mass N; norm_num at mass N
          have k3 : (3:ℝ)≤k := by linarith only [N,nr]
          have ml : l=1-k*h := by linarith only [mass]
          have ph : 0<h := (interior j).1
          have root : ((k:ℝ)^2+1)*h=2 := by
            apply mul_right_cancel₀ ph.ne'; rw [ml] at circle; linear_combination circle
          have large : 2*((k:ℝ)+1)<(k:ℝ)^2+1 := by nlinarith only [sq_nonneg ((k:ℝ)-3),k3]
          nlinarith only [mul_lt_mul_of_pos_right large ph,root,hl,ml]
      have uniq : S={j} := by
        obtain ⟨x,e⟩ := card_eq_one.mp one
        rw [e] at pj ⊢; simp only [mem_singleton] at pj; rw [pj]
      have mN : (m:ℝ)=n-1 := by rw [one] at N; norm_num at N; linarith only [N]
      have H : h=1-(n-1)*l := by rw [one,mN] at mass; norm_num at mass; linarith only [mass]
      have eqL : l*D=2 := by
        apply mul_left_cancel₀ (interior i).1.ne'; change l*(l*D)=l*2
        rw [H] at circle; dsimp [D]; linear_combination circle
      have L := (eq_div_iff posD.ne').mpr eqL
      have A : h=(n-2)^2/D := by
        apply (eq_div_iff posD.ne').mpr
        rw [H]
        dsimp [D] at *
        linear_combination -(n-1)*eqL
      right; refine ⟨j,fun x ↦ ?_⟩; by_cases t : x=j
      · subst x; simp [A,show p j=h by rfl]
      · have notS : x∉S := by rw [uniq]; simpa using t
        have notH : p x≠h := fun e ↦ notS (by simp [S,e]); simp [t,(binary x).resolve_left notH,L]
  · rintro (all|⟨j,all⟩) i
    · rw [all,all]
    · let h := (n-2)^2/D; let l := 2/D
      have circle : (1-h)^2+(1-l)^2=1 := by dsimp only [h,l]; field_simp [posD.ne']; dsimp [D]; ring
      have same : badge h=badge l := by
        unfold badge; have e : 1-(1-h)^2=(1-l)^2 := by linarith only [circle]
        rw [e]; linear_combination (1-l)^2*circle
      rw [all,all]
      change badge (if i=j then h else l)=badge (if o=j then h else l)
      split_ifs <;> first | rfl | exact same | exact same.symm

end MathlibExt.Probability.FlatTwinBatchDisagreement
