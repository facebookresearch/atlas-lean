/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Enforcing balanced decoding has an exact positive price for an unknown ternary rotation.**
Three labels have known masses $a>b>c>0$ summing to one. A channel either keeps every label
or advances every label by one cyclically. One randomized decoder serves both possibilities;
score its smaller success probability. Requiring it to preserve uniform input makes the best
guarantee $1/2$. Without that restriction the best guarantee is
$a+\max(b^2/(a+b),bc/(b+c))>1/2$. Thus even a lottery over permutations is strictly worse
than unrestricted decoding. The formula includes the tie $b^2=ac$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.19, p. 465, poses communication over a compound channel.
Proved here: the exact balance price for the one-use cyclic uncertainty model.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cyclic_decoder_balance_price (a b c : ℝ) (cp : 0 < c) (cb : c < b) (ba : b < a)
    (unit : a + b + c = 1) :
    let M := a+max (b^2/(a+b)) (b*c/(b+c))
    let ok := fun K : Fin 3 → Fin 3 → ℝ => (∀ i j,0≤K i j) ∧ ∀ i,(∑ j,K i j)=1
    let bal := fun K : Fin 3 → Fin 3 → ℝ => ∀ j,(∑ i,K i j)=1
    let W := fun K : Fin 3 → Fin 3 → ℝ => min (a*K 0 0+b*K 1 1+c*K 2 2)
      (a*K 1 0+b*K 2 1+c*K 0 2)
    IsGreatest {v : ℝ | ∃ K,ok K ∧ bal K ∧ v=W K} (1/2) ∧
      IsGreatest {v : ℝ | ∃ K,ok K ∧ v=W K} M ∧ 1/2<M := by
  intro M ok bal W; have bp := cp.trans cb; have ap := bp.trans ba
  let code := fun x y z : ℝ => (![![x,0,1-x],![1-y,y,0],![0,1-z,z]] : Fin 3 → Fin 3 → ℝ)
  have good x y z (u : x∈Set.Icc (0:ℝ) 1) (v : y∈Set.Icc (0:ℝ) 1) (w : z∈Set.Icc (0:ℝ) 1) :
      ok (code x y z) := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [code, *] <;>
        linarith [u.1,u.2,v.1,v.2,w.1,w.2]
    · intro i; fin_cases i <;> simp [code,Fin.sum_univ_three]
  have value x y z : W (code x y z)=min (a*x+b*y+c*z) (a*(1-y)+b*(1-z)+c*(1-x)) := by simp [W,code]
  have balanced : IsGreatest {v : ℝ | ∃ K,ok K ∧ bal K ∧ v=W K} (1/2) := by
    constructor
    · refine ⟨code (1/2) (1/2) (1/2),good _ _ _ (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by constructor <;> norm_num),?_,?_⟩
      · intro j; fin_cases j <;> norm_num [code,Fin.sum_univ_three]
      · rw [value]; have v : a*(1/2)+b*(1/2)+c*(1/2)=1/2 := by linarith only [unit]
        norm_num at v ⊢; rw [v]
    · rintro v ⟨K,⟨nn,_⟩,full,rfl⟩; dsimp only [W]; by_contra! h
      have h' := lt_min_iff.mp h
      have x := full 0; have y := full 1; have z := full 2; simp only [Fin.sum_univ_three] at x y z
      have ux : K 0 0+K 1 0≤1 := by linarith only [x,nn 2 0]
      have uy : K 1 1+K 2 1≤1 := by linarith only [y,nn 0 1]
      have uz : K 2 2+K 0 2≤1 := by linarith only [z,nn 1 2]
      nlinarith only [unit,h'.1,h'.2,mul_le_mul_of_nonneg_left ux ap.le,
        mul_le_mul_of_nonneg_left uy bp.le,mul_le_mul_of_nonneg_left uz cp.le]
  have lo : 1/2<M := by
    have z := le_max_right (b^2/(a+b)) (b*c/(b+c)); have den := add_pos bp cp
    have gap : (a+b*c/(b+c)-1/2)*(2*(b+c))=a*(b+c)-b^2-c^2 := by
      field_simp; linear_combination (b+c)*unit
    have pos : 0<a*(b+c)-b^2-c^2 := by
        nlinarith only [mul_pos bp (sub_pos.mpr ba),
      mul_pos cp (sub_pos.mpr (cb.trans ba))]
    have g := pos_of_mul_pos_left (gap ▸ pos) (by positivity); dsimp only [M]; linarith only [g,z]
  refine ⟨balanced,?_,lo⟩
  have z₀ : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have z₁ : (1:ℝ)∈Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let C := fun x y z : ℝ => a*x+b*y+c*z
  let F := fun x y z : ℝ => a*(1-y)+b*(1-z)+c*(1-x)
  have cap K (h : ok K) : W K≤min (C (K 0 0) (K 1 1) (K 2 2)) (F (K 0 0) (K 1 1) (K 2 2)) := by
    apply min_le_min le_rfl; have u := h.2 0; have v := h.2 1; have w := h.2 2
    simp only [Fin.sum_univ_three] at u v w; dsimp only [F]
    nlinarith only [mul_nonneg ap.le (h.1 1 2),mul_nonneg bp.le (h.1 2 0),
      mul_nonneg cp.le (h.1 0 1),
      congrArg (fun e : ℝ => c*e) u,congrArg (fun e : ℝ => a*e) v,congrArg (fun e : ℝ => b*e) w]
  have xcap K (h : ok K) : K 0 0≤1 := by
    have e := h.2 0; rw [Fin.sum_univ_three] at e; linarith [h.1 0 1,h.1 0 2]
  rcases le_total (a*c) (b^2) with one|two
  · have den := add_pos ap bp; have t : b*c/(b+c)≤b^2/(a+b) := by
      apply (div_le_div_iff₀ (add_pos bp cp) den).mpr
      nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr one)]
    dsimp only [M]; rw [max_eq_left t]; constructor
    · let g := b/(a+b)
      have gp : g∈Set.Icc (0:ℝ) 1 := ⟨(div_pos bp den).le,(div_le_one den).mpr (by linarith)⟩
      refine ⟨_,good _ _ _ z₁ gp z₀,?_⟩; rw [value]; dsimp only [g]
      symm; apply min_eq_iff.mpr; left; constructor
      · field_simp; ring
      · apply le_of_eq; field_simp; ring
    · rintro v ⟨K,h,rfl⟩; apply (cap K h).trans; by_contra! bad
      obtain ⟨f,g⟩ := lt_min_iff.mp bad; dsimp only [C,F] at f g
      have v := add_pos (mul_pos ap (sub_pos.mpr f)) (mul_pos bp (sub_pos.mpr g))
      have c₁ := mul_nonneg (sub_nonneg.mpr (xcap K h)) (by
        nlinarith only [sq_pos_of_pos ap,mul_pos ap (sub_pos.mpr ba),
          mul_pos bp (sub_pos.mpr (cb.trans ba))] : 0≤a*a-b*c)
      have c₂ := mul_nonneg (h.1 2 2) (sub_nonneg.mpr one)
      have ratio := div_mul_cancel₀ (b^2) den.ne'; linarith only [v,c₁,c₂,ratio]
  · have den := add_pos bp cp; have t : b^2/(a+b)≤b*c/(b+c) := by
      apply (div_le_div_iff₀ (add_pos ap bp) den).mpr
      nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr two)]
    dsimp only [M]; rw [max_eq_right t]; constructor
    · let g := b/(b+c)
      have gp : g∈Set.Icc (0:ℝ) 1 := ⟨(div_pos bp den).le,(div_le_one den).mpr (by linarith)⟩
      refine ⟨_,good _ _ _ z₁ z₀ gp,?_⟩; rw [value]; dsimp only [g]
      symm; apply min_eq_iff.mpr; left; constructor
      · field_simp; ring
      · apply le_of_eq; field_simp; ring
    · rintro v ⟨K,h,rfl⟩; apply (cap K h).trans; by_contra! bad
      obtain ⟨f,g⟩ := lt_min_iff.mp bad; dsimp only [C,F] at f g
      have v := add_pos (mul_pos bp (sub_pos.mpr f)) (mul_pos cp (sub_pos.mpr g))
      have c₁ := mul_nonneg (sub_nonneg.mpr (xcap K h)) (by
        nlinarith only [mul_pos bp (sub_pos.mpr ba),
          mul_pos (add_pos bp cp) (sub_pos.mpr cb)] : 0≤a*b-c^2)
      have c₂ := mul_nonneg (h.1 1 1) (sub_nonneg.mpr two)
      have ratio := div_mul_cancel₀ (b*c) den.ne'; linarith only [v,c₁,c₂,ratio]

end InformationTheory
