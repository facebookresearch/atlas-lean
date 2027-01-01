/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Best identification probability with one noisy yes-or-no question.**
Choose one binary question about a finite unknown label. Its answer crosses over with
probability $e\le1/2$. Both question and decision may be randomized. If the two largest
prior masses are $A,B$, the best probability of a correct identification is
$\max(A,(1-e)(A+B))$. The observation helps strictly exactly when $(1-e)B>eA$.
Otherwise always choosing the most probable label is optimal. The optimizing informative
question places the two most probable labels on opposite sides; the assignments of the
other labels do not affect the success of this decision.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 13 (binary questions), and §17.3, p. 347 (optimal decoding).
Proved here: the one-noisy-question optimum for a nonuniform prior and its gain threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem one_question_noisy_identification {I : Type*} [Fintype I]
    (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (a b : I) (ab : a ≠ b) (top : ∀ i, p i ≤ p a)
    (next : ∀ i, i ≠ a → p i ≤ p b) (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let row := fun d : I → ℝ => (∀ i,0≤d i) ∧ (∑ i,d i)=1
    let q := fun (f : I → ℝ) i => e+(1-2*e)*f i
    let P := fun f u v : I → ℝ => ∑ i,p i*((1-q f i)*u i+q f i*v i)
    let S := (1-e)*(p a+p b)
    IsGreatest {z | ∃ f u v,(∀ i,f i ∈ Set.Icc 0 1) ∧ row u ∧ row v ∧ P f u v=z}
      (max (p a) S) ∧ (p a<max (p a) S ↔ e*p a<(1-e)*p b) := by
  classical
  intro row q P S
  let pt := fun (j i : I) => if i=j then (1:ℝ) else 0
  have dist j : row (pt j) := ⟨fun i => by dsimp [pt]; split <;> norm_num,by simp [pt]⟩
  have pair f i j : P f (pt i) (pt j) = p i*(1-q f i)+p j*(q f j) := by
    dsimp only [P,pt]; simp_rw [mul_add,←mul_assoc,sum_add_distrib]; simp
  have best := le_max_left (p a) S; have other := le_max_right (p a) S
  constructor
  · constructor
    · by_cases low : S≤p a
      · rw [max_eq_left low]
        refine ⟨fun _ => 0,pt a,pt a,fun _ => ⟨le_rfl,zero_le_one⟩,dist a,dist a,?_⟩
        rw [pair]; ring
      · rw [max_eq_right (le_of_not_ge low)]; refine ⟨pt b,pt a,pt b,?_,dist a,dist b,?_⟩
        · intro i; dsimp only [pt]; split <;> norm_num [Set.mem_Icc]
        · rw [pair]; simp [q,pt,ab,S]; ring
    · rintro _ ⟨f,u,v,hf,hu,hv,rfl⟩
      have fe i : e ≤ q f i ∧ q f i ≤ 1-e := by
        dsimp only [q]; constructor <;>
          nlinarith only [mul_nonneg (show 0≤1-2*e by linarith only [he.2]) (hf i).1,
          mul_nonneg (show 0≤1-2*e by linarith only [he.2]) (sub_nonneg.mpr (hf i).2)]
      have pure i j : p i*(1-q f i)+p j*q f j ≤ max (p a) S := by
        by_cases eq : i=j
        · subst j; apply le_trans _ best; linarith only [top i]
        · have mass : p i+p j≤p a+p b := by
            by_cases ia : i=a
            · subst i; linarith only [next j (Ne.symm eq)]
            · linarith only [next i ia,top j]
          apply le_trans _ other; dsimp only [S]
          nlinarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left (fe i).1 1) (nn i),
            mul_le_mul_of_nonneg_left (fe j).2 (nn j),
            mul_le_mul_of_nonneg_left mass (show 0≤1-e by linarith only [he.2])]
      have expand (i j : I) : u i*v j*(p i*(1-q f i)+p j*q f j)=
          (p i*((1-q f i)*u i))*v j+u i*(p j*(q f j*v j)) := by ring
      have le := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
        mul_le_mul_of_nonneg_left (pure i j) (mul_nonneg (hu.1 i) (hv.1 j))
      simp_rw [expand,sum_add_distrib,←mul_sum,hv.2,mul_one] at le
      rw [←sum_mul,hu.2,one_mul] at le
      simp only [mul_assoc,←sum_mul,hv.2,one_mul,hu.2,←mul_sum] at le
      dsimp only [P]; simp_rw [mul_add,sum_add_distrib]; exact le
  · rw [lt_max_iff]; dsimp only [S]; constructor <;> intro h
    · rcases h with h|h <;> linarith
    · right; linarith

end InformationTheory
