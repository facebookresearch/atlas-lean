/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Half the largest Jensen violation is the exact uniform cost of convex repair.**
At counts $0,\ldots,n$ let a real score table be given. For each count, minimize the expected
original score over probability tables with that mean count. These minima form the greatest
minorant satisfying all the discrete Jensen inequalities. Half the largest difference
between the original score and this minorant is the minimum uniform repair radius. Raising
the minorant by that radius gives the pointwise greatest optimal fit, including at endpoints.

Source: M. P. Cullinan, *Piecewise Convex-Concave Approximation in the ℓ∞ Norm*,
arXiv:1007.4518v1, §2.1, Theorem 2, p. 6, and its proof, pp. 7–8, for data at strictly
increasing abscissae (here $0,\ldots,n$): the largest minorant with nonnegative second
differences, raised by half its largest gap to the data, is a best uniform approximation with
nonnegative second differences. -/
theorem count_score_convex_repair {n : ℕ} (f : Fin (n + 1) → ℝ) :
    let E := fun (p h : Fin (n+1) → ℝ) => ∑ i,p i*h i
    let law := fun (j : Fin (n+1)) p => (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ E p (fun k => (k.val:ℝ))=j.val
    let cv := fun h => ∀ j p,law j p → h j≤E p h
    let fit := fun h e => cv h ∧ ∀ j,|h j-f j|≤e
    ∃ g : Fin (n+1) → ℝ,(∀ j,IsLeast {v | ∃ p,law j p ∧ E p f=v} (g j)) ∧
      cv g ∧ (∀ j,g j≤f j) ∧ (∀ h,cv h → (∀ j,h j≤f j) → ∀ j,h j≤g j) ∧
      let e := univ.sup' univ_nonempty (fun j => f j-g j)/2
      fit (fun j => g j+e) e ∧ (∀ h t,fit h t → e≤t) ∧ ∀ h,fit h e → ∀ j,h j≤g j+e := by
  classical
  intro E law cv fit
  have witness j : ∃ p,law j p ∧ ∀ q,law j q → E p f≤E q f := by
    let S := Set.Icc (0 : Fin (n+1) → ℝ) (fun _ => 1) ∩
      {p | (∑ i,p i)=1} ∩ {p | E p (fun k => (k.val:ℝ))=j.val}
    have id p : p∈S ↔ law j p := by
      change (((0≤p ∧ p≤fun _ => 1) ∧ _) ∧ _) ↔ _
      constructor
      · rintro ⟨⟨⟨a,_⟩,b⟩,c⟩; exact ⟨a,b,c⟩
      · rintro ⟨a,b,c⟩; exact ⟨⟨⟨a,fun i => b ▸ single_le_sum (fun i _ => a i) (mem_univ i)⟩,b⟩,c⟩
    have cont (h : Fin (n+1) → ℝ) : Continuous (fun p => E p h) := by dsimp [E]; fun_prop
    have compact : IsCompact S := (isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
        continuous_const)).inter_right (isClosed_eq (cont _) continuous_const)
    let d := fun i => if i=j then (1:ℝ) else 0
    have dOk : law j d := ⟨by intro i; dsimp only [d]; split <;> norm_num,by simp [d],
      by simp [E,d,ite_mul]⟩
    obtain ⟨p,mem,opt⟩ := compact.exists_isMinOn ⟨d,(id d).mpr dOk⟩ (cont f).continuousOn
    exact ⟨p,(id _).mp mem,fun q h => opt ((id _).mpr h)⟩
  choose p ok opt using witness; let g := fun j => E (p j) f
  have rep j : IsLeast {v | ∃ q,law j q ∧ E q f=v} (g j) :=
    ⟨⟨_,ok j,rfl⟩,fun _ ⟨q,h,e⟩ => e ▸ opt j q h⟩
  have mon (q h l : Fin (n+1) → ℝ) (nn : ∀ i,0≤q i) (le : ∀ i,h i≤l i) : E q h≤E q l :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le i) (nn i))
  have convex : cv g := by
    intro j q h; let v := fun k => ∑ i,q i*p i k
    have expan z : E v z=∑ i,q i*E (p i) z := by
      dsimp only [v,E]; simp_rw [sum_mul,mul_assoc,mul_sum]; rw [sum_comm]
    have fv : law j v := by
      refine ⟨fun k => sum_nonneg (fun i _ => mul_nonneg (h.1 i) ((ok i).1 k)),?_,?_⟩
      · have e := expan (fun _ => 1); change (∑ k,v k*1)=_ at e; dsimp only [E] at e
        simpa only [mul_one,(ok _).2.1,h.2.1] using e
      · rw [expan]; simpa only [(ok _).2.2] using h.2.2
    exact (opt j v fv).trans_eq (expan f)
  have minor j : g j≤f j := by
    let d := fun i => if i=j then (1:ℝ) else 0
    have dl : law j d := ⟨by intro i; dsimp only [d]; split <;> norm_num,by simp [d],
      by simp [d,E,ite_mul]⟩
    simpa [d,E,ite_mul] using opt j d dl
  have translate h (v : cv h) (c : ℝ) : cv (fun j => h j+c) := by
    intro j q l; change h j+c≤∑ i,q i*(h i+c)
    simp_rw [mul_add,sum_add_distrib,←sum_mul,l.2.1,one_mul]; linarith only [v j q l]
  have greatest h (v : cv h) (b : ∀ j,h j≤f j) j : h j≤g j := (v j _ (ok j)).trans
    (mon _ _ _ (ok j).1 b)
  refine ⟨g,rep,convex,minor,greatest,?_⟩; intro e
  have bound j : f j-g j≤2*e := by
    dsimp only [e]; linarith only [le_sup' (fun j => f j-g j) (mem_univ j)]
  have cap h t (v : fit h t) j : h j≤g j+t := by
    have h0 := translate h v.1 (-t); have l j := (abs_le.mp (v.2 j)).2
    have le := greatest _ h0 (fun i => by linarith only [l i]) j; linarith only [le]
  refine ⟨⟨translate _ convex e,fun j => abs_le.mpr
    ⟨by linarith only [bound j],by linarith only [minor j]⟩⟩,?_,fun h v j => cap h e v j⟩
  intro h t v; obtain ⟨j,_,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun j => f j-g j)
  dsimp only [e]; rw [eq]; linarith only [cap h t v j,(abs_le.mp (v.2 j)).1]

end MathlibExt.Probability
