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
open Finset Set Real
open scoped BigOperators

/-- **Two scenarios certify the minimax constant prediction under squared loss.**
There is at least one scenario, and each of finitely many scenarios gives a response mean and
a nonnegative variance. The least worst-case mean squared error of a constant equals the largest
variance attainable by mixing two scenarios, including singleton mixtures. There is a pair of
scenarios and a mixing weight attaining this largest variance whose mixture mean is the unique
minimax constant: moving it increases worst risk by at least the squared move.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.13, p. 27, gives the variance identity. The
least-favorable pair and the minimax constant predictor for finitely many mean-variance
scenarios are proved here. -/
theorem pair_certified_constant_prediction {I : Type*} [Fintype I] [Nonempty I]
    (m v : I → ℝ) (pv : ∀ i, 0 ≤ v i) :
    let r := fun i (x : ℝ) => v i+(x-m i)^2
    let W := fun x => univ.sup' univ_nonempty (fun i => r i x)
    let b := fun i j (t : ℝ) => (1-t)*m i+t*m j
    let V := fun i j (t : ℝ) => (1-t)*v i+t*v j+t*(1-t)*(m i-m j)^2
    ∃ i j t,t∈Set.Icc (0:ℝ) 1 ∧ W (b i j t)=V i j t ∧ 0≤V i j t ∧
      (∀ l k s,s∈Set.Icc (0:ℝ) 1 → V l k s≤V i j t) ∧
      ∀ x,W (b i j t)+(x-b i j t)^2≤W x ∧ (W x=W (b i j t) ↔ x=b i j t) := by
  classical
  intro r W b V
  have id i j t x : (1-t)*r i x+t*r j x=V i j t+(x-b i j t)^2 := by dsimp [r,V,b]; ring
  have lower i j t (h : t∈Set.Icc (0:ℝ) 1) x : V i j t+(x-b i j t)^2≤W x := by
    rw [←id]; have a := mul_le_mul_of_nonneg_left (le_sup' (fun i => r i x) (mem_univ i))
      (sub_nonneg.mpr h.2)
    have c := mul_le_mul_of_nonneg_left (le_sup' (fun i => r i x) (mem_univ j)) h.1
    change _≤(1-t)*W x at a; change _≤t*W x at c; linarith only [a,c]
  have pair (z : I × I) : ∃ t∈Set.Icc (0:ℝ) 1,
      max (r z.1 (b z.1 z.2 t)) (r z.2 (b z.1 z.2 t))=V z.1 z.2 t := by
    obtain ⟨i,j⟩ := z; change ∃ t∈Set.Icc (0:ℝ) 1,max (r i (b i j t)) (r j (b i j t))=V i j t
    by_cases e : r j (m i)≤v i
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩; simpa [b,V,r] using e
    by_cases f : r i (m j)≤v j
    · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩; simpa [b,V,r] using f
    let g := fun t => r j (b i j t)-r i (b i j t)
    have l : g 0≥0 := by dsimp [g,b,r] at *; simp at *; linarith
    have u : g 1≤0 := by dsimp [g,b,r] at *; simp at *; linarith
    have cont : Continuous g := by dsimp [g,b,r]; fun_prop
    obtain ⟨t,h,z⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn
      (show (0:ℝ)∈Set.Icc (g 1) (g 0) from ⟨u,l⟩)
    have same := sub_eq_zero.mp z; change r j (b i j t)=r i (b i j t) at same
    have eq := id i j t (b i j t); rw [same,sub_self] at eq
    exact ⟨t,h,by rw [same,max_self]; linarith only [eq]⟩
  choose t valid cert using pair
  let val := fun z : I × I => V z.1 z.2 (t z)
  obtain ⟨p,_,big⟩ := univ.exists_max_image val univ_nonempty
  let R := val p
  have feasible i j : ∃ x : ℝ,r i x≤R ∧ r j x≤R := by
    have h := (cert (i,j)).trans_le (big (i,j) (mem_univ _)); exact ⟨_,max_le_iff.mp h⟩
  have vr i : v i≤R := by
    obtain ⟨x,h,_⟩ := feasible i i; exact (le_add_of_nonneg_right (sq_nonneg (x-m i))).trans h
  let rad := fun i => sqrt (R-v i)
  have interval i x : r i x≤R ↔ x∈Set.Icc (m i-rad i) (m i+rad i) := by
    have sqr : (rad i)^2=R-v i := sq_sqrt (sub_nonneg.mpr (vr i))
    dsimp only [r]
    have iffSq : v i+(x-m i)^2≤R ↔ (x-m i)^2≤(rad i)^2 := by
      rw [sqr]; constructor <;> intro h <;> linarith
    rw [iffSq,sq_le_sq,abs_of_nonneg (sqrt_nonneg _),abs_le]
    constructor <;> rintro ⟨h,q⟩ <;> exact ⟨by linarith,by linarith⟩
  obtain ⟨k,_,top⟩ := univ.exists_max_image (fun i => m i-rad i) univ_nonempty
  let x := m k-rad k; have all i : r i x≤R := by
    obtain ⟨u,l,h⟩ := feasible k i
    exact (interval _ _).mpr ⟨top i (mem_univ _),
      ((interval _ _).mp l).1.trans ((interval _ _).mp h).2⟩
  have wx : W x≤R := sup'_le _ _ (fun i _ => all i)
  have eq : x=b p.1 p.2 (t p) := by
    have le := lower p.1 p.2 (t p) (valid p) x; change R+_≤W x at le
    nlinarith only [le,wx,sq_nonneg (x-b p.1 p.2 (t p))]
  have out : W (b p.1 p.2 (t p))=R := by
    rw [←eq]; have le := lower p.1 p.2 (t p) (valid p) x
    change R+_≤W x at le
    exact le_antisymm wx ((le_add_of_nonneg_right (sq_nonneg _)).trans le)
  refine ⟨p.1,p.2,t p,valid p,out,(pv k).trans (vr k),?_,?_⟩
  · intro l j s hs; have le := lower l j s hs x
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le.trans wx)
  · intro z; have le := lower p.1 p.2 (t p) (valid p) z; rw [out]; refine ⟨le,⟨?_,?_⟩⟩
    · intro h; change R+_≤W z at le; nlinarith only [h,le,sq_nonneg (z-b p.1 p.2 (t p))]
    · rintro rfl; exact out

end MathlibExt.Probability
