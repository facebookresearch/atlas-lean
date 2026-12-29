/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Polynomial Finset
open scoped BigOperators

/-- **A polynomial with endpoint zeros can be realized as a scaled stability gap.**
Up to a positive scalar, the difference of the stability curves of two centered unit-energy
real cube tables on $n$ bits can equal any such nonzero polynomial of degree at most $n$. The
construction uses disjoint Walsh supports, with at most one frequency per degree in their union. The
identity holds at all real rates as a polynomial identity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the noise-stability polynomial in terms of
Fourier level weights. The inverse construction realizing a prescribed nonzero polynomial of
degree at most n vanishing at zero and one, up to a positive scaling, as a difference of two
centered unit-energy stability profiles is proved here. -/
theorem cube_stability_gap_realization {n : ℕ} (P : ℝ[X]) (pn : P.natDegree ≤ n) (nz : P ≠ 0)
    (zero : P.eval 0 = 0) (one : P.eval 1 = 0) :
    ∃ (s : ℝ) (f g : BoolCube n → ℝ), 0<s ∧ (𝔼 x,f x)=0 ∧ (𝔼 x,g x)=0 ∧
      (𝔼 x,f x^2)=1 ∧ (𝔼 x,g x^2)=1 ∧ (∀ S,boolFourierCoeff n f S*boolFourierCoeff n g S=0) ∧
      (∀ S T : Finset (Fin n),S.card=T.card → boolFourierCoeff n f S≠0 ∨ boolFourierCoeff n g S≠0 →
        boolFourierCoeff n f T≠0 ∨ boolFourierCoeff n g T≠0 → S=T) ∧
      ∀ r,boolNoiseStab r f-boolNoiseStab r g=s*P.eval r := by
  classical
  let J := Fin (n+1)
  have existsA (j : J) : ∃ A : Finset (Fin n),A.card=j.val := by
    obtain ⟨A,_,eq⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using Nat.le_of_lt_succ j.isLt)
    exact ⟨A,eq⟩
  choose A size using existsA
  have inj : Function.Injective A := fun i j eq =>
     Fin.ext ((size i).symm.trans ((congrArg card eq).trans (size j)))
  let b := fun j : J => P.coeff j.val
  have eval r : P.eval r=∑ j : J,b j*r^j.val := by
    rw [eval_eq_sum_range' (by omega : P.natDegree<n+1)]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i*r^i) _).symm
  have total : (∑ j,b j)=0 := by simpa [eval] using one
  have bz : b 0=0 := by change P.coeff 0=0; rw [coeff_zero_eq_eval_zero,zero]
  let v := fun (j : J) => max (b j) 0
  let w := fun (j : J) => max (-b j) 0
  have minus j : v j-w j=b j := by
    dsimp only [v,w]; by_cases h : 0≤b j
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right (lt_of_not_ge h).le,max_eq_left (by linarith)]; ring
  let m := ∑ j,v j
  have eqm : (∑ j,w j)=m := by
    have e := total; simp_rw [←minus] at e; rw [sum_sub_distrib] at e
    dsimp only [m]; linarith
  have mp : 0<m := by
    have nonneg : 0≤m := sum_nonneg (fun j _ => le_max_right ..)
    by_contra! h; have z := le_antisymm h nonneg; have zw := eqm.trans z
    have pv := (sum_eq_zero_iff_of_nonneg (fun j _ => (le_max_right (b j) 0))).mp z
    have pw := (sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (-b j) 0)).mp zw
    change ∀ j ∈ univ,v j=0 at pv; change ∀ j ∈ univ,w j=0 at pw
    apply nz; ext i; by_cases small : i<n+1
    · have d := minus (⟨i,small⟩ : J); rw [pv _ (mem_univ _),pw _ (mem_univ _)] at d
      simpa [b] using d.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]
  let degree := fun S : Finset (Fin n) => (⟨S.card,by
    have := card_le_univ S; simpa using Nat.lt_succ_of_le this⟩ : J)
  let label := fun (q : J → ℝ) (S : Finset (Fin n)) =>
    if S=A (degree S) then Real.sqrt (q (degree S)/m) else 0
  let tbl := fun q x => ∑ S,label q S*cubeChi n S x
  have cf q S : boolFourierCoeff n (tbl q) S=label q S := boolFourierCoeff_sum_mul_cubeChi ..
  have atA q j : label q (A j)=Real.sqrt (q j/m) := by dsimp only [label]; simp [degree,size]
  have outside q S (ne : S∉univ.image A) : label q S=0 := by
    dsimp only [label]; split_ifs with h
    · exact (ne (mem_image.mpr ⟨_,mem_univ _,h.symm⟩)).elim
    · rfl
  have stab q (nonneg : ∀ j,0≤q j) r : boolNoiseStab r (tbl q)=(∑ j : J,q j*r^j.val)/m := by
    rw [boolNoiseStab_eq_sum,
      ←sum_subset (subset_univ (univ.image A)) (fun S _ h => by rw [cf,outside q S h]; simp),
      sum_image (f := fun S : Finset (Fin n) => r^S.card*boolFourierCoeff n (tbl q) S^2)
        (fun i _ j _ h => inj h)]
    simp_rw [cf,atA,size,Real.sq_sqrt (div_nonneg (nonneg _) mp.le),sum_div]
    exact sum_congr rfl (fun _ _ => by ring)
  have mean q (qz : q 0=0) : (𝔼 x,tbl q x)=0 := by
    rw [expect_eq_boolFourierCoeff_empty,cf]; simp [label,degree,qz]
  have norm q (pq : ∀ j,0≤q j) (mass : (∑ j,q j)=m) : (𝔼 x,tbl q x^2)=1 := by
    have e := stab q pq 1; rw [boolNoiseStab_eq_sum] at e
    simpa [←expect_sq_eq_sum_boolFourierCoeff_sq,mass,mp.ne'] using e
  refine ⟨1/m,tbl v,tbl w,one_div_pos.mpr mp,mean v (by simp [v,bz]),mean w (by simp [w,bz]),
    norm v (fun _ => le_max_right ..) rfl,norm w (fun _ => le_max_right ..) eqm,?_,?_,?_⟩
  · intro S; by_cases hit : S ∈ univ.image A
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hit; simp_rw [cf,atA]
      by_cases nonneg : 0≤b j
      · have z : w j=0 := max_eq_right (neg_nonpos.mpr nonneg); simp [z]
      · have z : v j=0 := max_eq_right (le_of_lt (lt_of_not_ge nonneg)); simp [z]
    · simp only [cf,outside _ S hit,mul_zero]
  · intro S T card hs ht; by_contra ne
    have mem U (h : label v U≠0 ∨ label w U≠0) : U∈univ.image A := by
      by_contra out; simp [outside _ U out] at h
    simp_rw [cf] at hs ht; obtain ⟨i,_,rfl⟩ := mem_image.mp (mem S hs)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem T ht)
    exact ne (congrArg A (Fin.ext (by simpa [size] using card)))
  · intro r
    rw [stab v (fun _ => le_max_right ..),stab w (fun _ => le_max_right ..),eval,
      ←sub_div,←sum_sub_distrib]
    simp_rw [←sub_mul,minus]; ring

end BooleanCube
