/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Set

private theorem maximizeBernoulli (k l : ℕ) (hn : 0 < k + l) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    let q := (k:ℝ)/((k:ℝ)+l)
    p^k*(1-p)^l ≤ q^k*(1-q)^l ∧ (p^k*(1-p)^l=q^k*(1-q)^l ↔ p=q) := by
  intro q
  cases k with
  | zero =>
    have hl : 0<l := by omega
    have hq : q=0 := by simp [q]
    rw [hq]; simp only [pow_zero,one_mul,sub_zero,one_pow]
    refine ⟨pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]),?_⟩
    constructor
    · intro h; by_contra ne; have po : 0<p := lt_of_le_of_ne hp.1 (Ne.symm ne)
      exact (pow_lt_one₀ (sub_nonneg.mpr hp.2) (by linarith : 1-p<1) (Nat.ne_of_gt hl)).ne h
    · rintro rfl; simp
  | succ k =>
    cases l with
    | zero =>
      have hq : q=1 := by
        dsimp only [q]; rw [Nat.cast_zero,add_zero,div_self (by positivity)]
      rw [hq]; simp only [pow_zero,mul_one,one_pow]
      refine ⟨pow_le_one₀ hp.1 hp.2,?_⟩; constructor
      · intro h; by_contra ne; exact (pow_lt_one₀ hp.1 (lt_of_le_of_ne hp.2 ne) (by omega)).ne h
      · rintro rfl; simp
    | succ l =>
      let F := fun z : ℝ => z^(k+1)*(1-z)^(l+1)
      have tot : 0 < ((k+1:ℕ):ℝ)+(l+1:ℕ) := by positivity
      have qi : q ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [q]; positivity,
        (div_lt_one tot).mpr (lt_add_of_pos_right _ (by positivity))⟩
      have der z : deriv F z=z^k*(1-z)^l*(((k+1:ℕ):ℝ)-(((k+1:ℕ):ℝ)+(l+1:ℕ))*z) := by
        have d := ((hasDerivAt_id z).pow (k+1)).mul (((hasDerivAt_id z).const_sub 1).pow (l+1))
        apply HasDerivAt.deriv
        apply d.congr_deriv
        simp only [id_eq,Pi.pow_apply,Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]; ring
      have inc : StrictMonoOn F (Icc 0 q) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by dsimp [F]; fun_prop)
        rw [interior_Icc]; intro z hz; rw [der]
        have e := (lt_div_iff₀ tot).mp hz.2
        exact mul_pos (mul_pos (pow_pos hz.1 _) (pow_pos (by linarith [hz.2,qi.2]) _)) (by linarith)
      have dec : StrictAntiOn F (Icc q 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc ..) (by dsimp [F]; fun_prop)
        rw [interior_Icc]; intro z hz; rw [der]
        have e := (div_lt_iff₀ tot).mp hz.1
        exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (by linarith [qi.1,hz.1]) _)
          (pow_pos (by linarith [hz.2]) _)) (by linarith)
      change F p ≤ F q ∧ (F p=F q ↔ p=q)
      rcases lt_trichotomy p q with h|h|h
      · have e := inc ⟨hp.1,h.le⟩ ⟨qi.1.le,le_rfl⟩ h; exact ⟨e.le,iff_of_false e.ne h.ne⟩
      · simp [h]
      · have e := dec ⟨le_rfl,qi.2.le⟩ ⟨h.le,hp.2⟩ h; exact ⟨e.le,iff_of_false e.ne h.ne'⟩

/-- **Agreement count gives the unique most likely signed noise correlation.**
For a nonempty cube observation with $k$ matching and $l$ differing coordinates, the
likelihood at $r\in[-1,1]$ equals $((1+r)/2)^k((1-r)/2)^l$. The unique maximizer is
$(k-l)/(k+l)$, including either endpoint when all coordinates have the same outcome.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, gives the per-coordinate agreement and flip
probabilities for signed cube noise. The likelihood as a function of observed agreement count,
its unique maximizer for mixed observations and its two homogeneous endpoint cases are proved
here. -/
theorem cube_agreement_likelihood_maximum {n : ℕ} (hn : 0 < n) (x y : BoolCube n) :
    let k := (univ.filter fun i => x i=y i).card
    let l := (univ.filter fun i => x i≠y i).card
    let r₀ := ((k:ℝ)-l)/((k:ℝ)+l)
    let L := fun r : ℝ => ∏ i, (1+r*cubeVal (x i)*cubeVal (y i))/2
    r₀ ∈ Icc (-1:ℝ) 1 ∧ ∀ r ∈ Icc (-1:ℝ) 1, L r=((1+r)/2)^k*((1-r)/2)^l ∧
      L r ≤ L r₀ ∧ (L r=L r₀ ↔ r=r₀) := by
  classical
  intro k l r₀ L
  have count : k+l=n := by
    simpa [k,l] using card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => x i=y i)
  have pos : 0<(k:ℝ)+l := by exact_mod_cast (count ▸ hn : 0<k+l)
  have form r : L r=((1+r)/2)^k*((1-r)/2)^l := by
    dsimp only [L]; have e i : (1+r*cubeVal (x i)*cubeVal (y i))/2 =
        if x i=y i then (1+r)/2 else (1-r)/2 := by cases x i <;> cases y i <;> simp [sub_eq_add_neg]
    simp_rw [e]; rw [prod_ite]; simp [k,l,div_pow]
  have q : (1+r₀)/2=(k:ℝ)/((k:ℝ)+l) := by dsimp [r₀]; field_simp; ring
  have incl : r₀ ∈ Icc (-1:ℝ) 1 := by
    refine ⟨(le_div_iff₀ pos).mpr ?_,(div_le_one pos).mpr ?_⟩ <;>
      linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) l]
  refine ⟨incl,?_⟩; intro r hr; refine ⟨form r,?_⟩
  have h := maximizeBernoulli k l (count ▸ hn) ((1+r)/2) (by constructor <;> linarith [hr.1,hr.2])
  rw [form,form]; rw [←q] at h; simp only [show 1-(1+r)/2=(1-r)/2 by ring,
    show 1-(1+r₀)/2=(1-r₀)/2 by ring] at h
  exact ⟨h.1,h.2.trans (by constructor <;> intro e <;> linarith)⟩

end BooleanCube
