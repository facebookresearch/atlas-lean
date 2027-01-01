/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Multiplicative likelihood-ratio repair has three sharp obstructions.**
Throughout, the reference mean is the unnormalized weighted sum $E(f)=\sum_i p_i f_i$;
the positive weights need not sum to one. Given these weights and positive target ratios
on a nonempty ordered finite alphabet,
seek nondecreasing ratios of unit reference mean. Each repaired ratio must lie between
the original ratio divided by $K$ and the original ratio times $K$. The least feasible
factor is the maximum of three quantities: the square root of the worst backward ratio,
the mean of prefix maxima, and the reciprocal mean of suffix minima. The last two terms
are necessary even when the original ratios have unit reference mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, computes expectations by weighting a reference law on
the cube. The exact multiplicative cost of restoring monotone likelihood ratios while preserving
unit mass is proved here. -/
theorem normalized_ratio_repair {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
    (p r : I → ℝ) (pp : ∀ i, 0 < p i) (pr : ∀ i, 0 < r i) :
    let lo := fun i => (univ.filter (fun j : I => j ≤ i)).sup' ⟨i,by simp⟩ r
    let hi := fun i => (univ.filter (fun j : I => i ≤ j)).inf' ⟨i,by simp⟩ r
    let M := univ.sup' univ_nonempty (fun i => lo i/r i)
    let E := fun f : I → ℝ => ∑ i,p i*f i
    let K := max (sqrt M) (max (E lo) (E hi)⁻¹)
    let ok := fun k (f : I → ℝ) => 0<k ∧ Monotone f ∧ E f=1 ∧ ∀ i,r i/k≤f i ∧ f i≤k*r i
    (∀ k,(∃ f,ok k f) ↔ K≤k) ∧ ∃ f,ok K f := by
  classical
  intro lo hi M E K ok
  have above (i j : I) (le : j ≤ i) : r j≤lo i := by
    exact le_sup' r (show j∈univ.filter (fun x : I => x ≤ i) from mem_filter.mpr ⟨mem_univ j,le⟩)
  have below (i j : I) (le : i ≤ j) : hi i≤r j := by
    exact inf'_le r (show j∈univ.filter (fun x : I => i ≤ x) from mem_filter.mpr ⟨mem_univ j,le⟩)
  have lm : Monotone lo := by
    intro i j le; apply sup'_le; intro k hk; exact above _ _ ((mem_filter.mp hk).2.trans le)
  have hm : Monotone hi := by
    intro i j le; apply le_inf'; intro k hk; exact below _ _ (le.trans (mem_filter.mp hk).2)
  have ph i : 0<hi i := by
    obtain ⟨j,_,hmin⟩ := exists_min_image (univ.filter (fun x : I => i ≤ x)) r ⟨i,by simp⟩
    exact (pr j).trans_le (le_inf' _ _ hmin)
  have eh : 0<E hi := sum_pos (fun i _ => mul_pos (pp i) (ph i)) univ_nonempty
  have el : 0<E lo :=
    sum_pos (fun i _ => mul_pos (pp i) ((pr i).trans_le (above i i le_rfl))) univ_nonempty
  have bound i : lo i/r i≤M := le_sup' (fun j => lo j/r j) (mem_univ i)
  have eMono {f g : I → ℝ} (le : ∀ i,f i≤g i) : E f≤E g :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le i) (pp i).le)
  have crit k : (∃ f,ok k f) ↔ K≤k := by
    constructor
    · rintro ⟨f,pos,mon,one,fits⟩
      have l i : lo i≤k*f i := by
        apply sup'_le; intro j hj; have z := (div_le_iff₀ pos).mp (fits j).1
        nlinarith only [z,mul_le_mul_of_nonneg_left (mon (mem_filter.mp hj).2) pos.le]
      have h i : f i/k≤hi i := by
        apply le_inf'; intro j hj; apply (div_le_iff₀ pos).mpr
        linarith only [mon (mem_filter.mp hj).2,(fits j).2]
      have mk : M≤k^2 := by
        apply sup'_le; intro i _; apply (div_le_iff₀ (pr i)).mpr
        nlinarith only [l i,mul_le_mul_of_nonneg_left (fits i).2 pos.le]
      have al := eMono l; change E lo≤∑ i,p i*(k*f i) at al
      simp_rw [mul_left_comm (p _) k,←mul_sum] at al; change E lo≤k*E f at al
      rw [one,mul_one] at al
      have bh := eMono h; change (∑ i,p i*(f i/k))≤E hi at bh
      simp_rw [←mul_div_assoc,←sum_div] at bh; change E f/k≤E hi at bh; rw [one] at bh
      have inv : (E hi)⁻¹≤k := by
        rw [←one_div]; apply (div_le_iff₀ eh).mpr; linarith only [(div_le_iff₀ pos).mp bh]
      exact max_le ((sqrt_le_iff).mpr ⟨pos.le,mk⟩) (max_le al inv)
    · intro h
      obtain ⟨hs,el',eh'⟩ := (show sqrt M≤k ∧ E lo≤k ∧ (E hi)⁻¹≤k by
        simpa only [K,max_le_iff] using h)
      have pos := el.trans_le el'; have mk := ((sqrt_le_iff).mp hs).2
      let L := fun i => lo i/k; let H := fun i => k*hi i
      have non i : L i≤H i := by
        apply (div_le_iff₀ pos).mpr
        obtain ⟨j,hj,hmin⟩ := exists_min_image (univ.filter (fun j : I => i ≤ j)) r ⟨i,by simp⟩
        have eq : hi i=r j := le_antisymm (below i j (mem_filter.mp hj).2) (le_inf' _ _ hmin)
        have v := (div_le_iff₀ (pr j)).mp ((bound j).trans mk); dsimp only [H]; rw [eq]
        linarith only [v,lm (mem_filter.mp hj).2]
      have l : E L≤1 := by
        dsimp only [E,L]; simp_rw [←mul_div_assoc,←sum_div]; exact (div_le_one pos).mpr el'
      have h : 1≤E H := by
        dsimp only [E,H]; simp_rw [mul_left_comm (p _) k,←mul_sum]
        have v := (div_le_iff₀ eh).mp (show 1/E hi≤k by simpa only [one_div] using eh'); exact v
      let a := if E H=E L then 0 else (1-E L)/(E H-E L)
      have choice : 0≤a ∧ a≤1 ∧ (1-a)*E L+a*E H=1 := by
        by_cases eq : E H=E L
        · simp [a,eq]; linarith only [l,h,eq]
        · have den := sub_pos.mpr ((l.trans h).lt_of_ne (Ne.symm eq))
          simp only [a,ite_eq_right eq]
          refine ⟨div_nonneg (sub_nonneg.mpr l) den.le,
            (div_le_one den).mpr (by linarith only [h]),?_⟩
          field_simp [den.ne']; ring
      let f := fun i => (1-a)*L i+a*H i
      refine ⟨f,pos,fun i j ij => add_le_add
        (mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right pos).mpr (lm ij))
          (sub_nonneg.mpr choice.2.1))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm ij) pos.le) choice.1),
        ?_,fun i => ?_⟩
      · dsimp only [E,f]
        simp_rw [mul_add,mul_left_comm (p _) (1-a),mul_left_comm (p _) a,sum_add_distrib,←mul_sum]
        exact choice.2.2
      · have l' := (div_le_div_iff_of_pos_right pos).mpr (above i i le_rfl)
        have h' := mul_le_mul_of_nonneg_left (below i i le_rfl) pos.le
        change r i/k≤(1-a)*L i+a*H i ∧ (1-a)*L i+a*H i≤k*r i
        constructor
        · nlinarith only [l',mul_nonneg choice.1 (sub_nonneg.mpr (non i))]
        · nlinarith only [h',mul_nonneg (sub_nonneg.mpr choice.2.1) (sub_nonneg.mpr (non i))]
  exact ⟨crit,(crit K).mpr le_rfl⟩

end MathlibExt.Probability
