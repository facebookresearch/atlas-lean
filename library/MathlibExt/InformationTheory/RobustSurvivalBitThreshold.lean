/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Robust threshold for a one-bit scale measurement.**
A positive lifetime has survival probability $s/(s+t)$ at time $t$ for an unknown scale $s$. A
single survival bit has Fisher information $st/(s+t)^2$ in log scale. For $0<a\le b$ and positive
time thresholds $t$, the minimum over $s\in[a,b]$ is the smaller endpoint information. The unique
threshold maximizing this minimum is the geometric mean of the endpoints, including when the
uncertainty interval collapses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6, pp. 36–37 (local Fisher information).
Proved here: the endpoint envelope and the robust survival-bit threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem robust_survival_bit_threshold (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let F := fun (s t : ℝ) => s*t/(s+t)^2
    let g := sqrt (a*b)
    let worst := fun t => min (F a t) (F b t)
    (∀ s > 0, ∀ t > 0, HasDerivAt (fun x : ℝ => x/(x+t)) (t/(s+t)^2) s ∧
      (s*(t/(s+t)^2))^2/((s/(s+t))*(1-s/(s+t)))=F s t) ∧
    (∀ t > 0, IsLeast {v | ∃ s ∈ Set.Icc a b, F s t=v} (worst t)) ∧
      IsGreatest {v | ∃ t > 0, worst t=v} (F a g) ∧
      ∀ t > 0, worst t=F a g ↔ t=g := by
  intro F g worst
  constructor
  · intro s hs t ht; have nz := (add_pos hs ht).ne'; constructor
    · have d := (hasDerivAt_id s).fun_div ((hasDerivAt_id s).add_const t) nz
      convert d using 1 <;> first | rfl | simp [id_eq]
    · dsimp only [F]; field_simp [nz,hs.ne',ht.ne']; ring
  have hb := ha.trans_le hab; have gp : 0<g := sqrt_pos.mpr (mul_pos ha hb)
  have gs : g^2=a*b := sq_sqrt (mul_pos ha hb).le
  have ag : a≤g := by nlinarith only [gs,mul_le_mul_of_nonneg_left hab ha.le,sq_nonneg (g-a),gp,ha]
  have gb : g≤b := by nlinarith only [gs,mul_le_mul_of_nonneg_right hab hb.le,sq_nonneg (b-g),gp,hb]
  have symm (x y : ℝ) : F x y=F y x := by dsimp only [F]; rw [mul_comm,add_comm]
  have cross {x y t : ℝ} (hx : 0<x) (hy : 0<y) (ht : 0<t) :
      F y t-F x t=t*(y-x)*(t^2-x*y)/((x+t)^2*(y+t)^2) := by
    dsimp only [F]; field_simp [(add_pos hx ht).ne',(add_pos hy ht).ne']; ring
  have mono {x y t : ℝ} (hx : 0<x) (hxy : x≤y) (ht : 0<t) (sq : x*y≤t^2) : F x t≤F y t := by
    have id := cross hx (hx.trans_le hxy) ht; rw [←sub_nonneg,id]; positivity
  have anti {x y t : ℝ} (hx : 0<x) (hxy : x≤y) (ht : 0<t) (sq : t^2≤x*y) : F y t≤F x t := by
    rw [←sub_nonpos,cross hx (hx.trans_le hxy) ht]; apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le (sub_nonneg.mpr hxy))
        (sub_nonpos.mpr sq)
    · positivity
  have meet : F b g=F a g := sub_eq_zero.mp (by rw [cross ha hb gp,gs,sub_self]; ring)
  have center : worst g=F a g := by dsimp only [worst]; rw [meet,min_self]
  have strict t (ht : 0<t) (diff : t≠g) : worst t<F a g := by
    rcases lt_or_gt_of_ne diff with low|high
    · apply lt_of_le_of_lt (min_le_right _ _); rw [←meet,symm b t,symm b g,←sub_pos,cross ht gp hb]
      have up : t*g<b^2 := by
        nlinarith only [mul_lt_mul_of_pos_right low gp,mul_self_le_mul_self gp.le gb]
      exact div_pos (mul_pos (mul_pos hb (sub_pos.mpr low)) (sub_pos.mpr up)) (by positivity)
    · apply lt_of_le_of_lt (min_le_left _ _); rw [symm a t,symm a g,←sub_pos,cross (ht) gp ha]
      have up : a^2<t*g := by
        nlinarith only [mul_lt_mul_of_pos_right high gp,mul_self_le_mul_self ha.le ag]
      exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (sub_neg.mpr high))
        (sub_neg.mpr up)) (by positivity)
  refine ⟨?_,⟨⟨g,gp,center⟩,?_⟩,?_⟩
  · intro t ht
    refine ⟨?_,?_⟩
    · rcases le_total (F a t) (F b t) with h|h
      · exact ⟨a,⟨le_rfl,hab⟩,(min_eq_left h).symm⟩
      · exact ⟨b,⟨hab,le_rfl⟩,(min_eq_right h).symm⟩
    · rintro _ ⟨s,hs,rfl⟩; have sp := ha.trans_le hs.1
      by_cases below : s≤t
      · exact (min_le_left _ _).trans (mono ha hs.1 ht (by
          nlinarith only [mul_le_mul_of_nonneg_right hs.1 sp.le,mul_self_le_mul_self sp.le below]))
      · exact (min_le_right _ _).trans (anti sp hs.2 ht (by
          nlinarith only [mul_le_mul_of_nonneg_left hs.2 sp.le,
            mul_self_le_mul_self ht.le (le_of_not_ge below)]))
  · rintro _ ⟨t,ht,rfl⟩; by_cases h : t=g
    · rw [h,center]
    · exact (strict t ht h).le
  · intro t ht; exact ⟨fun h => by_contra fun ne => (strict t ht ne).ne h,fun h => h ▸ center⟩

end InformationTheory
