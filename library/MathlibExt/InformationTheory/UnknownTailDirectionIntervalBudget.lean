/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Optimal confidence pieces under uncertain exponential tail direction.**
For two independent equal-rate exponential errors conditional on their common direction,
work in units of their mean. The gap between readings has unit exponential density,
independent of the distance of
the nearer reading from the location, which has rate two. Put total width $k>0$ times the gap
outside the observed range, with $a$ gap units on the more likely side. At orientation odds
$g^2:1$, $g\ge1$, the optimal allocation to that side is the smaller of $k$ and
$[g(1+2k)-1]/[2(g+1)]$. It leaves the other side empty precisely when $g\ge1+2k$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, asks for tests between two exponential rates. The
exponential density is used here for the normalized spacing model, not for that testing problem.
Proved here: optimal allocation of two outer confidence pieces for uncertain tail orientation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unknown_tail_direction_interval_budget (k g : ℝ) (kp : 0 < k) (gg : 1 ≤ g) :
    let miss := fun a : ℝ => ∫ d in Ioi (0:ℝ),exp (-d)*exp (-2*a*d)
    let Q := fun a : ℝ => (g^2*miss a+miss (k-a))/(1+g^2)
    let raw := (g*(1+2*k)-1)/(2*(g+1)); let opt := min raw k
    (∀ a≥0,miss a=1/(1+2*a)) ∧ opt∈Icc (0:ℝ) k ∧ (opt=k ↔ 1+2*k≤g) ∧
      (∀ a∈Icc (0:ℝ) k,Q opt≤Q a ∧ (Q opt=Q a ↔ a=opt)) ∧
      (g≤1+2*k → Q opt=(g+1)^2/((2+2*k)*(1+g^2))) ∧
      (1+2*k≤g → Q opt=(g^2/(1+2*k)+1)/(1+g^2)) := by
  intro miss Q raw opt; have gp : 0<g := zero_lt_one.trans_le gg
  have tail a (an : 0≤a) : miss a=1/(1+2*a) := by
    dsimp only [miss]; simp_rw [show ∀ d : ℝ,exp (-d)*exp (-2*a*d)=exp (-(1+2*a)*d) by
      intro d; rw [←exp_add]; congr 1; ring]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by linarith only [an]))]
    simp only [mul_zero,exp_zero,neg_div_neg_eq]
  have bound : raw≤k ↔ g≤1+2*k := by
    dsimp only [raw]
    rw [div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  have opposite : k≤raw ↔ 1+2*k≤g := by
    dsimp only [raw]
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  have rp : 0≤raw := div_nonneg (by nlinarith only [gg,mul_pos gp kp]) (by positivity)
  have oi : opt∈Icc (0:ℝ) k := ⟨le_min rp kp.le,min_le_right _ _⟩
  let C := 2+2*k; let V := (g+1)^2/(C*(1+g^2))
  have cf : 0<C := by dsimp [C]; positivity
  have den a (hi : a≤k) : 0<1+2*(k-a) := by linarith only [hi]
  have expr a (h : a∈Icc (0:ℝ) k) : Q a=(g^2/(1+2*a)+1/(1+2*(k-a)))/(1+g^2) := by
    dsimp only [Q]; rw [tail _ h.1,tail _ (sub_nonneg.mpr h.2)]; ring
  have gap a (h : a∈Icc (0:ℝ) k) : (Q a-V)*((1+g^2)*C*(1+2*a)*(1+2*(k-a)))=
      (g*(1+2*(k-a))-(1+2*a))^2 := by
    rw [expr _ h]
    dsimp only [V]
    field_simp [(den _ h.2).ne',show 1+2*a≠0 by linarith only [h.1]]
    dsimp only [C]
    ring
  have atRaw (r : raw≤k) : Q raw=V := by
    have a := gap _ ⟨rp,r⟩
    rw [show g*(1+2*(k-raw))-(1+2*raw)=0 by dsimp only [raw]; field_simp; ring] at a
    exact sub_eq_zero.mp ((mul_eq_zero.mp (a.trans (by ring))).resolve_right
      (by have x := den _ r; positivity))
  have unique a (h : a∈Icc (0:ℝ) k) (ne : a≠opt) : Q opt<Q a := by
    by_cases r : raw≤k
    · have o : opt=raw := min_eq_left r; rw [o,atRaw r]; have e := gap a h
      have nz : g*(1+2*(k-a))-(1+2*a)≠0 := by
        intro z
        apply ne
        rw [o]
        dsimp only [raw]
        apply (eq_div_iff (by positivity)).mpr
        linarith only [z]
      apply sub_pos.mp; apply pos_of_mul_pos_left (e ▸ sq_pos_of_ne_zero nz)
      have d := den _ h.2; have aa := h.1; positivity
    · have o : opt=k := min_eq_right (le_of_not_ge r); rw [o] at ne ⊢
      have gt := lt_of_not_ge ((not_congr bound).mp r); have lt := lt_of_le_of_ne h.2 ne
      rw [expr a h,expr k ⟨kp.le,le_rfl⟩,div_lt_div_iff_of_pos_right (by positivity)]
      rw [sub_self,mul_zero,add_zero,div_one]; have aa : 0<1+2*a := by linarith only [h.1]
      have pos : (1+2*a)*(1+2*k)<g^2*(1+2*(k-a)) := by
        nlinarith only [mul_pos (sub_pos.mpr lt) (by linarith only [kp] : 0<2*(1+2*k)),
          (sq_lt_sq₀ (by linarith only [kp] : 0≤1+2*k) gp.le).mpr gt,
          mul_nonneg (sq_nonneg g) (show 0≤2*(k-a) by linarith only [lt])]
      field_simp [(den a h.2).ne',aa.ne']
      nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr pos)]
  refine ⟨tail,oi,by dsimp only [opt]; rw [min_eq_right_iff,opposite],?_,?_,?_⟩
  · intro a h; by_cases e : a=opt
    · rw [e]; simp
    · exact ⟨(unique _ h e).le,iff_of_false (unique _ h e).ne e⟩
  · intro h; rw [show opt=raw from min_eq_left (bound.mpr h)]; exact atRaw (bound.mpr h)
  · intro h; rw [show opt=k from min_eq_right (opposite.mpr h),expr _ ⟨kp.le,le_rfl⟩]; simp

end InformationTheory
