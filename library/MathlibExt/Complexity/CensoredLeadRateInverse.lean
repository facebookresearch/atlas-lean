/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset MeasureTheory
open scoped BigOperators

/-- **A calibrated winner-lead cutoff identifies absolute rates, not just their ratios.** Start at
least two independent exponential clocks simultaneously at time zero, with rates $Tp_i$, $T>0$ and
positive shares $p_i$ summing to one. Keep the winning label only when it finishes at least one
time unit before the runner-up. Its recorded mass is $p_i e^{-T(1-p_i)}$. For positive shares
below one, equality of these raw masses identifies both the total and all shares. More sharply, if
a competing larger total fits a particular label's reading, its share must be strictly larger at
that label. Knowing the rejection probability as well as the conditional winner proportions is
equivalent to knowing the raw masses and therefore supplies the missing time scale.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, begins with a positive finite reference law.
Identification of absolute race rates after a fixed lead-time rejection is proved here. -/
theorem censored_lead_rate_inverse {I : Type*} [Fintype I] [Nonempty I]
    (T : ℝ) (p : I → ℝ) (pt : 0 < T) (pp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (sp : ∑ i, p i = 1) :
    let Y := fun (t x : ℝ) => x*exp (-(t*(1-x)))
    let A := ∑ i,Y T (p i)
    let l := univ.inf' univ_nonempty p; let h := univ.sup' univ_nonempty p
    (∀ i,(∫ x in Set.Ioi (0:ℝ),(T*p i)*exp (-(T*p i*x))*
      exp (-(T*(1-p i)*(x+1))))=Y T (p i)) ∧
      0<A ∧ A<1 ∧ -log A/(1-l)≤T ∧ T≤ -log A/(1-h) ∧
      (∀ U>0,∀ x∈Set.Ioo (0:ℝ) 1,∀ i,T<U → Y U x=Y T (p i) → p i<x) ∧
      ∀ U q,0<U → (∀ i,q i∈Set.Ioo (0:ℝ) 1) → (∑ i,q i)=1 →
        ((∀ i,Y U (q i)=Y T (p i)) ↔ U=T ∧ q=p) := by
  intro Y A l h
  have inc t (pos : 0<t) : StrictMonoOn (Y t) (Set.Ioo 0 1) := by
    intro x hx y hy xy; have le : exp (-(t*(1-x)))≤exp (-(t*(1-y))) := by
      apply exp_le_exp.mpr; nlinarith only [mul_pos pos (sub_pos.mpr xy)]
    exact (mul_lt_mul_of_pos_right xy (exp_pos _)).trans_le (mul_le_mul_of_nonneg_left le hy.1.le)
  have down t u x (lt : t<u) (hx : x<1) (px : 0<x) : Y u x<Y t x := by
    apply mul_lt_mul_of_pos_left _ px; apply exp_lt_exp.mpr
    linarith only [mul_lt_mul_of_pos_right lt (sub_pos.mpr hx)]
  have order t u x y (lt : t<u) (pu : 0<u) (bx : x∈Set.Ioo (0:ℝ) 1)
      (by' : y∈Set.Ioo (0:ℝ) 1) (eq : Y t x=Y u y) : x<y := by
    by_contra! ne; have v := (inc _ pu).monotoneOn by' bx ne
    rw [←eq] at v; exact (down _ _ _ lt bx.2 bx.1).not_ge v
  have positive : 0<A := sum_pos (fun i _ => mul_pos (pp i).1 (exp_pos _)) univ_nonempty
  have small : A<1 := by
    rw [←sp]; apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _; dsimp only [Y]; apply mul_lt_of_lt_one_right (pp i).1
    exact exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos pt (sub_pos.mpr (pp i).2)))
  obtain ⟨a,_,low⟩ := exists_min_image univ p univ_nonempty
  obtain ⟨b,_,high⟩ := exists_max_image univ p univ_nonempty
  have la : l=p a := le_antisymm (inf'_le _ (mem_univ _)) (le_inf' _ _ low)
  have hb : h=p b := le_antisymm (sup'_le _ _ high) (le_sup' _ (mem_univ _))
  have bound i : exp (-(T*(1-l)))≤exp (-(T*(1-p i))) ∧ exp (-(T*(1-p i)))≤exp (-(T*(1-h))) := by
    rw [la,hb]; constructor <;> apply exp_le_exp.mpr <;>
      nlinarith only [mul_nonneg pt.le (sub_nonneg.mpr (low i (mem_univ _))),
        mul_nonneg pt.le (sub_nonneg.mpr (high i (mem_univ _)))]
  have lower := sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (bound i).1 (pp i).1.le)
  have upper := sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (bound i).2 (pp i).1.le)
  rw [←sum_mul,sp,one_mul] at lower; rw [←sum_mul,sp,one_mul] at upper
  have lb := log_le_log (exp_pos _) lower; have ub := log_le_log positive upper
  rw [log_exp] at lb ub
  have actual i : (∫ x in Set.Ioi (0:ℝ),(T*p i)*exp (-(T*p i*x))*
      exp (-(T*(1-p i)*(x+1))))=Y T (p i) := by
    have form x : (T*p i)*exp (-(T*p i*x))*exp (-(T*(1-p i)*(x+1)))=
        (T*Y T (p i))*exp (-T*x) := by
      rw [mul_assoc,←exp_add,show -(T*p i*x)+ -(T*(1-p i)*(x+1))= -(T*(1-p i))+ -T*x by ring,
        exp_add]; dsimp only [Y]; ring
    simp_rw [form]; rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos pt)]
    simp; field_simp
  refine ⟨actual,positive,small,(div_le_iff₀ (sub_pos.mpr (la ▸ (pp a).2))).mpr ?_,
    (le_div_iff₀ (sub_pos.mpr (hb ▸ (pp b).2))).mpr ?_,
    fun U pu x bx i lt eq => order _ _ _ _ lt pu (pp i) bx eq.symm,?_⟩
  · change -(T*(1-l))≤log A at lb; linarith only [lb]
  · change log A≤ -(T*(1-h)) at ub; linarith only [ub]
  · intro U q pu box unit; constructor
    · intro eq; have equal : U=T := by
        rcases lt_trichotomy U T with lt|v|gt
        · have z := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
            (fun i _ => order _ _ _ _ lt pt (box i) (pp i) (eq i))
          linarith only [z,sp,unit]
        · exact v
        · have z := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
            (fun i _ => order _ _ _ _ gt pu (pp i) (box i) (eq i).symm)
          linarith only [z,sp,unit]
      exact ⟨equal,funext fun i => (inc T pt).injOn (box i) (pp i) (equal ▸ eq i)⟩
    · rintro ⟨rfl,rfl⟩; exact fun _ => rfl

end MathlibExt.Probability
