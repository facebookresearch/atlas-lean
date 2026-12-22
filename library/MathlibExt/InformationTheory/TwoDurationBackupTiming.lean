/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory

/-- **The exact price interval for delaying a backup until the short job would finish.**
A primary request lasts $a$ or $b$, where $0<a<b$, and is short (lasts $a$) with probability $p$,
where $0<p<1$. A single independent
backup lasts a uniform time on $[0,B]$, $B\ge b$, and incurs fee $h$ only if launched while
the primary is outstanding. Minimize expected completion time plus fees. It suffices to
compare launching immediately, launching at $a$ if still needed, and never launching.
The delayed launch is uniquely best among all nonnegative launch times exactly when $h$
is strictly between $[pa^2+(1-p)(2ab-a^2)]/(2Bp)$ and $(b-a)^2/(2B)$. The interval may
be empty, in which case no price makes this delay strictly best.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (unit-uniform draws; scale here is $B$).
Proved here: the three timing candidates and the sharp delayed-launch fee interval.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_duration_backup_timing (a b B p h : ℝ) (ap : 0 < a) (ab : a < b)
    (cap : b ≤ B) (hp : p ∈ Ioo 0 1) :
    let gain := fun d : ℝ => (∫ x in (0:ℝ)..B,max 0 (d-x))/B
    let G := fun t : ℝ => (if t<a then p*(gain (a-t)-h) else 0)+
      (if t<b then (1-p)*(gain (b-t)-h) else 0)
    let low := (p*a^2+(1-p)*(2*a*b-a^2))/(2*B*p); let high := (b-a)^2/(2*B)
    (∀ d∈Icc (0:ℝ) B,gain d=d^2/(2*B)) ∧ G b=0 ∧
      (∀ t≥0,G t≤max (G 0) (max (G a) 0)) ∧
      ((∀ t≥0,t≠a → G t<G a) ↔ low<h ∧ h<high) := by
  intro gain G low high; have bp := ap.trans ab; have Bp := bp.trans_le cap
  have pp := hp.1; have qq := sub_pos.mpr hp.2
  have form d (hd : d∈Icc (0:ℝ) B) : gain d=d^2/(2*B) := by
    have c : Continuous (fun x : ℝ => max 0 (d-x)) := by fun_prop
    have l : (∫ x in (0:ℝ)..d,max 0 (d-x))=d^2/2 := by
      rw [intervalIntegral.integral_congr (g:=fun x => d-x) ?_,intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_id]
      · simp; ring
      · intro x hx; rw [uIcc_of_le hd.1] at hx; exact max_eq_right (sub_nonneg.mpr hx.2)
    have r : (∫ x in d..B,max 0 (d-x))=0 := by
      rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_]
      · simp
      · intro x hx; rw [uIcc_of_le hd.2] at hx; exact max_eq_left (sub_nonpos.mpr hx.1)
    dsimp only [gain]; rw [←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 d) (c.intervalIntegrable d B),l,r]; ring
  have base : G 0=p*(a^2/(2*B)-h)+(1-p)*(b^2/(2*B)-h) := by
    dsimp only [G]; rw [ite_eq_left ap,ite_eq_left bp,sub_zero,sub_zero,
      form _ ⟨ap.le,ab.le.trans cap⟩,form _ ⟨bp.le,cap⟩]
  have mid : G a=(1-p)*((b-a)^2/(2*B)-h) := by
    simp only [G,lt_irrefl,ite_false,zero_add,ite_eq_left ab]
    rw [form _ ⟨(sub_pos.mpr ab).le,by linarith⟩]
  have done t (tall : b≤t) : G t=0 := by simp [G,not_lt.mpr (ab.le.trans tall),not_lt.mpr tall]
  have stric d t (tp : 0<t) (td : t<d) (db : d≤B) : gain (d-t)<gain d := by
    rw [form _ ⟨(sub_pos.mpr td).le,by linarith⟩,form _ ⟨(tp.trans td).le,db⟩]
    exact div_lt_div_of_pos_right (sq_lt_sq₀ (sub_pos.mpr td).le (tp.trans td).le |>.mpr
      (by linarith only [tp])) (by positivity)
  have earlier t (tp : 0<t) (ta : t<a) : G t<G 0 := by
    dsimp only [G]; rw [ite_eq_left ta,ite_eq_left (ta.trans ab),ite_eq_left ap,ite_eq_left bp,
      sub_zero,sub_zero]
    linarith only [mul_lt_mul_of_pos_left (stric a t tp ta (ab.le.trans cap)) pp,
      mul_lt_mul_of_pos_left (stric b t tp (ta.trans ab) cap) qq]
  have later t (at' : a<t) (tb : t<b) : G t<G a := by
    simp only [G,ite_eq_right at'.not_gt,lt_irrefl,ite_false,zero_add,ite_eq_left tb,ite_eq_left ab]
    have z := stric (b-a) (t-a) (sub_pos.mpr at') (by linarith) (by linarith)
    rw [show b-a-(t-a)=b-t by ring] at z; linarith only [mul_lt_mul_of_pos_left z qq]
  have left : G 0<G a ↔ low<h := by
    have eq : (G a-G 0)*(2*B)=2*B*p*h-(p*a^2+(1-p)*(2*a*b-a^2)) := by
      rw [base,mid]; field_simp; ring
    dsimp only [low]; rw [div_lt_iff₀ (by positivity)]
    constructor
    · intro e; nlinarith only [eq,mul_pos (sub_pos.mpr e) (show 0<2*B by positivity)]
    · intro e; by_contra! no; nlinarith only [eq,e,mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr no) (show 0≤2*B by positivity)]
  have right : 0<G a ↔ h<high := by
    rw [mid]; dsimp only [high]; exact mul_pos_iff_of_pos_left qq |>.trans sub_pos
  refine ⟨form,done b le_rfl,?_,⟨?_,?_⟩⟩
  · intro t tz; rcases lt_trichotomy t a with lt|rfl|gt
    · rcases tz.eq_or_lt with rfl|pos
      · exact le_max_left _ _
      · exact (earlier _ pos lt).le.trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · by_cases tb : t<b
      · exact (later _ gt tb).le.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [done _ (not_lt.mp tb)]; exact (le_max_right _ _).trans (le_max_right _ _)
  · intro best; refine ⟨left.mp (best 0 le_rfl ap.ne),right.mp ?_⟩
    simpa only [done b le_rfl] using best b bp.le ab.ne'
  · rintro ⟨l,r⟩ t tz ne; rcases lt_or_gt_of_ne ne with lt|gt
    · rcases tz.eq_or_lt with rfl|pos
      · exact left.mpr l
      · exact (earlier _ pos lt).trans (left.mpr l)
    · by_cases tb : t<b
      · exact later _ gt tb
      · rw [done _ (not_lt.mp tb)]; exact right.mpr r

end InformationTheory
