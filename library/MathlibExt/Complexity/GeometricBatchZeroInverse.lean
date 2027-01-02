/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **One second-arm probe decompounds geometric batches after all zero totals are dropped.**
For a single-stage pgf $P$, sum a positive geometric number of iid stages, with the
number independent of the entire stage sequence. The transform of the sum is
$G_r(P)=(1-r)P/(1-rP)$. The histogram at each continuation rate is
normalized after removing zero counts. Observe its entire transform at one interior
rate, and just one interior argument at a different interior rate. If the single-stage
zero mass is below one and the probe sees some positive but not all mass after
zero truncation, these data determine the original pgf on $[0,1]$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.26, p. 30, interprets a convolution as the distribution of
an independent sum on the cube. Identification of an original count transform from two truncated
geometric-batch readouts is proved here. -/
theorem geometric_batch_zero_inverse (P Q : ℝ → ℝ) (p : P 0 ∈ Ico (0 : ℝ) 1)
    (q : Q 0 ∈ Ico (0 : ℝ) 1) (hp : ∀ x ∈ Icc (0 : ℝ) 1, P x ∈ Icc (P 0) 1)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, Q x ∈ Icc (Q 0) 1) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (pp : P t ∈ Ioo (P 0) 1) (pq : Q t ∈ Ioo (Q 0) 1) (r s : ℝ)
    (pr : r ∈ Ioo (0 : ℝ) 1) (ps : s ∈ Ioo (0 : ℝ) 1) (ne : r ≠ s) :
    let G := fun r z : ℝ => (1-r)*z/(1-r*z)
    let H := fun r (p : ℝ → ℝ) x => (G r (p x)-G r (p 0))/(1-G r (p 0))
    (((∀ x∈Icc (0:ℝ) 1,H r P x=H r Q x) ∧ H s P t=H s Q t) ↔
      ∀ x∈Icc (0:ℝ) 1,P x=Q x) := by
  intro G H
  have pos r z (h : r∈Ioo (0:ℝ) 1) (m : z≤1) : 0<1-r*z := by
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr m),h.2]
  have raw (F : ℝ → ℝ) (p : F 0<1) r x (pr : r∈Ioo (0:ℝ) 1) (hx : F x≤1) :
      H r F x=((1-r)*(F x-F 0))/((1-F 0)*(1-r*F x)) := by
    have a := pos r (F 0) pr p.le; have b := pos r (F x) pr hx
    have e : 1-G r (F 0)=(1-F 0)/(1-r*F 0) := by
      dsimp only [G]; field_simp [a.ne']; ring
    rw [show H r F x=(G r (F x)-G r (F 0))/(1-G r (F 0)) from rfl,e]
    dsimp only [G]; field_simp [a.ne',b.ne',(sub_pos.mpr p).ne']; ring
  have odds (F : ℝ → ℝ) (p : F 0<1) r (pr : r∈Ioo (0:ℝ) 1) (x : F t∈Ioo (F 0) 1) :
      (1/H r F t-1)*(1-r)=((1-F t)/(F t-F 0))*(1-r*F 0) := by
    rw [raw F p r t pr x.2.le]; field_simp [(sub_pos.mpr pr.2).ne',(sub_pos.mpr x.1).ne',
      (sub_pos.mpr p).ne',(pos r (F t) pr x.2.le).ne']; ring
  constructor
  · rintro ⟨obs,extra⟩
    let a := (1-P t)/(P t-P 0); let b := (1-Q t)/(Q t-Q 0)
    have aP : 0<a := div_pos (sub_pos.mpr pp.2) (sub_pos.mpr pp.1)
    have f : a*(1-r*P 0)=b*(1-r*Q 0) := by
      rw [←odds P p.2 r pr pp,obs t ⟨ht.1.le,ht.2.le⟩,odds Q q.2 r pr pq]
    have g : a*(1-s*P 0)=b*(1-s*Q 0) := by rw [←odds P p.2 s ps pp,extra,odds Q q.2 s ps pq]
    have z : (s-r)*(a-b)=0 := by linear_combination s*f-r*g
    have ab := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne.symm))
    rw [←ab] at f
    have z := mul_left_cancel₀ aP.ne' f
    have c : P 0=Q 0 := by apply mul_left_cancel₀ pr.1.ne'; linear_combination -z
    intro x hx; have ep := raw P p.2 r x pr (hp x hx).2; have eq := raw Q q.2 r x pr (hq x hx).2
    have h := ep.symm.trans ((obs x hx).trans eq); rw [←c] at h
    have k := (div_eq_div_iff (mul_pos (sub_pos.mpr p.2) (pos r _ pr (hp x hx).2)).ne'
      (mul_pos (sub_pos.mpr p.2) (pos r _ pr (hq x hx).2)).ne').mp h
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_pos.mpr pr.2).ne' (sub_pos.mpr p.2).ne')
      (pos r _ pr p.2.le).ne'); linear_combination k
  · intro eq; have z := eq 0 (by norm_num); dsimp only [H]; rw [z]
    exact ⟨fun x h => by rw [eq x h],by rw [eq t ⟨ht.1.le,ht.2.le⟩]⟩

end MathlibExt.Probability
