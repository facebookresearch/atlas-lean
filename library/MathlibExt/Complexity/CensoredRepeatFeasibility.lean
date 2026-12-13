/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Set
open scoped BigOperators

/-- **First adjacent-repeat reports identify a hidden continuation probability.**
Draw i.i.d. labels from one law $p$ on a nonempty finite alphabet. An equal adjacent pair
reports its label. After an unequal pair, the scan continues to the next overlapping pair
if a fresh Bernoulli($s$) coin succeeds, and otherwise stops without reporting. Each coin
is independent of all labels and all other coins.
Write $d_i$ for the raw probabilities of the reports and $A$ for their sum. Given positive $d_i$
with $A<1$, a full-support source and an interior continuation rate fit exactly when the square
roots of the raw probabilities sum to more than one. The fit is unique, although no failed path or
path length was retained.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses repeated independent draws from a finite
law. The hidden continuation-rate criterion for adjacent-repeat reports is proved here. -/
theorem censored_repeat_feasibility {I : Type*} [Fintype I] [Nonempty I] (d : I → ℝ)
    (pd : ∀ i, 0 < d i) (miss : ∑ i, d i < 1) :
    let A := ∑ i,d i; let K := fun s : ℝ => (1-s^2*A)/(1-s)
    let fit := fun (p : I → ℝ) s => s∈Ioo (0:ℝ) 1 ∧ (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧
      ∀ i,d i=K s*(p i)^2/(1+s*p i)
    ((∃ p s,fit p s) ↔ 1<∑ i,sqrt (d i)) ∧
      ∀ p s,fit p s → ∀ q t,fit q t → p=q ∧ s=t := by
  classical
  intro A K fit; have pA : 0≤A := sum_nonneg fun i _ => (pd i).le
  have kp s (h : s∈Icc (0:ℝ) 1) : 0<1-s^2*A := by
    have u : s^2≤1 := by nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2),h.2]
    nlinarith only [mul_le_mul_of_nonneg_right u pA,miss]
  let G := fun s : ℝ => (1-s)/(1-s^2*A)
  let y := fun s i => G s*d i
  let P := fun s i => (s*y s i+sqrt ((s*y s i)^2+4*y s i))/2
  have pg s (h : s∈Ico (0:ℝ) 1) : 0<G s := div_pos (sub_pos.mpr h.2) (kp _ ⟨h.1,h.2.le⟩)
  have val s (h : s∈Ico (0:ℝ) 1) i : 0<P s i ∧ (P s i)^2=y s i*(1+s*P s i) := by
    have py : 0<y s i := mul_pos (pg _ h) (pd i)
    have pos : 0<(s*y s i)^2+4*y s i := by nlinarith only [sq_nonneg (s*y s i),py]
    have sq := sq_sqrt pos.le; have root := sqrt_pos.mpr pos
    dsimp only [P]; exact ⟨by nlinarith only [root,mul_nonneg h.1 py.le],by linear_combination sq/4⟩
  let B := fun s x : ℝ => (1+s)/(1+s*x)+(1-A)*(s/(1-s))*(s/(1+s*x))
  have form s (h : s∈Ico (0:ℝ) 1) x (px : 0≤x) : K s/(1+s*x)=B s x := by
    have den : 0<1+s*x := by nlinarith only [mul_nonneg h.1 px]
    dsimp only [K,B]; field_simp [(sub_pos.mpr h.2).ne',den.ne']; ring
  have strict x (hx : x∈Icc (0:ℝ) 1) s t (hs : s∈Ico (0:ℝ) 1) (ht : t∈Ico (0:ℝ) 1) (st : s<t) :
      B s x<B t x := by
    have ds : 0<1+s*x := by nlinarith only [mul_nonneg hs.1 hx.1]
    have dt : 0<1+t*x := by nlinarith only [mul_nonneg ht.1 hx.1]
    have part : (1+s)/(1+s*x)≤(1+t)/(1+t*x) := (div_le_div_iff₀ ds dt).mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr st.le) (sub_nonneg.mpr hx.2)])
    have asc : s/(1-s)<t/(1-t) := (div_lt_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)).mpr
      (by linarith only [st])
    have inc : s/(1+s*x)<t/(1+t*x) := (div_lt_div_iff₀ ds dt).mpr (by linarith only [st])
    have pos : 0<t/(1-t) := div_pos (hs.1.trans_lt st) (sub_pos.mpr ht.2)
    dsimp only [B]; apply add_lt_add_of_le_of_lt part; rw [mul_assoc,mul_assoc]
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr miss)
    exact mul_lt_mul' asc.le inc (div_nonneg hs.1 ds.le) pos
  have rise s (h : s∈Ico (0:ℝ) 1) : StrictMonoOn (fun x => K s*x^2/(1+s*x)) (Ici 0) := by
    intro a ha b hb ab; change 0≤a at ha; change 0≤b at hb
    have pk : 0<K s := div_pos (kp _ ⟨h.1,h.2.le⟩) (sub_pos.mpr h.2)
    have da : 0<1+s*a := by nlinarith only [mul_nonneg h.1 ha]
    have db : 0<1+s*b := by nlinarith only [mul_nonneg h.1 hb]
    apply (div_lt_div_iff₀ da db).mpr
    have f : 0<(b-a)*(a+b+s*a*b) := mul_pos (sub_pos.mpr ab)
      (by nlinarith only [ha,ab,mul_nonneg (mul_nonneg h.1 ha) hb])
    nlinarith only [mul_pos pk f]
  have mono s t x (hs : s∈Ico (0:ℝ) 1) (ht : t∈Ico (0:ℝ) 1) (st : s<t) (px : x∈Ioc (0:ℝ) 1) :
      K s*x^2/(1+s*x)<K t*x^2/(1+t*x) := by
    simpa only [div_mul_eq_mul_div] using mul_lt_mul_of_pos_right
      (show K s/(1+s*x)<K t/(1+t*x) by rw [form _ hs _ px.1.le,form _ ht _ px.1.le]
                                       exact strict _ ⟨px.1.le,px.2⟩ _ _ hs ht st)
      (sq_pos_of_pos px.1)
  have unique p s (h : fit p s) q t (f : fit q t) : ¬s<t := by
    intro st; have all i : q i<p i := by
      by_contra! no
      have p1 : p i≤1 := h.2.2.1 ▸ single_le_sum (f := p) (fun j _ => (h.2.1 j).le) (mem_univ i)
      have a := mono s t (p i) ⟨h.1.1.le,h.1.2⟩ ⟨f.1.1.le,f.1.2⟩ st ⟨h.2.1 i,p1⟩
      have b := (rise t ⟨f.1.1.le,f.1.2⟩).monotoneOn (h.2.1 i).le (f.2.1 i).le no
      exact (a.trans_le b).ne ((h.2.2.2 i).symm.trans (f.2.2.2 i))
    have sum := sum_lt_sum_of_nonempty (univ_nonempty : (univ:Finset I).Nonempty) fun i _ => all i
    linarith only [sum,h.2.2.1,f.2.2.1]
  constructor
  · constructor
    · rintro ⟨p,s,h⟩; have gt i : p i<sqrt (d i) := by
        have p1 : p i≤1 := h.2.2.1 ▸ single_le_sum (f := p) (fun j _ => (h.2.1 j).le) (mem_univ i)
        have e := mono 0 s (p i) (by norm_num) ⟨h.1.1.le,h.1.2⟩ h.1.1 ⟨h.2.1 i,p1⟩
        rw [←h.2.2.2 i] at e; apply (lt_sqrt (h.2.1 i).le).mpr; simpa [K] using e
      rw [←h.2.2.1]; exact sum_lt_sum_of_nonempty univ_nonempty fun i _ => gt i
    · intro gt; have cnt : ContinuousOn (fun s => ∑ i,P s i) (Icc 0 1) := by
        have term (i : I) : ContinuousOn (fun s => P s i) (Icc 0 1) := by
          intro s hs; dsimp only [P,y,G]; have den := (kp _ hs).ne'; fun_prop (disch := assumption)
        have part (U : Finset I) : ContinuousOn (fun s => ∑ i∈U,P s i) (Icc 0 1) := by
          induction U using Finset.induction_on with
          | empty =>
            simpa only [sum_empty] using
              (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1))
          | insert i S hi ih => simpa only [sum_insert hi,Pi.add_def] using (term i).add ih
        exact part univ
      have lo : (∑ i,P 0 i)=∑ i,sqrt (d i) := by
        apply sum_congr rfl; intro i _; norm_num [P,y,G,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      have hi : (∑ i,P 1 i)=0 := by simp [P,y,G]
      obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) cnt
        (show (1:ℝ)∈Icc (∑ i,P 1 i) (∑ i,P 0 i) from ⟨hi ▸ zero_le_one,lo ▸ gt.le⟩)
      have left := lt_of_le_of_ne hs.1 (by rintro rfl; linarith only [lo,eq,gt])
      have right := lt_of_le_of_ne hs.2 (by rintro rfl; linarith only [eq,hi])
      have b := val s ⟨left.le,right⟩
      refine ⟨P s,s,⟨left,right⟩,fun i => (b i).1,eq,?_⟩; intro i
      have term : 0<1+s*P s i := by nlinarith only [mul_pos left (b i).1]
      apply (eq_div_iff term.ne').mpr; rw [(b i).2]
      have inv : K s*G s=1 := by dsimp [K,G]; field_simp [(kp _ hs).ne',(sub_pos.mpr right).ne']
      dsimp only [y]; linear_combination -d i*(1+s*P s i)*inv
  · intro p s h q t f
    have eq := le_antisymm (le_of_not_gt (unique q t f p s h)) (le_of_not_gt (unique p s h q t f))
    subst t
    refine ⟨funext fun i => (rise s ⟨h.1.1.le,h.1.2⟩).injOn (h.2.1 i).le (f.2.1 i).le
      ((h.2.2.2 i).symm.trans (f.2.2.2 i)),rfl⟩

end MathlibExt.Probability
