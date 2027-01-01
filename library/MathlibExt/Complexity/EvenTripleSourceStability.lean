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
open Real Set Filter Topology

/-- **Even-parity source means remain Lipschitz stable across different noise calibrations.**
Compare two experiments with the same top corrupted parity $0<P<1$. Assume the
singleton gains $a,b$ lie in $(P,1)$, as for three independent noise channels with
gains in $(0,1)$ and product $P$.
For a latent mean $u$, the singleton and complementary-pair readings in the first
experiment are $au$ and $(P/a)u$. If the readouts change by at most $d$, the source mean changes by
at most $(1+P)d/(2P)$. This is the exact uniform coefficient, even with strict interior
gains and feasible source means: a positive-error family approaches it.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, describes Boolean cube probability densities.
The source-stability modulus under uncertain individual gains is proved here. -/
theorem even_triple_source_stability (P : ℝ) (prod : P ∈ Ioo (0 : ℝ) 1) :
    let E := fun a b u v : ℝ => max |a*u-b*v| |P/a*u-P/b*v|
    let K := (1+P)/(2*P)
    (∀ a∈Ioo P 1,∀ b∈Ioo P 1,∀ u v : ℝ,|u-v|≤K*E a b u v) ∧
      ∀ C : ℝ,C<K → ∃ a∈Ioo P 1,∃ b∈Ioo P 1,∃ u∈Ioo (-1:ℝ) 1,∃ v∈Ioo (-1:ℝ) 1,
        0<E a b u v ∧ C*E a b u v < |u-v| := by
  intro E K; have pp := prod.1
  have eq a b u v (pa : 0<a) (pb : 0<b) :
      (a+b)*P*(u-v)=P*(a*u-b*v)+(a*b)*(P/a*u-P/b*v) := by field_simp; ring
  refine ⟨?_,?_⟩
  · intro a ha b hb u v; have pa := pp.trans ha.1; have pb := pp.trans hb.1
    let d := E a b u v; have le1 : |a*u-b*v|≤d := le_max_left ..
    have le2 : |P/a*u-P/b*v|≤d := le_max_right ..; have nd := (abs_nonneg _).trans le1
    have bound : (a+b)*P*|u-v|≤(P+a*b)*d := by
      calc _ = |(a+b)*P*(u-v)| := by rw [abs_mul,abs_of_pos (mul_pos (add_pos pa pb) pp)]
           _ ≤ |P*(a*u-b*v)|+|(a*b)*(P/a*u-P/b*v)| := by rw [eq a b u v pa pb]; apply abs_add_le
           _ ≤ _ := by
             rw [abs_mul,abs_mul,abs_of_pos pp,abs_of_pos (mul_pos pa pb),add_mul]
             exact add_le_add (mul_le_mul_of_nonneg_left le1 pp.le)
               (mul_le_mul_of_nonneg_left le2 (mul_pos pa pb).le)
    have factor : 2*(P+a*b)≤(1+P)*(a+b) := by
      nlinarith only [mul_nonneg (sub_pos.mpr ha.1).le (sub_pos.mpr hb.2).le,
        mul_nonneg (sub_pos.mpr hb.1).le (sub_pos.mpr ha.2).le]
    change |u-v|≤(1+P)/(2*P)*d; rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) pp)]
    apply (mul_le_mul_iff_right₀ (add_pos pa pb)).mp
    nlinarith only [bound,mul_le_mul_of_nonneg_right factor nd]
  · intro C small
    let R := fun t : ℝ => (P+t^2*t)/(P*(t^2+t))
    have cont : ContinuousAt R 1 := by dsimp only [R]; fun_prop (disch := positivity)
    have at1 : R 1=K := by dsimp [R,K]; field_simp; ring
    have near : ∀ᶠ t in 𝓝 (1:ℝ), C<R t := cont.tendsto.eventually_const_lt (at1 ▸ small)
    have nsq : ∀ᶠ t in 𝓝 (1:ℝ),P<t^2 :=
      (continuousAt_id.pow 2).tendsto.eventually_const_lt (by simpa using prod.2)
    have np : ∀ᶠ t in 𝓝 (1:ℝ),0<t := eventually_gt_nhds (by norm_num)
    have some := ((near.and (nsq.and np)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and self_mem_nhdsWithin
    obtain ⟨t,⟨large,sq,pos⟩,lt⟩ := some.exists; change t<1 at lt
    let a := t^2; let b := t; have pa : 0<a := pp.trans sq
    have ab : a<b := by dsimp only [a,b]; nlinarith only [mul_pos pos (sub_pos.mpr lt)]
    let u := b-P/b; let v := a-P/a
    have cell g (pg : P<g) (hi : g<1) : g-P/g∈Ioo (-1:ℝ) 1 := by
      have gg := pp.trans pg; have r := div_pos pp gg; have l := (div_lt_one gg).mpr pg
      exact ⟨by linarith only [gg,l],by linarith only [hi,r]⟩
    have equal : a*u-b*v=P/a*u-P/b*v := by
      dsimp only [u,v]; field_simp [pa.ne',pos.ne']; ring
    have bp : 0<b := pos
    have err : 0<a*u-b*v := by
      have gap := mul_pos pp (sub_pos.mpr ((sq_lt_sq₀ pa.le bp.le).mpr ab))
      have formula : a*u-b*v=P*(b^2-a^2)/(a*b) := by
        dsimp only [u,v]; field_simp [bp.ne',pa.ne']; ring
      rw [formula]; exact div_pos gap (mul_pos pa bp)
    have act : E a b u v=a*u-b*v := by dsimp only [E]; rw [←equal,max_self,abs_of_pos err]
    have id := eq a b u v pa pos; rw [←equal] at id
    change C<(P+a*b)/(P*(a+b)) at large
    have cross := (lt_div_iff₀ (mul_pos pp (add_pos pa pos))).mp large
    refine ⟨a,⟨sq,ab.trans lt⟩,b,⟨sq.trans ab,lt⟩,u,cell _ (sq.trans ab) lt,
      v,cell _ sq (ab.trans lt),?_,?_⟩
    · rwa [act]
    · rw [act]; apply lt_of_lt_of_le _ (le_abs_self _)
      apply (mul_lt_mul_iff_right₀ (mul_pos pp (add_pos pa pos))).mp
      nlinarith only [mul_lt_mul_of_pos_right cross err,id]

end MathlibExt.Probability
