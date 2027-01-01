/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def clipC (a b x : ℝ) := b*x-x^2/2-a^2/2
private noncomputable def clipD (a b x : ℝ) := b*x^2-2*x^3/3+a^3/3
private noncomputable def clipGain (a b x : ℝ) := (clipC a b x)^2/clipD a b x

private theorem moments_pos {a b x : ℝ} (pa : 0 < a) (ab : a < b) (ax : a ≤ x) (xb : x ≤ b) :
    0<clipC a b x ∧ 0<clipD a b x := by
  have xp := pa.trans_le ax
  dsimp [clipC,clipD]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr xb),
      mul_pos (sub_pos.mpr ab) pa,mul_nonneg (sub_nonneg.mpr ax) xp.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr xb) (sq_nonneg x),pow_pos xp 3,pow_pos pa 3]

private theorem clip_deriv {a b x : ℝ} (hd : clipD a b x ≠ 0) :
    HasDerivAt (clipGain a b)
      (clipC a b x*(b-x)*(2*a-x)*(x+a)^2/(3*(clipD a b x)^2)) x := by
  have i := hasDerivAt_id' x
  have c : HasDerivAt (clipC a b) (b-x) x := by
    convert! (((i.const_mul b).sub ((i.pow 2).div_const 2)).sub_const (a^2/2)) using 1; ring
  have d : HasDerivAt (clipD a b) (2*x*(b-x)) x := by
    convert! ((((i.pow 2).const_mul b).sub (((i.pow 3).const_mul 2).div_const 3)).add_const
      (a^3/3)) using 1; ring
  convert! (c.pow 2).fun_div d hd using 1
  field_simp [hd]; dsimp [clipC,clipD]; ring

private theorem clipped_peak {a b : ℝ} (pa : 0 < a) (ab : a < b) :
    let k := min (2*a) b
    ∀ x ∈ Set.Icc a b, x≠k → clipGain a b x < clipGain a b k := by
  let k := min (2*a) b
  have ak : a<k := lt_min (by linarith) ab
  have kb : k≤b := min_le_right _ _; have k2 : k≤2*a := min_le_left _ _
  have cont : ContinuousOn (clipGain a b) (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun x hx =>
      (clip_deriv (moments_pos pa ab hx.1 hx.2).2.ne').continuousAt
  have left : StrictMonoOn (clipGain a b) (Set.Icc a k) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cont.mono (Set.Icc_subset_Icc le_rfl kb))
    rw [interior_Icc]; intro x hx; obtain ⟨ha,hk⟩ := hx
    obtain ⟨c,d⟩ := moments_pos pa ab ha.le (hk.le.trans kb)
    rw [(clip_deriv d.ne').deriv]; exact div_pos (mul_pos (mul_pos (mul_pos c
      (sub_pos.mpr (hk.trans_le kb))) (sub_pos.mpr (hk.trans_le k2)))
      (sq_pos_of_pos (by linarith))) (by positivity)
  change ∀ x ∈ Set.Icc a b, x≠k → clipGain a b x < clipGain a b k
  intro x hx hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact left ⟨hx.1,h.le⟩ ⟨ak.le,le_rfl⟩ h
  · have ke : k=2*a := by
      rcases le_total (2*a) b with y | y
      · exact min_eq_left y
      · have e : k=b := min_eq_right y
        linarith [hx.2]
    have right : StrictAntiOn (clipGain a b) (Set.Icc k b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont.mono (Set.Icc_subset_Icc ak.le le_rfl))
      rw [interior_Icc]; intro y hy; obtain ⟨h1,h2⟩ := hy
      obtain ⟨c,d⟩ := moments_pos pa ab (ak.trans h1).le h2.le
      rw [(clip_deriv d.ne').deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos c (sub_pos.mpr h2)) (by linarith))
        (sq_pos_of_pos (by linarith))) (by positivity)
    exact right ⟨le_rfl,kb⟩ ⟨h.le,hx.2⟩ h

/-- **The optimal clipping radius for a binary signal in uniform noise.**
For $0<a<b$ and $0<t\le b$ let $c(t)=(b-a)t$ and $d(t)=(a+b)t^2-4t^3/3$ when $t<a$, and
$c(t)=bt-t^2/2-a^2/2$ and $d(t)=bt^2-2t^3/3+a^3/3$ otherwise. Put
$\mathrm{loss}(t,g)=a+b-2g\,c(t)+g^2d(t)$ and $k=\min(2a,b)$. Over $0<t\le b$ and real $g$,
the pair $(k,c(k)/d(k))$ minimizes the loss, and it is the only minimizer. In particular the
optimal radius is strictly below $b$ precisely when $2a<b$.

Reading, not proved here: an equiprobable sign shifts an independent, zero-centred uniform
noise variable of half-width $(a+b)/2$ by $\pm(b-a)/2$. Estimate the sign by $g$ times the
resulting observation clipped to $[-t,t]$. Then $\mathrm{loss}$ is read as $(a+b)$ times the mean
squared error, and $c,d$ as
$(a+b)$ times the cross moment of the sign with the clipped observation and the clipped second
moment. These moment identities are not formalized here.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §2.4, p. 29, for additive noise independent of the input.
Proved here: the joint optimal gain and clipping radius for a binary location signal.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_uniform_clipping_radius {a b t : ℝ} (pa : 0 < a) (ab : a < b)
    (pt : 0 < t) (tb : t ≤ b) (g : ℝ) :
    let k := min (2*a) b
    let c := fun x : ℝ => if x<a then (b-a)*x else b*x-x^2/2-a^2/2
    let d := fun x : ℝ => if x<a then (a+b)*x^2-4*x^3/3 else b*x^2-2*x^3/3+a^3/3
    let loss := fun x h => a+b-2*h*c x+h^2*d x
    loss k (c k/d k) ≤ loss t g ∧ (loss t g=loss k (c k/d k) ↔ t=k ∧ g=c k/d k) := by
  let k := min (2*a) b; let c := fun x : ℝ => if x<a then (b-a)*x else clipC a b x
  let d := fun x : ℝ => if x<a then (a+b)*x^2-4*x^3/3 else clipD a b x
  let loss := fun x g => a+b-2*g*c x+g^2*d x
  change loss k (c k/d k) ≤ loss t g ∧ (loss t g=loss k (c k/d k) ↔ t=k ∧ g=c k/d k)
  have ak : a<k := lt_min (by linarith) ab
  have kb : k≤b := min_le_right _ _
  have ck : c k=clipC a b k := by simp only [c,ite_eq_right (not_lt.mpr ak.le)]
  have dk : d k=clipD a b k := by simp only [d,ite_eq_right (not_lt.mpr ak.le)]
  have pk : 0<d k := dk ▸ (moments_pos pa ab ak.le kb).2
  have dp : 0<d t := by
    dsimp [d]; split_ifs with h
    · nlinarith [mul_pos (show 0<a+b-4*t/3 by linarith) (sq_pos_of_pos pt)]
    · exact (moments_pos pa ab (le_of_not_gt h) tb).2
  have peak (neq : t ≠ k) : (c t)^2/d t < (c k)^2/d k := by
    rw [ck,dk]; change _<clipGain a b k
    dsimp only [c,d]; split_ifs with h
    · apply lt_trans _ (clipped_peak pa ab a ⟨le_rfl,ab.le⟩ ak.ne)
      dsimp [clipGain,clipC,clipD]
      have bb : 0<a+b-4*t/3 := by linarith
      have ba : 0<a+b-4*a/3 := by linarith
      have frac (x : ℝ) (px : 0 < x) (den : 0 < a + b-4 * x / 3) :
          ((b-a)*x)^2/((a+b)*x^2-4*x^3/3)=(b-a)^2/(a+b-4*x/3) := by
        rw [show (a+b)*x^2-4*x^3/3 = (a+b-4*x/3)*x^2 by ring]; field_simp
      rw [frac t pt bb,show b*a-a^2/2-a^2/2=(b-a)*a by ring,
        show b*a^2-2*a^3/3+a^3/3=(a+b)*a^2-4*a^3/3 by ring,frac a pa ba]
      exact div_lt_div_of_pos_left (sq_pos_of_pos (sub_pos.mpr ab)) ba (by linarith)
    · exact clipped_peak pa ab t ⟨le_of_not_gt h,tb⟩ neq
  have complete (x u : ℝ) (nz : d x ≠ 0) :
      loss x u = a+b-(c x)^2/d x + d x*(u-c x/d x)^2 := by
    dsimp [loss]; field_simp; ring
  rw [complete k _ pk.ne',sub_self]
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero]
  rw [complete t g dp.ne']; by_cases tk : t=k
  · subst t; constructor
    · linarith [mul_nonneg dp.le (sq_nonneg (g-c k/d k))]
    · constructor
      · intro h; have z : d k*(g-c k/d k)^2=0 := by linarith only [h]
        exact ⟨rfl,by simpa [dp.ne',sub_eq_zero] using z⟩
      · rintro ⟨_,gg⟩; change g=c k/d k at gg; rw [gg]; ring
  · have h := peak tk
    have pos := mul_nonneg dp.le (sq_nonneg (g-c t/d t))
    exact ⟨by linarith,⟨fun eq => by linarith,fun eq => False.elim (tk eq.1)⟩⟩

end InformationTheory
