/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **The refresh with the largest break-even fee leaves just one or two attempts after it.**
A fresh job draws a failure probability, $6/7$ with probability $w$ and $3/7$ otherwise, where
$0<w<1$. Attempts fail independently at that fixed rate. A job that has not finished may redraw
its rate once. Missing the deadline costs one. A fee for redrawing is paid only if reached. With
$n+2$ total attempts, $n\ge2$, let $j$ be the positive number left after the redraw; require at
least one attempt before it as well. The largest fee that still breaks even for this placement
is the no-refresh failure probability divided by the probability of reaching the redraw, minus
the new $j$-step failure probability. Put $t=2^{-n}$ and $h=t(5+2t)/(2(1-t)(2-t))$. The largest
such fee is attained only at $j=1$ for $w<h$, only at $j=2$ for $w>h$, and at both for $w=h$.
Both regimes occur at every one of these horizons. No later remaining length ties, even though
the single-rate differences at lengths two and three are identical.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, models repeated binary trials at a common bias.
Proved here: the exact reset-fee frontier for a persistent two-speed retry job.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem persistent_retry_fee_boundary (n : ℕ) (size : 2 ≤ n) (w : ℝ)
    (mix : w ∈ Ioo (0 : ℝ) 1) :
    let r:=(6/7:ℝ); let s:=(3/7:ℝ); let m:=fun k : ℕ=>w*r^k+(1-w)*s^k
    let N:=n+2; let fee:=fun j : ℕ=>m N/m (N-j)-m j
    let t:=(1/2:ℝ)^n; let h:=t*(5+2*t)/(2*(1-t)*(2-t))
    h∈Ioo (0:ℝ) 1 ∧ ∀ j : ℕ,0<j → j<N →
      ((∀ k : ℕ,0<k → k<N → fee k≤fee j) ↔ (j=1 ∧ w≤h) ∨ (j=2 ∧ h≤w)) := by
  intro r s m N fee t h; obtain ⟨wp,wu⟩:=mix
  let z:=fun j : ℕ=>(1/2:ℝ)^j; let A:=fun j : ℕ=>r^j-s^j
  let B:=fun k : ℕ=>(1-z k)/(w+(1-w)*z k)
  have rs : 0<r := by norm_num [r]
  have wp' : 0<1-w := sub_pos.mpr wu
  have zz j : 0<z j := by dsimp only [z]; positivity
  have den j : 0<w+(1-w)*z j := add_pos wp (mul_pos wp' (zz j))
  have fact k : s^k=r^k*z k := by dsimp only [z,r,s]; rw [←mul_pow]; norm_num
  have mf k : m k=r^k*(w+(1-w)*z k) := by dsimp only [m]; rw [fact k]; ring
  have form j (small : j≤N) : fee j=w*(1-w)*A j*B (N-j) := by
    let k:=N-j; have eq : N=k+j := by dsimp only [k]; omega
    change m N/m k-m j=_; change m N/m k-m j=w*(1-w)*A j*B k; rw [mf k,eq]
    dsimp only [m,A,B]; rw [pow_add,pow_add,fact k]; field_simp [(den k).ne']; ring
  have mono : StrictMono B := by
    intro i j lt; have rev : z j<z i := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) lt
    dsimp only [B]; rw [div_lt_div_iff₀ (den _) (den _)]; linarith only [rev]
  have bpos k (p : 0<k) : 0<B k := by
    have z0 : B 0=0 := by simp [B,z]
    rw [←z0]; exact mono p
  have cap0 j (j2 : 2≤j) : z j≤1/4 := by
    rcases j2.eq_or_lt with e|e
    · rw [←e]; norm_num [z]
    · have l : z j<z 2 := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) e
      exact l.le.trans_eq (by norm_num [z])
  have aa j (j2 : 2≤j) : A j≤A 2 := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le j2; induction k with
    | zero => simp
    | succ k ih =>
      have le:=cap0 (2+k) (by omega)
      have p:=mul_nonneg (pow_pos rs (2+k)).le (sub_nonneg.mpr le)
      have e : A (2+k+1)-A (2+k)=(r^(2+k))*(4*z (2+k)-1)/7 := by
        dsimp only [A]; rw [pow_succ,pow_succ,fact (2+k)]; dsimp only [r,s]; ring
      exact (show A (2+k+1)≤A (2+k) by linarith only [p,e]).trans (ih (by omega))
  have n1 : 1<N := by dsimp only [N]; omega
  have n2 : 2<N := by dsimp only [N]; omega
  have late j (l : 2<j) (u : j<N) : fee j<fee 2 := by
    rw [form _ u.le,form _ n2.le]; have b:=mono (show N-j<N-2 by omega)
    have a:=mul_le_mul_of_nonneg_right (aa j l.le) (bpos _ (by omega : 0<N-j)).le
    have a2 : 0<A 2 := by norm_num [A,r,s]
    nlinarith only [mul_le_mul_of_nonneg_left a (mul_pos wp wp').le,
      mul_pos (mul_pos (mul_pos wp wp') a2) (sub_pos.mpr b)]
  have tpos:=zz n; change 0<t at tpos
  have cap : t≤1/4 := cap0 n size
  have hd : 0<2*(1-t)*(2-t) := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hi : h∈Ioo (0:ℝ) 1 := ⟨div_pos (mul_pos tpos (by linarith)) hd,
    (div_lt_one hd).mpr (by nlinarith only [cap])⟩
  have one := form 1 n1.le; have two:=form 2 n2.le
  rw [show N-1=n+1 by dsimp only [N]; omega] at one; rw [show N-2=n by dsimp only [N]; omega] at two
  have z1 : z (n+1)=t/2 := by dsimp only [t,z]; rw [pow_succ]; ring
  have comp : (fee 1-fee 2)*((w+(1-w)*t/2)*(w+(1-w)*t))=
      (3/98)*w*(1-w)*(2*(1-t)*(2-t))*(h-w) := by
    have he : (2*(1-t)*(2-t))*(h-w)=t*(5+2*t)-(2*(1-t)*(2-t))*w := by
      have hz : h*(2*(1-t)*(2-t))=t*(5+2*t) := div_mul_cancel₀ _ hd.ne'
      linear_combination hz
    rw [one,two,mul_assoc ((3/98)*w*(1-w)),he]; dsimp only [B]; rw [z1,show z n=t from rfl]
    dsimp only [A,r,s]; field_simp; ring
  have pp : 0<(w+(1-w)*t/2)*(w+(1-w)*t) := by positivity
  have kk : 0<(3/98)*w*(1-w)*(2*(1-t)*(2-t)) := by positivity
  have cmp : fee 2≤fee 1 ↔ w≤h := by
    constructor <;> intro e <;> by_contra! rev
    · nlinarith only [comp,mul_nonneg (sub_nonneg.mpr e) pp.le,
        mul_neg_of_pos_of_neg kk (sub_neg.mpr rev)]
    · nlinarith only [comp,mul_neg_of_neg_of_pos (sub_neg.mpr rev) pp,
        mul_nonneg kk.le (sub_nonneg.mpr e)]
  have cmp' : fee 1≤fee 2 ↔ h≤w := by
    constructor <;> intro e <;> by_contra! rev
    · nlinarith only [comp,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) pp.le,
        mul_pos kk (sub_pos.mpr rev)]
    · nlinarith only [comp,mul_pos (sub_pos.mpr rev) pp,
        mul_nonpos_of_nonneg_of_nonpos kk.le (sub_nonpos.mpr e)]
  refine ⟨hi,?_⟩; intro j jp ju; constructor
  · intro best; rcases lt_trichotomy j 2 with l|rfl|l
    · have e : j=1 := by omega
      exact Or.inl ⟨e,cmp.mp (e ▸ best 2 (by decide) n2)⟩
    · exact Or.inr ⟨rfl,cmp'.mp (best 1 (by decide) n1)⟩
    · exact (not_lt.mpr (best 2 (by decide) n2) (late j l ju)).elim
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩) k kp ku
    · rcases lt_trichotomy k 2 with l|rfl|l
      · rw [show k=1 by omega]
      · exact cmp.mpr h
      · exact (late _ l ku).le.trans (cmp.mpr h)
    · rcases lt_trichotomy k 2 with l|rfl|l
      · rw [show k=1 by omega]; exact cmp'.mpr h
      · exact le_rfl
      · exact (late _ l ku).le

end InformationTheory
