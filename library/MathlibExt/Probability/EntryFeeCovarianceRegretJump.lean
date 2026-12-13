/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Hedging a covariance uncertainty with a setup fee

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle mean. The two measurement
streams here have different marginal variances and a cost charged only to a combined estimate.
-/

@[expose] public section
namespace MathlibExt.Probability.EntryFeeCovarianceRegretJump

/-- **Variance plus the fee for using both oracle streams.**
The two unbiased estimates have standard deviations one and $b>1$. The
second gets convex weight $w$. Covariance ranges from $-b$ to $b$. Both the
chosen design and its informed comparator pay the same fee for a strictly
mixed design. Neither single-stream design pays a fee.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies estimating an oracle mean. Here
covariance is unobserved at design time and accessing a second stream costs a fixed amount. -/
noncomputable def cost (b f c w : ℝ) :=
  (1-w)^2+b^2*w^2+2*c*w*(1-w)+(if w=0 ∨ w=1 then 0 else f)

/-- **A startup charge separates the optimal mixed hedge from a fee-free single stream.**
For $b>1$, parameterize the fee by a positive $t<1/(1+b)$ with
$f=1-4bt(1-t)>0$. Equivalently $t$ is the smaller root at a given fee in
$(0,1)$. Compare every convex action with every convex informed action for
all physical covariances. The minimax regret is the smaller of $1-f$ and
$(1-(b+1)t)^2$. Only weight zero can attain the first when it is smaller,
and only $t$ can attain the second when it is smaller; both attain a tie.
The crossing occurs at a unique positive $t$ in the indicated interval, so
the two optimal actions remain a positive distance apart at the switch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan motivates estimation by sampling. The
discontinuous decision here comes from a fee paid by the informed comparator as well as the fixed
hedge. -/
theorem jump (b : ℝ) (noisy : 1 < b) :
    let B := 1+b; let z := 1/B
    let A := fun t : ℝ ↦ 4*b*t*(1-t); let C := fun t : ℝ ↦ (1-B*t)^2
    let legal := Set.Icc (0:ℝ) 1
    let ok := fun f w R ↦ ∀ c∈Set.Icc (-b) b,∀ v∈legal,cost b f c w-cost b f c v≤R
    (∃ t∈Set.Ioo (0:ℝ) z,A t=C t ∧ A t<1 ∧ ∀ s∈Set.Ioo (0:ℝ) z,(C s<A s ↔ t<s)) ∧
    ∀ t∈Set.Ioo (0:ℝ) z,A t<1 → let f := 1-A t; let K := min (A t) (C t)
      (∀ w∈legal,ok f w K ↔ (w=0 ∧ A t≤C t) ∨ (w=t ∧ C t≤A t)) ∧
      (∃ w∈legal,ok f w K) ∧ ∀ R w : ℝ,w∈legal → ok f w R → K≤R := by
  intro B z A C legal ok; have pb : 0<b := zero_lt_one.trans noisy
  have pB : 0<B := by dsimp [B]; linarith only [noisy]
  have pz : 0<z := one_div_pos.mpr pB
  have uz : z<1/2 := (div_lt_div_iff₀ pB (by norm_num)).mpr (by dsimp [B]; linarith only [noisy])
  have ez : B*z=1 := by dsimp [z]; field_simp
  have inc (u v : ℝ) (h : u<v) (v0 : v≤z) : A u<A v := by
    dsimp [A]
    nlinarith only [mul_pos (mul_pos (by linarith : 0<4*b) (sub_pos.mpr h)) (show 0<1-u-v by
        linarith only [h,v0,uz])]
  have dec (u v : ℝ) (h : u<v) (v0 : v≤z) : C v<C u := by
    have l := mul_lt_mul_of_pos_left h pB; have r := mul_le_mul_of_nonneg_left v0 pB.le
    dsimp [C]; nlinarith only [mul_pos (sub_pos.mpr l) (show 0<2-B*u-B*v by linarith only [l,r,ez])]
  constructor
  · let F := fun t ↦ A t-C t; have cont : Continuous F := by dsimp [F,A,C]; fun_prop
    have zero : F 0<0 := by norm_num [F,A,C]
    have top : 0<F z := by
      dsimp [F,A,C]
      rw [ez]
      nlinarith only [mul_pos (mul_pos (by linarith : 0<4*b) pz) (show 0<1-z by linarith only [uz])]
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc pz.le cont.continuousOn (show (0:ℝ)∈Set.Icc (F 0)
        (F z) from ⟨zero.le,top.le⟩)
    have lt : 0<t := lt_of_le_of_ne ht.1 (fun e' ↦ zero.ne (e' ▸ e))
    have rt : t<z := lt_of_le_of_ne ht.2 (fun e' ↦ top.ne' (e' ▸ e))
    have eq := sub_eq_zero.mp e
    refine ⟨t,⟨lt,rt⟩,eq,?_,?_⟩
    · have h := dec 0 t lt ht.2; simpa [C,eq] using h
    · intro s hs; constructor
      · intro l; by_contra! rev; rcases rev.eq_or_lt with r|r
        · rw [r,eq] at l; exact l.false
        · linarith only [l,eq,inc s t r ht.2,dec s t r ht.2]
      · intro l; linarith only [eq,inc t s l hs.2.le,dec t s l hs.2.le]
  · intro t ht small f K; have pf : 0<f := sub_pos.mpr small
    have pt := ht.1; have tz := ht.2; have t1 : t<1 := by linarith only [tz,uz]
    let fee := fun w : ℝ ↦ if w=0 ∨ w=1 then 0 else f
    have low w : cost b f (-b) w=(1-B*w)^2+fee w := by unfold cost; dsimp only [B,fee]; ring
    have hi w : cost b f b w=(1+(b-1)*w)^2+fee w := by unfold cost; dsimp only [fee]; ring
    have at0 : fee 0=0 := by simp [fee]
    have at1 : fee 1=0 := by simp [fee]
    have inside (w : ℝ) (pw : 0<w) (uw : w<1) : fee w=f := by simp [fee,pw.ne',uw.ne]
    have z1 : z<1 := by linarith only [uz]
    have Apos : 0<A t := mul_pos (mul_pos (by linarith : 0<4*b) pt) (sub_pos.mpr t1)
    have uf : f<1 := by dsimp [f]; linarith only [Apos]
    have best (v : ℝ) (vok : v∈legal) : f≤cost b f (-b) v ∧ 1≤cost b f b v := by
      rw [low,hi]; have p := mul_nonneg (sub_nonneg.mpr noisy.le) vok.1
      rcases vok.1.eq_or_lt with r|r
      · subst v; simp [at0,uf.le]
      rcases vok.2.eq_or_lt with e|e
      · subst v; rw [at1]; dsimp only [B]; constructor <;> nlinarith only [noisy,uf,sq_nonneg (b-1)]
      · rw [inside _ r e]
        constructor <;> nlinarith only [pf,p,sq_nonneg (1-B*v),sq_nonneg ((b-1)*v)]
    have ends w R : ok f w R ↔ cost b f (-b) w-f≤R ∧ cost b f b w-1≤R := by
      have left : cost b f (-b) z=f := by rw [low,inside _ pz z1,ez]; ring
      have right : cost b f b 0=1 := by rw [hi,at0]; ring
      constructor
      · intro h
        have l := h (-b) ⟨le_rfl,by linarith only [pb]⟩ z ⟨pz.le,z1.le⟩
        have r := h b ⟨by linarith only [pb],le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
        rw [left] at l; rw [right] at r; exact ⟨l,r⟩
      · rintro ⟨L,H⟩ c hc v hv; have l := (best v hv).1; have h := (best v hv).2
        unfold cost at *; by_cases ord : w*(1-w)≤v*(1-v)
        · nlinarith only [L,l,mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr ord)]
        · nlinarith only [H,h,mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr (le_of_not_ge ord))]
    have eq : (1+(b-1)*t)^2+f-1=C t := by dsimp [C,B,f,A]; ring
    have safe R : ok f 0 R ↔ A t≤R := by
      rw [ends,low,hi,at0]; dsimp only [f]; constructor
      · intro h; linarith only [h.1]
      · intro h; constructor <;> linarith only [h,Apos]
    have mix R : ok f t R ↔ C t≤R := by rw [ends,low,hi,inside _ pt t1,eq]; simp [C]
    have bound (R w : ℝ) (hw : w∈legal) (cap : ok f w R) : K≤R := by
      rcases hw.1.eq_or_lt with h|h
      · subst w; exact (min_le_left _ _).trans ((safe R).mp cap)
      have limits := (ends w R).mp cap; rw [low,hi] at limits
      by_cases endp : w=1
      · subst w
        rw [at1] at limits
        apply (min_le_left _ _).trans
        dsimp [f,B] at limits
        nlinarith only [limits.1,noisy,sq_nonneg (b-1)]
      have pi := inside w h (lt_of_le_of_ne hw.2 endp); rw [pi] at limits
      rcases le_or_gt w t with le|gt
      · apply (min_le_right _ _).trans; rcases le.eq_or_lt with r|r
        · subst w; simpa [C] using limits.1
        · have c := dec w t r tz.le; dsimp [C] at *; linarith only [limits.1,c]
      · have p := mul_pos (sub_pos.mpr noisy) (sub_pos.mpr gt)
        have plus : 0<2+(b-1)*w+(b-1)*t := by
          nlinarith only [mul_pos (sub_pos.mpr noisy) h,mul_pos (sub_pos.mpr noisy) pt]
        apply (min_le_right _ _).trans; nlinarith only [limits.2,eq,mul_pos p plus]
    have identify (w : ℝ) (hw : w∈legal) (cap : ok f w K) : w=0 ∨ w=t := by
      by_cases zw : w=0
      · exact Or.inl zw
      right; by_contra ne; have e := (ends w K).mp cap; rw [low,hi] at e
      have ka : K≤A t := min_le_left _ _; have kc : K≤C t := min_le_right _ _
      by_cases endp : w=1
      · subst w; rw [at1] at e; dsimp [B,f] at e; nlinarith only [e.1,ka,noisy,sq_nonneg (b-1)]
      have pi := inside w (lt_of_le_of_ne hw.1 (Ne.symm zw)) (lt_of_le_of_ne hw.2 endp)
      rw [pi] at e
      rcases lt_or_gt_of_ne ne with l|l
      · have z := dec w t l tz.le; dsimp only [C] at z kc; linarith only [e.1,kc,z]
      · have p := mul_pos (sub_pos.mpr noisy) (sub_pos.mpr l)
        have plus : 0<2+(b-1)*w+(b-1)*t := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr noisy.le) hw.1,mul_pos (sub_pos.mpr noisy) pt]
        nlinarith only [e.2,kc,eq,mul_pos p plus]
    refine ⟨?_,?_,bound⟩
    · intro w hw; constructor
      · intro h; rcases identify w hw h with rfl|rfl
        · exact Or.inl ⟨rfl,((safe K).mp h).trans (min_le_right _ _)⟩
        · exact Or.inr ⟨rfl,((mix K).mp h).trans (min_le_left _ _)⟩
      · rintro (⟨rfl,e⟩|⟨rfl,e⟩)
        · exact (safe K).mpr (le_min le_rfl e)
        · exact (mix K).mpr (le_min e le_rfl)
    · rcases le_total (A t) (C t) with l|r
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,(safe K).mpr (le_min le_rfl l)⟩
      · exact ⟨t,⟨pt.le,t1.le⟩,(mix K).mpr (le_min r le_rfl)⟩

end MathlibExt.Probability.EntryFeeCovarianceRegretJump
