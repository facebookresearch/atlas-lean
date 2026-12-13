/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A hidden lower load behind product-estimator budgets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan motivates estimating a mean by oracle queries.
The per-unit loads $v$ and $c/v$ have fixed product $c>0$, with $0<l\le v\le h$.
For budget $B>0$ and ratio $x>0$, continuous efforts $E_1=Bx/(1+x)$ and $E_2=B/(1+x)$
yield independent nonzero-mean estimates with relative variances $v/E_1$ and $c/(vE_2)$.
The physical excess is the relative variance of their product.
-/

@[expose] public section
namespace MathlibExt.Probability.ReciprocalOracleBudgetSurvey
open Real

/-- **Squared optimal effort ratio quoted by a reciprocal-load budget survey.**
At budget $B$ the unconstrained squared ratio is $(1+aB)/(1+bB)$; the survey
clips it at $k^2$. For per-unit loads $(v,c/v)$ with $c>0$ and $0<l\le v\le h$ the
coordinates are $a=h/c$, $b=1/h$, $k=lh/c$. Thus they encode both endpoints and the
common load product. The asymmetric regime below is $0<b$, $1<k$ and
$bk^2<a$. The effort ratio is first effort divided by second effort.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers oracle averages. Here independent
factor estimates share a budget and one load can rise only at the expense of the other. -/
noncomputable def survey (a b k B : ℝ) := min (k^2) ((1+a*B)/(1+b*B))

private noncomputable def phi (U V x : ℝ) := (1+x)*(U/x+V)

private theorem change (U V x y : ℝ) (px : 0 < x) (py : 0 < y) :
    (phi U V x-phi U V y)*(x*y)=(x-y)*(V*x*y-U) := by
  dsimp [phi]; field_simp [px.ne',py.ne']; ring

private theorem optimum (a b k B : ℝ) (pb : 0 < b) (pk : 1 < k) (gap : b * k ^ 2 < a)
    (pB : 0 < B) :
    let bill := fun s x : ℝ ↦ phi (1+B*s) (1+B*(a*b/s)) x
    let R := fun x ↦ max (bill a x) (bill (k*b) x)
    let z := sqrt (survey a b k B)
    0<z ∧ (∀ x>0,∀ s∈Set.Icc (k*b) a,bill s x≤R x) ∧
      ∀ x>0,x≠z → R z<R x := by
  intro bill R z
  have k0 := zero_lt_one.trans pk
  have kb := mul_pos k0 pb
  have kk : k<k^2 := by nlinarith only [mul_pos k0 (sub_pos.mpr pk)]
  have la : k*b<a := by nlinarith only [gap,mul_lt_mul_of_pos_left kk pb]
  have pa := kb.trans la
  let U := 1+B*a; let V := 1+B*b; let w := sqrt (U/V)
  have u0 : 0<U := by dsimp [U]; positivity
  have v0 : 0<V := by dsimp [V]; positivity
  have w0 : 0<w := sqrt_pos_of_pos (div_pos u0 v0)
  have ww : V*w^2=U := by dsimp only [w]; rw [sq_sqrt (div_pos u0 v0).le]; field_simp
  have sA x : bill a x=phi U V x := by dsimp [bill,U,V]; rw [mul_div_cancel_left₀ _ pa.ne']
  let L := 1+B*(k*b); let H := 1+B*(a/k)
  have sL x : bill (k*b) x=phi L H x := by
    dsimp [bill,L,H]; rw [mul_div_mul_right _ _ pb.ne']
  have vh : 0<H := by dsimp [H]; positivity
  have lh : L<H := by
    have h : k*b<a/k := (lt_div_iff₀ k0).mpr (by linarith only [gap])
    dsimp only [L,H]; linarith only [mul_lt_mul_of_pos_left h pB]
  have boundH {x s : ℝ} (px : 0<x) (xk : x≤k) (hs : s∈Set.Icc (k*b) a) :
      bill s x≤bill a x := by
    have ps := kb.trans_le hs.1
    have sub : 0≤s-b*x := by nlinarith only [hs.1,mul_le_mul_of_nonneg_left xk pb.le]
    have id : (bill a x-bill s x)*(x*s)=(1+x)*B*(a-s)*(s-b*x) := by
      rw [sA]; dsimp [phi,U,V,bill]; field_simp [px.ne',ps.ne']; ring
    have f := mul_nonneg (by linarith : 0 ≤ 1+x) pB.le
    have nn := mul_nonneg (mul_nonneg f (sub_nonneg.mpr hs.2)) sub
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (id ▸ nn) (mul_pos px ps))
  have boundL {x s : ℝ} (px : 0<x) (kx : k≤x) (hs : s∈Set.Icc (k*b) a) :
      bill s x≤bill (k*b) x := by
    have ps := kb.trans_le hs.1
    have sub : 0 ≤ a*x-k*s := by
      nlinarith only [mul_le_mul_of_nonneg_left kx pa.le, mul_le_mul_of_nonneg_left hs.2 k0.le]
    have id : (bill (k*b) x-bill s x)*(x*s*k)=(1+x)*B*(s-k*b)*(a*x-k*s) := by
      rw [sL]; dsimp [phi,L,H,bill]; field_simp [px.ne',ps.ne',k0.ne']; ring
    have f := mul_nonneg (by linarith : 0 ≤ 1+x) pB.le
    have nn := mul_nonneg (mul_nonneg f (sub_nonneg.mpr hs.1)) sub
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (id ▸ nn) (mul_pos (mul_pos px ps) k0))
  have high x (px : 0<x) (le : x≤k) : R x=bill a x := max_eq_left (boundH px le ⟨le_rfl,la.le⟩)
  have low x (px : 0<x) (le : k≤x) : R x=bill (k*b) x := max_eq_right (boundL px le ⟨la.le,le_rfl⟩)
  have zm : z=min k w := by
    dsimp only [z,survey,w,U,V]
    rw [show a*B=B*a by ring,show b*B=B*b by ring,Monotone.map_min sqrt_monotone,Real.sqrt_sq k0.le]
  have pz : 0<z := zm ▸ lt_min k0 w0
  refine ⟨pz,?_,?_⟩
  · intro x px s hs; rcases le_total x k with le|le
    · exact (boundH px le hs).trans (le_max_left ..)
    · exact (boundL px le hs).trans (le_max_right ..)
  · intro x px diff
    rcases le_total w k with wk|kw
    · rw [min_eq_right wk] at zm; rw [zm,high w w0 wk]
      apply lt_of_lt_of_le _ (le_max_left ..); rw [sA,sA]
      have id := change U V x w px w0
      have zz : 0<(x-w)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (zm ▸ diff))
      apply sub_pos.mp; apply pos_of_mul_pos_left (b:=x*w) _ (mul_pos px w0).le
      rw [id,←ww]; nlinarith only [mul_pos (mul_pos v0 w0) zz]
    · rw [min_eq_left kw] at zm; rw [zm] at diff ⊢
      rcases lt_or_gt_of_ne diff with xk|kx
      · rw [high k k0 le_rfl,high x px xk.le,sA,sA]
        have id := change U V x k px k0
        have neg : V*x*k-U<0 := by
          have z1 := mul_lt_mul_of_pos_right xk k0
          have z2 := pow_le_pow_left₀ k0.le kw 2
          nlinarith only [ww,mul_lt_mul_of_pos_left z1 v0,mul_le_mul_of_nonneg_left z2 v0.le]
        have more := mul_pos_of_neg_of_neg (sub_neg.mpr xk) neg
        exact sub_pos.mp (pos_of_mul_pos_left (id ▸ more) (mul_pos px k0).le)
      · rw [low k k0 le_rfl,low x px kx.le,sL,sL]
        have id := change L H x k px k0
        have pos : 0<H*x*k-L := by
          have x1 := pk.trans kx; have h := lt_mul_of_one_lt_right vh x1
          nlinarith only [lh,h,lt_mul_of_one_lt_right (mul_pos vh px) pk]
        have more := mul_pos (sub_pos.mpr kx) pos
        exact sub_pos.mp (pos_of_mul_pos_left (id ▸ more) (mul_pos px k0).le)

private theorem cutoff (a b k : ℝ) (pb : 0 < b) (pk : 1 < k) (gap : b * k ^ 2 < a) :
    ∃ t>0,(∀ B>0,B<t → survey a b k B=(1+a*B)/(1+b*B)) ∧ ∀ B≥t,survey a b k B=k^2 := by
  let t := (k^2-1)/(a-b*k^2)
  have den := sub_pos.mpr gap
  have top : 0<k^2-1 := by nlinarith only [mul_pos (sub_pos.mpr pk) (by linarith : 0<k+1)]
  have pt : 0<t := div_pos top den; have eq : t*(a-b*k^2)=k^2-1 := div_mul_cancel₀ _ den.ne'
  refine ⟨t,pt,?_,?_⟩
  · intro B hB lt; apply min_eq_right; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [eq,mul_lt_mul_of_pos_right lt den]
  · intro B le; have hB := pt.trans_le le
    apply min_eq_left; apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [eq,mul_le_mul_of_nonneg_right le den.le]

/-- **A full budget survey identifies three load parameters, while bounded surveys may not.**
Assume $b>0$, $k>1$, $bk^2<a$. Write $s=v/c$ for the first normalized
load, so $kb\le s\le a$, and let $x>0$ be the effort ratio at budget $B>0$.
With the independent estimates and continuous efforts above, the relative variance of the
product is $(1+v/E_1)(1+c/(vE_2))-1$. Multiplying by $B^2/c$ gives the normalized excess
$(1+x)((1+Bs)/x+1+Bab/s)$. Its worst value over loads occurs at an endpoint and is uniquely
minimized over $x$ by the square root of the survey quote.
Within this regime, equality of the entire squared-ratio curve is equivalent
to equality of all three parameters. Nevertheless for every positive budget
ceiling two distinct plateau parameters at $a=4,b=1$ give identical quotes
through that ceiling and different complete curves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a bounded oracle average. The
budget-dependent plateau and its identifiability concern a product of two independent estimates
with reciprocal per-unit loads. -/
theorem identify (a b k A d K : ℝ) (pb : 0 < b) (pk : 1 < k) (gap : b * k ^ 2 < a)
    (pd : 0 < d) (pK : 1 < K) (other : d * K ^ 2 < A) :
    (∀ B>0,let bill := fun s x : ℝ ↦ (1+x)*((1+B*s)/x+(1+B*(a*b/s)))
           let R := fun x ↦ max (bill a x) (bill (k*b) x)
           let z := sqrt (survey a b k B)
           0<z ∧ (∀ x>0,∀ s∈Set.Icc (k*b) a,bill s x≤R x) ∧ ∀ x>0,x≠z → R z<R x) ∧
    ((∀ B>0,survey a b k B=survey A d K B) ↔ a=A ∧ b=d ∧ k=K) ∧
    ∀ D>0,∃ h H : ℝ,1<h ∧ h<H ∧ H<2 ∧ (∀ B∈Set.Ioc (0:ℝ) D,survey 4 1 h B=survey 4 1 H B) ∧
      ∃ B>0,survey 4 1 h B≠survey 4 1 H B := by
  refine ⟨fun B pB ↦ optimum a b k B pb pk gap pB,?_,?_⟩
  · obtain ⟨t,pt,small,big⟩ := cutoff a b k pb pk gap
    obtain ⟨T,pT,sm,lg⟩ := cutoff A d K pd pK other
    refine ⟨?_,?_⟩
    · intro same; have top := same (max t T) (lt_of_lt_of_le pt (le_max_left ..))
      rw [big _ (le_max_left ..),lg _ (le_max_right ..)] at top
      have c : k=K := by nlinarith only [top,pk,pK]
      let x := min t T/3; have px : 0<x := div_pos (lt_min pt pT) (by norm_num)
      have st : 2*x<t := by dsimp [x]; linarith only [min_le_left t T,pt]
      have sT : 2*x<T := by dsimp [x]; linarith only [min_le_right t T,pT]
      have cross (B : ℝ) (p : 0<B) (lt : B<t) (LT : B<T) : (a+d-A-b)+B*(a*d-A*b)=0 := by
        have e := same B p; rw [small B p lt,sm B p LT] at e
        have h := (div_eq_div_iff (by positivity : 1+b*B≠0) (by positivity : 1+d*B≠0)).mp e
        apply mul_left_cancel₀ p.ne'; linear_combination h
      have e := cross x px (by linarith) (by linarith)
      have f := cross (2*x) (by positivity) st sT
      have prod : a*d=A*b := by apply mul_left_cancel₀ px.ne'; linear_combination f-e
      have lin : a+d=A+b := by rw [prod] at e; linarith only [e]
      have extra : 0 < k^2-1 := by nlinarith only [pk,sq_nonneg (k-1)]
      have ab : b<a := by nlinarith only [gap,mul_pos pb extra]
      have bd : b=d := by
        apply mul_left_cancel₀ (sub_pos.mpr ab).ne'; linear_combination -prod+b*lin
      exact ⟨by linarith only [bd,lin],bd,c⟩
    · rintro ⟨rfl,rfl,rfl⟩ B _; rfl
  · intro D pD; let z := (1+4*D)/(1+D); let r := sqrt z
    have den : 0<1+D := by linarith
    have one : 1<z := (one_lt_div den).mpr (by linarith)
    have four : z<4 := (div_lt_iff₀ den).mpr (by linarith)
    have rs : r^2=z := sq_sqrt (zero_lt_one.trans one).le
    have non := sqrt_nonneg z; change 0≤r at non
    have p : 1<r := by nlinarith only [rs,one,non]
    have l : r<2 := by nlinarith only [rs,four,non]
    let h := (r+2)/2; let H := (h+2)/2
    have rh : r<h := by dsimp [h]; linarith
    have hh : h<2 := by dsimp [h]; linarith
    have lt : h<H := by dsimp [H]; linarith
    have high : H<2 := by dsimp [H]; linarith
    have po := p.trans rh; refine ⟨h,H,po,lt,high,?_,?_⟩
    · intro B hb; have dB : 0<1+B := by linarith only [hb.1]
      have le : (1+4*B)/(1+B)≤z := (div_le_div_iff₀ dB den).mpr (by nlinarith only [hb.2])
      have m := pow_le_pow_left₀ non rh.le 2; have n := pow_le_pow_left₀ non (rh.trans lt).le 2
      simp only [survey,one_mul, min_eq_right (le.trans (rs ▸ m)),min_eq_right (le.trans (rs ▸ n))]
    · have h2 : 1*h^2<4 := by nlinarith only [mul_pos (sub_pos.mpr hh) (show 0<2+h by linarith)]
      obtain ⟨x,px,_,endh⟩ := cutoff 4 1 h (by norm_num) po h2
      have H2 : 1*H^2<4 := by nlinarith only [mul_pos (sub_pos.mpr high) (show 0<2+H by linarith)]
      obtain ⟨y,_,_,endH⟩ := cutoff 4 1 H (by norm_num) (po.trans lt) H2
      refine ⟨max x y,px.trans_le (le_max_left ..),?_⟩
      rw [endh _ (le_max_left ..),endH _ (le_max_right ..)]
      nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<H+h by linarith)]

end MathlibExt.Probability.ReciprocalOracleBudgetSurvey
