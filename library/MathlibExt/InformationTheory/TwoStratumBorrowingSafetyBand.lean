/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def riskB (A B C p q : ℝ) := A*p*(1-p)+B*q*(1-q)+C*(p-q)^2
private theorem blend_id {A B : ℝ} (pos : 0 < A + B) (C p q : ℝ) :
    riskB A B C p q=(A+B)/4+(C-A*B/(A+B))*(p-q)^2-
      (A+B)*(q-1/2+A*(p-q)/(A+B))^2 := by
  dsimp [riskB]; field_simp; ring

private theorem blend_worst {A B d : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (pos : 0 < A + B)
    (hd : d ∈ Set.Icc (0 : ℝ) (1 / 2)) (C : ℝ) :
    IsGreatest {r | ∃ p∈Set.Icc (0:ℝ) 1,∃ q∈Set.Icc (0:ℝ) 1,
      |p-q|≤d ∧ riskB A B C p q=r} ((A+B)/4+max 0 (C-A*B/(A+B))*d^2) := by
  let k := C-A*B/(A+B); let u := A/(A+B); let v := B/(A+B)
  have tot : u+v=1 := by dsimp [u,v]; field_simp
  have pu : 0≤u := div_nonneg a pos.le; have pv : 0≤v := div_nonneg b pos.le
  have h0 := hd.1; have h1 := hd.2
  constructor
  · by_cases hk : 0≤k
    · change ∃ _, _; refine ⟨1/2+v*d,⟨by positivity,?_⟩,1/2-u*d,⟨?_,?_⟩,?_,?_⟩
      · nlinarith only [mul_nonneg pu h0,h1,congrArg (fun x : ℝ => x*d) tot]
      · nlinarith only [mul_nonneg pv h0,h1,congrArg (fun x : ℝ => x*d) tot]
      · nlinarith only [mul_nonneg pu h0]
      · rw [show 1/2+v*d-(1/2-u*d)=d by linear_combination d*tot,abs_of_nonneg h0]
      · rw [blend_id pos,max_eq_right hk]
        rw [show 1/2+v*d-(1/2-u*d)=d by linear_combination d*tot]
        have zero : 1/2-u*d-1/2+A*d/(A+B)=0 := by dsimp [u]; ring
        rw [zero]; ring
    · refine ⟨1/2,by constructor <;> norm_num,1/2,by constructor <;> norm_num,by simpa using h0,?_⟩
      rw [max_eq_left (le_of_not_ge hk)]; dsimp [riskB]; ring
  · rintro r ⟨p,_,q,_,diff,rfl⟩; rw [blend_id pos]
    have sq := sq_le_sq₀ (abs_nonneg (p-q)) h0 |>.mpr diff
    rw [sq_abs] at sq
    have st := mul_le_mul_of_nonneg_left sq (le_max_left 0 k)
    have ct := mul_le_mul_of_nonneg_right (le_max_right 0 k) (sq_nonneg (p-q))
    linarith only [st,ct,mul_nonneg pos.le (sq_nonneg (q-1/2+A*(p-q)/(A+B)))]

-- Reading (not proved in Lean here): for two independent samples of $n$ Bernoulli observations
-- at rates $p,q$, the blend $w\bar X+(1-w)\bar Y$ of the sample means has mean squared error
-- $R(p,q)$ for the target $sp+(1-s)q$ (variance plus squared bias). The value $1/(8n)$ is the
-- worst-case risk of the pooled sample mean for the equal-weight target $s=1/2$.
/-- **Greatest value of a two-stratum blend score, and when it stays at most $1/(8n)$.**
Let $n>0$ be a natural number, let $s,w$ be any real numbers, and let $0<d\le1/2$. Put
$A=w^2/n$ and $B=(1-w)^2/n$, and for $p,q\in[0,1]$ let
$R(p,q)=A\,p(1-p)+B\,q(1-q)+(w-s)^2(p-q)^2$. Over all such pairs with $|p-q|\le d$, the
greatest value of $R$ is $(A+B)/4+d^2\max(0,(w-s)^2-AB/(A+B))$, and $R\le 1/(8n)$ on all of
them exactly when $w=1/2$ and $(1/2-s)^2\le 1/(8n)$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise VI.7, pp. 662–663, for estimating a Bernoulli parameter.
Proved here: the greatest value of the score and the band of targets $s$ for equal weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_stratum_borrowing_safety_band (n : ℕ) (num : 0 < n) (s w d : ℝ)
    (radius : d ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let A := w^2/n; let B := (1-w)^2/n
    let scores := {r : ℝ | ∃ p∈Set.Icc (0:ℝ) 1,∃ q∈Set.Icc (0:ℝ) 1,|p-q|≤d ∧
      A*p*(1-p)+B*q*(1-q)+(w-s)^2*(p-q)^2=r}
    IsGreatest scores ((A+B)/4+max 0 ((w-s)^2-A*B/(A+B))*d^2) ∧
    ((∀ r∈scores,r≤1/(8*n)) ↔ w=1/2 ∧ (1/2-s)^2≤1/(8*n)) := by
  let A := w^2/(n:ℝ); let B := (1-w)^2/(n:ℝ); have pn : 0<(n:ℝ) := by exact_mod_cast num
  have pos : 0<A+B := by
    dsimp [A,B]; rw [← add_div]; exact div_pos (by nlinarith [sq_nonneg (w-1/2)]) pn
  have h := blend_worst (show 0≤A by positivity) (show 0≤B by positivity) pos
    ⟨radius.1.le,radius.2⟩ ((w-s)^2)
  refine ⟨h,?_⟩
  have dec : (A+B)/4=1/(8*(n:ℝ))+(w-1/2)^2/(2*n) := by dsimp [A,B]; field_simp; ring
  have eq (e : w=1/2) : A*B/(A+B)=1/(8*(n:ℝ)) := by dsimp [A,B]; rw [e]; field_simp; ring
  constructor
  · intro all; have U := all _ h.1; change (A+B)/4+_≤_ at U; rw [dec] at U
    have v := mul_nonneg (le_max_left 0 ((w-s)^2-A*B/(A+B))) (sq_nonneg d)
    have zz : (w-1/2)^2=0 := by
      by_contra nz
      have sp : 0 < (w-1/2)^2 / (2*n) :=
        div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm nz)) (mul_pos (by norm_num) pn)
      linarith only [U,v,sp]
    have e : w=1/2 := by nlinarith only [zz]
    refine ⟨e,?_⟩
    rw [zz,zero_div,add_zero,eq e,e] at U
    have dpos := sq_pos_of_pos radius.1
    by_contra! no; have g := mul_pos (lt_of_lt_of_le (sub_pos.mpr no) (le_max_right 0 _)) dpos
    linarith
  · rintro ⟨e, safe⟩ r mem; have U := h.2 mem; change r≤(A+B)/4+_ at U
    rw [dec,eq e,e,max_eq_left (sub_nonpos.mpr safe)] at U; simpa using U

end InformationTheory
