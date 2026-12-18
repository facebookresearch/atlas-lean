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
# Two ordered cutoffs identify a shared minimum-or-maximum reporting mode

Motivation (not formalized here): group four independent draws from one ordered law into two
pairs, and let an independent common coin choose the smaller member of each pair with
probability $(1+z)/2$, otherwise the larger. If $x$ is the cumulative mass at a cutoff, the
probability that the first report is at most the cutoff, and the probability that both reports
are, form the pair $R(x, z)$ of `shared_extreme_mode_pair_inverse`. For interior coin
probabilities, readings at two cutoffs with strictly increasing interior cumulative masses in
both fits identify both masses and the coin bias, while one cutoff does not.
-/

namespace InformationTheory

private noncomputable def pairExtreme (p u : ℝ) : ℝ × ℝ :=
  let low := p^2; let high := 1-(1-p)^2; let w := (1+u)/2
  (w*high+(1-w)*low,w*high^2+(1-w)*low^2)

private theorem pairExtreme_stats (p u : ℝ) :
    (pairExtreme p u).1=p+u*(p*(1-p)) ∧
      (pairExtreme p u).2-(pairExtreme p u).1^2=(1-u^2)*(p*(1-p))^2 := by
  dsimp [pairExtreme]; constructor <;> ring

private theorem folded_stretch {p q P Q t k : ℝ} (p0 : 0 < p) (q1 : q < 1)
    (P0 : 0 < P) (Q1 : Q < 1) (order : P < Q)
    (ap : p = P + t * P * (1 - P)) (aq : q = Q + t * Q * (1 - Q))
    (xp : p * (1 - p) = k * (P * (1 - P))) (xq : q * (1 - q) = k * (Q * (1 - Q))) : t = 0 := by
  have P1 : P<1 := order.trans Q1; have Q0 := P0.trans order
  have rep (x y : ℝ) (y0 : 0<y) (y1 : y<1) (a : x=y+t*y*(1-y))
      (b : x*(1-x)=k*(y*(1-y))) : (1+t*(1-y))*(1-t*y)=k := by
    apply mul_left_cancel₀ (mul_pos y0 (sub_pos.mpr y1)).ne'
    rw [a] at b; linear_combination b
  have eqn := (rep p P P0 P1 ap xp).trans (rep q Q Q0 Q1 aq xq).symm
  have f : (t*(Q-P))*(2+t*(1-P-Q))=0 := by linear_combination eqn
  have a : 0<1+t*(1-P) := by
    apply pos_of_mul_pos_right (a:=P) _ P0.le
    linarith only [show P*(1+t*(1-P))=p by linear_combination -ap,p0]
  have b : 0<1-t*Q := by
    apply pos_of_mul_pos_right (a:=1-Q) _ (sub_nonneg.mpr Q1.le)
    linarith only [show (1-Q)*(1-t*Q)=1-q by linear_combination aq,q1]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (by linarith only [a,b]))).resolve_right
    (sub_pos.mpr order).ne'

/-- **Two ordered cutoffs identify a shared minimum-or-maximum reporting mode.**
For real $x$ and $z$ put $w = (1+z)/2$ and

$$R(x, z) = \bigl(w(1-(1-x)^2) + (1-w)x^2,\ w(1-(1-x)^2)^2 + (1-w)x^4\bigr).$$

If $0 < p < q < 1$, $0 < P < Q < 1$, $|u| < 1$ and $|v| < 1$, then $R(p, u) = R(P, v)$
and $R(q, u) = R(Q, v)$ hold if and only if $p = P$, $q = Q$ and $u = v$. At a single
cutoff two different fits can agree: $R(2/5, 5/12) = R(3/5, -5/12)$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.19, p. 178, for order statistics of independent observations.
Proved here: the identification of $p$, $q$ and $u$ from the values of $R$ at two cutoffs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_extreme_mode_pair_inverse {p q P Q u v : ℝ}
    (p0 : 0 < p) (pq : p < q) (q1 : q < 1) (P0 : 0 < P) (PQ : P < Q) (Q1 : Q < 1)
    (hu : |u| < 1) (hv : |v| < 1) :
    let read := fun x z : ℝ =>
      let lo := x^2; let hi := 1-(1-x)^2; let w := (1+z)/2
      (w*hi+(1-w)*lo,w*hi^2+(1-w)*lo^2)
    ((read p u=read P v ∧ read q u=read Q v) ↔ p=P ∧ q=Q ∧ u=v) ∧
      read (2/5) (5/12)=read (3/5) (-(5/12)) := by
  refine ⟨⟨?_,?_⟩,by norm_num⟩
  · rintro ⟨h,g⟩
    let A := Real.sqrt (1-u^2); let B := Real.sqrt (1-v^2)
    have pos (s : ℝ) (hs : |s|<1) : 0<1-s^2 := by
      nlinarith only [mul_self_lt_mul_self (abs_nonneg s) hs,sq_abs s]
    have ap : 0<A := Real.sqrt_pos.mpr (pos u hu); have bp : 0<B := Real.sqrt_pos.mpr (pos v hv)
    have sa : A^2=1-u^2 := Real.sq_sqrt (pos u hu).le
    have sb : B^2=1-v^2 := Real.sq_sqrt (pos v hv).le
    let k := B/A; let t := v-k*u
    have atCut (x y : ℝ) (xx : x ∈ Set.Ioo (0:ℝ) 1) (yy : y ∈ Set.Ioo (0:ℝ) 1)
        (e : pairExtreme x u=pairExtreme y v) : x=y+t*y*(1-y) ∧ x*(1-x)=k*(y*(1-y)) := by
      obtain ⟨m,s⟩ := pairExtreme_stats x u; obtain ⟨M,S⟩ := pairExtreme_stats y v
      rw [e] at m s; have eqn : (A*(x*(1-x)))^2=(B*(y*(1-y)))^2 := by
        rw [mul_pow A,mul_pow B,sa,sb]; linarith only [s,S]
      have b : A*(x*(1-x))=B*(y*(1-y)) :=
        (sq_eq_sq₀ (mul_pos ap (mul_pos xx.1 (sub_pos.mpr xx.2))).le
          (mul_pos bp (mul_pos yy.1 (sub_pos.mpr yy.2))).le).mp eqn
      have scale : x*(1-x)=k*(y*(1-y)) := by dsimp [k]; field_simp; linear_combination b
      refine ⟨?_,scale⟩; dsimp [t]; rw [scale] at m; linear_combination M-m
    obtain ⟨e,s⟩ := atCut p P ⟨p0,pq.trans q1⟩ ⟨P0,PQ.trans Q1⟩ h
    obtain ⟨f,r⟩ := atCut q Q ⟨p0.trans pq,q1⟩ ⟨P0.trans PQ,Q1⟩ g
    have zero := folded_stretch p0 q1 P0 Q1 PQ e f s r
    rw [zero] at e f; have pp : p=P := by linarith
    have qq : q=Q := by linarith
    change pairExtreme p u=pairExtreme P v at h
    have mean := (pairExtreme_stats p u).1; rw [h,(pairExtreme_stats P v).1,pp] at mean
    exact ⟨pp,qq,mul_right_cancel₀ (mul_pos P0 (sub_pos.mpr (PQ.trans Q1))).ne'
      (add_left_cancel mean.symm)⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end InformationTheory
