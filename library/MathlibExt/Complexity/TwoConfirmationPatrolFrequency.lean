/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# A weighted rational bound behind a patrol-rhythm question

Motivation (not formalized here). Visits are separated by gaps whose lengths vary
stationarily with a uniformly random phase; a single harmonic with angle $\theta$ gives lag-$j$
gap covariance equal to its variance times $\cos(j\theta)$, and $(x,y)=(\cos\theta,\sin\theta)$.
Each visit independently misses with probability $r$, and one waits for two confirmations
after a uniformly timed arrival. The intended reading is that, relative to constant spacing,
the extra mean wait in units of gap variance over mean gap is $1/2+c$: the half from arriving
in a length-biased gap, and $c$ the in-phase part of the remaining wait, given by the
recursions of the main theorem. A mixture of harmonics weights each term by its variance share.
No declaration here proves this reading; the main theorem states only the algebraic bound.
-/

@[expose] public section
namespace MathlibExt.Probability
open Set Filter Topology

private theorem pricing {r x y a b c d : ℝ} (pr : 0 < r) (ur : r < 1) (circle : x ^ 2 + y ^ 2 = 1)
    (one : a = r * (x * (1 + a) - y * b) ∧ b = r * (y * (1 + a) + x * b))
    (two : c = x * (1 + r * c + (1 - r) * a) - y * (r * d + (1 - r) * b) ∧
      d = y * (1 + r * c + (1 - r) * a) + x * (r * d + (1 - r) * b)) :
    1 / 2 + c = (1 - r) ^ 2 * (1 - 2 * r - r ^ 2 + 2 * x) / (2 * (1 - 2 * r * x + r ^ 2) ^ 2) := by
  let D := 1-2*r*x+r^2
  have ux : x≤1 := by nlinarith only [sq_nonneg (x-1),sq_nonneg y,circle]
  have pD : 0<D := by
    dsimp only [D]; nlinarith only [sq_pos_of_pos (sub_pos.mpr ur),
      mul_nonneg pr.le (sub_nonneg.mpr ux)]
  have a0 : D*a=r*x-r^2 := by
    dsimp only [D]; linear_combination (1-r*x)*one.1 - r*y*one.2 - (r^2*(1+a))*circle
  have b0 : D*b=r*y := by dsimp only [D]; linear_combination r*y*one.1+(1-r*x)*one.2-r^2*b*circle
  have c0 : D*c=(x-r)*(1+(1-r)*a)-(1-r)*y*b := by
    dsimp only [D]; linear_combination (1-r*x)*two.1-r*y*two.2-(r^2*c+r*(1+(1-r)*a))*circle
  apply (eq_div_iff (mul_pos (by norm_num) (sq_pos_of_pos pD)).ne').mpr
  linear_combination 2*D*c0+2*(x-r)*(1-r)*a0-2*(1-r)*y*b0 -2*(1-r)*r*circle

/-- **A weighted rational bound over unit vectors whose minimizer moves off $-1$ above one half.**
For $0<r<1$ put $X(r)=-1$ and $H(r)=-(1-r)^2/(2(1+r)^2)$ if $r\le1/2$, and
$X(r)=-(1+2r-3r^2-2r^3)/(2r)$ and $H(r)=-(1-r)/(8r(1+r)^2)$ if $r>1/2$. Then
$-1\le X(r)<1$, and $-1<X(r)$ when $r>1/2$. Let $I$ be a finite index set with positive
weights $w_i$ summing to one, and for each $i$ let $x_i,y_i,a_i,b_i,c_i,d_i$ be real numbers
with $x_i^2+y_i^2=1$ such that
$a_i=r(x_i(1+a_i)-y_ib_i)$, $b_i=r(y_i(1+a_i)+x_ib_i)$,
$c_i=x_i(1+rc_i+(1-r)a_i)-y_i(rd_i+(1-r)b_i)$ and
$d_i=y_i(1+rc_i+(1-r)a_i)+x_i(rd_i+(1-r)b_i)$; in complex form, with $z_i=x_i+\mathrm{i}y_i$,
$\alpha_i=a_i+\mathrm{i}b_i$ and $\gamma_i=c_i+\mathrm{i}d_i$, these say
$\alpha_i=rz_i(1+\alpha_i)$ and $\gamma_i=z_i(1+r\gamma_i+(1-r)\alpha_i)$. Then
$B=\sum_i w_i(1/2+c_i)$ satisfies $H(r)\le B$, with equality if and only if $x_i=X(r)$ for
every $i$. Finally $H(r)/(1-r)$ tends to $-1/32$ as $r$ tends to $1$ from below.

Source: Proved here. -/
theorem two_confirmation_patrol_frequency :
    let X := fun r : ℝ => if r≤1/2 then -1 else -(1+2*r-3*r^2-2*r^3)/(2*r)
    let H := fun r : ℝ => if r≤1/2 then -(1-r)^2/(2*(1+r)^2) else -(1-r)/(8*r*(1+r)^2)
    (∀ r∈Ioo (0:ℝ) 1,X r∈Ico (-1:ℝ) 1 ∧ (1/2<r → X r∈Ioo (-1:ℝ) 1) ∧
      ∀ {I : Type} [Fintype I] (w x y a b c d : I → ℝ),
      (∀ i,0<w i) → (∑ i,w i)=1 → (∀ i,x i^2+y i^2=1) →
      (∀ i,a i=r*(x i*(1+a i)-y i*b i) ∧ b i=r*(y i*(1+a i)+x i*b i)) →
      (∀ i,c i=x i*(1+r*c i+(1-r)*a i)-y i*(r*d i+(1-r)*b i) ∧
        d i=y i*(1+r*c i+(1-r)*a i)+x i*(r*d i+(1-r)*b i)) →
      let B := ∑ i,w i*(1/2+c i); H r≤B ∧ (B=H r ↔ ∀ i,x i=X r)) ∧
      Tendsto (fun r : ℝ => H r/(1-r)) (𝓝[<] 1) (𝓝 (-1/32)) := by
  classical
  intro X H; constructor
  · intro r hr; have p := hr.1; have u := hr.2
    let center := -(1+2*r-3*r^2-2*r^3)/(2*r); have den := mul_pos (by norm_num : (0:ℝ)<2) p
    have mid (gt : 1/2<r) : center∈Ioo (-1:ℝ) 1 := by
      constructor
      · apply (lt_div_iff₀ den).mpr
        nlinarith only [mul_pos (show 0<2*r-1 by linarith) (sq_pos_of_pos (show 0<1+r by linarith))]
      · apply (div_lt_iff₀ den).mpr
        nlinarith only [mul_pos (sub_pos.mpr u) (show 0<1+5*r+2*r^2 by positivity)]
    refine ⟨?_,fun gt => ?_,?_⟩
    · dsimp only [X]; split_ifs with h
      · constructor <;> norm_num
      · exact ⟨(mid (lt_of_not_ge h)).1.le,(mid (lt_of_not_ge h)).2⟩
    · dsimp only [X]; rw [ite_eq_right (not_le.mpr gt)]; exact mid gt
    · intro I _ w x y a b c d pos unit circle one two B
      have row i : H r≤1/2+c i ∧ (1/2+c i=H r ↔ x i=X r) := by
        let t := x i; let D := 1-2*r*t+r^2
        have px : -1≤t ∧ t≤1 := by
          dsimp only [t]; constructor <;>
            nlinarith only [circle i,sq_nonneg (y i),sq_nonneg (x i-1),sq_nonneg (x i+1)]
        have pD : 0<D := by
          dsimp only [D]; nlinarith only [sq_pos_of_pos (sub_pos.mpr u),
            mul_nonneg p.le (sub_nonneg.mpr px.2)]
        have v := pricing p u (circle i) (one i) (two i)
        have plus : 0<(1+r)^2 := sq_pos_of_pos (by linarith)
        let A := (1-r)^2; have pA : 0<A := sq_pos_of_pos (sub_pos.mpr u)
        have price : (1/2+c i)*(2*D^2)=A*(1-2*r-r^2+2*t) :=
          (eq_div_iff (mul_pos (by norm_num) (sq_pos_of_pos pD)).ne').mp v
        by_cases h : r≤1/2
        · have ex : (1/2+c i-H r)*(2*D^2*(1+r)^2)=
              A*(t+1)*(2*(1+r)^2*(1-2*r)+4*r^2*(t+1)) := by
            have h0 : H r*(2*(1+r)^2)= -A := by
              dsimp only [H,A]; rw [ite_eq_left h]; exact div_mul_cancel₀ _ (by positivity)
            linear_combination (1+r)^2*price-D^2*h0
          have q : 0≤2*(1+r)^2*(1-2*r) := by apply mul_nonneg (by positivity); linarith
          have positive (lt : -1<t) : H r<1/2+c i := by
            have a := mul_pos (mul_pos pA (by linarith : 0<t+1))
              (show 0<2*(1+r)^2*(1-2*r)+4*r^2*(t+1) by
                nlinarith only [q,mul_pos (sq_pos_of_pos p) (show 0<t+1 by linarith)])
            exact sub_pos.mp (pos_of_mul_pos_left (ex ▸ a) (by positivity))
          dsimp only [X]; rw [ite_eq_left h]; rcases eq_or_lt_of_le px.1 with e|lt
          · have z : 1/2+c i=H r := by
              apply sub_eq_zero.mp
              apply (mul_eq_zero.mp _).resolve_right (by positivity : 2*D^2*(1+r)^2≠0)
              rw [ex,←e]; ring
            exact ⟨z.ge,iff_of_true z e.symm⟩
          · exact ⟨(positive lt).le,iff_of_false (positive lt).ne' lt.ne'⟩
        · have ex : (1/2+c i-H r)*(8*r*(1+r)^2*D^2)=(1-r)*(2*r)^2*(t-center)^2 := by
            have h0 : H r*(8*r*(1+r)^2)= -(1-r) := by
              dsimp only [H]; rw [ite_eq_right h]; exact div_mul_cancel₀ _ (by positivity)
            have id : (2*r)*center= -(1+2*r-3*r^2-2*r^3) := by
              dsimp only [center]; field_simp
            rw [mul_assoc (1-r),show (2*r)^2*(t-center)^2=((2*r)*t-(2*r)*center)^2 by ring]
            rw [id]; linear_combination (4*r*(1+r)^2)*price-D^2*h0
          have eq := sq_nonneg (t-center)
          have coeff : 0<(1-r)*(2*r)^2 := mul_pos (sub_pos.mpr u) (sq_pos_of_pos den)
          have fac : 0<8*r*(1+r)^2*D^2 := by positivity
          refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (ex ▸ mul_nonneg coeff.le eq) fac),?_⟩
          rw [show X r=center from ite_eq_right h,←sub_eq_zero,←mul_left_inj' fac.ne',zero_mul,ex]
          simp [coeff.ne',t,sub_eq_zero]
      have lower := Finset.sum_le_sum (s:=Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_left (row i).1 (pos i).le)
      rw [←Finset.sum_mul,unit,one_mul] at lower; refine ⟨lower,?_⟩; constructor
      · intro eq i; by_contra! ne
        have more := Finset.sum_lt_sum (s:=Finset.univ)
          (fun j _ => mul_le_mul_of_nonneg_left (row j).1 (pos j).le)
          ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (row i).1
            (Ne.symm fun h => ne ((row i).2.mp h))) (pos i)⟩
        rw [←Finset.sum_mul,unit,one_mul] at more; exact (lt_of_lt_of_eq more eq).false
      · intro eq; dsimp only [B]; simp_rw [(row _).2.mpr (eq _)]; rw [←Finset.sum_mul,unit,one_mul]
  · have cont : ContinuousAt (fun r : ℝ => -1/(8*r*(1+r)^2)) 1 := by fun_prop (disch := norm_num)
    have lim : Tendsto (fun r : ℝ => -1/(8*r*(1+r)^2)) (𝓝[<] 1) (𝓝 (-1/32)) := by
      convert cont.tendsto.mono_left nhdsWithin_le_nhds using 1; norm_num
    have band : Ioi (1/2:ℝ) ∈ 𝓝[<] (1:ℝ) := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
    apply lim.congr'; filter_upwards [self_mem_nhdsWithin,band] with r lo hi
    dsimp only [H]; rw [ite_eq_right (not_le.mpr hi)]
    field_simp [sub_ne_zero.mpr (show (1:ℝ)≠r from (ne_of_lt lo).symm)]

end MathlibExt.Probability
