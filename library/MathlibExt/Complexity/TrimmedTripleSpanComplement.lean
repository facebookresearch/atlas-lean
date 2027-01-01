/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **A secretly trimmed triple span leaves at most one complementary endpoint-mass fit.**
On three consecutive sites take positive masses $a,b,c$ totaling one. Orient the row so
$a<c$. Record iid pair spans. Independently of a fresh iid triple, toss a coin of fixed
bias $w\in[0,1]$ to delete a smallest observation with probability $w$ and a largest
otherwise. Record the remaining span. Put $s=a+c$,
$k=ac$, $H=wa+(1-w)c$, and $K=k+s(1-s)$. The two histograms determine $k$ and $H$.
The endpoint sum of a rival is either $s$, or $1-s$ with $H=K$. A candidate $S$ from that
list fits exactly when $S^2>4k$ and $H^2-SH+k\le0$. Once $S$ is given the endpoints and
the deletion probability are unique, including at a deterministic deletion. The unreported
span-zero frequencies are redundant, since each experiment has a normalized histogram.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The trimmed span fit and its admissibility test are derived here. -/
theorem trimmed_triple_span_complement (a b c w : ℝ) (pa : 0 < a) (pb : 0 < b)
    (ac : a < c) (unit : a + b + c = 1) (pw : w ∈ Icc (0 : ℝ) 1) :
    let s := a+c; let k := a*c; let h := w*a+(1-w)*c; let K := k+s*(1-s)
    let raw := fun a b c w : ℝ => (a*c,b*(a+c),a*c*(w*a+(1-w)*c),
      w*(a^2*b+b^2*c+2*a*b*c)+(1-w)*(a*b^2+b*c^2+2*a*b*c))
    let fit := fun S A B C W : ℝ => 0<A ∧ 0<B ∧ A<C ∧ A+B+C=1 ∧ W∈Icc (0:ℝ) 1 ∧
      A+C=S ∧ raw A B C W=raw a b c w
    fit s a b c w ∧ (∀ S : ℝ,(∃ A B C W,fit S A B C W) ↔
      (S=s ∨ (S=1-s ∧ h=K)) ∧ 4*k<S^2 ∧ h^2-S*h+k≤0) ∧
      ∀ S A B C W,fit S A B C W → A=(S-Real.sqrt (S^2-4*k))/2 ∧ B=1-S ∧
        C=S-A ∧ W=(C-h)/(C-A) := by
  intro s k h K raw fit; have pc := pa.trans ac; have pk := mul_pos pa pc
  have ps : 0<s := add_pos pa pc
  have b0 : b=1-s := by dsimp only [s]; linarith only [unit]
  have middle (a b c w : ℝ) (norm : a+b+c=1) :
      w*(a^2*b+b^2*c+2*a*b*c)+(1-w)*(a*b^2+b*c^2+2*a*b*c)=
      b*(a*c+b*(a+c)+(2*(a+c)-1)*(w*a+(1-w)*c)) := by
    rw [show b=1-a-c by linarith only [norm]]; ring
  have deduce S A B C W (f : fit S A B C W) :
      A*C=k ∧ W*A+(1-W)*C=h ∧ B*S=b*s ∧ B=1-S ∧ A+C=S ∧
        (S=s ∨ S=1-s ∧ h=K) := by
    obtain ⟨_,_,_,norm,_,tot,eq⟩ := f; dsimp only [raw] at eq; simp only [Prod.mk.injEq] at eq
    obtain ⟨prod,odd,wide,m⟩ := eq; change A*C=k at prod; rw [tot] at odd
    change A*C*(W*A+(1-W)*C)=k*h at wide; rw [prod] at wide
    have v := mul_left_cancel₀ pk.ne' wide; have bc : B=1-S := by linarith only [norm,tot]
    refine ⟨prod,v,odd,bc,tot,?_⟩
    have z : (S-s)*(S+s-1)=0 := by rw [bc,b0] at odd; linear_combination -odd
    rcases mul_eq_zero.mp z with eq|eq
    · exact Or.inl (sub_eq_zero.mp eq)
    have ss : S=1-s := by linarith only [eq]
    by_cases same : S=s
    · exact Or.inl same
    rw [middle _ _ _ _ norm,middle _ _ _ _ unit,prod,tot,v,odd,bc,b0] at m
    change (1-S)*(k+(1-s)*s+(2*S-1)*h)=(1-s)*(k+(1-s)*s+(2*s-1)*h) at m
    rw [ss] at m; have e : (S-s)*(h-K)=0 := by rw [ss]; dsimp only [K]; linear_combination m
    exact Or.inr ⟨ss,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr same))⟩
  refine ⟨⟨pa,pb,ac,unit,pw,rfl,rfl⟩,?_,?_⟩
  · intro S; constructor
    · rintro ⟨A,B,C,W,f⟩; obtain ⟨prod,v,_,_,tot,locus⟩ := deduce _ _ _ _ _ f
      obtain ⟨_,_,lt,_,weights,_,_⟩ := f
      have lo : A≤h := by
        nlinarith only [v,mul_nonneg (sub_nonneg.mpr weights.2) (sub_pos.mpr lt).le]
      have hi : h≤C := by nlinarith only [v,mul_nonneg weights.1 (sub_pos.mpr lt).le]
      exact ⟨locus,by rw [←tot,←prod]; nlinarith only [sq_pos_of_pos (sub_pos.mpr lt)],
        by rw [←tot,←prod]; nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]⟩
    · rintro ⟨loc,disc,inside⟩; have box : 0<S ∧ S<1 := by
        rcases loc with l|⟨l,_⟩ <;> rw [l] <;> constructor <;> linarith only [pb,b0,ps]
      let D := Real.sqrt (S^2-4*k); have dd : D^2=S^2-4*k := Real.sq_sqrt (sub_nonneg.mpr disc.le)
      have pd : 0<D := Real.sqrt_pos.mpr (sub_pos.mpr disc)
      let A := (S-D)/2; let C := (S+D)/2
      have sum : A+C=S := by dsimp [A,C]; ring
      have prod : A*C=k := by dsimp only [A,C]; linear_combination -dd/4
      have pC : 0<C := half_pos (add_pos box.1 pd)
      have pA : 0<A := pos_of_mul_pos_left (prod ▸ pk) pC.le
      have lt : A<C := by dsimp only [A,C]; linarith only [pd]
      have bet : (h-A)*(h-C)≤0 := by rw [←sum,←prod] at inside; nlinarith only [inside]
      have lo : A≤h := by
        by_contra! l; exact (not_lt_of_ge bet)
          (mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr (l.trans lt)))
      have hi : h≤C := by
        by_contra! l; exact (not_lt_of_ge bet) (mul_pos (sub_pos.mpr (lt.trans l)) (sub_pos.mpr l))
      let W := (C-h)/(C-A); have wv : W*(C-A)=C-h := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
      have v : W*A+(1-W)*C=h := by linear_combination -wv
      have odd : (1-S)*S=b*s := by rw [b0]; rcases loc with e|⟨e,_⟩ <;> rw [e]; ring
      refine ⟨A,1-S,C,W,pA,sub_pos.mpr box.2,lt,by linarith only [sum],
        ⟨div_nonneg (sub_nonneg.mpr hi) (sub_pos.mpr lt).le,(div_le_one (sub_pos.mpr lt)).mpr
          (by linarith only [lo])⟩,sum,?_⟩
      dsimp only [raw]; simp only [Prod.mk.injEq]; refine ⟨prod,by rw [sum]; exact odd,?_,?_⟩
      · change A*C*(W*A+(1-W)*C)=k*h; rw [prod,v]
      · rw [middle _ _ _ _ (by linarith only [sum]),middle _ _ _ _ unit,prod,sum,v,odd]
        change (1-S)*(k+b*s+(2*S-1)*h)=b*(k+b*s+(2*s-1)*h)
        rw [b0]; rcases loc with l|⟨l,res⟩
        · rw [l]
        · rw [l,res]; dsimp only [K]; ring
  · intro S A B C W f; obtain ⟨prod,v,_,bb,sum,_⟩ := deduce _ _ _ _ _ f
    have lt := f.2.2.1; have sq : S^2-4*k=(C-A)^2 := by rw [←sum,←prod]; ring
    rw [sq,Real.sqrt_sq (sub_pos.mpr lt).le]; exact ⟨by linarith only [sum],bb,
      by linarith only [sum],(eq_div_iff (sub_pos.mpr lt).ne').mpr (by linear_combination -v)⟩

end MathlibExt.Probability
