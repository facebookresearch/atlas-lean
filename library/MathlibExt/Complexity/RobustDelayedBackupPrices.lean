/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem staircase (F : ℕ → ℝ) (k : ℕ) (up : ∀ j < k, F j < F (j + 1))
    (down : ∀ j, k ≤ j → F (j + 1) < F j) : ∀ j,j≠k → F j<F k := by
  intro j ne; rcases lt_or_gt_of_ne ne with low|high
  · have ascent n (h : j<n) (bound : n≤k) : F j<F n := by
      induction n,h using Nat.le_induction with
      | base => exact up j (by omega)
      | succ n _ ih => exact (ih (by omega)).trans (up n (by omega))
    exact ascent k low le_rfl
  · induction j,high using Nat.le_induction with
    | base => exact down k le_rfl
    | succ n hn ih => exact (down n (by omega)).trans (ih (by omega))

/-- **Every delayed backup launch can be uniquely best even against unknown type dependence.**
A job is fast with probability $w$ and slow with probability $1-w$, where $0<w<1$. In each
tick a fast job misses with probability $x$ and a slow one with probability $y$, where
$0<x<y<1$. A backup has the same type frequencies but may be coupled to the original in any
way. Within a pair of types the tick outcomes are independent. If the original survives $j$
misses, pay $c$ to start the backup and retain *both* copies until the first success. Let
$S(p,q)=\frac{1}{1-p}-\frac{1}{1-pq}$. Equal marginals leave a common mass $z$ in the two
off-diagonal type cells, and the gain of delay $j$ at fee $c$ (expected ticks saved less
expected launch fees) is
$F_j(c,z)=(w-z)x^j(S(x,x)-c)+z\,x^j(S(x,y)-c)+z\,y^j(S(y,x)-c)+(1-w-z)y^j(S(y,y)-c)$.
For every delay $j$, every fee $c$ and every $z\ge0$, $F_j(c,0)\le F_j(c,z)$, with equality
only when $z=0$: copying the original's type is the worst admissible coupling (a joint law
also requires $z\le\min(w,1-w)$). Let $U_j=wx^j(1-x)$, $V_j=(1-w)y^j(1-y)$ and
$L_j=\dfrac{U_jS(x,x)+V_jS(y,y)}{U_j+V_j}$. The switch prices $L_j$ rise strictly in $j$.
Every fee $c$ strictly between $L_j$ and $L_{j+1}$ gives $F_{j+1}(c,0)>0$ and
$F_k(c,0)<F_{j+1}(c,0)$ for every $k\ne j+1$: for $z=0$, delay $j+1$ is the unique best
among all finite delays, with a strictly positive gain over never launching.

Source: the model, the least favourable coupling and the robust delayed launch prices are
derived here. -/
theorem robust_delayed_backup_prices (x y w : ℝ) (px : 0 < x) (xy : x < y) (uy : y < 1)
    (mix : w ∈ Ioo (0 : ℝ) 1) :
    let S := fun (p q : ℝ) => 1/(1-p)-1/(1-p*q)
    let F := fun j c z => (w-z)*x^j*(S x x-c)+z*x^j*(S x y-c)+
      z*y^j*(S y x-c)+(1-w-z)*y^j*(S y y-c)
    let U := fun j : ℕ => w*x^j*(1-x); let V := fun j : ℕ => (1-w)*y^j*(1-y)
    let L := fun j => (U j*S x x+V j*S y y)/(U j+V j)
    (∀ (j : ℕ) c z,0≤z → F j c 0≤F j c z ∧ (F j c z=F j c 0 ↔ z=0)) ∧
      StrictMono L ∧ ∀ (j : ℕ) c,c∈Ioo (L j) (L (j+1)) →
        0<F (j+1) c 0 ∧ ∀ k : ℕ,k≠j+1 → F k c 0<F (j+1) c 0 := by
  intro S F U V L
  have py := px.trans xy; have ux := xy.trans uy
  have pw := mix.1; have qw := sub_pos.mpr mix.2
  have sx := sub_pos.mpr ux; have sy := sub_pos.mpr uy
  have xx : 0<1-x*x := by nlinarith only [mul_pos sx (show 0<1+x by linarith)]
  have yy : 0<1-y*y := by nlinarith only [mul_pos sy (show 0<1+y by linarith)]
  have between : 0<1-x*y := by nlinarith only [yy,mul_pos (sub_pos.mpr xy) py]
  have single p (u : 0<1-p) (v : 0<1-p*p) : S p p=p/(1-p*p) := by
    dsimp only [S]; rw [←sq p] at v ⊢; field_simp [u.ne',v.ne']; ring
  have AB : S x x<S y y := by
    rw [single x sx xx,single y sy yy]; apply (div_lt_div_iff₀ xx yy).mpr
    nlinarith only [xy,mul_pos (mul_pos px py) (sub_pos.mpr xy)]
  have up j : 0<U j := mul_pos (mul_pos pw (pow_pos px _)) sx
  have vp j : 0<V j := mul_pos (mul_pos qw (pow_pos py _)) sy
  have all j := add_pos (up j) (vp j)
  have ldef j : L j*(U j+V j)=U j*S x x+V j*S y y := div_mul_cancel₀ _ (all j).ne'
  have um j : U (j+1)=U j*x := by dsimp only [U]; rw [pow_succ]; ring
  have vm j : V (j+1)=V j*y := by dsimp only [V]; rw [pow_succ]; ring
  have mono : StrictMono L := by
    apply strictMono_nat_of_lt_succ; intro j
    apply (lt_of_mul_lt_mul_right (a := (U j+V j)*(U (j+1)+V (j+1))) _ (mul_pos (all j) (all _)).le)
    have h := ldef j; have g := ldef (j+1)
    have id : L (j+1)*((U j+V j)*(U (j+1)+V (j+1)))-L j*((U j+V j)*(U (j+1)+V (j+1)))=
        U j*V j*(y-x)*(S y y-S x x) := by
      calc _=(U j+V j)*(L (j+1)*(U (j+1)+V (j+1)))-(U (j+1)+V (j+1))*(L j*(U j+V j)) := by ring
           _=_ := by rw [h,g,um,vm]; ring
    exact sub_pos.mp (id ▸ mul_pos (mul_pos (mul_pos (up _) (vp _)) (sub_pos.mpr xy))
      (sub_pos.mpr AB))
  have diff j c : F (j+1) c 0-F j c 0=(c-L j)*(U j+V j) := by
    rw [sub_mul,ldef]; dsimp only [F,U,V]; rw [pow_succ,pow_succ]; ring
  refine ⟨?_,mono,?_⟩
  · intro j c z hz
    let D := 1-x*y; have pair : 0<y^(j+1)/(1-y*y)-x^(j+1)/(1-x*x) := by
      apply sub_pos.mpr; apply (div_lt_div_iff₀ xx yy).mpr
      have lt : x^(j+1)<y^(j+1) := pow_lt_pow_left₀ xy px.le (Nat.succ_ne_zero j)
      calc _<y^(j+1)*(1-y*y) := mul_lt_mul_of_pos_right lt yy
           _<_ := mul_lt_mul_of_pos_left
             (by nlinarith only [mul_pos (sub_pos.mpr xy) (add_pos px py)])
             (pow_pos py _)
    have id : F j c z-F j c 0=z*((y-x)/D)*(y^(j+1)/(1-y*y)-x^(j+1)/(1-x*x)) := by
      dsimp only [F,S,D]; rw [mul_comm y x,pow_succ,pow_succ]
      rw [←sq x] at xx ⊢; rw [←sq y] at yy ⊢
      field_simp [sx.ne',sy.ne',xx.ne',yy.ne',between.ne']; ring
    have p : 0<(y-x)/D := div_pos (sub_pos.mpr xy) between
    have non := mul_nonneg (mul_nonneg hz p.le) pair.le
    refine ⟨sub_nonneg.mp (id ▸ non),?_⟩
    constructor
    · intro eq; by_contra ne
      have pos := mul_pos (mul_pos (lt_of_le_of_ne hz (Ne.symm ne)) p) pair
      rw [←id,eq,sub_self] at pos; exact lt_irrefl _ pos
    · rintro rfl; rfl
  · intro j c price
    have rise k (kj : k<j+1) : F k c 0<F (k+1) c 0 := by
      have le := mono.monotone (show k≤j by omega)
      exact sub_pos.mp ((diff k c) ▸ mul_pos (sub_pos.mpr (le.trans_lt price.1)) (all _))
    have fall k (jk : j+1≤k) : F (k+1) c 0<F k c 0 := by
      have le := mono.monotone jk
      exact sub_neg.mp ((diff k c) ▸ mul_neg_of_neg_of_pos
        (sub_neg.mpr (price.2.trans_le le)) (all _))
    have best := staircase (fun k => F k c 0) (j+1) rise fall
    have tx := tendsto_pow_atTop_nhds_zero_of_lt_one px.le ux
    have ty := tendsto_pow_atTop_nhds_zero_of_lt_one py.le uy
    have tend : Filter.Tendsto (fun k : ℕ => F k c 0) Filter.atTop (nhds 0) := by
      have fast := ((tendsto_const_nhds (x:=w)).mul tx).mul (tendsto_const_nhds (x:=S x x-c))
      simpa [F] using fast.add
        (((tendsto_const_nhds (x:=1-w)).mul ty).mul (tendsto_const_nhds (x:=S y y-c)))
    have non : 0≤F (j+2) c 0 := by
      apply le_of_tendsto tend; filter_upwards [Filter.eventually_ge_atTop (j+2)] with k hk
      induction k,hk using Nat.le_induction with
      | base => rfl
      | succ k h ih => exact (fall k (by omega)).le.trans ih
    exact ⟨non.trans_lt (best (j+2) (by omega)),best⟩

end MathlibExt.Probability
