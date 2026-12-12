/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Three spaced binary pool readings separate failure rate from detector errors.**
A detector fires with probability $f$ on every pool containing no successes, including a
pool of size zero, and $g>f$ on a pool with any success, with $0\le f<g\le1$. Independent bits
have a common failure probability
$r\in(0,1)$. At pool sizes $n,n+k,n+2k$, where $n\ge0$ and $k>0$, report probabilities $a,b,c$.
For increasing readings let $z=(c-b)/(b-a)$. A fit exists exactly when $0<z<1$ and
the extrapolated ceiling $G=a+(b-a)/(1-z)$ and floor $F=G-(G-a)/R^n$ satisfy
$G\le1$ and $F\ge0$, where $R=z^{1/k}$. In that case $r=R$, $f=F$, $g=G$ uniquely.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, describes independent bits with individual
biases. The inverse for an OR detector with unknown response floor and ceiling across pool sizes
is proved here. -/
theorem noisy_or_three_sizes (n k : ℕ) (hk : 0 < k) (a b c : ℝ) (ab : a < b) (bc : b < c) :
    let z := (c-b)/(b-a)
    let R := z^((k:ℝ)⁻¹)
    let G := a+(b-a)/(1-z)
    let F := G-(G-a)/R^n
    let y := fun r f g (i : ℕ) => g-(g-f)*r^i
    let ok := fun r f g => r∈Ioo (0:ℝ) 1 ∧ 0≤f ∧ f<g ∧ g≤1 ∧
      y r f g n=a ∧ y r f g (n+k)=b ∧ y r f g (n+k+k)=c
    ((∃ r f g,ok r f g) ↔ z<1 ∧ 0≤F ∧ G≤1) ∧
      (z<1 ∧ 0≤F ∧ G≤1 → ok R F G) ∧ ∀ r f g,ok r f g → r=R ∧ f=F ∧ g=G := by
  intro z R G F y ok
  have pz : 0<z := div_pos (sub_pos.mpr bc) (sub_pos.mpr ab)
  have rk : R^k=z := rpow_inv_natCast_pow pz.le hk.ne'
  have pr : 0<R := rpow_pos_of_pos pz _
  have solve r f g (fit : ok r f g) : z<1 ∧ r=R ∧ f=F ∧ g=G := by
    obtain ⟨hr,_,fg,_,x,bx,cx⟩ := fit
    dsimp only [y] at x bx cx; rw [pow_add] at bx; rw [pow_add,pow_add] at cx
    have w : z=r^k := by
      apply (div_eq_iff (sub_pos.mpr ab).ne').mpr
      linarith only [cx,bx,
      congrArg (fun u : ℝ => u*r^k) bx,congrArg (fun u : ℝ => u*r^k) x]
    have lt := pow_lt_one₀ hr.1.le hr.2 hk.ne'
    have rr : r=R := by dsimp only [R]; rw [w,pow_rpow_inv_natCast hr.1.le hk.ne']
    have nz := (sub_pos.mpr lt).ne'; have top : g=G := by
      dsimp only [G]; rw [w]; apply (sub_eq_iff_eq_add'.mp ?_); apply (eq_div_iff nz).mpr
      linarith only [bx,x,congrArg (fun u : ℝ => u*r^k) x]
    refine ⟨w ▸ lt,rr,?_,top⟩
    dsimp only [F]; rw [←top,←rr]; apply (eq_sub_iff_add_eq).mpr
    field_simp [(pow_pos hr.1 n).ne']; linarith only [x]
  have gen (lt : z<1) (pf : 0≤F) (pg : G≤1) : ok R F G := by
    have less : R<1 := by by_contra! le; have h := one_le_pow₀ le (n := k); rw [rk] at h; linarith
    have delta : (G-a)*(1-z)=b-a := by
      dsimp only [G]; rw [add_sub_cancel_left,div_mul_cancel₀ _ (sub_pos.mpr lt).ne']
    have g : a<G := lt_add_of_pos_right a (div_pos (sub_pos.mpr ab) (sub_pos.mpr lt))
    have dz := (eq_div_iff (pow_pos pr n).ne').mp (show G-F=(G-a)/R^n by dsimp only [F]; ring)
    have step : z*(b-a)=c-b := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
    have fg : F<G := by dsimp only [F]; linarith only [div_pos (sub_pos.mpr g) (pow_pos pr n)]
    refine ⟨⟨pr,less⟩,pf,fg,pg,?_,?_,?_⟩
    · dsimp only [y]; linarith only [dz]
    · dsimp only [y]; rw [pow_add,rk]; nlinarith only [delta,congrArg (fun u : ℝ => u*z) dz]
    · dsimp only [y]; rw [pow_add,pow_add,rk]
      nlinarith only [step,delta,congrArg (fun u : ℝ => u*z) delta,
        congrArg (fun u : ℝ => u*z^2) dz]
  refine ⟨⟨fun ⟨r,f,g,fit⟩ => ?_,fun ⟨lt,pf,pg⟩ => ⟨_,_,_,gen lt pf pg⟩⟩,
    fun ⟨l,f,g⟩ => gen l f g,fun _ _ _ h => (solve _ _ _ h).2⟩
  obtain ⟨lt,_,rfl,rfl⟩ := solve r f g fit; exact ⟨lt,fit.2.1,fit.2.2.2.1⟩

end MathlibExt.Probability
