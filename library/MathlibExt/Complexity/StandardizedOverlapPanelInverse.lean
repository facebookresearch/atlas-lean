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

private theorem decodePanels (n m k : ℕ) (kn : k ≤ n) (km : k ≤ m) (pk : 0 < k)
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (nf : p ≠ 1 / 2) :
    let v := p*(1-p); let s := sqrt n; let t := sqrt m
    let bit := fun j : ℕ => (1-p)*(-p/sqrt v)^j+p*((1-p)/sqrt v)^j
    let b := bit 3; let d := bit 4-3
    let c := (k:ℝ)/(s*t); let u := c*b/s; let w := c*b/t; let z := c*d/(s*t)
    let g := 2*c^2/(u*w-c*z); let N := g*w/u; let M := g*u/w
    let b0 := u*sqrt N/c
    0<u*w-c*z ∧ N=n ∧ M=m ∧ c*g=k ∧ (1-b0/sqrt (4+b0^2))/2=p := by
  intro v s t bit b d c u w z g N M b0
  have pn : 0<(n:ℝ) := by exact_mod_cast pk.trans_le kn
  have pm : 0<(m:ℝ) := by exact_mod_cast pk.trans_le km
  have ps : 0<s := sqrt_pos.mpr pn; have pt : 0<t := sqrt_pos.mpr pm
  have pc : 0<c := div_pos (by exact_mod_cast pk) (mul_pos ps pt)
  have pv : 0<v := mul_pos hp.1 (sub_pos.mpr hp.2)
  have rv := sqrt_pos.mpr pv; have vs := sq_sqrt pv.le
  have B : b=(1-2*p)/sqrt v := by
    dsimp only [b,bit]; apply (eq_div_iff rv.ne').mpr
    field_simp [rv.ne']; rw [vs]; dsimp only [v]; ring
  have D : d=(1-6*v)/v := by
    dsimp only [d,bit]; rw [div_pow,div_pow,show (sqrt v)^4=((sqrt v)^2)^2 by ring,vs]
    field_simp [pv.ne']; dsimp only [v]; ring
  have b2 : b^2=(1-2*p)^2/v := by rw [B,div_pow,vs]
  have diff : b^2-d=2 := by
    rw [b2,D]; rw [←sub_div]; apply (div_eq_iff pv.ne').mpr; dsimp [v]; ring
  have den : u*w-c*z=2*c^2/(s*t) := by dsimp only [u,w,z]; rw [←diff]; ring
  have pos : 0<u*w-c*z := den ▸ div_pos (by positivity) (mul_pos ps pt)
  have gg : g=s*t := by dsimp only [g]; rw [den]; field_simp [pc.ne',ps.ne',pt.ne']
  have nb : b≠0 := by rw [B]; exact div_ne_zero (by intro e; apply nf; linarith only [e]) rv.ne'
  have NN : N=n := by
    dsimp only [N,u,w]; rw [gg]; field_simp [pc.ne',nb,ps.ne',pt.ne']; exact sq_sqrt pn.le
  have MM : M=m := by
    dsimp only [M,u,w]; rw [gg]; field_simp [pc.ne',nb,ps.ne',pt.ne']; exact sq_sqrt pm.le
  have bb : b0=b := by dsimp only [b0,u]; rw [NN]; change c*b/s*s/c=b; field_simp [ps.ne',pc.ne']
  have root : sqrt (4+b^2)=1/sqrt v := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr rv).le).mp
    rw [sq_sqrt (by positivity)]; rw [b2,div_pow,vs]; field_simp [pv.ne']; dsimp only [v]; ring
  refine ⟨pos,NN,MM,?_,?_⟩
  · rw [gg]; exact div_mul_cancel₀ _ (mul_pos ps pt).ne'
  · rw [bb,root,B]; field_simp [rv.ne']; ring

/-- **Standardized mixed cumulants reveal both biased-bit panel sizes and their overlap.**
Use two panels of sizes $n,m$ sharing exactly $k$ bits, with $0<k<n<m$. Distinct
underlying bits are mutually independent Bernoulli draws with parameter $0<p<1$,
$p\ne1/2$, and each shared bit is reused in both panels. Cumulants of the projection
onto coefficients $(a,b)$ add over shared and unshared bits; polarize these projections
to read the mixed entries without being given the marginal variances. Write
$s,t$ for the square roots of the two panel sizes and $k>0$ for their shared size.
The standardized mixed cumulants at orders $(1,1),(2,1),(1,2),(2,2)$ identify $s^2,t^2,k$
and the common bit bias, away from one half. The fourth reading is the cumulant, not
the uncorrected product of squared standardized counts. No individual panel variance
or marginal skewness is observed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. Recovery of two panel sizes and their overlap from standardized binary-sum
cumulants is proved here. -/
theorem standardized_overlap_panel_inverse (n m k : ℕ) (kn : k < n) (nm : n < m) (pk : 0 < k)
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (nf : p ≠ 1 / 2) :
    let v := p*(1-p); let s := sqrt n; let t := sqrt m
    let bit := fun j : ℕ => (1-p)*(-p/sqrt v)^j+p*((1-p)/sqrt v)^j
    let K := fun (j : ℕ) (a b : ℝ) =>
      (if j=2 then 1 else if j=3 then bit 3 else bit 4-3)*
        (((n-k:ℕ):ℝ)*(a/s)^j+((m-k:ℕ):ℝ)*(b/t)^j+(k:ℝ)*(a/s+b/t)^j)
    let c := (K 2 1 1-K 2 1 (-1))/4
    let u := (K 3 1 1-K 3 1 (-1)-2*K 3 0 1)/6
    let w := (K 3 1 1+K 3 1 (-1)-2*K 3 1 0)/6
    let z := (K 4 1 1+K 4 1 (-1)-2*K 4 1 0-2*K 4 0 1)/12
    let g := 2*c^2/(u*w-c*z); let N := g*w/u; let M := g*u/w
    let b0 := u*sqrt N/c
    0<u*w-c*z ∧ N=n ∧ M=m ∧ c*g=k ∧ (1-b0/sqrt (4+b0^2))/2=p := by
  intro v s t bit K c u w z g N M b0
  let C := (k:ℝ)/(s*t)
  have cov : c=C := by dsimp only [c,K,C]; norm_num; ring
  have U : u=C*bit 3/s := by dsimp only [u,K,C]; norm_num; ring
  have W : w=C*bit 3/t := by dsimp only [w,K,C]; norm_num; ring
  have Z : z=C*(bit 4-3)/(s*t) := by dsimp only [z,K,C]; norm_num; ring
  dsimp only [b0,N,M,g]; rw [cov,U,W,Z]
  exact decodePanels n m k kn.le (kn.trans nm).le pk p hp nf

end MathlibExt.Probability
