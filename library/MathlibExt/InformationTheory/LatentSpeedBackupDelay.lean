/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set Filter Topology

/-- **Two launch prices identify a hidden service rate and its prevalence.**
The original request has positive exponential rate $a$ with probability $p$ and known rate
$b>a$ otherwise, with $0<p<1$. A backup with an exponential service time of known rate $c>0$,
independent of the original service time and rate choice, starts only if the original has not
finished; the first completion wins. Set $g(u)=1/u-1/(u+c)$. Observe two
prices: $X$ makes the derivative of unconditional net saving at delay zero vanish; $Y$ is
the limiting break-even launch price conditional on the original still running. These data
are feasible exactly when $g(b)<X<Y$. They identify $a=(\sqrt{c^2+4c/Y}-c)/2$ and
$p=b(X-g(b))/[a(Y-X)+b(X-g(b))]$. The two fees need not come from optimizing a launch time.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing between exponential rates.
Proved here: calibration of hidden service speed and prevalence from two backup launch prices.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem latent_speed_backup_delay (b c X Y : ℝ) (bp : 0 < b) (cp : 0 < c) :
    let g := fun u : ℝ => 1/u-1/(u+c)
    let A := (sqrt (c^2+4*c/Y)-c)/2
    let P := b*(X-g b)/(A*(Y-X)+b*(X-g b))
    let fit := fun a p : ℝ => 0<a ∧ a<b ∧ p∈Ioo (0:ℝ) 1 ∧
      deriv (fun t : ℝ => p*(g a-X)*exp (-a*t)+(1-p)*(g b-X)*exp (-b*t)) 0=0 ∧
      Tendsto (fun t : ℝ => (p*g a*exp (-a*t)+(1-p)*g b*exp (-b*t))/
        (p*exp (-a*t)+(1-p)*exp (-b*t))) atTop (𝓝 Y)
    let ok := g b<X ∧ X<Y
    ((∃ a p,fit a p) ↔ ok) ∧ ∀ a p,fit a p ↔ ok ∧ a=A ∧ p=P := by
  intro g A P fit ok
  have gain u (up : 0<u) : g u=c/(u*(u+c)) := by dsimp only [g]; field_simp; ring
  have gb : 0<g b := gain _ bp ▸ div_pos cp (mul_pos bp (add_pos bp cp))
  have obs a p (ap : 0<a) (ab : a<b) (pi : p∈Ioo (0:ℝ) 1) :
      fit a p ↔ Y=g a ∧ a*p*(g a-X)=b*(1-p)*(X-g b) := by
    have ep u : HasDerivAt (fun t : ℝ => exp (-u*t)) (-u) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul (-u)).exp) using 1 <;> simp
    have der := (((ep a).const_mul (p*(g a-X))).add ((ep b).const_mul ((1-p)*(g b-X)))).deriv
    simp only [Pi.add_def] at der
    let e := fun t : ℝ => exp (-((b-a)*t))
    have et : Tendsto e atTop (𝓝 0) := tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (sub_pos.mpr ab)))
    have norm t : exp (-b*t)=exp (-a*t)*e t := by dsimp only [e]; rw [←exp_add]; congr 1; ring
    have lim : Tendsto (fun t : ℝ => (p*g a*exp (-a*t)+(1-p)*g b*exp (-b*t))/
        (p*exp (-a*t)+(1-p)*exp (-b*t))) atTop (𝓝 (g a)) := by
      have h := ((tendsto_const_nhds (x:=p*g a)).add (et.const_mul ((1-p)*g b))).div
        (tendsto_const_nhds.add (et.const_mul (1-p))) (by simpa using pi.1.ne' : p+(1-p)*0≠0)
      have h' : Tendsto (fun t => (p*g a+(1-p)*g b*e t)/(p+(1-p)*e t)) atTop (𝓝 (g a)) := by
        simpa [Pi.div_def,pi.1.ne'] using h
      apply h'.congr; intro t; rw [norm]; field_simp
    constructor
    · rintro ⟨_,_,_,d,y⟩; refine ⟨(tendsto_nhds_unique y lim),?_⟩
      rw [der] at d; linarith only [d]
    · rintro ⟨rfl,lin⟩; exact ⟨ap,ab,pi,by rw [der]; linarith only [lin],lim⟩
  have solveA a (ap : 0<a) (y : Y=g a) : a=A := by
    have yp : 0<Y := by rw [y,gain _ ap]; positivity
    have eq := (eq_div_iff (mul_pos ap (add_pos ap cp)).ne').mp (y.trans (gain _ ap))
    have rad : c^2+4*c/Y=(2*a+c)^2 := by field_simp; linarith only [eq]
    dsimp only [A]; rw [rad,sqrt_sq (by positivity)]; ring
  have unique a p (f : fit a p) : ok ∧ a=A ∧ p=P := by
    have ap := f.1; have ab := f.2.1; have pi := f.2.2.1
    obtain ⟨y,lin⟩ := (obs a p ap ab pi).mp f
    have order : g b<g a := by
      rw [gain b bp,gain a ap]; apply div_lt_div_of_pos_left cp
      · positivity
      · nlinarith only [mul_pos (sub_pos.mpr ab) (add_pos (add_pos bp ap) cp)]
    have left : g b<X := by
      by_contra! n
      have l := mul_pos (mul_pos ap pi.1)
          (sub_pos.mpr (n.trans_lt order))
      have r := mul_nonpos_of_nonneg_of_nonpos
          (mul_pos bp (sub_pos.mpr pi.2)).le (sub_nonpos.mpr n)
      linarith only [lin,l,r]
    have right : X<g a := by
      by_contra! n
      have l := mul_nonpos_of_nonneg_of_nonpos
          (mul_pos ap pi.1).le (sub_nonpos.mpr n)
      have r := mul_pos (mul_pos bp (sub_pos.mpr pi.2))
          (sub_pos.mpr left)
      linarith only [lin,l,r]
    have aa := solveA a ap y; refine ⟨⟨left,y ▸ right⟩,aa,?_⟩
    dsimp only [P]; rw [←aa,y]; apply (eq_div_iff (by positivity)).mpr; linarith only [lin]
  have back (valid : ok) : fit A P := by
    obtain ⟨l,r⟩ := valid; have yp := gb.trans (l.trans r); have z : 0<4*c/Y := by positivity
    have root := sq_sqrt (show 0≤c^2+4*c/Y by positivity)
    have big : c<sqrt (c^2+4*c/Y) := by
      by_contra! n
      have v := mul_nonneg (sub_nonneg.mpr n) (add_nonneg cp.le (sqrt_nonneg (c^2+4*c/Y)))
      nlinarith only [v,root,z]
    have ap : 0<A := div_pos (sub_pos.mpr big) (by norm_num)
    have ay : A*(A+c)=c/Y := by dsimp only [A]; linear_combination root/4
    have y : Y=g A := by rw [gain _ ap,ay]; field_simp
    have ab : A<b := by
      by_contra! n; have bad : g A≤g b := by
        rw [gain _ ap,gain _ bp]; apply div_le_div_of_nonneg_left cp.le (by positivity)
        exact mul_le_mul n (by linarith only [n]) (add_pos bp cp).le ap.le
      linarith only [y,r,l,bad]
    have den := add_pos (mul_pos ap (sub_pos.mpr r)) (mul_pos bp (sub_pos.mpr l))
    have pi : P∈Ioo (0:ℝ) 1 := ⟨div_pos (mul_pos bp (sub_pos.mpr l)) den,
      (div_lt_one den).mpr (lt_add_of_pos_left _ (mul_pos ap (sub_pos.mpr r)))⟩
    apply (obs _ _ ap ab pi).mpr; refine ⟨y,?_⟩
    rw [←y]; have eq : P*(A*(Y-X)+b*(X-g b))=b*(X-g b) := div_mul_cancel₀ _ den.ne'
    linarith only [eq]
  exact ⟨⟨fun ⟨a,p,f⟩ => (unique _ _ f).1,fun v => ⟨A,P,back v⟩⟩,
    fun a p => ⟨unique a p,fun ⟨v,ea,ep⟩ => ea ▸ ep ▸ back v⟩⟩

end InformationTheory
