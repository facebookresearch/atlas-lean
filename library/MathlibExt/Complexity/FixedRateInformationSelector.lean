/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **A fixed-rate information-penalized binary selector follows one logistic intercept.**
For a positive finite law, real rewards and a prescribed interior acceptance rate $u$,
there is exactly one common log-odds offset at each reward multiplier. Its logistic
selector uniquely maximizes scaled accepted reward minus mutual information among all
rules whose acceptance probabilities lie in $[0,1]$, endpoints allowed, and have mean $u$
under the law. The objective gap is an average binary relative entropy. Between any two
distinct multipliers, the secant slope of the optimal reward is the unnormalized sum
$\sum_i w_i(f_i-\bar f)^2$. Here $w_i>0$ is the probability of atom $i$ times the divided
difference of the logistic function between its two log odds, or the derivative there if
they coincide, and $\bar f$ is the $w$-weighted mean of the scores $f_i$.
Hence the optimal reward increases strictly unless all scores coincide.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49 and Exercise 10.22(c), p. 320, relate finite entropy to
relative entropy. The binary-selector utility frontier at prescribed acceptance rate is proved
here. -/
theorem fixed_rate_information_selector {I : Type*} [Fintype I] [Nonempty I] (p f : I → ℝ)
    (pp : ∀ i, 0 < p i) (unit : (∑ i, p i) = 1) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let sig := fun x : ℝ => exp x/(1+exp x)
    let kl := fun x y : ℝ => x*log (x/y)+(1-x)*log ((1-x)/(1-y))
    let good := fun x : I → ℝ => (∀ i,x i∈Set.Icc (0:ℝ) 1) ∧ (∑ i,p i*x i)=u
    let U := fun (x : I → ℝ) => ∑ i,p i*x i*f i
    let D := fun (x : I → ℝ) => ∑ i,p i*kl (x i) u
    ∃ c : ℝ → ℝ,let x := fun b i => sig (c b+b*f i)
      (∀ b,good (x b) ∧ ∀ l,(∑ i,p i*sig (l+b*f i))=u ↔ l=c b) ∧
      (∀ b y,good y → (b*U (x b)-D (x b))-(b*U y-D y)=∑ i,p i*kl (y i) (x b i) ∧
        ((b*U y-D y)≤(b*U (x b)-D (x b)) ∧ (b*U y-D y=b*U (x b)-D (x b) ↔ y=x b))) ∧
      ∀ b d : ℝ,b<d → let z := fun t i => c t+t*f i
        let w := fun i => if z d i=z b i then p i*sig (z b i)*(1-sig (z b i))
          else p i*(x d i-x b i)/(z d i-z b i)
        let avg := (∑ i,w i*f i)/(∑ i,w i)
        (∀ i,0<w i) ∧ (U (x d)-U (x b))/(d-b)=∑ i,w i*(f i-avg)^2 ∧
          (U (x d)=U (x b) ↔ ∀ i j,f i=f j) := by
  classical
  intro sig kl good U D
  have pos z := exp_pos z; have den z : 0<1+exp z := by linarith only [pos z]
  have rng z : sig z∈Set.Ioo (0:ℝ) 1 := ⟨div_pos (pos z) (den z),
    (div_lt_one (den z)).mpr (by linarith)⟩
  have sm : StrictMono sig := by
    intro a b lt; apply (div_lt_div_iff₀ (den a) (den b)).mpr; linarith only [exp_lt_exp.mpr lt]
  let offset := log (u/(1-u))
  have hit : sig offset=u := by
    dsimp only [sig,offset]; rw [exp_log (div_pos hu.1 (sub_pos.mpr hu.2))]
    field_simp [(sub_pos.mpr hu.2).ne']; ring
  have pick b : ∃ c,(∑ i,p i*sig (c+b*f i))=u := by
    obtain ⟨lo,_,low⟩ := exists_min_image univ (fun i => b*f i) univ_nonempty
    obtain ⟨hi,_,high⟩ := exists_max_image univ (fun i => b*f i) univ_nonempty
    let F := fun c => ∑ i,p i*sig (c+b*f i)
    have cs : Continuous sig := continuous_exp.div (continuous_const.add continuous_exp) (fun z =>
      (den z).ne')
    have cf : Continuous F := by dsimp only [F]; fun_prop
    have avg : (∑ i,p i*u)=u := by rw [←sum_mul,unit,one_mul]
    have l : F (offset-b*f hi)≤u := by
      rw [←avg]; apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (pp i).le
      rw [←hit]; exact sm.monotone (by linarith only [high i (mem_univ _)])
    have r : u≤F (offset-b*f lo) := by
      rw [←avg]; apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (pp i).le
      rw [←hit]; exact sm.monotone (by linarith only [low i (mem_univ _)])
    obtain ⟨c,_,eq⟩ := intermediate_value_Icc (sub_le_sub_left (low hi (mem_univ _)) offset)
      cf.continuousOn ⟨l,r⟩; exact ⟨c,eq⟩
  choose c total using pick; refine ⟨c,?_⟩; intro x
  have ok b : good (x b) := ⟨fun i => ⟨(rng _).1.le,(rng _).2.le⟩,total b⟩
  have gen a (pa : 0≤a) y (py : 0<y) : 0≤a*log (a/y)-a+y ∧ (a*log (a/y)-a+y=0 ↔ a=y) := by
    by_cases z : a=0; · simp [z,py.le,py.ne',py.ne]
    have lt := pa.lt_of_ne (Ne.symm z)
    have eq : log (a/y)= -log (y/a) := by rw [log_div lt.ne' py.ne',log_div py.ne' lt.ne']; ring
    have prod : a*(y/a-1)=y-a := by field_simp
    rw [eq]
    refine ⟨by linarith only [prod,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos py lt)) pa],?_⟩; constructor
    · intro h; by_contra ne
      have e := log_lt_sub_one_of_pos (div_pos py lt) (fun r => ne ((div_eq_one_iff_eq lt.ne').mp
        r).symm); linarith only [prod,mul_lt_mul_of_pos_left e lt,h]
    · rintro rfl; simp [lt.ne']
  have divg y (hy : y∈Set.Icc (0:ℝ) 1) z (hz : z∈Set.Ioo (0:ℝ) 1) : 0≤kl y z ∧ (kl y z=0 ↔ y=z) :=
    by
    have a := gen y hy.1 z hz.1; have b := gen (1-y) (sub_nonneg.mpr hy.2) (1-z) (sub_pos.mpr hz.2)
    dsimp only [kl]
    refine ⟨by linarith only [a.1,b.1],⟨fun eq => a.2.mp (by linarith only [eq,a.1,b.1]),?_⟩⟩
    rintro rfl; simp [hz.1.ne',(sub_pos.mpr hz.2).ne']
  have logOdds z : log (sig z)-log (1-sig z)=z := by
    have e : 1-sig z=1/(1+exp z) := by dsimp [sig]; field_simp; ring
    rw [e]; dsimp only [sig]
    rw [log_div (pos z).ne' (den z).ne',log_div one_ne_zero (den z).ne',log_exp,log_one]; ring
  have split v y (pv : 0<y) : v*log (v/y)=v*log v-v*log y := by
    by_cases z : v=0; · simp [z]
    rw [log_div z pv.ne']; ring
  refine ⟨fun b => ⟨ok b,?_⟩,?_,?_⟩
  · intro l
    have m : StrictMono (fun l => ∑ i,
      p i*sig (l+b*f i)) := fun a b h => sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
      mul_lt_mul_of_pos_left (sm (by linarith only [h])) (pp i)); exact ⟨fun e => m.injective
      (e.trans (total b).symm),fun e => e ▸ total b⟩
  · intro b y hy; let l := c b-(log u-log (1-u))
    have cell i : p i*kl (y i) (x b i)=(p i*kl (y i) u-p i*kl (x b i) u)+b*(p i*x b i*f i-p i*y i*f
      i)+l*(p i*x b i-p i*y i) := by
      have px : 0<x b i := (rng _).1; have qx : 0<1-x b i := sub_pos.mpr (rng _).2
      dsimp only [kl,l]
      simp only [split _ _ hu.1,split _ _ (sub_pos.mpr hu.2),split _ _ px,split _ _ qx]
      have e := logOdds (c b+b*f i); change log (x b i)-log (1-x b i)=_ at e
      linear_combination p i*(x b i-y i)*e
    have id : (b*U (x b)-D (x b))-(b*U y-D y)=∑ i,p i*kl (y i) (x b i) := by
      simp only [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,hy.2,(ok b).2,sub_self,mul_zero]
      dsimp only [U,D]; ring
    have nn i := (divg _ (hy.1 i) _ (rng (c b+b*f i))).1
    have non := sum_nonneg (s := univ) (fun i _ => mul_nonneg (pp i).le (nn i))
    refine ⟨id,by linarith only [id,non],?_⟩
    constructor
    · intro h; have z : (∑ i,p i*kl (y i) (x b i))=0 := by linarith only [id,h]
      funext i
      exact (divg _ (hy.1 i) _ (rng _)).2.mp ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _
        => mul_nonneg (pp i).le (nn i))).mp z i (mem_univ _))).resolve_left (pp i).ne')
    · rintro rfl; rfl
  · intro b d lt z w avg; have dl := sub_pos.mpr lt
    have posw i : 0<w i := by
      dsimp only [w]; split_ifs with eq
      · exact mul_pos (mul_pos (pp i) (rng _).1) (sub_pos.mpr (rng _).2)
      rcases lt_or_gt_of_ne eq with h|h
      · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pp i) (sub_neg.mpr (sm h)))
          (sub_neg.mpr h)
      · exact div_pos (mul_pos (pp i) (sub_pos.mpr (sm h))) (sub_pos.mpr h)
    have W := sum_pos (s := univ) (fun i _ => posw i) univ_nonempty
    have line i : p i*(x d i-x b i)=w i*((c d-c b)+(d-b)*f i) := by
      have id : (c d-c b)+(d-b)*f i=z d i-z b i := by dsimp [z]; ring
      rw [id]; dsimp only [w]; split_ifs with eq
      · change p i*(sig (z d i)-sig (z b i))=_; simp [eq]
      · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr eq)]
    have zero : (∑ i,p i*(x d i-x b i))=0 := by
      simp_rw [mul_sub,sum_sub_distrib,(ok d).2,(ok b).2,sub_self]
    simp_rw [line,mul_add,mul_left_comm _ (d-b),sum_add_distrib,←sum_mul,←mul_sum] at zero
    have norm : avg*(∑ i,w i)=∑ i,w i*f i := div_mul_cancel₀ _ W.ne'
    have shift : c d-c b= -(d-b)*avg := by
      apply mul_right_cancel₀ W.ne'; linarith only [zero,congrArg ((d-b)*·) norm]
    have entry i : p i*x d i*f i-p i*x b i*f i=(d-b)*(w i*(f i-avg)^2)+(d-b)*avg*(w i*f i-w i*avg)
      := by have h := line i; rw [shift] at h; linear_combination f i*h
    have id : (U (x d)-U (x b))/(d-b)=∑ i,w i*(f i-avg)^2 := by
      dsimp only [U]; rw [←sum_sub_distrib]
      simp only [entry,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]; rw [←norm]
      field_simp [dl.ne']; ring
    refine ⟨posw,id,?_⟩; constructor
    · intro e; rw [e,sub_self,zero_div] at id
      have h := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (posw i).le (sq_nonneg (f
        i-avg)))).mp id.symm
      have same i := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (h i (mem_univ
        _))).resolve_left (posw i).ne')); exact fun i j => (same i).trans (same j).symm
    · intro eq; let j : I := Classical.arbitrary I
      have a : avg=f j := by
        apply (div_eq_iff W.ne').mpr; rw [mul_sum]
        exact sum_congr rfl (fun i _ => by rw [eq i j,mul_comm])
      have zero : (∑ i,w i*(f i-avg)^2)=0 := sum_eq_zero fun i _ => by rw [eq i j,a,sub_self]; ring
      rw [zero] at id; exact sub_eq_zero.mp ((div_eq_zero_iff.mp id).resolve_right dl.ne')

end MathlibExt.Probability
