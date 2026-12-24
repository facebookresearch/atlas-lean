/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Real

/-- **An asymmetric binary channel has an explicit sharp relative-entropy contraction factor.**
An input of bias $p$ gives output bias $a+(b-a)p$, with $0<a<b<1$. Write
$A=\sqrt{a(1-a)}$, $B=\sqrt{b(1-b)}$. Over all pairs of interior input biases, the least
multiplier bounding the output Bernoulli KL divergence by the input divergence is
$(b-a)^2/(a(1-b)+b(1-a)+2AB)$. The output-to-input local curvature ratio reaches this
value at input bias $A/(A+B)$. Logarithms are natural.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49 and Exercise 10.22(c), p. 320, relate cube entropy to
KL divergence. The optimal contraction constant for interior biases of an asymmetric two-state
channel is proved here. -/
theorem asymmetric_bit_entropy_contraction (a b : ℝ) (pa : 0 < a) (ab : a < b) (hb : b < 1) :
    let d := b-a; let m := fun p : ℝ => a+d*p
    let A := sqrt (a*(1-a)); let B := sqrt (b*(1-b)); let p0 := A/(A+B)
    let C := a*(1-b)+b*(1-a)+2*A*B; let eta := d^2/C
    let K := fun x y : ℝ => x*log (x/y)+(1-x)*log ((1-x)/(1-y))
    p0∈Ioo (0:ℝ) 1 ∧ d^2*p0*(1-p0)/(m p0*(1-m p0))=eta ∧
      IsLeast {c : ℝ | ∀ x∈Ioo (0:ℝ) 1,∀ y∈Ioo (0:ℝ) 1,K (m x) (m y)≤c*K x y} eta := by
  intro d m A B p0 C eta K
  let J := Ioo (0:ℝ) 1
  have bp : 0<b := pa.trans ab; have a1 : a<1 := ab.trans hb; have pd : 0<d := sub_pos.mpr ab
  have pA : 0<A := Real.sqrt_pos.mpr (mul_pos pa (sub_pos.mpr a1))
  have pB : 0<B := Real.sqrt_pos.mpr (mul_pos bp (sub_pos.mpr hb))
  have pC : 0<C := add_pos (add_pos (mul_pos pa (sub_pos.mpr hb)) (mul_pos bp (sub_pos.mpr a1)))
    (by positivity)
  have pz : p0∈J := ⟨div_pos pA (add_pos pA pB),(div_lt_one (add_pos pA pB)).mpr (by linarith)⟩
  have im x (hx : x∈J) : m x∈J := ⟨add_pos pa (mul_pos pd hx.1),by
    dsimp [m,d]; nlinarith only [hb,mul_pos pd (sub_pos.mpr hx.2),show d=b-a from rfl]⟩
  have rem x : m x*(1-m x)-C*x*(1-x)=(A*(1-x)-B*x)^2 := by
    have u : A^2=a*(1-a) := Real.sq_sqrt (mul_pos pa (sub_pos.mpr a1)).le
    have v : B^2=b*(1-b) := Real.sq_sqrt (mul_pos bp (sub_pos.mpr hb)).le
    dsimp only [m,d,C]; linear_combination -(1-x)^2*u-x^2*v
  have center : m p0*(1-m p0)=C*p0*(1-p0) := by
    have h := rem p0; have z : A*(1-p0)-B*p0=0 := by dsimp [p0]; field_simp; ring
    rw [z] at h; linarith only [h]
  let g := fun x : ℝ => log x-log (1-x)
  have bern x y (hx : x∈J) (hy : y∈J) : K x y= -binEntropy x+binEntropy y-g y*(x-y) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    dsimp only [K,g,negMulLog]
    rw [log_div hx.1.ne' hy.1.ne',log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne']; ring
  let G := fun c x => c*g x-d*g (m x)
  let F := fun c x => -c*binEntropy x+binEntropy (m x)
  have dm x : HasDerivAt m d x := by simpa [m] using (((hasDerivAt_id x).const_mul d).const_add a)
  have dg x (hx : x∈J) : HasDerivAt g (1/(x*(1-x))) x := by
    convert (Real.hasDerivAt_log hx.1.ne').sub
      (((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx.2).ne') using 1 <;>
      first | rfl | (dsimp; field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne']; ring)
  let curv := fun c x => c/(x*(1-x))-d^2/(m x*(1-m x))
  have dG c x (hx : x∈J) : HasDerivAt (G c) (curv c x) x := by
    convert ((dg x hx).const_mul c).sub ((((dg (m x) (im x hx)).comp x (dm x))).const_mul d)
      using 1 <;> first | rfl | (dsimp [curv]; ring)
  have dF c x (hx : x∈J) : HasDerivAt (F c) (G c x) x := by
    have ent z (hz : z∈J) := hasDerivAt_binEntropy hz.1.ne' hz.2.ne
    convert ((ent x hx).const_mul (-c)).add ((ent (m x) (im x hx)).comp x (dm x)) using 1 <;>
      first | rfl | (dsimp [G,g]; ring)
  have diff c x y (hx : x∈J) (hy : y∈J) : c*K x y-K (m x) (m y)=F c x-F c y-G c y*(x-y) := by
    rw [bern x y hx hy,bern _ _ (im x hx) (im y hy)]; dsimp only [F,G,m]; ring
  have pos x (hx : x∈J) : 0<x*(1-x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have cv x (hx : x∈J) : 0≤curv eta x := by
    dsimp only [curv,eta]; apply sub_nonneg.mpr
    rw [div_div,div_le_div_iff₀ (pos _ (im x hx)) (mul_pos pC (pos x hx))]
    nlinarith only [mul_nonneg (sq_nonneg d) (sq_nonneg (A*(1-x)-B*x)),
      congrArg (fun z => d^2*z) (rem x)]
  have gm : MonotoneOn (G eta) J := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
    (fun x hx => (dG _ _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (dG _ _ (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => cv x (interior_subset hx))
  have within x y (hx : x∈J) (hy : y∈J) (xy : x<y) : ∃ z∈Ioo x y,F eta y-F eta x=G eta z*(y-x) := by
    have sub : Icc x y⊆J := fun u hu => ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (F eta) (G eta) xy
      (fun u h => (dF _ _ (sub h)).continuousAt.continuousWithinAt)
      (fun u h => dF _ _ (sub ⟨h.1.le,h.2.le⟩))
    exact ⟨z,hz,((eq_div_iff (sub_pos.mpr xy).ne').mp e).symm⟩
  refine ⟨pz,?_,⟨?_,?_⟩⟩
  · rw [center]; dsimp only [eta]; field_simp [pC.ne',pz.1.ne',(sub_pos.mpr pz.2).ne']
  · intro x hx y hy; apply sub_nonneg.mp; rw [diff _ _ _ hx hy]
    rcases lt_trichotomy x y with lt|eq|gt
    · obtain ⟨z,iz,e⟩ := within x y hx hy lt
      have gz := gm (show z∈J from ⟨hx.1.trans iz.1,iz.2.trans hy.2⟩) hy iz.2.le
      nlinarith only [e,mul_nonneg (sub_nonneg.mpr gz) (sub_nonneg.mpr lt.le)]
    · simp [eq]
    · obtain ⟨z,iz,e⟩ := within y x hy hx gt
      have gz := gm hy (show z∈J from ⟨hy.1.trans iz.1,iz.2.trans hx.2⟩) iz.1.le
      nlinarith only [e,mul_nonneg (sub_nonneg.mpr gz) (sub_nonneg.mpr gt.le)]
  · intro c good; have mono : MonotoneOn (G c) J := by
      intro x hx y hy le; rcases lt_or_eq_of_le le with lt|eq
      · have l := sub_nonneg.mpr (good x hx y hy); have r := sub_nonneg.mpr (good y hy x hx)
        rw [diff _ _ _ hx hy] at l; rw [diff _ _ _ hy hx] at r
        exact le_of_mul_le_mul_right (a := y-x) (by linarith only [l,r]) (sub_pos.mpr lt)
      · rw [eq]
    have h := mono.derivWithin_nonneg (x := p0)
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds pz),(dG _ _ pz).deriv] at h
    dsimp only [curv] at h; rw [center] at h; dsimp only [eta]; apply (div_le_iff₀ pC).mpr
    have v := (div_le_div_iff₀ (mul_pos (mul_pos pC pz.1) (sub_pos.mpr pz.2))
      (pos p0 pz)).mp (sub_nonneg.mp h)
    exact le_of_mul_le_mul_right (a := p0*(1-p0)) (by linarith only [v]) (pos p0 pz)

end MathlibExt.Probability
