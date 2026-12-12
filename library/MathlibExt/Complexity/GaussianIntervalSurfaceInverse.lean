/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open ProbabilityTheory MeasureTheory Real Filter Set
open scoped Topology

/-- **Mass and boundary density determine a Gaussian interval's endpoints up to reflection.**
A bounded interval stands here for its ordered pair of endpoints, whether or not the endpoints
belong to it. At fixed mass $p$ strictly between zero and one, let $u$ be the mass strictly left
of the interval under the standard normal law. Its endpoints have quantiles $Q(u)$
and $Q(u+p)$. The sum of their normal densities is strictly increasing for $u$ up to
$(1-p)/2$ and strictly decreasing afterwards. Two admissible positions have the same
sum exactly when equal or related by reflection. The centered endpoint pair is the unique
maximizer among bounded intervals of that mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 11.50, p. 345, gives endpoint densities for Gaussian interval
boundaries. The fixed-mass inverse up to reflection is proved here. -/
theorem gaussian_interval_surface_inverse (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    let Q := cdfQuantile (gaussianReal 0 1)
    let U := fun t => gaussianPDFReal 0 1 (Q t)
    let S := fun u => U u+U (u+p)
    let c := (1-p)/2
    StrictMonoOn S (Ioc 0 c) ∧ StrictAntiOn S (Ico c (1-p)) ∧
      (∀ x∈Ioo 0 (1-p),∀ y∈Ioo 0 (1-p), S x=S y ↔ x=y ∨ x+y=1-p) ∧
      ∀ x∈Ioo 0 (1-p), S x≤S c ∧ (S x=S c ↔ x=c) := by
  intro Q U S c
  let F := cdf (gaussianReal 0 1); let φ := gaussianPDFReal 0 1
  have mono : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
  have inv t (ht : t∈Ioo (0:ℝ) 1) : F (Q t)=t :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) ht
  have ord {x y} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (ne : x<y) : Q x<Q y :=
    mono.lt_iff_lt.mp (by rw [inv x hx,inv y hy]; exact ne)
  have pos x : 0<φ x := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have qr t (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt Q (φ (Q t))⁻¹ t := by
    apply HasDerivAt.of_local_left_inverse _ (hasDerivAt_stdNormal_cdf (Q t)) (pos _).ne'
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using inv u hu
    · apply tendsto_order.mpr; constructor
      · intro a ha; have bound := (mono ha).trans_eq (inv t ht)
        filter_upwards [lt_mem_nhds bound,isOpen_Ioo.mem_nhds ht] with u h m
        exact mono.lt_iff_lt.mp (h.trans_eq (inv u m).symm)
      · intro a ha; have bound := (inv t ht).symm.trans_lt (mono ha)
        filter_upwards [gt_mem_nhds bound,isOpen_Ioo.mem_nhds ht] with u h m
        exact mono.lt_iff_lt.mp ((inv u m).trans_lt h)
  have der t (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt U (-Q t) t := by
    have e x : φ x=(sqrt (2*π))⁻¹*exp (-x^2/2) := by simp [φ,gaussianPDFReal_def]
    have d : HasDerivAt (fun x : ℝ => -x^2/2) (-Q t) (Q t) := by
      convert (hasDerivAt_pow 2 (Q t)).neg.div_const 2 using 1; ring
    have h := (d.exp.const_mul (sqrt (2*π))⁻¹).comp t (qr t ht)
    convert h using 1
    · funext x; exact e (Q x)
    · rw [e]; field_simp
  have sym t : U (1-t)=U t := by simp [U,Q,cdfQuantile_gaussianReal_one_sub,gaussianPDFReal_def]
  have reflect x : S (1-p-x)=S x := by
    dsimp only [S]; rw [show 1-p-x=1-(x+p) by ring,sym,show 1-(x+p)+p=1-x by ring,sym,add_comm]
  have domain t (h : t∈Ioo 0 (1-p)) : t∈Ioo (0:ℝ) 1 ∧ t+p∈Ioo (0:ℝ) 1 := by
    exact ⟨⟨h.1,by linarith only [h.2,hp.1]⟩,⟨add_pos h.1 hp.1,by linarith only [h.2]⟩⟩
  have ds t (h : t∈Ioo 0 (1-p)) : HasDerivAt S (-Q t-Q (t+p)) t := by
    have q := domain t h
    convert (der t q.1).fun_add ((der (t+p) q.2).comp t ((hasDerivAt_id t).add_const p)) using 1 <;>
      first | rfl | ring
  have pc : 0<c := by dsimp only [c]; linarith only [hp.2]
  have c1 : c<1-p := by dsimp only [c]; linarith only [hp.2]
  have inc : StrictMonoOn S (Ioc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
    · intro x hx; exact (ds x ⟨hx.1,hx.2.trans_lt c1⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioc] at hx; have d : x∈Ioo 0 (1-p) := ⟨hx.1,hx.2.trans c1⟩
      rw [(ds x d).deriv]
      have range : 1-x∈Ioo (0:ℝ) 1 := ⟨by linarith only [(domain x d).1.2],by linarith only [d.1]⟩
      have h := ord (domain x d).2 range
        (show x+p<1-x by dsimp only [c] at hx; linarith only [hx.2])
      rw [show Q (1-x)= -Q x from cdfQuantile_gaussianReal_one_sub x] at h; linarith
  have dec : StrictAntiOn S (Ico c (1-p)) := by
    intro x hx y hy lt; rw [←reflect x,←reflect y]; apply inc
    · exact ⟨by linarith only [hy.2],by dsimp only [c] at *; linarith only [hy.1]⟩
    · exact ⟨by linarith only [hx.2],by dsimp only [c] at *; linarith only [hx.1]⟩
    · linarith
  have eqv x (hx : x∈Ioo 0 (1-p)) y (hy : y∈Ioo 0 (1-p)) : S x=S y ↔ x=y ∨ x+y=1-p := by
    constructor
    · intro e; by_cases l : x≤c <;> by_cases r : y≤c
      · exact Or.inl (inc.injOn ⟨hx.1,l⟩ ⟨hy.1,r⟩ e)
      · have h := inc.injOn ⟨hx.1,l⟩ (x₂ := 1-p-y) ⟨by linarith only [hy.2],by
          dsimp only [c] at *; linarith only [lt_of_not_ge r]⟩ (e.trans (reflect y).symm)
        exact Or.inr (by linarith)
      · have h := inc.injOn ⟨hy.1,r⟩ (x₂ := 1-p-x) ⟨by linarith only [hx.2],by
          dsimp only [c] at *; linarith only [lt_of_not_ge l]⟩ (e.symm.trans (reflect x).symm)
        exact Or.inr (by linarith)
      · exact Or.inl (dec.injOn ⟨le_of_not_ge l,hx.2⟩ ⟨le_of_not_ge r,hy.2⟩ e)
    · rintro (rfl|h); · rfl
      rw [show x=1-p-y by linarith,reflect]
  refine ⟨inc,dec,eqv,?_⟩; intro x hx; rcases le_total x c with l|l
  · exact ⟨inc.monotoneOn ⟨hx.1,l⟩ ⟨pc,le_rfl⟩ l,inc.injOn.eq_iff ⟨hx.1,l⟩ ⟨pc,le_rfl⟩⟩
  · exact ⟨dec.antitoneOn ⟨le_rfl,c1⟩ ⟨l,hx.2⟩ l,dec.injOn.eq_iff ⟨l,hx.2⟩ ⟨le_rfl,c1⟩⟩

end MathlibExt.Probability
