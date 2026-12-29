/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Tactic

/-!
# The space of elliptic functions with one pole of order at most two

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §3, pp. 42, 44–45.
-/

open Set Filter
open scoped Topology
open MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
namespace PeriodPair

private lemma analytic_zero_order {g : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ g z) (e : g z = 0) :
    1 ≤ meromorphicOrderAt g z := by
  have hn := h.analyticOrderAt_ne_zero.mpr e
  rw [h.meromorphicOrderAt_eq]; cases H : analyticOrderAt g z with
  | top => simp
  | coe n => have nz : n≠0 := by intro h; subst n; exact hn H
             exact WithTop.coe_le_coe.mpr (show (1:ℤ)≤n by omega)

private lemma quotientBound {a b : WithTop ℤ} {n : ℤ} (ha : (n : WithTop ℤ) ≤ a) (hb : b = n) :
    0 ≤ a-b := by
  subst b; cases a with
  | top => simp
  | coe m => exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (WithTop.coe_le_coe.mp ha))

private lemma subtract_bound {f g : ℂ → ℂ} {z : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z)
    (a : (n : WithTop ℤ) ≤ meromorphicOrderAt f z) (b : (n : WithTop ℤ) ≤ meromorphicOrderAt g z) :
    (n : WithTop ℤ) ≤ meromorphicOrderAt (fun w => f w-g w) z := by
  simpa only [sub_eq_add_neg,Pi.add_def,Pi.neg_def] using
    (le_min a (meromorphicOrderAt_neg (f := g) ▸ b)).trans
    (meromorphicOrderAt_add hf hg.neg)

private lemma pointEq {g h : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z) (hh : ContinuousAt h z)
    (eq : g =ᶠ[𝓝[≠] z] h) : g z=h z :=
  tendsto_nhds_unique_of_eventuallyEq hg.continuousWithinAt hh.continuousWithinAt eq

private lemma odd_zero (L : PeriodPair) {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (ha : ∀ z ∉ L.lattice, AnalyticAt ℂ f z)
    (bound : ∀ z ∈ L.lattice, -2 ≤ meromorphicOrderAt f z) :
    ∀ z ∉ L.lattice, f z=f (-z) := by
  let u := fun z => f z-f (-z)
  let v := L.derivWeierstrassP
  have ma (z : ℂ) : MeromorphicAt (fun w : ℂ => f (-w)) z := by
    exact (meromorphicAt_comp_iff_of_deriv_ne_zero (g := fun w : ℂ => -w)
      (by fun_prop) (by simp)).mpr (hf.meromorphic _)
  have mu (z : ℂ) : MeromorphicAt u z := (hf.meromorphic z).sub (ma z)
  have mv := L.meromorphic_derivWeierstrassP
  have per (l : L.lattice) (z : ℂ) : u (z+l)=u z := by
    dsimp [u]; rw [hf.periodic l z,neg_add]; exact congrArg (f z - ·) (hf.periodic (-l) (-z))
  have ell : L.IsEllipticFunction (u/v) := ⟨fun z => (mu z).div (mv z),fun l z => by
    change u (z+l)/L.derivWeierstrassP (z+l)=_; rw [per,L.derivWeierstrassP_add_coe]; rfl⟩
  have pole {z : ℂ} (hz : z∈L.lattice) : meromorphicOrderAt v z=((-3:ℤ):WithTop ℤ) := by
    rw [show v=deriv L.weierstrassP from L.deriv_weierstrassP.symm]
    exact meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num) (L.order_weierstrassP z hz)
  have pos {z : ℂ} (hz : z∈L.lattice) : 0<meromorphicOrderAt (u/v) z := by
    have e := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun w : ℂ => -w)
      (x := z) (by fun_prop) (by simp)
    have h := subtract_bound (hf.meromorphic z) (ma z) (n := -2) (bound z hz)
      (e ▸ bound (-z) (neg_mem hz))
    rw [meromorphicOrderAt_div (mu z) (mv z),pole hz]
    change (-2:WithTop ℤ)≤meromorphicOrderAt u z at h
    cases H : meromorphicOrderAt u z with
    | top => simp
    | coe n => rw [H] at h; have hn : (-2:ℤ)≤n := WithTop.coe_le_coe.mp h
               exact WithTop.coe_lt_coe.mpr (show (0:ℤ)<n-(-3) by omega)
  have regular (z : ℂ) : 0 ≤ meromorphicOrderAt (u/v) z := by
    by_cases hz : z∈L.lattice; · exact (pos hz).le
    have au : AnalyticAt ℂ u z := (ha z hz).sub ((ha (-z) (by simpa using hz)).comp
      (show AnalyticAt ℂ (fun w : ℂ => -w) z from analyticAt_id.neg))
    have av := L.analyticOnNhd_derivWeierstrassP z hz
    by_cases e : v z=0
    · have h2 := (L.derivWeierstrassP_eq_zero_iff hz).mp e
      have eq := hf.periodic (⟨2*z,h2⟩ : L.lattice) (-z)
      change f (-z+2*z)=f (-z) at eq; rw [show -z+2*z=z by ring] at eq
      have q := av.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e
        (L.deriv_derivWeierstrassP_ne_zero hz h2)
      rw [meromorphicOrderAt_div (mu z) (mv z)]
      exact quotientBound (n := 1) (analytic_zero_order au (sub_eq_zero.mpr eq)) (by
        change meromorphicOrderAt L.derivWeierstrassP z=_; simp [av.meromorphicOrderAt_eq,q])
    · exact (au.div av e).meromorphicOrderAt_nonneg
  obtain ⟨c,hc⟩ := exists_eventuallyEq_const_of_nonneg_order L _ ell regular
  have cz : c=0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hc 0).symm)
    (tendsto_zero_of_meromorphicOrderAt_pos (pos L.lattice.zero_mem))
  have finite := mv.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    ⟨0,by rw [pole L.lattice.zero_mem]; simp⟩
  intro z hz; apply sub_eq_zero.mp
  apply pointEq ((ha z hz).continuousAt.sub
    ((ha (-z) (by simpa using hz)).continuousAt.comp (by fun_prop))) continuousAt_const
  filter_upwards [hc z,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mv z)).mp (finite z)] with w hw hn
  change u w/v w=c at hw; rw [cz] at hw; exact (div_eq_zero_iff.mp hw).resolve_right hn

/-- **An elliptic function with only a double pole at the lattice is affine in ℘.**
A pole of smaller order, or no pole at all, is allowed. Values assigned at a lattice point
are immaterial: the normal form holds off the lattice and on every punctured germ.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31, §3: Corollary 3.2 (p. 42) and the discussion after Lemma 3.7 (pp. 44–45), where such a
function is shown to be even and determined by the normalization $f(z) = z^{-2} + O(z^2)$; see
also the proof of Proposition 3.11 (p. 46). -/
public theorem elliptic_single_double_pole_normal_form (L : PeriodPair) {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (ha : ∀ z ∉ L.lattice, AnalyticAt ℂ f z)
    (hp : ∀ z ∈ L.lattice, -2 ≤ meromorphicOrderAt f z) :
    ∃! ab : ℂ × ℂ, (∀ z ∉ L.lattice, f z=ab.1*L.weierstrassP z+ab.2) ∧
      ∀ z, f =ᶠ[𝓝[≠] z] fun w => ab.1*L.weierstrassP w+ab.2 := by
  have even := odd_zero L hf ha hp
  obtain ⟨p,hpL,hp'⟩ : ∃ p ∉ L.lattice, L.derivWeierstrassP p≠0 := by
    have ord := meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num : ((-2:ℤ):ℂ)≠0)
      (L.order_weierstrassP 0 L.lattice.zero_mem); rw [L.deriv_weierstrassP] at ord
    obtain ⟨p,hn⟩ := ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (L.meromorphic_derivWeierstrassP 0)).mp (by rw [ord]; simp)).exists
    exact ⟨p,fun h => hn (L.derivWeierstrassP_coe ⟨p,h⟩),hn⟩
  let u := fun z => f z-f p; let v := fun z => L.weierstrassP z-L.weierstrassP p
  have mv := (L.isEllipticFunction_weierstrassP_sub (L.weierstrassP p)).meromorphic
  have mu (z) : MeromorphicAt u z := (hf.meromorphic z).sub (MeromorphicAt.const _ _)
  have e : L.IsEllipticFunction (u/v) := ⟨fun z => (mu z).div (mv z),fun l z => by
    simp [Pi.div_apply,u,v,hf.periodic l z,L.weierstrassP_add_coe]⟩
  have reg (z) : 0 ≤ meromorphicOrderAt (u/v) z := by
    by_cases hz : z∈L.lattice
    · rw [meromorphicOrderAt_div (mu z) (mv z)]
      exact quotientBound (n := -2) (subtract_bound (hf.meromorphic z) (MeromorphicAt.const _ _)
        (hp z hz) (le_trans (by decide : (-2:WithTop ℤ) ≤ 0)
          analyticAt_const.meromorphicOrderAt_nonneg))
        (L.meromorphicOrderAt_weierstrassP_sub_of_mem _ hz)
    have au : AnalyticAt ℂ u z := (ha z hz).sub analyticAt_const
    have av := L.analyticAt_weierstrassP_sub (L.weierstrassP p) hz
    by_cases eq : L.weierstrassP z=L.weierstrassP p
    · rcases (L.weierstrassP_eq_weierstrassP_iff hpL hz).mp eq.symm with h|h
      all_goals
        have eqf : f z=f p := by first
          | simpa using hf.periodic (⟨z-p,h⟩ : L.lattice) p
          | exact (by simpa using hf.periodic (⟨z+p,h⟩ : L.lattice) (-p) : f z=f (-p))
              |>.trans (even p hpL).symm
        have hd : L.derivWeierstrassP z≠0 := by
          intro H; have K := (L.derivWeierstrassP_eq_zero_iff hz).mp H
          apply hp'; apply (L.derivWeierstrassP_eq_zero_iff hpL).mpr
          first
          | exact (by ring : 2*z-((z-p)+(z-p))=2*p) ▸ sub_mem K (add_mem h h)
          | exact (by ring : (z+p+(z+p))-2*z=2*p) ▸ sub_mem (add_mem h h) K
        have q := av.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr eq)
          (by rwa [deriv_sub_const,L.deriv_weierstrassP])
        rw [meromorphicOrderAt_div (mu z) (mv z)]
        exact quotientBound (n := 1) (analytic_zero_order au (sub_eq_zero.mpr eqf)) (by
          change meromorphicOrderAt (fun w => L.weierstrassP w-L.weierstrassP p) z=_
          simp [av.meromorphicOrderAt_eq,q])
    · exact (au.div av (sub_ne_zero.mpr eq)).meromorphicOrderAt_nonneg
  obtain ⟨A,hA⟩ := exists_eventuallyEq_const_of_nonneg_order L _ e reg
  let B := f p-A*L.weierstrassP p
  have germ (z : ℂ) : f =ᶠ[𝓝[≠] z] fun w => A*L.weierstrassP w+B := by
    filter_upwards [hA z,(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mv z)).mp
      (L.meromorphicOrderAt_weierstrassP_sub_ne_top _ z)] with w hw hn
    change u w/v w=A at hw; dsimp [u,v] at hw; dsimp [B]; linear_combination (div_eq_iff hn).mp hw
  have off (z) (hz : z ∉ L.lattice) : f z=A*L.weierstrassP z+B :=
    pointEq (ha z hz).continuousAt (continuousAt_const.mul
      (L.analyticOnNhd_weierstrassP z hz).continuousAt |>.add continuousAt_const) (germ z)
  refine ⟨(A,B),⟨off,germ⟩,?_⟩
  intro ab hab; obtain ⟨z,hz,h0⟩ := L.exists_weierstrassP_eq 0
  obtain ⟨w,hw,h1⟩ := L.exists_weierstrassP_eq 1
  have eq (t) (ht : t∉L.lattice) := (hab.1 t ht).symm.trans (off t ht)
  have b := eq z hz; have a := eq w hw
  change ab.1*L.weierstrassP z+ab.2=A*L.weierstrassP z+B at b
  change ab.1*L.weierstrassP w+ab.2=A*L.weierstrassP w+B at a
  rw [h0] at b; rw [h1] at a
  apply Prod.ext
  · linear_combination a-b
  · linear_combination b

end PeriodPair
