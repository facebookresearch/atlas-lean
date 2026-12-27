/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Tactic

/-!
# Even elliptic functions with no pole off the lattice

In a negative-order germ $z^k g(z)$ with $g(0)\ne0$, evenness forces $k$ to be even.
A power of the Weierstrass function has the same pole order. Subtract the appropriate
multiple to cancel the leading coefficient and strictly decrease the pole order. The
pole-free remainder is constant by elliptic Liouville.
-/

namespace MathlibExt.NumberTheory
open Filter Set Complex Polynomial MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
open scoped Topology

private lemma evenOrder {f : ℂ → ℂ} (hf : MeromorphicAt f 0) (he : ∀ z, f (-z) = f z)
    {k : ℤ} (hk : meromorphicOrderAt f 0 = k) : Even k := by
  obtain ⟨g,hg,h0,H⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hk
  simp only [sub_zero,smul_eq_mul] at H
  have negT : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_neg.tendsto' _ _ neg_zero).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hz; simpa using hz
  by_contra notEven
  have sign : (-1 : ℂ)^k = -1 := by simp [neg_one_zpow_eq_ite,notEven]
  have rel : (fun z ↦ g z) =ᶠ[𝓝[≠] (0:ℂ)] (fun z ↦ -g (-z)) := by
    filter_upwards [H,negT.eventually H,self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hp hm hn
    have eq := he z; rw [hm,hp,← neg_one_mul z,mul_zpow,sign,neg_one_mul] at eq
    simp only [neg_one_mul] at eq
    exact mul_left_cancel₀ (zpow_ne_zero k hn) (by linear_combination -eq)
  have cont := hg.continuousAt.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  have zz := tendsto_nhds_unique_of_eventuallyEq cont.tendsto (cont.tendsto.comp negT).neg rel
  exact h0 (by linear_combination (1/2:ℂ)*zz)

private lemma cancel {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0)
    {k : ℤ} (ofn : meromorphicOrderAt f 0 = k) (ogn : meromorphicOrderAt g 0 = k) :
    ∃ c : ℂ, (k : WithTop ℤ) < meromorphicOrderAt (fun z ↦ f z-c*g z) 0 := by
  obtain ⟨F,hF,_,eF⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ofn
  obtain ⟨G,hG,h0,eG⟩ := (meromorphicOrderAt_eq_int_iff hg).mp ogn
  let c := F 0/G 0; let U := fun z ↦ F z-c*G z
  have hU : AnalyticAt ℂ U 0 := hF.sub (analyticAt_const.mul hG)
  have ez : U 0=0 := by dsimp [U,c]; field_simp; ring
  have limit := (hU.continuousAt.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)).tendsto
  rw [ez] at limit
  have pos := (tendsto_zero_iff_meromorphicOrderAt_pos hU.meromorphicAt).mp limit
  have e : (fun z ↦ f z-c*g z) =ᶠ[𝓝[≠] 0] (fun z : ℂ ↦ z^k * U z) := by
    filter_upwards [eF,eG] with z a b; simp only [a,b,sub_zero,smul_eq_mul,U]; ring
  have ord : meromorphicOrderAt (fun z : ℂ ↦ z^k) 0 = (k : WithTop ℤ) := by
    apply (meromorphicOrderAt_eq_int_iff (by fun_prop)).mpr
    exact ⟨1,analyticAt_const,one_ne_zero,by simp⟩
  refine ⟨c,?_⟩; rw [meromorphicOrderAt_congr e]
  change _ < meromorphicOrderAt ((fun z : ℂ ↦ z^k) * U) 0
  rw [meromorphicOrderAt_mul (by fun_prop) hU.meromorphicAt,ord]
  cases h : meromorphicOrderAt U 0 with
  | top => simp
  | coe a =>
    rw [h] at pos; have hpos : 0 < a := by exact_mod_cast pos
    exact_mod_cast lt_add_of_pos_right k hpos

/-- **An even elliptic function holomorphic away from its period lattice is a polynomial in ℘.**
There is no upper bound on the pole order. Equality is pointwise away from the lattice, so
no convention about the values assigned at poles is needed.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 17,
Lemma 17.3(iii), pp. 3–4, <https://math.mit.edu/classes/18.783/2019/LectureNotes17.pdf>.
Only the polynomial assertion for even functions is treated. -/
public theorem even_elliptic_function_is_polynomial_in_weierstrass_p (L : PeriodPair)
    (f : ℂ → ℂ) (hf : L.IsEllipticFunction f) (he : ∀ z, f (-z) = f z)
    (ha : ∀ z ∉ L.lattice, AnalyticAt ℂ f z) :
    ∃ P : ℂ[X], ∀ z ∉ L.lattice, f z = P.eval (L.weierstrassP z) := by
  classical
  let ord (g : ℂ → ℂ) := meromorphicOrderAt g 0
  let size (g : ℂ → ℂ) := (-(ord g).untop₀).toNat
  generalize hN : size f = N
  induction N using Nat.strong_induction_on generalizing f with
  | ind N ih =>
    by_cases good : 0 ≤ ord f
    · have allPos (z : ℂ) : 0 ≤ meromorphicOrderAt f z := by
        by_cases hz : z ∈ L.lattice
        · have t := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
            (f := f) (x := 0) (c := z)
          have eq : f ∘ (· + z) = f := funext (hf.periodic ⟨z,hz⟩)
          rw [eq,zero_add] at t; rw [← t]; exact good
        · exact (ha z hz).meromorphicOrderAt_nonneg
      obtain ⟨c,hc⟩ := exists_eventuallyEq_const_of_nonneg_order L f hf allPos
      refine ⟨C c,fun z hz ↦ ?_⟩
      simpa using tendsto_nhds_unique_of_eventuallyEq
        (ha z hz).continuousAt.continuousWithinAt.tendsto tendsto_const_nhds (hc z)
    · have neg := lt_of_not_ge good
      obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt neg)
      have o : meromorphicOrderAt f 0=k := hk.symm
      have kneg : k<0 := by exact_mod_cast (show (k:WithTop ℤ)<0 from hk ▸ neg)
      obtain ⟨l,hl⟩ := evenOrder (hf.meromorphic 0) he o
      let d := (-l).toNat
      have hd : (d:ℤ)*(-2)=k := by dsimp [d]; omega
      let g := fun z ↦ L.weierstrassP z ^ d
      have mg (z) : MeromorphicAt g z := (L.meromorphic_weierstrassP z).pow d
      have og : meromorphicOrderAt g 0=k := by
        change meromorphicOrderAt (L.weierstrassP ^ d) 0=_
        rw [meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
          L.order_weierstrassP _ (zero_mem _)]
        rw [← hd]; rfl
      obtain ⟨c,lt⟩ := cancel (hf.meromorphic 0) (mg 0) o og
      let h := fun z ↦ f z-c*g z
      have eh : L.IsEllipticFunction h := ⟨
        fun z ↦ (hf.meromorphic z).sub ((MeromorphicAt.const c z).mul (mg z)),
        fun w z ↦ by simp [h,g,hf.periodic w z,L.periodic_weierstrassP w z]⟩
      have sh : size h < N := by
        rw [← hN]; dsimp only [size,ord]; rw [o]; simp only [WithTop.untop₀_coe]
        cases e : meromorphicOrderAt h 0 with
        | top => simp; omega
        | coe j => change (k:WithTop ℤ) < meromorphicOrderAt h 0 at lt; rw [e] at lt
                   have : k<j := by exact_mod_cast lt
                   simp; omega
      obtain ⟨P,hP⟩ := ih (size h) sh h eh (fun z ↦ by simp [h,g,he,L.weierstrassP_neg])
        (fun z hz ↦ (ha z hz).sub
          (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).pow _))) rfl
      refine ⟨P + C c * X^d,fun z hz ↦ ?_⟩
      have H := hP z hz; dsimp [h,g] at H; simp; linear_combination H

end MathlibExt.NumberTheory
