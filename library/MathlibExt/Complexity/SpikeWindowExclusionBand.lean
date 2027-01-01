/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Best fixed-width Laplace windows can lose and regain an isolated spike at prescribed widths.**
Use exponential coordinates for centers, spike location and half-widths; the centered
window has key one and windows are closed intervals. For any $2<u<v$, choose a spike location
$L>v^2$ and positive spike odds $b$. Among all windows with width key $1<z\le\sqrt L$, every best
window excludes the spike precisely on the intermediate band $u<z<v$. At either boundary exactly
two distinct windows tie. On the exterior of the band the unique optimum puts its right endpoint
at the spike. The same contaminated law serves every width.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the finite expectation over the spike
indicator. The continuous coverage-band construction for spike-contaminated Laplace noise is
proved here. -/
theorem spike_window_exclusion_band (u v : ℝ) (pu : 2 < u) (uv : u < v) :
    let H := fun z t : ℝ => if z≤t then (z-1/z)/(2*t) else 1-(t+1/t)/(2*z)
    ∃ L b : ℝ,v^2<L ∧ 0<b ∧ ∀ z : ℝ,1<z → z^2≤L →
      let A := fun x : ℝ => H z (max x (1/x))+(if x/z≤L ∧ L≤x*z then b else 0)
      ∀ x>0,(∀ y>0,A y≤A x) ↔
        (x=1 ∧ z∈Icc u v) ∨ (x=L/z ∧ (z≤u ∨ v≤z)) := by
  intro H; let L := u*v*(u+v)/2
  let b := 1-1/u-(u^2-1)/(2*L)
  have U : 0<u := by linarith only [pu]
  have V := U.trans uv
  have pL : 0<L := by dsimp only [L]; positivity
  have far : v^2<L := by
    dsimp only [L]
    nlinarith only [mul_pos (sub_pos.mpr pu) (sq_pos_of_pos V),mul_pos V (sq_pos_of_pos U)]
  have pb : 0<b := by
    dsimp only [b]
    have scaled : u*(2*L)*b=(u-1)*(2*L-u*(u+1)) := by
      dsimp only [b]; field_simp; ring
    have d : u^2<L := ((sq_lt_sq₀ U.le V.le).mpr uv).trans far
    have gap : 0<2*L-u*(u+1) := by nlinarith only [d,mul_pos U (show 0<u-1 by linarith only [pu])]
    exact pos_of_mul_pos_right (scaled ▸ mul_pos (by linarith only [pu]) gap)
      (by positivity : 0≤u*(2*L))
  refine ⟨L,b,far,pb,?_⟩; intro z pz fit A; have Z := zero_lt_one.trans pz
  have anti (x y : ℝ) (px : 1≤x) (xy : x<y) : H z y<H z x := by
    have x0 := zero_lt_one.trans_le px; have y0 := x0.trans xy
    have num : 0<z-1/z := by have inv := (div_lt_one Z).mpr pz; linarith only [pz,inv]
    have left (j k : ℝ) (pj : 1≤j) (jk : j<k) : j+1/j<k+1/k := by
      have aj := zero_lt_one.trans_le pj; have ak := aj.trans jk
      apply (mul_lt_mul_iff_right₀ (mul_pos aj ak)).mp; field_simp [aj.ne',ak.ne']
      have prod : 1<j*k := one_lt_mul_of_le_of_lt pj (pj.trans_lt jk)
      nlinarith only [mul_pos (sub_pos.mpr jk) (sub_pos.mpr prod)]
    have join : (z-1/z)/(2*z)=1-(z+1/z)/(2*z) := by field_simp; ring
    dsimp only [H]; split_ifs with h k k
    · apply div_lt_div_of_pos_left num (by positivity); linarith only [xy]
    · rcases eq_or_lt_of_le h with eq|lt
      · rw [←eq,join]
        exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right (by positivity)).mpr
          (left _ _ px (lt_of_not_ge k))) _
      · have one := div_lt_div_of_pos_left num (by positivity : 0<2*z)
          (show 2*z<2*y by linarith only [lt])
        rw [join] at one
        exact one.trans (sub_lt_sub_left ((div_lt_div_iff_of_pos_right (by positivity)).mpr
          (left _ _ px (lt_of_not_ge k))) _)
    · linarith only [h,k,xy]
    · exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right (by positivity)).mpr (left _ _ px xy)) _
  have peak : 1<L/z := by
    apply (one_lt_div Z).mpr; nlinarith only [fit,pz,mul_pos Z (sub_pos.mpr pz)]
  have rad (x : ℝ) (px : 0<x) : 1≤max x (1/x) ∧ (max x (1/x)=1 ↔ x=1) := by
    rcases lt_trichotomy x 1 with h|rfl|h
    · have big := (one_lt_div px).mpr h; rw [max_eq_right (h.le.trans big.le)]; grind
    · norm_num
    · have lo := (div_lt_one px).mpr h; rw [max_eq_left (lo.le.trans h.le)]; grind
  have one : A 1=1-1/z := by
    dsimp only [A,H]
    norm_num [not_le.mpr pz,show ¬L≤z by have := (one_lt_div Z).mp peak; linarith]; ring
  have endValue : A (L/z)=(z^2-1)/(2*L)+b := by
    have w := (div_lt_one (zero_lt_one.trans peak)).mpr peak
    have zlt := (le_div_iff₀ Z).mpr (by nlinarith only [fit] : z*z≤L)
    have lo : L/z/z≤L := by
      apply (div_le_iff₀ Z).mpr; apply (div_le_iff₀ Z).mpr
      nlinarith only [mul_nonneg pL.le (sub_nonneg.mpr (one_le_pow₀ pz.le (n := 2)))]
    dsimp only [A,H]
    rw [max_eq_left (w.le.trans peak.le),ite_eq_left zlt,
      ite_eq_left (show L/z/z≤L ∧ L≤L/z*z from ⟨lo,(div_mul_cancel₀ _ Z.ne').ge⟩)]
    field_simp
  have eq : A 1-A (L/z)=(z-u)*(v-z)*(u+v+z)/(2*L*z) := by
    rw [one,endValue]; dsimp only [b,L]; field_simp; ring
  have sign : (A (L/z)≤A 1 ↔ z∈Icc u v) ∧ (A 1≤A (L/z) ↔ z≤u ∨ v≤z) := by
    have same : (z-u)*(v-z)*(u+v+z)/(2*L*z)=(z-u)*(v-z)*((u+v+z)/(2*L*z)) := by ring
    rw [same] at eq; have positive : 0<(u+v+z)/(2*L*z) := by positivity
    constructor
    · rw [←sub_nonneg,eq,mul_nonneg_iff_of_pos_right positive,mul_nonneg_iff]; grind
    · rw [←sub_nonpos,eq,show (z-u)*(v-z)*((u+v+z)/(2*L*z))≤0 ↔ (z-u)*(v-z)≤0 by
            constructor
            · intro h; by_contra! lt; exact (mul_pos lt positive).not_ge h
            · intro h; exact mul_nonpos_of_nonpos_of_nonneg h positive.le,
          mul_nonpos_iff]; constructor <;> rintro (h|h) <;> grind only
  have localBest y (p : 0<y) : (A y≤A 1 ∧ (A y=A 1 → y=1)) ∨
      (A y≤A (L/z) ∧ (A y=A (L/z) → y=L/z)) := by
    by_cases touch : y/z≤L ∧ L≤y*z
    · right; have left := (div_le_iff₀ Z).mpr touch.2; rcases left.eq_or_lt with h|l
      · simp [h]
      · have yp := peak.trans l
        have m : max y (1/y)=y := max_eq_left (((div_lt_one p).mpr yp).le.trans yp.le)
        have zlt := (le_div_iff₀ Z).mpr (by nlinarith only [fit] : z*z≤L)
        have less := anti _ _ peak.le l
        have id : A (L/z)=H z (L/z)+b := by
          rw [endValue]; dsimp only [H]; rw [ite_eq_left zlt]; field_simp
        have out : A y<A (L/z) := by
          rw [id]; change H z (max y (1/y))+(if _ then b else 0)<_
          rw [m,ite_eq_left touch]; linarith only [less]
        exact ⟨out.le,fun e => (out.ne e).elim⟩
    · left; rcases eq_or_lt_of_le (rad y p).1 with e|l
      · have h := (rad y p).2.mp e.symm; simp [h]
      · have less := anti _ _ le_rfl l
        have base : H z 1=A 1 := by
          rw [one]; dsimp only [H]; rw [ite_eq_right (not_le.mpr pz)]; ring
        have out : A y<A 1 := by
          rw [←base]; change H z (max y (1/y))+(if _ then b else 0)<_
          rwa [ite_eq_right touch,add_zero]
        exact ⟨out.le,fun e => (out.ne e).elim⟩
  intro x px; constructor
  · intro best; rcases localBest x px with ⟨l,m⟩|⟨l,m⟩
    · have h := m (le_antisymm l (best _ zero_lt_one))
      exact Or.inl ⟨h,sign.1.mp (h ▸ best _ (zero_lt_one.trans peak))⟩
    · have h := m (le_antisymm l (best _ (zero_lt_one.trans peak)))
      exact Or.inr ⟨h,sign.2.mp (h ▸ best _ zero_lt_one)⟩
  · rintro (⟨rfl,m⟩|⟨rfl,m⟩) y py <;> rcases localBest y py with ⟨l,_⟩|⟨l,_⟩
    · exact l
    · exact l.trans (sign.1.mpr m)
    · exact l.trans (sign.2.mpr m)
    · exact l

end MathlibExt.Probability
