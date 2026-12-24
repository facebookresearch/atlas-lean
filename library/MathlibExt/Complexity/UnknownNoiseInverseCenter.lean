/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The midpoint of the endpoint noise inverses is the unique minimax clean cube table.**
An observed real table is the noise image of an unrestricted real signal, with unknown
correlation in $[a,b]$, $0<a\le b\le1$. In uniform mean-square error the least possible
worst loss is one quarter of the mean squared difference of the endpoint inverses. Their
pointwise midpoint attains this radius. Every other estimate incurs at least this radius
plus its mean squared distance to the midpoint at one of the two endpoints.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the spectral action of bit noise. The
unique minimax reconstruction and its uncertainty radius when the noise correlation lies in a
positive interval are proved here. -/
theorem unknown_noise_inverse_center {n : ℕ} (y : BoolCube n → ℝ) (a b : ℝ)
    (pa : 0 < a) (ab : a ≤ b) (hb : b ≤ 1) :
    let inv := fun r : ℝ => boolNoiseOp r⁻¹ y
    let m := fun x => (inv a x+inv b x)/2
    let loss := fun (f g : BoolCube n → ℝ) => 𝔼 x,(f x-g x)^2
    let R := loss (inv a) (inv b)/4
    let ok := fun f t => ∀ r∈Set.Icc a b,∀ g,boolNoiseOp r g=y → loss f g≤t
    (∀ r∈Set.Icc a b,r∈Set.Ioc (0:ℝ) 1 ∧ ∀ g,boolNoiseOp r g=y ↔ g=inv r) ∧ ok m R ∧
      (∀ f,R+loss f m≤max (loss f (inv a)) (loss f (inv b))) ∧
      (∀ f,ok f R ↔ f=m) ∧ IsLeast {t | ∃ f,ok f t} R := by
  classical
  intro inv m loss R ok
  have inverse r (pr : 0<r) g : boolNoiseOp r g=y ↔ g=inv r := by
    constructor
    · intro eq; apply boolFourierCoeff_injective; funext S
      have h := congrArg (fun f => boolFourierCoeff n f S) eq
      change boolFourierCoeff n (boolNoiseOp r g) S=boolFourierCoeff n y S at h
      rw [boolFourierCoeff_boolNoiseOp] at h
      dsimp only [inv]; rw [boolFourierCoeff_boolNoiseOp,←h,inv_pow]
      field_simp [pow_ne_zero _ pr.ne']
    · rintro rfl; apply boolFourierCoeff_injective; funext S
      dsimp only [inv]; rw [boolFourierCoeff_boolNoiseOp,boolFourierCoeff_boolNoiseOp,inv_pow]
      field_simp [pow_ne_zero _ pr.ne']
  let c := boolFourierCoeff n y
  let k := fun (r : ℝ) (S : Finset (Fin n)) => (r⁻¹)^S.card
  have ci r S : boolFourierCoeff n (inv r) S=k r S*c S := boolFourierCoeff_boolNoiseOp ..
  have cm S : boolFourierCoeff n m S=(k a S+k b S)/2*c S := by
    have repr : m=fun x => (1/2:ℝ)*(inv a x+inv b x) := by funext x; dsimp only [m]; ring
    rw [repr,boolFourierCoeff_const_mul,boolFourierCoeff_add,ci,ci]; ring
  have spec f g : loss f g=∑ S,(boolFourierCoeff n f S-boolFourierCoeff n g S)^2 := by
    dsimp only [loss]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [boolFourierCoeff_sub]
  have fit : ok m R := by
    rintro r ⟨lr,ur⟩ g eq; rw [(inverse r (pa.trans_le lr) g).mp eq,spec]
    dsimp only [R]; rw [spec,sum_div]
    apply sum_le_sum; intro S _; rw [cm,ci,ci,ci]
    have up : k r S≤k a S := pow_le_pow_left₀ (inv_nonneg.mpr (pa.le.trans lr))
      ((inv_le_inv₀ (pa.trans_le lr) pa).mpr lr) _
    have low : k b S≤k r S := pow_le_pow_left₀ (inv_nonneg.mpr (pa.le.trans ab))
      ((inv_le_inv₀ (pa.trans_le ab) (pa.trans_le lr)).mpr ur) _
    nlinarith only [mul_nonneg (sq_nonneg (c S))
      (mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr low))]
  have gap f : R+loss f m≤max (loss f (inv a)) (loss f (inv b)) := by
    have id x : (f x-inv a x)^2+(f x-inv b x)^2=(1/2:ℝ)*(inv a x-inv b x)^2+2*(f x-m x)^2 := by
      dsimp only [m]; ring
    have eq := expect_congr (s := univ) rfl (fun x _ => id x)
    simp only [expect_add_distrib,←mul_expect] at eq
    change loss f (inv a)+loss f (inv b)= (1/2:ℝ)*loss (inv a) (inv b)+2*loss f m at eq
    dsimp only [R]; linarith only [eq,le_max_left (loss f (inv a)) (loss f (inv b)),
      le_max_right (loss f (inv a)) (loss f (inv b))]
  have le f t (h : ok f t) : R+loss f m≤t := (gap f).trans
    (max_le (h a ⟨le_rfl,ab⟩ _ ((inverse a pa _).mpr rfl))
      (h b ⟨ab,le_rfl⟩ _ ((inverse b (pa.trans_le ab) _).mpr rfl)))
  refine ⟨fun r hr => ⟨⟨pa.trans_le hr.1,hr.2.trans hb⟩,inverse r (pa.trans_le hr.1)⟩,
    fit,gap,?_,⟨⟨m,fit⟩,?_⟩⟩
  · intro f; constructor
    · intro h; have bound := le f R h; have nn : 0≤loss f m := expect_nonneg fun x _ => sq_nonneg _
      have zero : loss f m=0 := by linarith only [nn,bound]
      have e := (expect_eq_zero_iff_of_nonneg (fun x (_ : x∈univ) => sq_nonneg (f x-m x))).mp zero
      funext x; have z := e x (mem_univ _); nlinarith only [z]
    · rintro rfl; exact fit
  · rintro t ⟨f,h⟩
    exact (le_add_of_nonneg_right (expect_nonneg fun x (_ : x∈univ) => sq_nonneg (f x-m x))).trans
      (le f t h)

end BooleanCube
