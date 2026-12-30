/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two marginal survival probabilities and one joint survival identify a shared gamma shape.**
Use the shared-exposure survival transform $L_k(s)=(1+s)^{-k}$ with $k>0$. Two clocks
have positive dimensionless loadings $a,b$. Observe $L_k(a),L_k(b)$ and $L_k(a+b)$ at
one horizon. At fixed marginal probabilities the joint probability decreases strictly
as the shape increases. Hence the three binary survival readings identify the shape
and both loadings, without recovering a separate physical time scale.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.1, p. 235, asks about products of possibly different finite
probability spaces. Identification under shared random exposure, rather than unconditionally
independent survival, is proved here. -/
theorem shared_gamma_survival_shape (k h a b c d : ℝ) (pk : 0 < k) (ph : 0 < h)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) :
    let L := fun k s : ℝ => (1+s)^(-k)
    L k a=L h c → L k b=L h d →
      ((L k (a+b)<L h (c+d) ↔ h<k) ∧ (L k (a+b)=L h (c+d) ↔ k=h ∧ a=c ∧ b=d)) := by
  intro L m n
  have strict (k h a b c d : ℝ) (pk : 0<k) (ph : 0<h) (pa : 0<a) (pb : 0<b)
      (pc : 0<c) (pd : 0<d) (m : L k a=L h c) (n : L k b=L h d) (lt : h<k) :
      L k (a+b)<L h (c+d) := by
    let t := k/h; have big : 1<t := (one_lt_div ph).mpr lt
    have power x y (px : 0<x) (py : 0<y) (e : L k x=L h y) : (1+x)^t=1+y := by
      apply (rpow_left_inj (rpow_nonneg (by linarith only [px]) _) (by linarith only [py])
        (neg_ne_zero.mpr ph.ne')).mp
      rw [←rpow_mul (by linarith only [px]),show t*(-h)= -k by dsimp only [t]; field_simp]; exact e
    let f := fun x : ℝ => (x+a)^t-x^t
    have deriv x (hx : 0<x) : HasDerivAt f (t*((x+a)^(t-1)-x^(t-1))) x := by
      have u := ((hasDerivAt_id x).add_const a).rpow_const (p := t) (Or.inl (add_pos hx pa).ne')
      have v := hasDerivAt_rpow_const (x := x) (p := t) (Or.inl hx.ne')
      convert u.sub v using 1
      · funext y; rfl
      · dsimp; ring
    have mono : StrictMonoOn f (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      · exact fun x hx => (deriv x hx).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Ioi] at hx; rw [(deriv x hx).deriv]
        exact mul_pos (zero_lt_one.trans big)
          (sub_pos.mpr (rpow_lt_rpow hx.le (lt_add_of_pos_right _ pa) (sub_pos.mpr big)))
    have v := mono (show (1:ℝ)∈Ioi 0 by norm_num)
      (show 1+b∈Ioi 0 by exact add_pos one_pos pb) (lt_add_of_pos_right _ pb)
    dsimp only [f] at v; rw [one_rpow,power _ _ pa pc m,power _ _ pb pd n] at v
    have more : 1+(c+d)<(1+(a+b))^t := by rw [show 1+(a+b)=1+b+a by ring]; linarith only [v]
    dsimp only [L]; rw [←show t*(-h)= -k by dsimp only [t]; field_simp,
      rpow_mul (by positivity : 0≤1+(a+b))]
    exact (rpow_lt_rpow_iff_of_neg (rpow_pos_of_pos (by positivity) _) (by positivity)
      (neg_lt_zero.mpr ph)).mpr more
  have sk := strict k h a b c d pk ph pa pb pc pd m n
  have sh := strict h k c d a b ph pk pc pd pa pb m.symm n.symm
  have same (e : k=h) : a=c ∧ b=d := by
    rw [←e] at m n; dsimp only [L] at m n
    have eq (x y : ℝ) (px : 0<x) (py : 0<y) (z : (1+x)^(-k)=(1+y)^(-k)) : x=y := by
      have q := (rpow_left_inj (by linarith only [px] : 0≤1+x)
        (by linarith only [py] : 0≤1+y) (neg_ne_zero.mpr pk.ne')).mp z
      linarith only [q]
    exact ⟨eq _ _ pa pc m,eq _ _ pb pd n⟩
  constructor
  · refine ⟨fun lt => ?_,sk⟩; rcases lt_trichotomy k h with e|e|e
    · exact False.elim (lt_asymm lt (sh e))
    · obtain ⟨rfl,rfl⟩ := same e; rw [e] at lt; exact False.elim (lt_irrefl _ lt)
    · exact e
  · constructor
    · intro e; have x : k=h := le_antisymm (le_of_not_gt (fun l => (sk l).ne e))
          (le_of_not_gt (fun l => (sh l).ne e.symm)); exact ⟨x,same x⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
