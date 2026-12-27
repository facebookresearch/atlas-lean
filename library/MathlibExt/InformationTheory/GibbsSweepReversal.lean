/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **A full two-block Gibbs sweep is reversible exactly for independent blocks.**
For a strictly positive joint law $p(x,y)$ on two finite nonempty spaces, update the first
block from its conditional law given the old second block; then update the second given the
new first. The resulting transition has rows summing to 1 and leaves $p$ invariant. Its time
reversal performs the same updates in the opposite order. The forward sweep satisfies
detailed balance with $p$ if and only if $p$ is the product of its marginals.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), Exercise 29.9, §29.6, p. 374, and §30.2, p. 391 (not read;
unverified).

Source: P. E. Greenwood, I. W. McKeague and W. Wefelmeyer, *Outperforming the Gibbs sampler
empirical estimator for nearest-neighbor random fields*, Ann. Statist. 24 (1996), §3, state
invariance (p. 1440 (not read; unverified)), identify the time reversal as the
opposite-order sweep and state that reversibility requires independence (p. 1441, after
(3.2)). <http://www.columbia.edu/~im2131/ps/outperforming.pdf> The converse direction, the
finite strictly positive setting and the proofs are derived here. -/
public theorem gibbs_sweep_reversal {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y] (p : X → Y → ℝ) (hp : ∀ x y, 0 < p x y) (pn : ∑ x, ∑ y, p x y = 1) :
    let u := fun x => ∑ y, p x y
    let v := fun y => ∑ x, p x y
    let K := fun (z z' : X × Y) => (p z'.1 z.2 / v z.2) * (p z'.1 z'.2 / u z'.1)
    let L := fun (z z' : X × Y) => (p z.1 z'.2 / u z.1) * (p z'.1 z'.2 / v z'.2)
    (∀ z, (∑ z', K z z') = 1) ∧ (∀ z', (∑ z, p z.1 z.2 * K z z') = p z'.1 z'.2) ∧
      (∀ z z', p z.1 z.2 * K z z' = p z'.1 z'.2 * L z' z) ∧
      ((∀ z z', p z.1 z.2 * K z z' = p z'.1 z'.2 * K z' z) ↔
        ∀ x y, p x y = u x * v y) := by
  intro u v K L
  have up x : 0<u x := sum_pos (fun y _ => hp x y) univ_nonempty
  have vp y : 0<v y := sum_pos (fun x _ => hp x y) univ_nonempty
  have ux x : (∑ y,p x y/u x)=1 := by
    rw [← sum_div,show (∑ y,p x y)=u x from rfl,div_self (up x).ne']
  have vy y : (∑ x,p x y/v y)=1 := by
    rw [← sum_div,show (∑ x,p x y)=v y from rfl,div_self (vp y).ne']
  have nk z : (∑ z', K z z')=1 := by
    rw [Fintype.sum_prod_type]; dsimp only [K]; simp_rw [← mul_sum,ux,mul_one,vy]
  have nl z : (∑ z', L z z')=1 := by
    rw [Fintype.sum_prod_type,sum_comm]; dsimp only [L]
    simp_rw [← mul_sum,vy,mul_one,ux]
  have rev z z' : p z.1 z.2*K z z'=p z'.1 z'.2*L z' z := by dsimp [K,L]; ring
  refine ⟨nk,fun z => by simp_rw [rev,← mul_sum,nl,mul_one],rev,?_⟩
  constructor
  · intro h x y
    have cross (w : X) (b : Y) : p x y*(u w*v b)=p w b*(u x*v y) := by
      have e := h (w,y) (x,b)
      dsimp only [K] at e; field_simp [(up _).ne',(vp _).ne'] at e
      have hpos := mul_pos (hp w y) (hp x b)
      apply mul_left_cancel₀ hpos.ne'; convert e using 1 <;> ring
    have e := sum_congr (s₁ := univ) rfl (fun w (_ : w ∈ univ) =>
      sum_congr (s₁ := univ) rfl fun b (_ : b ∈ univ) => cross w b)
    have vn : ∑ b,v b=1 := by dsimp [v]; rw [sum_comm,pn]
    have un : ∑ w,u w=1 := pn
    simp only [← mul_sum,← sum_mul,vn,mul_one,un,pn,one_mul] at e; exact e
  · intro eq z z'; dsimp only [K]; simp_rw [eq]; field_simp [(up _).ne',(vp _).ne']

end InformationTheory
