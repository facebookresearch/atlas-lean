/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Set

private lemma entropyGap {X : Type*} [Fintype X] (p g : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) (hg : ∀ x, 0 < g x) (gn : ∑ x, g x = 1) :
    let D := ∑ x, p x * log (p x / g x)
    0 ≤ D ∧ (D = 0 ↔ p = g) := by
  intro D
  have row x : g x*klFun (p x/g x) = p x*log (p x/g x)-p x+g x := by
    rw [klFun]; field_simp [(hg _).ne']; ring
  have eq : (∑ x,g x*klFun (p x/g x)) = D := by
    simp_rw [row,sum_add_distrib,sum_sub_distrib,pn,gn]; dsimp [D]; ring
  have nn x : 0≤g x*klFun (p x/g x) :=
    mul_nonneg (hg _).le (klFun_nonneg (div_nonneg (hp _) (hg _).le))
  refine ⟨eq ▸ sum_nonneg (fun x _ => nn x),?_⟩; constructor
  · intro h; rw [← eq] at h; funext x
    have z := (sum_eq_zero_iff_of_nonneg (fun x _ => nn x)).mp h x (mem_univ _)
    exact (div_eq_one_iff_eq (hg _).ne').mp ((klFun_eq_zero_iff (div_nonneg (hp _) (hg _).le)).mp
      ((mul_eq_zero.mp z).resolve_left (hg _).ne'))
  · rintro rfl; simp [D]

/-- **An additive energy budget has a shared-temperature entropy maximizer.**
Take finite nonempty state spaces with real energies $a,b$ and a common inverse temperature
$\beta\ge0$. Normalize the two weights $e^{-\beta a}$ and $e^{-\beta b}$ separately and
let $G$ be their product. At the total mean energy of $G$, no joint law, including a dependent
one, has larger Shannon entropy in nats. Equality requires that law to be $G$. Its entropy is
the sum of the two marginal Gibbs entropies. For every competing law the entropy deficit is
its KL divergence to $G$ plus $\beta$ times its unused energy budget.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.27(c–d), (III.10)–(III.12), p. 336. The exercise asks
for the entropy and the common-temperature Gibbs form under a total energy constraint. The
result parametrized by a finite nonnegative inverse temperature, with exact KL deficit in nats
and uniqueness among dependent competitors, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_temperature_entropy {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (a : X → ℝ) (b : Y → ℝ) (β : ℝ) (hb : 0 ≤ β) :
    let A := ∑ x, exp (-β * a x)
    let B := ∑ y, exp (-β * b y)
    let u := fun x => exp (-β * a x) / A
    let v := fun y => exp (-β * b y) / B
    let G := fun z : X × Y => u z.1 * v z.2
    let E := fun (p : X × Y → ℝ) => ∑ z, p z * (a z.1 + b z.2)
    let H := fun (p : X × Y → ℝ) => -∑ z, p z * log (p z)
    (∑ z, G z) = 1 ∧ H G = -(∑ x, u x * log (u x)) - ∑ y, v y * log (v y) ∧
      ∀ p : X × Y → ℝ, (∀ z, 0 ≤ p z) → (∑ z, p z) = 1 →
        H G - H p = (∑ z, p z * log (p z / G z)) + β * (E G - E p) ∧
        (E p ≤ E G → H p ≤ H G ∧ (H p = H G ↔ p = G)) := by
  intro A B u v G E H
  have ap : 0<A := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have bp : 0<B := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have up x : 0<u x := div_pos (exp_pos _) ap
  have vp y : 0<v y := div_pos (exp_pos _) bp
  have gp z : 0<G z := mul_pos (up _) (vp _)
  have un : ∑ x,u x=1 := by dsimp only [u]; rw [← sum_div,div_self ap.ne']
  have vn : ∑ y,v y=1 := by dsimp only [v]; rw [← sum_div,div_self bp.ne']
  have gn : ∑ z,G z=1 := by
    rw [Fintype.sum_prod_type]; dsimp only [G]; simp_rw [← mul_sum,vn,mul_one,un]
  have logG z : log (G z) = -β*(a z.1+b z.2)-(log A+log B) := by
    dsimp only [G,u,v]; rw [log_mul (up _).ne' (vp _).ne',log_div (exp_pos _).ne' ap.ne',
      log_div (exp_pos _).ne' bp.ne',log_exp,log_exp]; ring
  have cross p (pn : ∑ z,p z=1) : (∑ z,p z*log (G z)) = -β*E p-(log A+log B) := by
    simp_rw [logG,mul_sub,mul_left_comm (p _) (-β),sum_sub_distrib,← mul_sum,
      ← sum_mul,pn,one_mul]; rfl
  refine ⟨gn,?_,?_⟩
  · dsimp only [H,G]; rw [Fintype.sum_prod_type]
    have atom x y : u x*v y*log (u x*v y) = (u x*log (u x))*v y+u x*(v y*log (v y)) := by
      rw [log_mul (up x).ne' (vp y).ne']; ring
    simp_rw [atom,sum_add_distrib,← mul_sum,vn,mul_one,← sum_mul,un,one_mul]; ring
  · intro p hp pn
    let D := ∑ z,p z*log (p z/G z)
    have atom z : p z*log (p z/G z) = p z*log (p z)-p z*log (G z) := by
      by_cases h : p z=0
      · simp [h]
      · rw [log_div h (gp _).ne']; ring
    have diff : H G-H p = D+β*(E G-E p) := by
      dsimp only [D,H]; simp_rw [atom,sum_sub_distrib,cross p pn,cross G gn]; ring
    refine ⟨diff,?_⟩; intro he; have hD := entropyGap p G hp pn gp gn
    change 0≤D ∧ (D=0 ↔ p=G) at hD
    have gap := mul_nonneg hb (sub_nonneg.mpr he)
    exact ⟨by linarith [hD.1],⟨fun eq => hD.2.mp (by linarith [hD.1]),fun eq => eq ▸ rfl⟩⟩

end InformationTheory
