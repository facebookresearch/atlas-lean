/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HallQuartic
open Polynomial
public noncomputable def A (u v w : ℚ) : ℚ[X] := X^4+C u*X^2+C v*X+C w
public noncomputable def B (u v w : ℚ) : ℚ[X] := C (3*u*w/4+3*v^2/8-u^3/16) + C
    (3*u*v/4)*X^1 + C (3*w/2+3*u^2/8)*X^2 + C (3*v/2)*X^3 + C (3*u/2)*X^4 + C (1)*X^6
private def k0 (u v w : ℚ) := w^3-9*u^2*w^2/16-9*u*v^2*w/16+3*u^4*w/32-9*v^4/64+3*u^3*v^2/64-u^6/256
private def k1 (u v w : ℚ) := 3*v*w^2-9*u^2*v*w/8-9*u*v^3/16+3*u^4*v/32
private def k2 (u v w : ℚ) := 3*u*w^2/4+15*v^2*w/8-3*u^3*w/8-27*u^2*v^2/32+3*u^5/64
private def k3 (u v w : ℚ) := 3*u*v*w/2-v^3/8-3*u^3*v/8
private def k4 (u v w : ℚ) := 3*w^2/4-3*u^2*w/8-3*u*v^2/8+3*u^4/64
private def k5 (u v w : ℚ) := 3*v*w/2-3*u^2*v/8
private lemma expansion (u v w : ℚ) : A u v w^3-B u v w^2=C (k0 u v w) + C (k1 u v w)*X^1 + C
    (k2 u v w)*X^2 + C (k3 u v w)*X^3 + C (k4 u v w)*X^4 + C (k5 u v w)*X^5 := by
  apply Polynomial.funext; intro t; simp [A,B,k0,k1,k2,k3,k4,k5]; ring
private lemma uniq (u v w : ℚ) (q : ℚ[X]) (hm : q.Monic) (hd : q.natDegree = 6)
    (h : (A u v w ^ 3 - q ^ 2).natDegree ≤ 5) : q = B u v w := by
  let p:=B u v w
  have e : (A u v w^3-p^2).natDegree≤5 := by dsimp [p]; rw [expansion]; compute_degree!
  have bd : ((q-p)*(q+p)).natDegree≤5 := by
    rw [show (q-p)*(q+p)=(A u v w^3-p^2)-(A u v w^3-q^2) by ring]
    exact (natDegree_sub_le ..).trans (max_le e h)
  have cq := hm.coeff_natDegree; rw [hd] at cq
  have cp : p.coeff 6=1 := by dsimp [p,B]; simp only [coeff_C_mul_X_pow,coeff_C]; norm_num
  have s : (q+p).coeff 6≠0 := by rw [coeff_add,cq,cp]; norm_num
  have six := le_natDegree_of_ne_zero s
  by_contra ne; have nz : q+p≠0 := by intro z; rw [z,coeff_zero] at s; exact s rfl
  rw [natDegree_mul (sub_ne_zero.mpr ne) nz] at bd; omega
private lemma classify (u v w : ℚ) (q : ℚ[X]) (hm : q.Monic) (hd : q.natDegree = 6) :
    (A u v w^3-q^2).natDegree≤3 ↔
    (v=0 ∧ 4*w=u^2 ∧ q=(X^2+C (u/2))^3) ∨
    (u=0 ∧ w=0 ∧ v≠0 ∧ q=B 0 v 0) := by
  constructor
  · intro h; obtain rfl := uniq u v w q hm hd (by omega)
    have hi (n : ℕ) (hn : 3<n) := coeff_eq_zero_of_natDegree_lt (p:=A u v w^3-B u v w^2)
      (lt_of_le_of_lt h hn)
    have e := hi 5 (by decide); have f := hi 4 (by decide)
    rw [expansion] at e f; norm_num [coeff_C_mul,coeff_X_pow] at e f
    dsimp [k5] at e; dsimp [k4] at f
    have fac : v*(4*w-u^2)=0 := by linarith only [e]
    rcases mul_eq_zero.mp fac with z|z
    · subst v; have sq : (4*w-u^2)^2=0 := by nlinarith only [f]
      have eq := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp sq)
      left; refine ⟨rfl,eq,?_⟩; rw [show w=u^2/4 by linarith]; unfold B
      apply Polynomial.funext; intro t; simp; ring
    · have eq : w=u^2/4 := by linarith
      rw [eq] at f
      by_cases hv : v=0
      · subst v; left; refine ⟨rfl,by linarith,?_⟩; rw [eq]; unfold B
        apply Polynomial.funext; intro t; simp; ring
      · have z0 : u*v^2=0 := by nlinarith only [f]
        have hu := (mul_eq_zero.mp z0).resolve_right (pow_ne_zero _ hv)
        right; have hw : w=0 := by rw [eq,hu]; norm_num
        exact ⟨hu,hw,hv,by rw [hu,hw]⟩
  · rintro (⟨rfl,e,rfl⟩|⟨rfl,rfl,_,rfl⟩)
    · rw [show w=u^2/4 by linarith]; have eq : A u 0 (u^2/4)=(X^2+C (u/2))^2 := by
        apply Polynomial.funext; intro t; simp [A]; ring
      rw [eq,show ((X^2+C (u/2))^2)^3-((X^2+C (u/2))^3)^2=0 by ring]; simp
    · have e : A 0 v 0^3-B 0 v 0^2=C (-v^3/8)*X^3+C (-9*v^4/64) := by
        apply Polynomial.funext; intro t; simp [A,B]; ring
      rw [e]; compute_degree!
end HallQuartic
open Polynomial HallQuartic

/-- **The quartic cancellation locus for a cube minus a square.**
Let A=T⁴+uT²+vT+w over ℚ and let q be any monic sextic. The degree of A³−q² is at most
three precisely in two cases. The first case requires v=0, 4w=u² and q=(T²+u/2)³; then
A=(T²+u/2)² and the difference is zero. The second case requires u=w=0, v≠0 and
q=T⁶+3vT³/2+3v²/8; then A³−q²=−v³T³/8−9v⁴/64. In fact a difference of degree at most five already
determines q: its coefficients at degrees 6,5,4,3,2,1,0 are 1,0,3u/2,3v/2,3w/2+3u²/8,3uv/4,
and 3uw/4+3v²/8−u³/16. The residual coefficients at degrees five and four are
3v(4w−u²)/8 and 3((4w−u²)²−8uv²)/64. No bound on the rational coefficients is assumed.

Source: Noam D. Elkies, *Rational points near curves and small nonzero |x³−y²| via lattice
reduction*, [§4.1, p. 23](https://arxiv.org/pdf/math/0005139#page=23). -/
public theorem the_quartic_cancellation_locus_for_a_cube_minus_a_square :
    (∀ u v w (q : ℚ[X]),q.Monic → q.natDegree=6 → (A u v w^3-q^2).natDegree≤5 → q=B u v w) ∧
    (∀ u v w (q : ℚ[X]),q.Monic → q.natDegree=6 → ((A u v w^3-q^2).natDegree≤3 ↔
      (v=0 ∧ 4*w=u^2 ∧ q=(X^2+C (u/2))^3) ∨ (u=0 ∧ w=0 ∧ v≠0 ∧ q=B 0 v 0))) ∧
    (∀ v : ℚ,A 0 v 0^3-B 0 v 0^2=C (-v^3/8)*X^3+C (-9*v^4/64)) := by
  refine ⟨uniq,classify,?_⟩; intro v; apply Polynomial.funext; intro t; simp [A,B]; ring
end MetaMathlibExt
