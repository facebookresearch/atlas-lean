/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The first shell in a Gaussian congruence lattice

For an odd prime $p$, a chosen square root of minus one modulo $p$ sorts the integer
points of squared Euclidean length
$x^2+y^2=p$ into two lattices. In one lattice the inner product and the determinant with a
fixed boundary vector are both multiples of $p$. Dividing them by $p$ gives integral
coordinates in that vector and its quarter-turn. The first shell is therefore a single
four-element orbit.

## References

* Keith Conrad, *Sums of two squares and lattices*, pp. 1–2, after display (1),
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Picksumofsq.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma coords {p : ℕ} [hp : Fact p.Prime] (k : ZMod p) (hk : k ^ 2 = -1)
    (a b x y : ℤ) (hab : a ^ 2 + b ^ 2 = p)
    (hs : (b : ZMod p) = k * a) (h : (y : ZMod p) = k * x) :
    ∃ u v : ℤ, x=u*a-v*b ∧ y=u*b+v*a ∧ x^2+y^2=p*(u^2+v^2) := by
  have dot : (p : ℤ) ∣ a*x+b*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast; rw [hs,h]
    linear_combination (a:ZMod p)*x*hk
  have det : (p : ℤ) ∣ a*y-b*x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast; rw [hs,h]; ring
  obtain ⟨u,eu⟩ := dot; obtain ⟨v,ev⟩ := det
  have nz : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  have X : x=u*a-v*b := mul_left_cancel₀ nz (by linear_combination a*eu-b*ev-x*hab)
  have Y : y=u*b+v*a := mul_left_cancel₀ nz (by linear_combination b*eu+a*ev-y*hab)
  refine ⟨u,v,X,Y,?_⟩; rw [X,Y,← hab]; ring

/-- **The first shell in one Gaussian congruence lattice consists of four quarter-turns.**
Let $p \ne 2$ be a prime, let $k$ be a residue modulo $p$ with $k^2=-1$, and let $a, b$ be
integers with $a^2+b^2=p$ and $b \equiv ka \pmod p$. In the lattice of integer points
$(x,y)$ with $y \equiv kx \pmod p$, the only point of squared Euclidean length
$x^2+y^2<p$ is the origin, and the points with $x^2+y^2=p$ are exactly the four
quarter-turns $(a,b)$, $(-b,a)$, $(-a,-b)$, $(b,-a)$. Every integer point with $x^2+y^2=p$
satisfies exactly one of $y \equiv kx$ and $y \equiv -kx \pmod p$.

Source: Keith Conrad, *Sums of two squares and lattices*, pp. 1–2, after display (1),
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Picksumofsq.pdf>. Conrad credits the
geometric proof suggestion to D. Clausen. The integral-coordinate proof is derived here. -/
public theorem gaussian_congruence_first_shell (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2)
    (k : ZMod p) (hk : k ^ 2 = -1) (a b : ℤ) (hab : a ^ 2 + b ^ 2 = p)
    (hs : (b : ZMod p) = k * a) :
    let lattice (s : ZMod p) (x y : ℤ) := (y : ZMod p) = s*x
    (∀ x y : ℤ, lattice k x y → x^2+y^2 < p → x=0 ∧ y=0) ∧
    (∀ x y : ℤ, lattice k x y ∧ x^2+y^2=p ↔
      (x,y) ∈ ({(a,b),(-b,a),(-a,-b),(b,-a)} : Finset (ℤ × ℤ))) ∧
    ∀ x y : ℤ, x^2+y^2=p → (lattice k x y ↔ ¬lattice (-k) x y) := by
  intro lattice
  have pos : (0:ℤ)<p := by exact_mod_cast hp.out.pos
  have rot : (a:ZMod p)=k*(-b) := by rw [hs]; linear_combination (a:ZMod p)*hk
  refine ⟨?_,?_,?_⟩
  · intro x y h small; obtain ⟨u,v,X,Y,H⟩ := coords k hk a b x y hab hs h
    have bound : u^2+v^2<1 := by by_contra! bad; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr bad)]
    have U : u=0 := by nlinarith [sq_nonneg v]
    have V : v=0 := by nlinarith [sq_nonneg u]
    simp [X,Y,U,V]
  · intro x y; constructor
    · rintro ⟨h,H⟩; obtain ⟨u,v,X,Y,e⟩ := coords k hk a b x y hab hs h
      have eq : u^2+v^2=1 := by rw [H] at e; exact mul_left_cancel₀ pos.ne' (by simpa using e.symm)
      have u1 : -1≤u := by nlinarith [sq_nonneg v]
      have u2 : u≤1 := by nlinarith [sq_nonneg v]
      have v1 : -1≤v := by nlinarith [sq_nonneg u]
      have v2 : v≤1 := by nlinarith [sq_nonneg u]
      interval_cases u <;> interval_cases v <;> norm_num at eq <;> simp [X,Y]
    · simp only [Finset.mem_insert,Finset.mem_singleton]; rintro (e|e|e|e) <;> cases e
      all_goals constructor
      all_goals first
        | simpa [lattice] using hs
        | simpa [lattice] using rot
        | simpa [lattice] using congrArg Neg.neg hs
        | simpa [lattice] using congrArg Neg.neg rot
        | nlinarith [hab]
  · intro x y eq
    have e : (y:ZMod p)^2=(k*x)^2 := by
      have z := congrArg (Int.cast : ℤ → ZMod p) eq; push_cast at z; rw [ZMod.natCast_self] at z
      rw [mul_pow,hk]; linear_combination z
    have alt := eq_or_eq_neg_of_sq_eq_sq _ _ e
    have sep : ¬ (lattice k x y ∧ lattice (-k) x y) := by
      rintro ⟨h,g⟩; change (y:ZMod p)=k*x at h; change (y:ZMod p)=(-k)*x at g
      have two : (2:ZMod p)≠0 := by
        intro z; apply hodd <| (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ?_
        exact (ZMod.natCast_eq_zero_iff ..).mp (show ((2:ℕ):ZMod p)=0 from z)
      have yz : (y:ZMod p)=0 := mul_left_cancel₀ two (by linear_combination h+g)
      have kn : k≠0 := fun h ↦ by simp [h] at hk
      have xz := (mul_eq_zero.mp (h.symm.trans yz)).resolve_left kn
      obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp xz
      obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp yz
      have bad : (p:ℤ)*(p*(i^2+j^2))=p*1 := by rw [hi,hj] at eq; linear_combination eq
      have one : (p:ℤ)*(i^2+j^2)=1 := mul_left_cancel₀ pos.ne' bad
      exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p:ℤ)∣(1:ℕ) from ⟨_,one.symm⟩))
    exact ⟨fun h g ↦ sep ⟨h,g⟩,fun g ↦ alt.resolve_right (fun e ↦ g (by simpa [lattice] using e))⟩

end MathlibExt.NumberTheory
