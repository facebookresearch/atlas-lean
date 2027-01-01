/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Fivefold precision of a chord in the formal neighborhood of infinity

## References

* A. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Fall 2013, Lecture 24, Lemma 24.17.
-/

namespace PadicInt

private lemma unit_of_res_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (h : toZMod x = 1) : IsUnit x := by
  by_contra hn
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
  rw [←ker_toZMod,RingHom.mem_ker,h] at hm; exact one_ne_zero hm

private lemma vieta {R : Type*} [CommRing R] [IsDomain R] (c e f g x y z : R)
    (hx : c * x ^ 3 + e * x ^ 2 + f * x + g = 0) (hy : c * y ^ 3 + e * y ^ 2 + f * y + g = 0)
    (hz : c * z ^ 3 + e * z ^ 2 + f * z + g = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : c * (x + y + z) = -e := by
  have H {u v : R} (hu : c*u^3+e*u^2+f*u+g=0) (hv : c*v^3+e*v^2+f*v+g=0) (hne : u≠v) :
      c*(u^2+u*v+v^2)+e*(u+v)+f=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne); linear_combination hu-hv
  have H₁ := H hx hy hxy; have H₂ := H hx hz hxz
  have eqn : (y-z)*(c*(x+y+z)+e)=0 := by linear_combination H₁-H₂
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr hyz))

/-- **Fivefold congruence for the formal coordinates of three distinct chord intersections.**
Let $p$ be a prime, with $A, B$ integers, for the integral short equation $y^2=x^3+Ax+B$.
In the projective chart $y=1$, take three points $(x_i:1:z_i)$ on it with distinct
$x$-coordinates. For $n>0$, assume $p^n\mid x_i$ and $p^{3n}\mid z_i$ in the $p$-adic
integers. If the three points are collinear, then $p^{5n}$ divides $x_1+x_2+x_3$ there.
Collinearity means $(x_2-x_1)(z_3-z_1)=(x_3-x_1)(z_2-z_1)$.

Sutherland assumes good reduction (`¬(p : ℤ) ∣ -16 * (4 * A ^ 3 + 27 * B ^ 2)`); the congruence
for arbitrary integers `A, B` without a good-reduction hypothesis is derived here.

Source: A. Sutherland, [*18.782 Introduction to Arithmetic Geometry*, Lecture 24](https://math.mit.edu/classes/18.782/2013fa/LectureNotes24.pdf), Fall 2013, Lemma 24.17, pp. 5–6, gives the valuation bound for three collinear points of the filtration. This statement uses distinct intersections and makes the chart divisibilities explicit. -/
public theorem elliptic_formal_chord_fivefold_precision {p : ℕ} [Fact p.Prime]
    (A B : ℤ) {n : ℕ} (hn : 0 < n)
    (x z : Fin 3 → ℤ_[p])
    (onC : ∀ i, z i = x i ^ 3 + (A : ℤ_[p]) * x i * z i ^ 2 + (B : ℤ_[p]) * z i ^ 3)
    (hx : ∀ i, (p : ℤ_[p]) ^ n ∣ x i) (hz : ∀ i, (p : ℤ_[p]) ^ (3 * n) ∣ z i)
    (hxy : x 0 ≠ x 1) (hxz : x 0 ≠ x 2) (hyz : x 1 ≠ x 2)
    (col : (x 1 - x 0) * (z 2 - z 0) = (x 2 - x 0) * (z 1 - z 0)) :
    (p : ℤ_[p]) ^ (5 * n) ∣ x 0 + x 1 + x 2 := by
  let d : ℤ_[p] := (p : ℤ_[p])^n
  have hδ : toZMod d = 0 := by simp [d,map_natCast,hn.ne']
  choose u hu using hx
  have hd₃ : (p : ℤ_[p])^(3*n)=d^3 := by dsimp [d]; rw [←pow_mul,Nat.mul_comm]
  simp_rw [hd₃] at hz; choose v hv using hz
  have hu' (i) : x i = d*u i := hu i
  let D : ℤ_[p] := 1-A*x 0*(z 1+z 0)-B*((z 1)^2+z 1*z 0+(z 0)^2)
  have hD : IsUnit D := unit_of_res_one (by simp [D,hu',hv,hδ])
  have invD : D*↑hD.unit⁻¹ = 1 := by simpa only [IsUnit.unit_spec] using hD.unit.mul_inv
  let U : ℤ_[p] := (u 1)^2+u 1*u 0+(u 0)^2+A*d^4*(v 1)^2
  let m₀ : ℤ_[p] := U * ↑hD.unit⁻¹
  let m := d^2*m₀
  have hmD : D*m=d^2*U := by
    change D * (d^2*(U*↑hD.unit⁻¹))=d^2*U
    calc _ = d^2*U*(D*↑hD.unit⁻¹) := by ring
         _ = _ := by rw [invD,mul_one]
  have slope : z 1-z 0 = (x 1-x 0)*m := by
    apply hD.mul_right_inj.mp
    rw [show D*((x 1-x 0)*m) = (x 1-x 0)*(D*m) by ring,hmD]
    have hp : d^2*U=(x 1)^2+x 1*x 0+(x 0)^2+A*(z 1)^2 := by rw [hu' 0,hu' 1,hv 1]; dsimp [U]; ring
    rw [hp]; dsimp [D]; linear_combination onC 1-onC 0
  let b₀ := v 0-m₀*u 0
  let b := d^3*b₀
  have hb : b=z 0-m*x 0 := by rw [hu' 0,hv 0]; dsimp [b,b₀,m]; ring
  have lines (i : Fin 3) : z i = m*x i+b := by
    have h : (x 1-x 0)*((z 2-z 0)-(x 2-x 0)*m)=0 := by
      linear_combination col+(x 2-x 0)*slope
    have hh := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy.symm)
    rw [hb]; fin_cases i
    · change z 0 = m*x 0+(z 0-m*x 0); ring
    · change z 1 = m*x 1+(z 0-m*x 0); linear_combination slope
    · change z 2 = m*x 2+(z 0-m*x 0); linear_combination hh
  let c : ℤ_[p] := 1+A*m^2+B*m^3
  let e : ℤ_[p] := 2*A*m*b+3*B*m^2*b
  let f : ℤ_[p] := A*b^2+3*B*m*b^2-m
  let g : ℤ_[p] := B*b^3-b
  have root (i) : c*(x i)^3+e*(x i)^2+f*x i+g=0 := by
    have H := onC i; rw [lines i] at H; dsimp [c,e,f,g]; linear_combination -H
  have sumeq := vieta c e f g _ _ _ (root 0) (root 1) (root 2) hxy hxz hyz
  have hc : IsUnit c := unit_of_res_one (by simp [c,m,hδ])
  have invc : c*↑hc.unit⁻¹ = 1 := by simpa only [IsUnit.unit_spec] using hc.unit.mul_inv
  have he : e=d^5*(2*A*m₀*b₀+3*B*d^2*m₀^2*b₀) := by dsimp [e,m,b]; ring
  rw [show (p : ℤ_[p])^(5*n)=d^5 by dsimp [d]; rw [←pow_mul,Nat.mul_comm]]
  refine ⟨-(2*A*m₀*b₀+3*B*d^2*m₀^2*b₀)*↑hc.unit⁻¹,?_⟩
  apply hc.mul_right_inj.mp; rw [sumeq,he]
  calc _ = -(d^5*(2*A*m₀*b₀+3*B*d^2*m₀^2*b₀))*(c*↑hc.unit⁻¹) := by
             rw [invc,mul_one]
       _ = _ := by ring

end PadicInt
