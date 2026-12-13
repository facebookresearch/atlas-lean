/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace JordanHeight
open Function Filter Height
open scoped Topology
noncomputable section
public abbrev V := Fin 3→ℚ
/-- The Jordan monomial map on the affine chart [x:y:1]. -/
public def G (p : ℚ × ℚ) := (p.1 ^ 2 * p.2, p.2 ^ 2)
/-- The diagonal exponent in the iterate. -/
public def a (n : ℕ) := 2^n
/-- The off-diagonal exponent, including the identity at iterate zero (degree one). -/
public def b (n : ℕ) := n*2^(n-1)
private lemma succB (n : ℕ) : b (n+1)=2*b n+a n := by cases n <;> simp [a,b,pow_succ]; ring
private lemma iter (p : ℚ × ℚ) (n : ℕ) : G^[n] p = (p.1 ^ a n * p.2 ^ b n, p.2 ^ a n) := by
  induction n with
  | zero => simp [a,b]
  | succ n h =>
    rw [iterate_succ_apply',h,succB]; dsimp [G,a]
    congr 1 <;> simp only [pow_succ,pow_mul,pow_add,mul_pow]; ring
public abbrev M := MvPolynomial (Fin 3) ℚ
/-- Homogeneous polynomials of the iterate. -/
public def coords (n : ℕ) : Fin 3→M := let x := MvPolynomial.X (R:=ℚ)
![x 0^a n*x 1^b n,x 1^a n*x 2^b n,x 2^(a n+b n)]
private lemma noCancel (n : ℕ) (d : M) (h : ∀ i, d ∣ coords n i) : IsUnit d := by
  let x := MvPolynomial.X (σ:=Fin 3) (R:=ℚ)
  have rel (i : Fin 3) (hi : i≠2) : IsRelPrime (x i) (x 2) :=
    ((MvPolynomial.prime_X (R:=ℚ) (i:=i)).irreducible.isRelPrime_iff_not_dvd).mpr fun h => hi
      (MvPolynomial.X_dvd_X.mp h)
  have q : IsRelPrime (x 0^a n*x 1^b n) (x 2^(a n+b n)) := ((rel 0
    (by decide)).pow_left.mul_left (rel 1 (by decide)).pow_left).pow_right
  exact q (h 0) (h 2)
private lemma degrees (n : ℕ) (i : Fin 3) : (coords n i).totalDegree=a n+b n := by
  fin_cases i <;> dsimp [coords] <;> simp [MvPolynomial.totalDegree_mul_of_isDomain,
    pow_ne_zero _ (MvPolynomial.X_ne_zero _),MvPolynomial.totalDegree_X_pow]
/-- Logarithmic projective height on the affine chart. -/
public def height (x y : ℚ) := logHeight (![x,y,1]:V)
private lemma project (x y : ℚ) : logHeight₁ x≤height x y := by
  let g : Fin 2→Fin 3 := ![0,2]; have e : (![x,y,1]:V) ∘ g=![x,1] := by
    funext i; fin_cases i <;> rfl
  rw [logHeight₁_eq_logHeight,←e]; exact logHeight_comp_le _ _
private lemma duplicate (x : ℚ) (i j : Fin 2) : logHeight (![x,1] ∘ (![i,j,
    1]:Fin 3→Fin 2))≤logHeight₁ x := by
  rw [logHeight₁_eq_logHeight]; exact logHeight_comp_le _ _
private lemma Hmul (x y z w : ℚ) : height (x*z) (y*w)≤height x y+height z w := by
  have e : (![x,y,1]:V)*![z,w,1]=![x*z,y*w,1] := by funext i; fin_cases i <;> simp
  unfold height; rw [←e]; exact logHeight_mul_le _ _
private lemma oneSide (x u v : ℚ) (i j : Fin 2) (eq : (![x, 1] ∘
    (![i, j, 1] : Fin 3 → Fin 2)) = ![u, v,
    1]) : height u v≤logHeight₁ x := by
  have h := duplicate x i j; rw [eq] at h; exact h
private lemma firstH (x : ℚ) : height x 1=logHeight₁ x := le_antisymm (oneSide x x 1 0 1
    (by funext i; fin_cases i <;> rfl)) (project ..)
private lemma equalH (x : ℚ) : height x x=logHeight₁ x := le_antisymm (oneSide x x x 0 0
    (by funext i; fin_cases i <;> rfl)) (project ..)
private lemma secondH (x : ℚ) : height 1 x=logHeight₁ x := by
  apply le_antisymm (oneSide x 1 x 1 0 (by funext i; fin_cases i <;> rfl))
  rw [logHeight₁_eq_logHeight]; let g : Fin 2→Fin 3 := ![1,2]
  have e : (![1,x,1]:V) ∘ g=![x,1] := by funext i; fin_cases i <;> rfl
  rw [←e]; exact logHeight_comp_le _ _
private lemma sameBase (y : ℚ) (m k : ℕ) : height (y^m) (y^k)=(max m k:ℕ)*logHeight₁ y := by
  rcases le_total k m with h|h
  · rw [max_eq_left h,←logHeight₁_pow]; refine le_antisymm ?_ (project ..)
    have e : y^m=y^k*y^(m-k) := by rw [←pow_add]; congr 1; omega
    rw [e]; have z := Hmul (y^k) (y^k) (y^(m-k)) 1
    rw [mul_one,equalH,firstH,logHeight₁_pow,logHeight₁_pow] at z
    rw [←e] at z; rw [←e,logHeight₁_pow]; push_cast [h] at z; linarith
  · rw [max_eq_right h]; have e : y^k=y^m*y^(k-m) := by rw [←pow_add]; congr 1; omega
    have z := Hmul (y^m) (y^m) 1 (y^(k-m))
    rw [mul_one,←e,equalH,secondH,logHeight₁_pow,logHeight₁_pow] at z
    have bound : logHeight₁ (y^k)≤height (y^m) (y^k) := by
      rw [logHeight₁_eq_logHeight]; let g : Fin 2→Fin 3 := ![1,2]
      have eq : (![y^m,y^k,1]:V) ∘ g=![y^k,1] := by funext i; fin_cases i <;> rfl
      rw [←eq]; exact logHeight_comp_le _ _
    rw [logHeight₁_pow] at bound; push_cast [h] at z; exact le_antisymm (by linarith) bound
private lemma raw {x y : ℚ} (hx : x ≠ 0) (m k : ℕ) :
    k*logHeight₁ y-m*logHeight₁ x≤height (x^m*y^k) (y^m) ∧ height (x^m*y^k)
      (y^m)≤m*logHeight₁ x+(k+m)*logHeight₁ y := by
  have low := logHeight₁_mul_le (x^m)⁻¹ (x^m*y^k)
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ hx),logHeight₁_inv,logHeight₁_pow,logHeight₁_pow] at low
  have hi := Hmul (x^m) 1 (y^k) (y^m); rw [one_mul,firstH,sameBase,logHeight₁_pow] at hi
  have ny : 0≤logHeight₁ y := by rw [logHeight₁_eq_logHeight]; exact logHeight_nonneg _
  have v : (max k m:ℝ)≤k+m := by exact_mod_cast (show max k m≤k+m by omega)
  push_cast at hi ⊢
  constructor <;> linarith [project (x^m*y^k) (y^m),mul_le_mul_of_nonneg_right v ny]
public def normalized (p : ℚ × ℚ) (n : ℕ) := height (G^[n] p).1 (G^[n] p).2 / ((n:ℝ) * 2 ^ n)
private lemma error (p : ℚ × ℚ) (hx : p.1 ≠ 0) (n : ℕ) (hn : 0 < n) :
    -logHeight₁ p.1/n≤normalized p n-logHeight₁ p.2/2 ∧ normalized p n-logHeight₁
      p.2/2≤(logHeight₁ p.1+logHeight₁ p.2)/n := by
  have z := raw (y:=p.2) hx (a n) (b n); have e : 2*(b n)=n*a n := by
    cases n <;> simp [a,b,pow_succ]; ring
  have eq : 2*(b n:ℝ)=n*(2:ℝ)^n := by exact_mod_cast e
  have m : (a n:ℝ)=(2:ℝ)^n := by simp [a]
  rw [m] at z; unfold normalized; rw [iter]; dsimp only; have pos : (0:ℝ)<n := by exact_mod_cast hn
  constructor <;> field_simp <;> nlinarith [z.1,z.2,congrArg (fun r => r*logHeight₁ p.2) eq]
private lemma limit (p : ℚ × ℚ) (hx : p.1 ≠ 0) : Tendsto (normalized p) atTop (𝓝
    (logHeight₁ p.2/2)) := by
  have van (c : ℝ) : Tendsto (fun n : ℕ => c/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop
  let h := logHeight₁ p.2/2
  have low := (tendsto_const_nhds (x:=h)).add (van (-logHeight₁ p.1))
  have up := (tendsto_const_nhds (x:=h)).add (van (logHeight₁ p.1+logHeight₁ p.2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [h] using low) (by simpa [h] using up)
  · filter_upwards [eventually_gt_atTop 0] with n hn; linarith [(error p hx n hn).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn; linarith [(error p hx n hn).2]
end
end JordanHeight
open JordanHeight Height Filter
open scoped Topology

/-- **The normalized height and its error for a Jordan monomial map of dynamical degree two.**
Let G(x,y)=(x²y,y²), with exponent matrix $\begin{pmatrix}2&1\\0&2\end{pmatrix}$.
In the projective plane the map is [X²Y:Y²Z:Z³]. For n≥1 put a=2ⁿ and b=n2ⁿ⁻¹. Its nth
iterate is [XᵃYᵇ:YᵃZᵇ:Zᵃ⁺ᵇ]. It has degree a+b with no common factor, so its dynamical
degree is 2 and exponential growth alone misses a factor of order n.

Write h for logarithmic height and hₙ=h([xᵃyᵇ:yᵃ:1]) for nonzero rational x,y. The error
hₙ/(n2ⁿ)−h(y)/2 lies between −h(x)/n and (h(x)+h(y))/n. Thus the normalized height is h(y)/2.
At (3/2,1) the height is exactly 2ⁿ log 3: the arithmetic degree is 2 but the normalized
height is zero. At (1,3/2) the height is max(a,b) log 3, so its normalized value already
equals (log 3)/2 for all n≥2. This calculation is for a non-diagonalizable map.

Source: J. H. Silverman, *Geometry and Arithmetic of Dominant Rational Self-Maps of Projective
Space*, [slides 13–17](https://www.math.brown.edu/johsilve/Presentations/Japan2011.pdf#page=17).
The map is an explicit specialization of the monomial construction and height normalization. -/
public theorem the_normalized_height_and_its_error_for_a_quadratic_jordan_monomial_map :
    (∀ p n,G^[n] p=(p.1^a n*p.2^b n,p.2^a n)) ∧ (∀ n i,(coords n i).totalDegree=a n+b n) ∧
    (∀ n d,(∀ i,d ∣ coords n i) → IsUnit d) ∧
    (∀ p : ℚ×ℚ,p.1≠0 → ∀ n,0<n → -logHeight₁ p.1/n≤normalized p n-logHeight₁ p.2/2 ∧
      normalized p n-logHeight₁ p.2/2≤(logHeight₁ p.1+logHeight₁ p.2)/n) ∧
    (∀ p : ℚ×ℚ,p.1≠0 → Tendsto (normalized p) atTop (𝓝 (logHeight₁ p.2/2))) ∧
    (∀ n,height (G^[n] (3/2,1)).1 (G^[n] (3/2,1)).2=a n*Real.log 3) ∧
    (∀ n,height (G^[n] (1,3/2)).1 (G^[n] (1,3/2)).2=(max (b n) (a n):ℕ)*Real.log 3) := by
  have h : logHeight₁ (3/2:ℚ)=Real.log 3 := by
    rw [Rat.logHeight₁_eq_log_max,show max (3/2:ℚ).num.natAbs (3/2:ℚ).den=3 by decide +kernel]
    norm_num
  refine ⟨iter,degrees,noCancel,error,limit,?_,?_⟩
  · intro n; simp [iter,firstH,logHeight₁_pow,h]
  · intro n; simp [iter,sameBase,h]
end MetaMathlibExt
