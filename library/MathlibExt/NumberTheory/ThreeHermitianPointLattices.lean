/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HermitianGross
public abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
public abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0
public abbrev F16 := QuadraticAlgebra F4 (⟨0,1⟩:F4) 1
public local instance p2 : Fact (Nat.Prime 2) := ⟨by decide⟩
public local instance p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
public local instance irre4 : Fact (∀ r : ZMod 2,r^2≠1+1*r) := ⟨by decide +kernel⟩
public local instance irre9 : Fact (∀ r : ZMod 3,r^2≠ -1+0*r) := ⟨by decide +kernel⟩
public local instance finite4 : Fintype F4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) (QuadraticAlgebra.equivProd 1 1).symm
public local instance finite9 : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3) (QuadraticAlgebra.equivProd (-1) 0).symm
public local instance irre16 : Fact (∀ r : F4,r^2≠(⟨0,1⟩:F4)+1*r) := ⟨by decide +kernel⟩
public local instance finite16 : Fintype F16 :=
  Fintype.ofEquiv (F4 × F4) (QuadraticAlgebra.equivProd (⟨0,1⟩ : F4) 1).symm
/-- Normalized projective points, also used for the coefficients of projective lines. -/
public abbrev Plane (R : Type*) := Option (R ⊕ R×R)
private def xyz {R : Type*} [Zero R] [One R] : Plane R→R×R×R
  | none => (1,0,0)
  | some (.inl x) => (x,1,0)
  | some (.inr (x,y)) => (x,y,1)
private lemma chart {R : Type*} [Field R] (a b c : R) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ u : R,u≠0 ∧ ∃ P : Plane R,(a,b,c)=(u*(xyz P).1,u*(xyz P).2.1,u*(xyz P).2.2) := by
  by_cases z : c=0
  · subst c; by_cases w : b=0
    · subst b; exact ⟨a,by simpa using nz,none,by simp [xyz]⟩
    · exact ⟨b,w,some (.inl (a/b)),by dsimp [xyz]; field_simp; simp⟩
  · exact ⟨c,z,some (.inr (a/c,b/c)),by dsimp [xyz]; field_simp⟩
private def normSum {R : Type*} [Field R] (n : ℕ) (P : Plane R) : R :=
  (xyz P).1^(n+1)+(xyz P).2.1^(n+1)+(xyz P).2.2^(n+1)
/-- For prime-power `n` and `R` the field of `n²` elements, these are the rational points
of the projective Hermitian curve. -/
public def curve (n : ℕ) (R : Type*) [Field R] [Fintype R] [DecidableEq R] : Finset (Plane R) :=
    Finset.univ.filter (fun P => normSum n P=0)
private def dot {R : Type*} [Field R] (l x : Plane R) : R :=
  (xyz l).1*(xyz x).1+(xyz l).2.1*(xyz x).2.1+(xyz l).2.2*(xyz x).2.2
/-- For prime-power `n` and `R` the field of `n²` elements, count the rational Hermitian
points on the given line. -/
public def cut {R : Type*} [Field R] [Fintype R] [DecidableEq R] (n : ℕ) (l : Plane R) :=
    ((curve n R).filter (fun P => dot l P=0)).card
/-- For prime-power `n` and `R` the field of `n²` elements, the unique tangent of a
Hermitian point is its Frobenius polar. -/
public def polar {R : Type*} [Field R] (n : ℕ) (p : Plane R) : Plane R := p.map (Sum.map
    (·^n) (Prod.map (·^n) (·^n)))
/-- Three Weierstrass models, maximal elliptic for $(R,j)=(\mathbb F_4,0)$,
$(\mathbb F_9,1)$ and $(\mathbb F_{16},2)$, respectively. -/
public def target (R : Type*) [CommRing R] (j : Fin 3) : WeierstrassCurve R := ![⟨0,0,1,0,0⟩,
    ⟨0,0,0,-1,0⟩,⟨0,0,1,1,0⟩] j
public def ecCount (R : Type*) [Field R] [Fintype R] [DecidableEq R] (j : Fin 3) :=
    1 + (Finset.univ.filter (fun p : R×R =>
  let W := target R j; p.2^2+W.a₁*p.1*p.2+W.a₃*p.2=p.1^3+W.a₂*p.1^2+W.a₄*p.1+W.a₆)).card
/-- Census including the polarity criterion, tangent and secant totals, and the elliptic target. -/
public def Census (n : ℕ) (R : Type*) [Field R] [Fintype R] [DecidableEq R] (j : Fin 3)
    (p t s e : ℕ) : Prop :=
  (curve n R).card=p ∧ (∀ l : Plane R,cut n l=if l∈curve n R then 1 else n+1) ∧
  (∀ u∈curve n R,polar n u∈curve n R ∧ dot (polar n u) u=0 ∧ polar n (polar n u)=u) ∧
  (Finset.univ.filter (fun l : Plane R => cut n l=1)).card=t ∧
  (Finset.univ.filter (fun l : Plane R => cut n l=n+1)).card=s ∧
  (target R j).Δ≠0 ∧ ecCount R j=e
private lemma census {n : ℕ} {R : Type*} [Field R] [Fintype R] [DecidableEq R] {j : Fin 3} {p
    t s e : ℕ}
    (c : (curve n R).card = p) (rule : ∀ l : Plane R, cut n l = if l ∈ curve n R then 1 else n + 1)
    (inv : ∀ u∈curve n R,polar n u∈curve n R ∧ dot (polar n u) u=0 ∧ polar n (polar n u)=u)
    (hn : n≠0) (hc : p=t) (u : Fintype.card (Plane R)-p=s) (disc : (target R j).Δ≠0)
      (cnt : ecCount R j=e) : Census n R j p t s e := by
  have tan : Finset.univ.filter (fun l : Plane R => cut n l=1)=curve n R := by
    ext l; by_cases h : l∈curve n R <;> simp [rule,h,hn]
  have sec : Finset.univ.filter (fun l : Plane R => cut n l=n+1)=(curve n R)ᶜ := by
    ext l; by_cases h : l∈curve n R <;> simp [rule,h,hn]
  exact ⟨c,rule,inv,by rw [tan,c,hc],by rw [sec,Finset.card_compl,c,u],disc,cnt⟩
private lemma census2 : Census 2 F4 0 9 9 12 9 := by
  apply census <;> decide +kernel
private lemma census3 : Census 3 F9 1 28 28 63 16 := by
  apply census <;> decide +kernel
private lemma polar4 (u : Plane F16) (hu : u ∈ curve 4 F16) :
    polar 4 u∈curve 4 F16 ∧ dot (polar 4 u) u=0 ∧ polar 4 (polar 4 u)=u := by
  simp only [curve,Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
  exact (by decide +kernel : ∀ p : Plane F16,normSum 4 p=0 → normSum 4 (polar 4 p)=0 ∧
    dot (polar 4 p) p=0 ∧ polar 4 (polar 4 p)=p) u hu
set_option maxHeartbeats 1200000 in
-- Count incidences on each of the 273 lines through the normalized coordinate charts.
private lemma cut4 (l : Plane F16) : cut 4 l=if l∈curve 4 F16 then 1 else 5 :=
  (by decide +kernel : ∀ v : Plane F16,cut 4 v=if v∈curve 4 F16 then 1 else 5) l
private lemma census4 : Census 4 F16 2 65 65 208 25 := by
  apply census (rule:=cut4) (inv:=polar4) <;> decide +kernel
end HermitianGross
open HermitianGross
attribute [local instance] HermitianGross.p2 HermitianGross.p3 HermitianGross.irre4
  HermitianGross.irre9 HermitianGross.irre16 HermitianGross.finite4 HermitianGross.finite9
    HermitianGross.finite16

/-- **Tangents and secants of three Hermitian curves in the constant elliptic surface calculation.**
For n=2,3,4 put q=n² and take the smooth plane curve uⁿ⁺¹+vⁿ⁺¹+wⁿ⁺¹=0 over 𝔽_q. It has
9,28,65 rational points. Every rational line meets it in either one or n+1 rational points.
The tangent at [a:b:c] has coefficients [aⁿ:bⁿ:cⁿ], by differentiating the equation. The
numbers of tangent and secant lines are (9,12), (28,63), (65,208), respectively.

Use elliptic targets y²+y=x³ over 𝔽₄, y²=x³−x over 𝔽₉, and y²+y=x³+x over 𝔽₁₆.
They have 9, 16 and 25 points including infinity. The theorem checks the counts, the numerical
implications for a bound of the form `source count ≤ d * target count`, and the pairs
`(4g, qᵍ)` for `g = n(n−1)/2`.

Geometric background, not conclusions of the theorem: a nonconstant morphism over the ground
field has at most its degree many geometric preimages per target point, giving degree bounds
1, 2 and 3. With Gross's Tate and BSD inputs and trivial Sha, the constant-surface height
lattice has rank 4g and determinant qᵍ. These invariants do not identify the lattices.

Source: B. H. Gross, *Lectures on the Conjecture of Birch and Swinnerton-Dyer*,
[Lecture 3 §2, pp. 23–24](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=25).
The plane incidences and explicit target counts are computed over the three finite fields. -/
public theorem
    tangents_and_secants_of_three_hermitian_curves_in_the_constant_elliptic_surface_calculation :
    Census 2 F4 0 9 9 12 9 ∧ Census 3 F9 1 28 28 63 16 ∧ Census 4 F16 2 65 65 208 25 ∧
    (∀ d : ℕ,(curve 2 F4).card≤d*ecCount F4 0 → 1≤d) ∧
    (∀ d : ℕ,(curve 3 F9).card≤d*ecCount F9 1 → 2≤d) ∧
    (∀ d : ℕ,(curve 4 F16).card≤d*ecCount F16 2 → 3≤d) ∧
    ([2,3,4]:List ℕ).map (fun n => let g := n*(n-1)/2; (4*g,(n^2)^g))=[(4,4),(12,729),(24,
      16777216)] := by
  refine ⟨census2,census3,census4,?_,?_,?_,by decide +kernel⟩
  · rw [census2.1,census2.2.2.2.2.2.2]; omega
  · rw [census3.1,census3.2.2.2.2.2.2]; omega
  · rw [census4.1,census4.2.2.2.2.2.2]; omega
end MetaMathlibExt
