/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import MathlibExt.NumberTheory.Padics.PadicValRat
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open WeierstrassCurve

/-- Coefficients integral away from a finite set of primes. -/
public def shortIntegralAway (S : Finset Nat.Primes) (x : ℚ) : Prop :=
  ∀ p : Nat.Primes, p ∉ S → 0 ≤ padicValRat p x

private def product (S : Finset Nat.Primes) (e : S → ℤ) : ℚ := ∏ i, (i.1.1 : ℚ) ^ e i
private lemma pos {S : Finset Nat.Primes} (e : S → ℤ) : 0 < product S e := by
  apply Finset.prod_pos; intro p _; exact zpow_pos (by exact_mod_cast p.1.2.pos) _
private def sgn (s : Bool) : ℚ := if s then -1 else 1

/-- The signed unit with exponents reduced to the interval from zero to eleven. -/
public def shortMordellRepresentative (S : Finset Nat.Primes) (l : Bool × (S → Fin 12)) : ℚ :=
  (if l.1 then -1 else 1) * ∏ i, (i.1.1 : ℚ) ^ (l.2 i).val

/-- Two short equations are isomorphic by an admissible rational change of variables. -/
public def rationalShortEquivalent (a b c d : ℚ) : Prop :=
  ∃ C : VariableChange ℚ, C • (⟨0,0,0,a,b⟩ : WeierstrassCurve ℚ) = ⟨0,0,0,c,d⟩

private lemma scale {a b c d : ℚ} : rationalShortEquivalent a b c d ↔
    ∃ u : ℚ, u ≠ 0 ∧ c = u ^ 4 * a ∧ d = u ^ 6 * b := by
  constructor
  · rintro ⟨V,h⟩
    have h1 := congrArg a₁ h; have h2 := congrArg a₂ h; have h3 := congrArg a₃ h
    have h4 := congrArg a₄ h; have h6 := congrArg a₆ h
    simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆] at h1 h2 h3 h4 h6
    have m : (↑V.u⁻¹ : ℚ) ≠ 0 := Units.ne_zero _
    have s : V.s=0 := by simpa [m] using h1
    have r : V.r=0 := by simpa [s,m] using h2
    have t : V.t=0 := by simpa [r,m] using h3
    exact ⟨_,m,by simpa [r,s,t] using h4.symm,by simpa [r,s,t] using h6.symm⟩
  · rintro ⟨u,n,rfl,rfl⟩; refine ⟨⟨(Units.mk0 u n)⁻¹,0,0,0⟩,?_⟩
    ext <;> simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆]

private lemma valProd {S : Finset Nat.Primes} (p : Nat.Primes) (e : S → ℤ) :
    padicValRat p (product S e) = if h : p ∈ S then e ⟨p,h⟩ else 0 := by
  classical
  let primeAtMordellPlace : Fact (Nat.Prime p.1) := ⟨p.2⟩
  rw [product,padicValRat_finset_prod _ _ _
    (fun i _ ↦ zpow_ne_zero _ (by exact_mod_cast i.1.2.ne_zero))]
  have eval (i : S) : padicValRat p ((i.1.1:ℚ)^e i) = if i.1=p then e i else 0 := by
    rw [padicValRat.zpow]; by_cases h : i.1=p
    · simp [h,padicValRat.self p.2.one_lt]
    · have nd : ¬ p.1 ∣ i.1.1 := fun d ↦
        h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 i.1.2).mp d).symm)
      simp [h,padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd nd]
  simp_rw [eval]; split_ifs with h
  · rw [Finset.sum_eq_single (⟨p,h⟩ : S)] <;> simp +contextual
  · apply Finset.sum_eq_zero; intro i _; simp [show i.1 ≠ p from fun t ↦ h (t ▸ i.2)]

private lemma rep {S : Finset Nat.Primes} (l : Bool × (S → Fin 12)) :
    shortMordellRepresentative S l = sgn l.1 * product S (fun i ↦ (l.2 i).val) := by
  simp [shortMordellRepresentative,sgn,product]
private lemma sg0 (s : Bool) : sgn s ≠ 0 := by cases s <;> decide
private lemma valRep {S : Finset Nat.Primes} (l : Bool × (S → Fin 12)) (p : S) :
    padicValRat p.1 (shortMordellRepresentative S l) = (l.2 p).val := by
  let primeAtMordellLabel : Fact p.1.1.Prime := ⟨p.1.2⟩
  rw [rep,padicValRat.mul (sg0 _) (pos _).ne',valProd,dite_eq_left p.2]
  cases h : l.1 <;> simp [sgn]

private lemma separate {S : Finset Nat.Primes} (l m : Bool × (S → Fin 12)) (u : ℚ)
    (nu : u ≠ 0) (e : shortMordellRepresentative S m = u ^ 12 * shortMordellRepresentative S l) :
    m = l ∧ (u = 1 ∨ u = -1) := by
  have exps : m.2 = l.2 := by
    funext i; apply Fin.ext
    let primeAtMordellScale : Fact i.1.1.Prime := ⟨i.1.2⟩
    have z := congrArg (padicValRat i.1) e
    rw [valRep,padicValRat.mul (pow_ne_zero _ nu) (rep l ▸ mul_ne_zero (sg0 _) (pos _).ne'),
      padicValRat.pow,valRep] at z
    have a := (m.2 i).isLt; have b := (l.2 i).isLt; omega
  obtain ⟨s,f⟩ := m; obtain ⟨t,g⟩ := l; change f=g at exps; subst g
  rw [rep,rep,mul_left_comm] at e
  have sp := pos (S := S) (fun i ↦ ((f i).val:ℤ))
  change sgn s * _ = sgn t * (u^12 * _) at e
  rw [← mul_assoc] at e; have sg := mul_right_cancel₀ sp.ne' e
  have up : 0 < u^12 := Even.pow_pos (by decide) nu
  have pm (H : u^12=1) : u=1 ∨ u= -1 := by
    have k : (u^2)^6=(1:ℚ)^6 := by rw [← pow_mul]; norm_num; exact H
    have sq : u^2=1 := (pow_left_inj₀ (sq_nonneg u) zero_le_one (by decide : 6≠0)).mp k
    exact sq_eq_one_iff.mp sq
  cases s <;> cases t <;> norm_num [sgn] at sg ⊢ <;> first | linarith | (apply pm; linarith)

/-- **Rational short equations with unit discriminant have unique signed Mordell representatives.**
Let $S$ be a finite set of primes containing $2$ and $3$. Each rational isomorphism class of
equations $y^2=x^3+ax+b$ with $a,b\in\mathbb Z[1/S]$ and discriminant a unit of $\mathbb Z[1/S]$ has
a unique representative with $4a^3+27b^2=\pm\prod_{p\in S}p^{e_p}$, $0\le e_p\le11$. There are twice
twelve to the power of the size of the set possible right-hand sides.

Source: J. S. Milne, *Elliptic Curves*, second edition, V §4, p. 196,
<https://www.jmilne.org/math/Books/EC2.pdf#page=201>. The reduction to integral points at fixed
discriminant is stated there; uniqueness and the exact number of possible labels are derived. -/
public theorem s_unit_short_models_mordell_fiber_normalization (S : Finset Nat.Primes) :
    Function.Injective (shortMordellRepresentative S) ∧
    Fintype.card (Bool × (S → Fin 12)) = 2 * 12 ^ S.card ∧
    ∀ a b : ℚ, shortIntegralAway S a → shortIntegralAway S b →
      (∃ (s : Bool) (e : S → ℤ), 4 * a ^ 3 + 27 * b ^ 2 = (if s then - 1 else 1) *
        ∏ i, (i.1.1 : ℚ) ^ e i) →
      ∃! z : (Bool × (S → Fin 12)) × ℚ × ℚ,
        shortIntegralAway S z.2.1 ∧ shortIntegralAway S z.2.2 ∧
        4 * z.2.1 ^ 3 + 27 * z.2.2 ^ 2 = shortMordellRepresentative S z.1 ∧
        rationalShortEquivalent a b z.2.1 z.2.2 := by
  refine ⟨fun l m h ↦ (separate m l 1 one_ne_zero (by simpa using h)).1,by simp,?_⟩
  rintro a b ha hb ⟨s,e,disc⟩
  let v (i : S) := -(e i / 12)
  let u := product S v
  let f (i : S) : Fin 12 := ⟨(e i % 12).toNat,by omega⟩
  let l := (s,f)
  have nu := (pos v).ne'
  have normD : u^12*(4*a^3+27*b^2)=shortMordellRepresentative S l := by
    rw [disc,rep,mul_left_comm]; congr 1; dsimp [u,product]
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    rw [← zpow_natCast,← zpow_mul,← zpow_add₀ (by exact_mod_cast i.1.2.ne_zero)]
    congr 1; dsimp [l,v,f]; omega
  have integral (x : ℚ) (hx : shortIntegralAway S x) (n : ℕ) : shortIntegralAway S (u^n*x) := by
    intro p hp; let primeAtMordellIntegral : Fact p.1.Prime := ⟨p.2⟩
    by_cases z : x=0
    · simp [z]
    · rw [padicValRat.mul (pow_ne_zero _ nu) z,padicValRat.pow,show padicValRat p u=0 by
        change padicValRat p (product S v)=0; rw [valProd,dite_eq_right hp]]
      simpa using hx p hp
  refine ⟨⟨l,u^4*a,u^6*b⟩,⟨integral a ha 4,integral b hb 6,by dsimp; linear_combination normD,
    scale.mpr ⟨u,nu,rfl,rfl⟩⟩,?_⟩
  rintro ⟨m,c,d⟩ ⟨_,_,D,iso⟩; obtain ⟨t,nt,rfl,rfl⟩ := scale.mp iso
  have eq : shortMordellRepresentative S m=(t/u)^12*shortMordellRepresentative S l := by
    rw [← D,← normD,div_pow]
    change 4*(t^4*a)^3+27*(t^6*b)^2 = t^12/u^12*(u^12*(4*a^3+27*b^2))
    rw [div_mul_eq_mul_div, mul_comm (u^12) _, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero _ nu)]; ring
  obtain ⟨rfl,which⟩ := separate l m _ (div_ne_zero nt nu) eq
  rcases which with e1|e2
  · have h : t=u := (div_eq_one_iff_eq nu).mp e1; rw [h]
  · have h : t= -u := by have z := (div_eq_iff nu).mp e2; linarith
    rw [h,show (-u)^4=u^4 by ring,show (-u)^6=u^6 by ring]

end
end MetaMathlibExt
