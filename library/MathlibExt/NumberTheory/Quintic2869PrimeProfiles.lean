/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Three prime decompositions in the quintic of discriminant 2869

## References

* [J. S. Milne, *Algebraic Number Theory*, v3.08 (Example 3.51, p. 65)][milne2020ant]
-/

open Polynomial NumberField UniqueFactorizationMonoid
open scoped NumberField
namespace NumberField.Ideal

private lemma box {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (h : Algebra.adjoin ℤ {a} = ⊤) (s : Multiset (ZMod p)[X])
    (fac : (minpoly ℤ a).map (Int.castRingHom (ZMod p)) = s.prod)
    (good : ∀ f ∈ s, Irreducible f ∧ f.Monic) :
    ∃ e : (_root_.Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) ≃ ↥s.toFinset,
      ∀ Q, Q.val.ramificationIdx ℤ = s.count (e Q).val ∧
        Q.val.inertiaDeg ℤ = (e Q).val.natDegree ∧
        ∀ g : ℤ[X], g.map (Int.castRingHom (ZMod p)) = (e Q).val →
          Q.val = _root_.Ideal.span {(p : 𝓞 K), aeval a g} := by
  classical
  have hp : ¬p∣RingOfIntegers.exponent a := by
    rw [RingOfIntegers.exponent_eq_one_iff.mpr h]; exact (Fact.out : p.Prime).not_dvd_one
  let t := primesOverSpanEquivMonicFactorsMod hp
  have nf : normalizedFactors ((minpoly ℤ a).map (Int.castRingHom (ZMod p)))=s := by
    rw [fac,normalizedFactors_prod_eq s (fun f hf => (good f hf).1)]
    simpa using Multiset.map_congr rfl (fun f hf => (good f hf).2.normalize_eq_self)
  have seteq : a.monicFactorsMod p=s.toFinset := congrArg Multiset.toFinset nf
  let e := t.trans (Equiv.subtypeEquivRight (fun x =>
    (show x ∈ a.monicFactorsMod p ↔ x ∈ s.toFinset by rw [seteq])))
  refine ⟨e,?_⟩; intro Q
  have eq : (e Q).val=(t Q).val := rfl
  have hit := good (e Q).val (Multiset.mem_toFinset.mp (e Q).2)
  refine ⟨?_,inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp Q,?_⟩
  · rw [ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply hp Q]
    change multiplicity (e Q).val _=_
    rw [multiplicity_eq_count_normalizedFactors hit.1,nf,hit.2.normalize_eq_self]
  · intro g hg
    have hg' : g.map (Int.castRingHom (ZMod p))∈RingOfIntegers.monicFactorsMod a p := hg ▸ (t Q).2
    have H := primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp hg'
    have arg : (⟨g.map _,hg'⟩ : RingOfIntegers.monicFactorsMod a p)=t Q := Subtype.ext hg
    rw [arg] at H; simpa [t] using H

set_option maxRecDepth 18000 in
private lemma rootFree19 : ∀ z : ZMod 19, z^3+7*z^2+13*z+10≠0 := by decide +kernel

set_option maxRecDepth 18000 in
private lemma rootFree151 : ∀ z : ZMod 151, z^2+64*z+61≠0 := by decide +kernel

set_option maxRecDepth 18000 in
private lemma rootFree4027 : ∀ z : ZMod 4027, z^3+174*z^2+3499*z+790≠0 := by decide +kernel

set_option maxRecDepth 18000 in
/-- **The three prime-ideal profiles in the quintic field of discriminant 2869.**
Let $K$ be a number field and $a$ an algebraic integer of $K$ with $\mathcal O_K = \mathbb Z[a]$
and minimal polynomial $X^5-X-1$. Take the factorizations $(X+6)^2(X^3+7X^2+13X+10)$ modulo $19$,
$(X+9)(X+39)^2(X^2+64X+61)$ modulo $151$ and $(X+1261)(X+2592)(X^3+174X^2+3499X+790)$ modulo
$4027$. For each of these primes $p$, the prime ideals of $\mathcal O_K$ above $p$ correspond
bijectively to the distinct factors $F$ of its factorization. For the prime $Q$ matched to $F$,
the ramification index of $Q$ is the multiplicity of $F$, its residue degree is the degree of
$F$, and $Q = (p, g(a))$ for every $g \in \mathbb Z[X]$ reducing to $F$ modulo $p$.

Source: [J. S. Milne, *Algebraic Number Theory*, v3.08 (Example 3.51, p. 65)][milne2020ant].
The cubic cofactor at 19 is calculated here by polynomial division. The theorem uses the
integral power presentation of Milne's Example 2.39. -/
public theorem quintic_2869_prime_ideal_profiles {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (h : Algebra.adjoin ℤ {a} = ⊤) (minp : minpoly ℤ a = X ^ 5 - X - 1)
    (p : ℕ) (hp : p = 19 ∨ p = 151 ∨ p = 4027) :
    let s : Multiset (ZMod p)[X] := if p = 19 then
      {X + 6, X + 6, X ^ 3 + 7 * X ^ 2 + 13 * X + 10} else if p = 151 then
      {X + 9, X + 39, X + 39, X ^ 2 + 64 * X + 61} else
      {X + 1261, X + 2592, X ^ 3 + 174 * X ^ 2 + 3499 * X + 790}
    ∃ e : (_root_.Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) ≃ ↥s.toFinset,
      ∀ Q, Q.val.ramificationIdx ℤ = s.count (e Q).val ∧
        Q.val.inertiaDeg ℤ = (e Q).val.natDegree ∧
        ∀ g : ℤ[X], g.map (Int.castRingHom (ZMod p)) = (e Q).val →
          Q.val = _root_.Ideal.span {(p : 𝓞 K), aeval a g} := by
  classical
  have pr : p.Prime := by rcases hp with rfl|rfl|rfl <;> norm_num
  let : Fact p.Prime := ⟨pr⟩
  rcases hp with rfl|rfl|rfl
  · intro s; apply box a _ h s
    · rw [minp]
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
      dsimp [s]; simp only [Multiset.prod_cons,Multiset.prod_singleton]
      have cp : (19:(ZMod 19)[X])=0 := CharP.cast_eq_zero _ 19
      linear_combination -(X^4+7*X^3+22*X^2+31*X+19)*cp
    · intro f hf; change f∈({X+6,X+6,X^3+7*X^2+13*X+10} : Multiset (ZMod 19)[X]) at hf
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,
        or_self_left] at hf
      rcases hf with rfl|rfl
      · constructor
        · apply irreducible_of_degree_eq_one; compute_degree!
        · monicity!
      · constructor
        · apply irreducible_of_degree_le_three_of_not_isRoot
          · rw [show (X^3+7*X^2+13*X+10 : (ZMod 19)[X]).natDegree=3 by compute_degree!]
            decide
          · intro x; simp only [IsRoot,eval_add,eval_pow,eval_mul,eval_ofNat,eval_X]
            exact rootFree19 x
        · monicity!
  · intro s; apply box a _ h s
    · rw [minp]
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
      dsimp [s]; simp only [Multiset.prod_cons,Multiset.prod_singleton]
      have cp : (151:(ZMod 151)[X])=0 := CharP.cast_eq_zero _ 151
      linear_combination -(X^4+52*X^3+1068*X^2+6700*X+5530)*cp
    · intro f hf; change f∈({X+9,X+39,X+39,X^2+64*X+61} : Multiset (ZMod 151)[X]) at hf
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,
        or_self_left] at hf
      rcases hf with rfl|rfl|rfl
      · constructor
        · apply irreducible_of_degree_eq_one; compute_degree!
        · monicity!
      · constructor
        · apply irreducible_of_degree_eq_one; compute_degree!
        · monicity!
      · constructor
        · apply irreducible_of_degree_le_three_of_not_isRoot
          · rw [show (X^2+64*X+61 : (ZMod 151)[X]).natDegree=2 by compute_degree!]
            decide
          · intro x; simp only [IsRoot,eval_add,eval_pow,eval_mul,eval_ofNat,eval_X]
            exact rootFree151 x
        · monicity!
  · intro s; apply box a _ h s
    · rw [minp]
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
      dsimp [s]; simp only [Multiset.prod_cons,Multiset.prod_singleton]
      have cp : (4027:(ZMod 4027)[X])=0 := CharP.cast_eq_zero _ 4027
      linear_combination -(X^4+979*X^3+144575*X^2+2840717*X+641203)*cp
    · intro f hf; change f∈({X+1261,X+2592,X^3+174*X^2+3499*X+790} : Multiset (ZMod 4027)[X]) at hf
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hf
      rcases hf with rfl|rfl|rfl
      · constructor
        · apply irreducible_of_degree_eq_one; compute_degree!
        · monicity!
      · constructor
        · apply irreducible_of_degree_eq_one; compute_degree!
        · monicity!
      · constructor
        · apply irreducible_of_degree_le_three_of_not_isRoot
          · rw [show (X^3+174*X^2+3499*X+790 : (ZMod 4027)[X]).natDegree=3 by compute_degree!]
            decide
          · intro x; simp only [IsRoot,eval_add,eval_pow,eval_mul,eval_ofNat,eval_X]
            exact rootFree4027 x
        · monicity!

end NumberField.Ideal
