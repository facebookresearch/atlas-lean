/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-! # The two square representations of the fifth Fermat number recover both factors -/

namespace MetaMathlibExt
open Finset SumSquares
private abbrev P : ℕ := 4294967297
private def rows : Fin 16 → ℤ × ℤ := ![
  (1,65536),(1,-65536),(-1,65536),(-1,-65536),
  (65536,1),(65536,-1),(-65536,1),(-65536,-1),
  (20449,62264),(20449,-62264),(-20449,62264),(-20449,-62264),
  (62264,20449),(62264,-20449),(-62264,20449),(-62264,-20449)]
private lemma divisors : P.divisors={1,641,6700417,P} := by
  have p : Nat.Prime 641 := by norm_num
  have q : Nat.Prime 6700417 := by
    primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17449] }])
      [(by norm_num : Nat.Prime 17449)]
  rw [show P=641*6700417 by decide,Nat.divisors_mul,p.divisors,q.divisors]; decide +kernel
private lemma pairs (a b : ℕ) (ord : a ≤ b) :
    a^2+b^2=P ↔ (a,b)=(1,65536) ∨ (a,b)=(20449,62264) := by
  constructor
  · intro H
    let T := {v : ℤ × ℤ // v.1^2+v.2^2=(P:ℤ)}
    let f (i : Fin 16) : T := ⟨rows i,(show ∀ i : Fin 16, (rows i).1^2+(rows i).2^2=(P:ℤ)
      by decide +kernel) i⟩
    have h := representationNumber_two_jacobi_count P (by decide); rw [divisors] at h
    have cnt : Fintype.card T=16 := by
      have J : (4 * ∑ d ∈ {1,641,6700417,P}, ZMod.χ₄ (d:ℕ) : ℤ)=16 := by decide +kernel
      rw [J,representationNumber_two_eq] at h; exact_mod_cast h
    have I : Function.Injective f := fun i j h ↦
      (show Function.Injective rows by decide +kernel) (congrArg Subtype.val h)
    have S := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨I,by simpa using cnt.symm⟩).2
    obtain ⟨i,E⟩ := S ⟨(a,b),by
      change (a:ℤ)^2+(b:ℤ)^2=(P:ℕ); exact_mod_cast H⟩; have V := congrArg Subtype.val E
    change rows i=((a:ℤ),(b:ℤ)) at V
    have K : ∀ i : Fin 16, 0≤(rows i).1 → (rows i).1≤(rows i).2 →
        rows i=(1,65536) ∨ rows i=(20449,62264) :=
      by decide +kernel
    have B := K i (by rw [V]; exact Nat.cast_nonneg _)
      (by rw [V]; change (a:ℤ)≤(b:ℤ); exact_mod_cast ord)
    rw [V] at B; simp only [Prod.mk.injEq] at B ⊢; exact_mod_cast B
  · rintro (e|e) <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e <;> decide

/-- **The two square representations of the fifth Fermat number recover both factors.**
The two unordered representations give the factors $641$ and $6700417$ as gcds of
$2^{32}+1$ with the two signed cross products.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
§8, Example 8.2, p. 25. Conrad attributes the second representation to Euler. The
exhaustiveness and the two factor-extraction identities are derived here. -/
public theorem two_square_representations_and_cross_determinants_of_fermat_five :
    let N : ℕ := 2^32+1; let a : ℕ := 65536; let b : ℕ := 1
    let c : ℕ := 62264; let d : ℕ := 20449
    N=641*6700417 ∧ ¬N.Prime ∧ a^2+b^2=N ∧ c^2+d^2=N ∧
    N.gcd (a*d-b*c)=6700417 ∧ N.gcd (a*d+b*c)=641 ∧
    ∀ x y : ℕ, x≤y → (x^2+y^2=N ↔ (x,y)=(1,65536) ∨ (x,y)=(20449,62264)) :=
  ⟨by decide,Nat.not_prime_of_mul_eq (by decide : 641*6700417=2^32+1) (by decide) (by decide),
    by decide,by decide,by decide +kernel,by decide +kernel,fun x y h ↦ pairs x y h⟩

end MetaMathlibExt
