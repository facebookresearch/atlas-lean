/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Prime splitting in the cubic of discriminant minus thirty-one

Compute the ramification index and residue degree of each prime over four rational primes
in the monogenic integer-ring presentation for the polynomial $X^3+X+1$. Repeated pairs
correspond to distinct prime ideals of the same type.

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Example 2.37, p. 38, Theorem 3.41, p. 62,
  and Exercise 4-3, p. 83, <https://www.jmilne.org/math/CourseNotes/ANT.pdf>.
-/

namespace NumberField

open Polynomial _root_.Ideal UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

/-- **Prime decomposition profile.** The multiset of pairs $(e,f)$, one for each prime ideal
of the integer ring above $p$, records ramification and residue degrees, with repetitions.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Theorems 3.34 and 3.41, pp. 59–62,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. The multiset presentation is derived here. -/
public noncomputable def primeDecompositionProfile (p : ℕ) (hp : p.Prime) : Multiset (ℕ × ℕ) :=
  haveI : Fact p.Prime := ⟨hp⟩
  let S := (span {(p : ℤ)}).primesOver (𝓞 K)
  letI := Fintype.ofFinite S
  Finset.univ.val.map fun P : S ↦ ((P.val).ramificationIdx ℤ, (P.val).inertiaDeg ℤ)

variable {K}

private lemma profile {p : ℕ} [Fact p.Prime] (θ : 𝓞 K) (ht : Algebra.adjoin ℤ {θ} = ⊤)
    (S : Multiset (ZMod p)[X]) (hs : normalizedFactors ((minpoly ℤ θ).map
      (Int.castRingHom (ZMod p))) = S) : primeDecompositionProfile K p Fact.out =
      S.dedup.map (fun q ↦ (S.count q, q.natDegree)) := by
  classical
  have hp : ¬p ∣ RingOfIntegers.exponent θ := by
    rw [RingOfIntegers.exponent_eq_one_iff.mpr ht]; exact (Fact.out : p.Prime).not_dvd_one
  let E := Ideal.primesOverSpanEquivMonicFactorsMod hp
  let A := (span {(p : ℤ)}).primesOver (𝓞 K)
  let B := RingOfIntegers.monicFactorsMod θ p
  let _ := Fintype.ofFinite A
  let g (q : (ZMod p)[X]) := (S.count q, q.natDegree)
  change Finset.univ.val.map (fun P : A ↦ _) = _
  calc
    _ = Finset.univ.val.map (fun P : A ↦ g (E P).val) := by
      congr 1; funext P
      rw [Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp,
        Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply hp,
        multiplicity_eq_count_normalizedFactors (RingOfIntegers.irreducible_monicFactorsMod _),
        (RingOfIntegers.monic_monicFactorsMod _).normalize_eq_self, hs]
    _ = (Finset.univ : Finset B).val.map (fun q ↦ g q.val) := by
      rw [← Multiset.map_univ_val_equiv E, Multiset.map_map]; rfl
    _ = B.val.map g := by
      change B.attach.val.map (fun q ↦ g q.val) = _
      exact Multiset.attach_map_val' B.val g
    _ = _ := by simp only [B, RingOfIntegers.monicFactorsMod, hs, Multiset.toFinset_val]; rfl

private noncomputable abbrev cubic (R : Type*) [CommRing R] : R[X] := X ^ 3 + X + 1

private noncomputable abbrev lin {p : ℕ} (a : ZMod p) := (X - C a : (ZMod p)[X])

private lemma lin_factors {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    normalizedFactors (lin a) = {lin a} := by
  rw [normalizedFactors_irreducible (irreducible_X_sub_C _), (monic_X_sub_C _).normalize_eq_self]

private lemma lin_ne {p : ℕ} [NeZero p] {a b : ZMod p} (h : a ≠ b) : lin a ≠ lin b := by
  intro he; exact h (C_injective (sub_right_inj.mp he))

omit [NumberField K] in
private lemma reduction (θ : 𝓞 K) (hm : minpoly ℤ θ = cubic ℤ) (p : ℕ) :
    (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = cubic (ZMod p) := by simp [hm, cubic]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

private lemma cubic_mod_two : Irreducible (cubic (ZMod 2)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (cubic (ZMod 2)).natDegree = 3 by dsimp [cubic]; compute_degree!]; decide
  · intro x; simp only [cubic, IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private noncomputable abbrev quad : (ZMod 3)[X] := X ^ 2 + X + 2

private lemma quad_irred : Irreducible quad := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show quad.natDegree = 2 by dsimp [quad]; compute_degree!]; decide
  · intro x; simp only [quad, IsRoot, eval_add, eval_pow, eval_X, eval_ofNat]
    fin_cases x <;> decide

/-- **Four prime decompositions for the cubic $X^3+X+1$.** In its monogenic integer ring,
$2$ stays inert, $3$ has residue degrees $1,2$, $31$ has two degree-one primes of indices
$1,2$, and $47$ splits completely.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Exercise 4-3, p. 83, with the integer
ring in Example 2.37, p. 38, and Theorem 3.41, p. 62,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. The four explicit profiles are derived here. -/
public theorem cubic_minus_thirty_one_splitting (θ : 𝓞 K) (ht : Algebra.adjoin ℤ {θ} = ⊤)
    (hm : minpoly ℤ θ = X ^ 3 + X + 1) :
    primeDecompositionProfile K 2 (by decide) = {(1, 3)} ∧
    primeDecompositionProfile K 3 (by decide) = {(1, 1), (1, 2)} ∧
    primeDecompositionProfile K 31 (by decide) = {(1, 1), (2, 1)} ∧
    primeDecompositionProfile K 47 (by decide) = {(1, 1), (1, 1), (1, 1)} := by
  classical
  have hmod (p : ℕ) [NeZero p] : (p : (ZMod p)[X]) = 0 := by
    rw [← C_eq_natCast, ZMod.natCast_self, C_0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [profile θ ht {cubic (ZMod 2)} (by
      rw [reduction θ hm, normalizedFactors_irreducible cubic_mod_two]
      congr 1; exact (show (cubic (ZMod 2)).Monic by dsimp [cubic]; monicity!).normalize_eq_self)]
    simp [show (cubic (ZMod 2)).natDegree = 3 by dsimp [cubic]; compute_degree!]
  · have hfac : cubic (ZMod 3) = lin 1 * quad := by
      simp only [cubic, lin, quad, C_1]; linear_combination hmod 3
    have hne : lin (1 : ZMod 3) ≠ quad := fun H ↦ by
      have := congrArg natDegree H
      rw [natDegree_X_sub_C, show quad.natDegree = 2 by dsimp [quad]; compute_degree!] at this
      contradiction
    rw [profile θ ht {lin 1, quad} (by
      rw [reduction θ hm, hfac, normalizedFactors_mul (irreducible_X_sub_C _).ne_zero
        quad_irred.ne_zero, normalizedFactors_irreducible (irreducible_X_sub_C _),
        normalizedFactors_irreducible quad_irred, (monic_X_sub_C _).normalize_eq_self,
        (show quad.Monic by dsimp [quad]; monicity!).normalize_eq_self]; rfl)]
    simp [Multiset.count_cons, hne, Ne.symm hne,
      show quad.natDegree = 2 by dsimp [quad]; compute_degree!]
  · have hfac : cubic (ZMod 31) = lin 3 * (lin 14 * lin 14) := by
      simp only [cubic, lin, C_ofNat]; linear_combination (X ^ 2 - 9 * X + 19) * hmod 31
    have hne := lin_ne (by decide : (3 : ZMod 31) ≠ 14)
    rw [profile θ ht {lin 3, lin 14, lin 14} (by
      rw [reduction θ hm, hfac]
      simpa [normalizedFactors_mul, lin_factors, (irreducible_X_sub_C _).ne_zero]
        using Multiset.cons_swap (lin (14 : ZMod 31)) (lin 3) {lin 14})]
    simp [Multiset.count_cons, hne, Ne.symm hne]
  · have hfac : cubic (ZMod 47) = lin 25 * (lin 34 * lin 35) := by
      simp only [cubic, lin, C_ofNat]; linear_combination (2 * X ^ 2 - 62 * X + 633) * hmod 47
    have h₁ := lin_ne (by decide : (25 : ZMod 47) ≠ 34)
    have h₂ := lin_ne (by decide : (25 : ZMod 47) ≠ 35)
    have h₃ := lin_ne (by decide : (34 : ZMod 47) ≠ 35)
    rw [profile θ ht {lin 25, lin 34, lin 35} (by
      rw [reduction θ hm, hfac]
      simpa [normalizedFactors_mul, lin_factors, (irreducible_X_sub_C _).ne_zero]
        using Multiset.cons_swap (lin (34 : ZMod 47)) (lin 25) {lin 35})]
    simp [Multiset.count_cons, h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂,
      Ne.symm h₃]

end NumberField
