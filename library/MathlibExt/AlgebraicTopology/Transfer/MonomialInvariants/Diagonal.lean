/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Independent root-of-unity scalings of polynomial generators
-/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace MonomialTransfer

variable {I F : Type*} [Field F] {d : ℕ}
abbrev P (I F : Type*) [CommSemiring F] := MvPolynomial I F
abbrev Diag (I F : Type*) [Field F] (d : ℕ) := I → rootsOfUnity d F

@[expose] def scale (a : Diag I F d) : P I F →ₐ[F] P I F :=
  aeval fun i => C ((a i).val.val) * X i

lemma scale_X (a : Diag I F d) (i : I) : scale a (X i) = C ((a i).val.val) * X i := aeval_X ..

private abbrev charValue (a : Diag I F d) (m : I →₀ ℕ) := m.prod fun i j => (a i).val.val ^ j

lemma scale_monomial (a : Diag I F d) (m : I →₀ ℕ) (r : F) : scale a (monomial m r) =
    monomial m (r * m.prod fun i j => (a i).val.val ^ j) := by
  rw [scale, aeval_monomial, monomial_eq]
  simp only [algebraMap_eq, map_mul, mul_pow, ← map_pow, Finsupp.prod_mul, mul_assoc]
  congr 2
  classical
  simp [Finsupp.prod]

lemma scale_coeff (a : Diag I F d) (q : P I F) (m : I →₀ ℕ) : (scale a q).coeff m =
    q.coeff m * m.prod fun i j => (a i).val.val ^ j := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add q r h k => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, k, add_mul]
  | monomial t r => rw [scale_monomial, coeff_monomial, coeff_monomial]; split_ifs with e
                    · subst t; rfl
                    · rw [zero_mul]

lemma scale_expand (a : Diag I F d) (q : P I F) : scale a (expand d q) = expand d q := by
  have e : (scale a).comp (expand d) = (expand d : P I F →ₐ[F] P I F) := by
    ext1 i; rw [AlgHom.comp_apply, expand_X, map_pow, scale_X, mul_pow, ← map_pow C]
    have h : (a i).val.val ^ d = 1 := congrArg Units.val (a i).property
    rw [h, map_one, one_mul]
  exact DFunLike.congr_fun e q

private def axis [DecidableEq I] (z : rootsOfUnity d F) (i : I) : Diag I F d :=
  fun j => if i = j then z else 1

private lemma axis_char [DecidableEq I] (z : rootsOfUnity d F) (i : I) (m : I →₀ ℕ) :
    charValue (axis z i) m = z.val.val ^ m i := by
  unfold charValue Finsupp.prod; rw [Finset.prod_eq_single i]
  · simp [axis]
  · intro j _ h; simp [axis, Ne.symm h]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

/-- **Independent root scalings detect divisibility in every exponent.** Let a field contain
a primitive $d$th root of unity, with $d>0$. A polynomial in variables indexed by $I$ is
fixed by all independent scalings of the variables by $d$th roots of unity exactly when,
in every monomial of nonzero coefficient, every exponent is divisible by $d$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for this step over the prime
field. The coefficient test for arbitrary index sets over fields containing a primitive $d$th root
of unity is derived here. -/
theorem diagonal_iff [NeZero d] {ζ : F} (prim : IsPrimitiveRoot ζ d) (q : P I F) :
    (∀ a : Diag I F d, scale a q = q) ↔ ∀ m ∈ q.support, ∀ i, d ∣ m i := by
  classical
  constructor
  · intro h m hm i; let u := prim.toRootsOfUnity
    have eq := congrArg (fun f : P I F => f.coeff m) (h (axis u i)); rw [scale_coeff] at eq
    have hz : q.coeff m ≠ 0 := mem_support_iff.mp hm
    change q.coeff m * charValue (axis u i) m = q.coeff m at eq
    rw [axis_char] at eq; apply prim.dvd_of_pow_eq_one
    exact (mul_left_cancel₀ hz (eq.trans (mul_one _).symm) : u.val.val ^ m i = 1)
  · intro h a; ext m; rw [scale_coeff]; by_cases hm : m ∈ q.support
    · suffices h1 : charValue a m = 1 by change _ * charValue a m = _; rw [h1, mul_one]
      apply Finset.prod_eq_one; intro i _; obtain ⟨e, he⟩ := h m hm i
      have z : (a i).val.val ^ d = 1 := congrArg Units.val (a i).property
      change (a i).val.val ^ m i = 1; rw [he, pow_mul, z, one_pow]
    · rw [notMem_support_iff.mp hm, zero_mul]

private def shrink (d : ℕ) (m : I →₀ ℕ) : I →₀ ℕ := m.mapRange (· / d) (Nat.zero_div _)

/-- **Recovering a polynomial in the independent powers.** If every exponent occurring
in a polynomial is divisible by $d>0$, the polynomial is obtained uniquely by replacing
each variable by its $d$th power in another polynomial. This is a statement about formal
polynomials, not functions on the field's points.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the description in powers.
The reconstruction on exponent vectors and uniqueness over an arbitrary field are derived here. -/
theorem existsUnique_expand (hd : 0 < d) (q : P I F) (h : ∀ m ∈ q.support, ∀ i, d ∣ m i) :
    ∃! r : P I F, expand d r = q := by
  classical
  let r := ∑ m ∈ q.support, monomial (shrink d m) (q.coeff m)
  have e : expand d r = q := by
    unfold r; rw [map_sum]; conv_rhs => rw [q.as_sum]
    apply Finset.sum_congr rfl; intro m hm; rw [expand_monomial]
    have eq : d • shrink d m = m := by
      ext i; exact Nat.mul_div_cancel' (h m hm i)
    rw [eq]
  refine ⟨r, e, fun y hy => expand_injective hd (hy.trans e.symm)⟩

end MonomialTransfer
