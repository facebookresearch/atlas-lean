/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic

/-!
# Purely inseparable levels above the separable rational function field

## References

* J. S. Milne, *Fields and Galois Theory*, Proposition 6.5 and the discussion of separable closures.
-/
open IntermediateField Polynomial Module
open scoped IntermediateField
namespace RatFunc
variable (p : ℕ) [Fact p.Prime]
private abbrev K :=
  RatFunc (ZMod p)

private abbrev E :=
  AlgebraicClosure (K p)

private noncomputable abbrev S :=
  separableClosure (K p) (E p)

private noncomputable abbrev t :=
  algebraMap (K p) (E p) RatFunc.X

private lemma pos (n : ℕ) : 0 < p ^ n :=
  pow_pos (Fact.out : p.Prime).pos _

private lemma rtEx (n : ℕ) : ∃ z : E p, z ^ (p ^ n) = t p :=
  IsAlgClosed.exists_pow_nat_eq _ (pos p n)

private noncomputable def rt (n : ℕ) :=
  (rtEx p n).choose

private lemma rtPow (n : ℕ) : rt p n ^ (p ^ n) = t p :=
  (rtEx p n).choose_spec

private noncomputable abbrev lvl (n : ℕ) :=
  (S p)⟮rt p n⟯

private lemma tmem : t p ∈ S p :=
  (S p).algebraMap_mem _

private lemma noRootBase (z : K p) : z ^ p ≠ RatFunc.X := by
  intro h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have nz : z ≠ 0 := by
    rintro rfl; rw [zero_pow (Fact.out : Nat.Prime p).ne_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have ideg (i : ℕ) : (z ^ i).intDegree = (i : ℤ) * z.intDegree := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ nz) nz, ih]
      push_cast; ring
  have d := congrArg RatFunc.intDegree h; rw [ideg, RatFunc.intDegree_X] at d
  have dvd : (p : ℤ) ∣ 1 := ⟨z.intDegree, by simpa [nsmul_eq_mul, mul_comm] using d.symm⟩
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) dvd; omega

private lemma noRootSep (z : S p) : z.val ^ p ≠ t p := by
  intro h
  have eq :=
    IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable (K p) (E p)
      (show IsSeparable (K p) z.val from z.2) p
  rw [h,
    show (K p)⟮t p⟯ = ⊥ from bot_unique (adjoin_simple_le_iff.mpr ⟨RatFunc.X, rfl⟩)] at eq
  obtain ⟨u, hu⟩ := mem_bot.mp (eq ▸ mem_adjoin_simple_self (K p) z.val)
  apply noRootBase p u; apply (algebraMap (K p) (E p)).injective; rw [map_pow, hu]
  exact h

private lemma allCoeffs (n : ℕ) :
    ∀ b : K p, ∃ v : lvl p n, v.val ^ (p ^ n) = algebraMap (K p) (E p) b := by
  let L := lvl p n; let u := (algebraMap L (E p)).comp (iterateFrobenius L p n)
  let R := u.fieldRange
  have base (b : ZMod p) : algebraMap (K p) (E p) (algebraMap (ZMod p) (K p) b) ∈ R := by
    refine ⟨algebraMap (ZMod p) L b, ?_⟩
    change (algebraMap (ZMod p) (E p) b) ^ (p ^ n) = _; rw [← map_pow]
    have e : b ^ p ^ n = b := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    rw [e]; rfl
  have xt : t p ∈ R := ⟨⟨rt p n, mem_adjoin_simple_self (S p) _⟩, rtPow p n⟩
  intro b; have hb : b ∈ (ZMod p)⟮(RatFunc.X : K p)⟯ := by rw [RatFunc.adjoin_X]; trivial
  have goal : algebraMap (K p) (E p) b ∈ R := by
    induction hb using adjoin_induction with
    | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; exact xt
    | algebraMap a => exact base a
    | add a b _ _ ha hb => rw [map_add]; exact R.add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact R.inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact R.mul_mem ha hb
  exact goal

private lemma powerInSimple {k W : Type*} [Field k] [Field W] [Algebra k W] [CharP W p]
    (S : IntermediateField k W) (n : ℕ) (u : W) (hu : u ^ (p ^ n) ∈ S) {x : W}
    (h : x ∈ S⟮u⟯) : x ^ (p ^ n) ∈ S := by
  induction h using adjoin_induction with
  | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; exact hu
  | algebraMap a => change a.val ^ (p ^ n) ∈ S; exact S.toSubalgebra.pow_mem a.2 (p ^ n)
  | add a b _ _ ha hb => rw [add_pow_char_pow]; exact S.add_mem ha hb
  | mul a b _ _ ha hb => rw [mul_pow]; exact S.mul_mem ha hb
  | inv a _ ha => rw [inv_pow]; exact S.inv_mem ha

private lemma classify (n : ℕ) (x : E p) : x ∈ lvl p n ↔ x ^ (p ^ n) ∈ S p := by
  constructor
  · apply powerInSimple p; rw [rtPow]; exact tmem p
  · intro hx; let L := lvl p n
    let u := (algebraMap L (E p)).comp (iterateFrobenius L p n); let R := u.fieldRange
    let M : IntermediateField (K p) (E p) := { R with algebraMap_mem' := allCoeffs p n }
    let y := x ^ (p ^ n)
    have hy : y ∈ M := by
      have e :=
        IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable (K p)
          (E p) (show IsSeparable (K p) y from hx) p n
      apply (adjoin_simple_le_iff.mp (show (K p)⟮y⟯ ≤ M from ?_))
      rw [e, adjoin_simple_le_iff]; exact ⟨algebraMap (S p) L ⟨y, hx⟩, rfl⟩
    obtain ⟨v, hv⟩ := hy; have eq : v.val ^ (p ^ n) = x ^ (p ^ n) := hv
    exact (iterateFrobenius_inj (E p) p n eq) ▸ v.2

private lemma dimension (n : ℕ) : finrank (S p) (lvl p n) = p ^ n := by
  let z := rt p n; have H : IsPurelyInseparable (S p) (E p) := inferInstance
  obtain ⟨m, b, e⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C (S p) p z
  have be := minpoly.aeval (S p) z; rw [e] at be
  simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at be
  have deg := congrArg natDegree e; rw [natDegree_X_pow_sub_C] at deg
  let f := Polynomial.X ^ (p ^ n) - Polynomial.C (⟨t p, tmem p⟩ : S p)
  have mon : f.Monic := monic_X_pow_sub_C _ (pos p n).ne'
  have eq : aeval z f = 0 := by simp [f, z, rtPow]
  have ix : IsIntegral (S p) z := ⟨f, mon, eq⟩
  have le := natDegree_le_of_dvd (minpoly.dvd (S p) z eq) mon.ne_zero
  rw [deg, show f.natDegree = p ^ n from natDegree_X_pow_sub_C _] at le
  have mn : m = n := by
    apply le_antisymm ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le)
    by_contra h; obtain ⟨k, hk⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
    apply noRootSep p (b ^ (p ^ k)); change (b.val ^ (p ^ k)) ^ p = t p
    rw [← rtPow p n, ← show z ^ (p ^ m) = b.val from be, ← pow_mul, ← pow_mul,
      show p ^ m * (p ^ k * p) = p ^ n by rw [hk, pow_succ, pow_add, mul_assoc]]
  change finrank (S p) (S p)⟮z⟯ = _; rw [adjoin.finrank ix, deg, mn]

/-- **Successive purely inseparable layers above the separable closure of $\mathbb F_p(t)$.**
Over the separable closure of the rational function field in one variable over $\mathbb F_p$, for a
prime $p$, adjoining the unique $p^n$-th root of the variable gives exactly the elements whose
$p^n$-th powers are separable. The degrees are $p^n$ and the strictly increasing layers exhaust the
algebraic closure, although the variable has no $p$-th root in the separable closure itself.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Proposition 6.5 and the separable-closure discussion, pp. 88–91. The explicit rational function tower and its degrees are derived here from the general separability statements.
-/
public theorem separable_rational_function_closure_root_tower (p : ℕ) [Fact p.Prime] :
    let K := RatFunc (ZMod p)
    let E := AlgebraicClosure K
    let S := separableClosure K E
    let t := algebraMap K E RatFunc.X
    ∃ u : ℕ → E,
      (∀ n, ∃! x : E, x ^ (p ^ n) = t) ∧
        (∀ n, u n ^ (p ^ n) = t) ∧
          (∀ z : S, z.val ^ p ≠ t) ∧
            (∀ n, finrank S (S⟮u n⟯) = p ^ n ∧ ∀ x : E, x ∈ S⟮u n⟯ ↔ x ^ (p ^ n) ∈ S) ∧
              StrictMono (fun n => S⟮u n⟯) ∧ ∀ x : E, ∃ n, x ∈ S⟮u n⟯ := by
  intro K E S t
  refine
    ⟨rt p, fun n =>
      ⟨_, rtPow p n, fun x h => iterateFrobenius_inj E p n (h.trans (rtPow p n).symm)⟩,
      rtPow p, noRootSep p, fun n => ⟨dimension p n, classify p n⟩, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ; intro n; apply lt_of_le_of_ne
    · intro x hx; apply (classify p _ x).mpr; rw [pow_succ, pow_mul]
      exact S.toSubalgebra.pow_mem ((classify p n x).mp hx) p
    · intro e; have eq := congrArg (fun M : IntermediateField S E => finrank S M) e
      change finrank S (lvl p n) = finrank S (lvl p (n + 1)) at eq
      rw [dimension, dimension] at eq
      exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n)).ne eq
  · intro x; obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S p x
    exact ⟨n, (classify p n x).mpr (hy ▸ y.2)⟩


end RatFunc
