/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Linear operators commuting with polynomial translation

For polynomials over an infinite integral domain, evaluating a translation-invariant operator
at zero loses no information: any linear functional extends uniquely to such an operator. In
characteristic zero a single nonzero translation suffices as a test, as does commutation with
formal differentiation. No topology on the polynomial space is needed.
-/

public section

open Polynomial Function Finset
open scoped Polynomial

namespace PolynomialShiftCommutant

variable {K : Type*} [CommRing K] [IsDomain K]

private noncomputable def rebuild (L : K[X] →ₗ[K] K) (p : K[X]) : K[X] :=
  ∑ k ∈ range (p.natDegree + 1), monomial k (L (hasseDeriv k p))

omit [IsDomain K] in
private theorem rebuild_coeff (L : K[X] →ₗ[K] K) (p : K[X]) (k : ℕ) :
    (rebuild L p).coeff k = L (hasseDeriv k p) := by
  classical
  rw [rebuild, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · rw [hasseDeriv_eq_zero_of_lt_natDegree p k (by omega), map_zero]

private theorem translate_expansion [Infinite K] (p : K[X]) (a : K) :
    taylor a p = ∑ k ∈ range (p.natDegree + 1), a ^ k • hasseDeriv k p := by
  apply Polynomial.funext; intro z
  rw [taylor_eval, add_comm, ← taylor_eval z p a, eval_finsetSum]
  have he := (taylor z p).eval_eq_sum_range' (n := p.natDegree + 1)
    (by simp) a
  simpa only [taylor_coeff, eval_smul, smul_eq_mul, mul_comm] using he

private theorem rebuild_eval [Infinite K] (L : K[X] →ₗ[K] K) (p : K[X]) (a : K) :
    (rebuild L p).eval a = L (taylor a p) := by
  rw [rebuild, eval_finsetSum, translate_expansion, map_sum]
  simp only [eval_monomial, map_smul, smul_eq_mul, mul_comm]

/-- **Extending a linear functional uniquely to a translation-invariant polynomial operator.**
Let $K$ be an infinite integral domain and $L:K[X]\to K$ a linear functional. There is exactly
one $K$-linear operator $T:K[X]\to K[X]$ commuting with all translations $p(X)\mapsto p(X+a)$
and satisfying $(Tp)(0)=L(p)$ for every polynomial $p$.

Source: proved here. -/
theorem functional_extension [Infinite K] (L : K[X] →ₗ[K] K) :
    ∃! T : K[X] →ₗ[K] K[X], (∀ a : K, Function.Commute T (taylor a)) ∧
      ∀ p : K[X], (T p).eval 0 = L p := by
  let T : K[X] →ₗ[K] K[X] :=
    { toFun := rebuild L
      map_add' := fun p q => by ext k; simp [rebuild_coeff]
      map_smul' := fun c p => by ext k; simp [rebuild_coeff] }
  refine ⟨T, ⟨fun a p => Polynomial.funext fun x => ?_, fun p => ?_⟩, ?_⟩
  · change (rebuild L (taylor a p)).eval x = (taylor a (rebuild L p)).eval x
    rw [rebuild_eval, taylor_eval, rebuild_eval, taylor_taylor]
  · change (rebuild L p).eval 0 = _; rw [rebuild_eval, taylor_zero]
  · rintro U ⟨hu, h0⟩; apply LinearMap.ext; intro p; apply Polynomial.funext; intro a
    change (U p).eval a = (rebuild L p).eval a
    rw [rebuild_eval, ← h0, hu a p, taylor_eval, zero_add]

omit [IsDomain K] in
private theorem from_shift {T : K[X] →ₗ[K] K[X]} {a : K} (h : Function.Commute T (taylor a))
    (n : ℕ) : Function.Commute T (taylor ((n : K) * a)) := by
  induction n with
  | zero => simp [Function.Commute, Function.Semiconj]
  | succ n ih =>
    intro p; rw [Nat.cast_succ, add_mul, one_mul, ← taylor_taylor, ← taylor_taylor, ih, h]

/-- **One nonzero shift tests commutation with every polynomial translation.**
Let $K$ be an integral domain of characteristic zero, $a\ne0$ in $K$, and $T$ a $K$-linear
operator on $K[X]$. Then $T$ commutes with $p(X)\mapsto p(X+a)$ if and only if it commutes with
every translation $p(X)\mapsto p(X+b)$ for $b\in K$.

Source: proved here. -/
theorem one_shift_iff [CharZero K] (T : K[X] →ₗ[K] K[X]) {a : K} (ha : a ≠ 0) :
    Function.Commute T (taylor a) ↔ ∀ b : K, Function.Commute T (taylor b) := by
  refine ⟨fun h b p => Polynomial.funext fun x => ?_, fun h => h a⟩
  let L := (leval x).comp T
  have eqn : rebuild L p = taylor x (T p) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Injective (fun n : ℕ => (n : K) * a) := fun n m e =>
      Nat.cast_injective (mul_right_cancel₀ ha e)
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    change (rebuild L p).eval _ = (taylor x (T p)).eval _
    rw [rebuild_eval]; change (T (taylor _ p)).eval x = _
    rw [from_shift h n p, taylor_eval, taylor_eval, add_comm]
  have he := congrArg (Polynomial.eval b) eqn
  rw [rebuild_eval, taylor_eval] at he
  change (T (taylor b p)).eval x = (taylor b (T p)).eval x
  simpa only [L, LinearMap.comp_apply, leval_apply, taylor_eval, add_comm] using he

/-- **Commuting with differentiation is equivalent to commuting with all polynomial shifts.**
Let $K$ be an integral domain of characteristic zero. A $K$-linear endomorphism of $K[X]$
commutes with formal differentiation if and only if it commutes with every translation
$p(X)\mapsto p(X+a)$.

Source: proved here. -/
theorem derivative_iff [CharZero K] (T : K[X] →ₗ[K] K[X]) :
    Function.Commute T derivative ↔ ∀ a : K, Function.Commute T (taylor a) := by
  constructor
  · intro h a p
    have hc (k : ℕ) : T (hasseDeriv k p) = hasseDeriv k (T p) := by
      have he := h.iterate_right k p
      rw [← factorial_smul_hasseDeriv] at he
      simp only [LinearMap.smul_apply, map_nsmul] at he
      exact (smul_right_injective K[X] (by exact_mod_cast k.factorial_ne_zero :
        (k.factorial : K) ≠ 0)) (by simpa only [Nat.cast_smul_eq_nsmul] using he)
    ext n
    let L := (lcoeff K n).comp T
    have he : rebuild L p = hasseDeriv n (T p) := by
      ext j
      rw [rebuild_coeff, hasseDeriv_coeff]; change (T (hasseDeriv j p)).coeff n = _
      rw [hc, hasseDeriv_coeff, Nat.add_comm j n, Nat.choose_symm_add (a := n) (b := j)]
    change (T (taylor a p)).coeff n = (taylor a (T p)).coeff n
    rw [taylor_coeff, ← he, rebuild_eval]; rfl
  · intro h p; apply Polynomial.funext; intro x
    let L := (leval x).comp T
    have he : rebuild L p = taylor x (T p) := by
      apply Polynomial.funext; intro a
      rw [rebuild_eval]; change (T (taylor a p)).eval x = _
      rw [h a p, taylor_eval, taylor_eval, add_comm]
    have hc := congrArg (fun q : K[X] => q.coeff 1) he
    simpa only [rebuild_coeff, hasseDeriv_one, taylor_coeff_one, L, LinearMap.comp_apply,
      leval_apply] using hc

end PolynomialShiftCommutant
