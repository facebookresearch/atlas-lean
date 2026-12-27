/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Common denominators in rational special linear groups

Given a finitely generated subgroup `Λ` of `SL(d, ℚ)` whose entry denominators have bounded
`p`-adic exponent for every prime `p`, there is a single positive integer `D` such that `D * A`
has integer entries for every `A ∈ Λ`.

## Main results

* `Matrix.SpecialLinearGroup.exists_common_denominator_of_primewise_bounds`: primewise bounds on
  entry denominators of a finitely generated subgroup of `SL(d, ℚ)` yield a common denominator.

## Implementation notes

For each prime `p`, the rationals whose reduced denominator is not divisible by `p` form a
subring `ratLocal p` of `ℚ`. Using `coe_inv : ↑ₘ(A⁻¹) = adjugate A`, matrices in
`SL(d, ℚ)` with all entries in `ratLocal p` form a subgroup `slLocal d p`. Only primes dividing
denominators of a finite generating set of `Λ` can divide any entry denominator in `Λ`; taking the
product of those primes raised to the assumed bounds yields `D`. The hypothesis `1 ≤ d` is kept
from the statement although the argument holds vacuously for `d = 0`.

## References

* ATLAS, *Primewise denominator bounds give a common denominator* (statement).
* [Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press (2015),
  arXiv:math/0106063v6 (§16.3, common-denominator argument, pp. 328–329; entry added in
  companion PR #61859)][morris2015arithmetic] (not read; unverified).
-/

@[expose] public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

section Helpers

private def ratLocal (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := { q : ℚ | ¬ p ∣ q.den }
  zero_mem' := by simp [hp.not_dvd_one]
  one_mem' := by simp [hp.not_dvd_one]
  add_mem' := fun ha hb h =>
    (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))).elim ha hb
  neg_mem' := fun ha h => ha (by simpa [Rat.neg_den] using h)
  mul_mem' := fun ha hb h =>
    (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd _ _))).elim ha hb

private theorem det_mem_subring {d : ℕ} (R : Subring ℚ) (M : Matrix (Fin d) (Fin d) ℚ)
    (hM : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_apply]
  refine R.sum_mem fun σ _ => ?_
  have hprod : (∏ i : Fin d, M (σ i) i) ∈ R := R.prod_mem fun i _ => hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h] using R.neg_mem hprod

private def slLocal (d p : ℕ) (hp : p.Prime) : Subgroup SL(d, ℚ) where
  carrier := { A | ∀ i j, A i j ∈ ratLocal p hp }
  one_mem' := fun i j => by
    by_cases h : i = j
    · subst h; simp [ratLocal]
    · simp [ratLocal, Matrix.one_apply_ne h]
  mul_mem' := fun {A B} hA hB i j => by
    change (A.1 * B.1) i j ∈ ratLocal p hp
    rw [Matrix.mul_apply]
    exact (ratLocal p hp).sum_mem fun k _ => (ratLocal p hp).mul_mem (hA i k) (hB k j)
  inv_mem' := fun {A} hA i j => by
    change (A⁻¹).1 i j ∈ ratLocal p hp
    rw [coe_inv, Matrix.adjugate_apply]
    refine det_mem_subring (ratLocal p hp) _ fun r c => ?_
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]
      exact hA r c

private theorem exists_int_mul_of_den_dvd {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * q = z := by
  obtain ⟨k, hk⟩ := h
  refine ⟨q.num * (k : ℤ), ?_⟩
  rw [hk, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ) q,
    Rat.mul_den_eq_num]
  push_cast
  ring

end Helpers

/-- Let $d \ge 1$ and let $\Lambda$ be a finitely generated subgroup of $\mathrm{SL}_d(\mathbb Q)$.
Suppose that for every prime $p$ there is an integer $b_p \ge 0$ such that $p^{b_p+1}$ divides
none of the denominators of the entries of matrices in $\Lambda$. Denominators are positive and
in lowest terms, with denominator $1$ for zero. Then a single positive integer $D$ makes every
entry of $DA$ an integer for every $A \in \Lambda$.

Source: ATLAS, *Primewise denominator bounds give a common denominator* (statement), citing
[Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press (2015),
arXiv:math/0106063v6 (§16.3, common-denominator argument, pp. 328–329; entry added in
companion PR #61859)][morris2015arithmetic] (not read; unverified). -/
theorem exists_common_denominator_of_primewise_bounds {d : ℕ} (Λ : Subgroup SL(d, ℚ)) :
    1 ≤ d → Λ.FG →
    (∀ p : ℕ, p.Prime →
      ∃ b : ℕ, ∀ A ∈ Λ, ∀ i j : Fin d, ¬ p ^ (b + 1) ∣ (A i j).den) →
    ∃ D : ℕ, 0 < D ∧ ∀ A ∈ Λ, ∀ i j : Fin d, ∃ z : ℤ, (D : ℚ) * A i j = z := by
  classical
  intro _hd hfg hbound
  obtain ⟨S, hS⟩ := hfg
  let M : ℕ := ∏ g ∈ S, ∏ i : Fin d, ∏ j : Fin d, (g.1 i j).den
  have hMpos : 0 < M :=
    Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (g.1 i j).den_pos
  have hden_dvd_M : ∀ g ∈ S, ∀ i j : Fin d, (g.1 i j).den ∣ M := fun g hg i j =>
    (Finset.dvd_prod_of_mem (fun j' : Fin d => (g.1 i j').den) (Finset.mem_univ j)).trans <|
      (Finset.dvd_prod_of_mem (fun i' : Fin d => ∏ j' : Fin d, (g.1 i' j').den)
        (Finset.mem_univ i)).trans <|
        Finset.dvd_prod_of_mem (fun g' : Λ => ∏ i' : Fin d, ∏ j' : Fin d, (g'.1 i' j').den) hg
  have hnot_dvd : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ∀ A ∈ Λ, ∀ i j : Fin d, ¬ p ∣ (A i j).den := by
    intro p hp hpM
    have hle : (⊤ : Subsemigroup Λ) ≤ ((slLocal d p hp).comap Λ.subtype).toSubsemigroup := by
      rw [← hS, Subsemigroup.closure_le]
      intro g hg i j hdvd
      exact hpM (hdvd.trans (hden_dvd_M g hg i j))
    exact fun A hA i j => hle (Subsemigroup.mem_top (⟨A, hA⟩ : Λ)) i j
  choose b hb using fun p : ℕ => fun hp : p.Prime => hbound p hp
  let e : ℕ → ℕ := fun p => if hp : p.Prime then b p hp else 0
  let D : ℕ := ∏ p ∈ M.primeFactors, p ^ e p
  have hDpos : 0 < D :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨D, hDpos, fun A hA i j => exists_int_mul_of_den_dvd ?_⟩
  rw [← Nat.factorization_le_iff_dvd (A i j).den_pos.ne' hDpos.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpM : p ∣ M
    · have hpmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hMpos.ne'⟩
      have hfacD : D.factorization p = e p := by
        have hsum : D.factorization p = ∑ q ∈ M.primeFactors, (q ^ e q).factorization p :=
          Nat.factorization_prod_apply fun q hq =>
            (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _).ne'
        rw [hsum, Finset.sum_eq_single p]
        · rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
        · intro q hq hqp
          rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq),
            Finsupp.single_eq_of_ne hqp.symm]
        · intro hnot
          exact (hnot hpmem).elim
      rw [hfacD]
      simp only [e, dite_eq_left hp]
      by_contra hlt
      push Not at hlt
      have hdvd : p ^ (b p hp + 1) ∣ (A i j).den :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp (A i j).den_pos.ne').mpr hlt
      exact hb p hp A hA i j hdvd
    · have h0 : (A i j).den.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hnot_dvd p hp hpM A hA i j)
      rw [h0]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Matrix.SpecialLinearGroup
