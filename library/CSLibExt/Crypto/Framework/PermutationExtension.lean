/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.LazySampling
import Mathlib.Logic.Equiv.Fintype

/-!
# Probability that a random permutation extends a partial assignment

On a finite type of size $N$, a table prescribing values at $k$ distinct inputs has exactly
$(N-k)!$ permutation extensions if its recorded outputs are distinct, and none otherwise. Under
uniform sampling the corresponding probabilities are $1/(N)_k$ and zero, respectively. The empty
table is allowed, even on an empty type.

## References

* Shan Chen and John Steinberger, *Tight Security Bounds for Key-Alternating Ciphers*,
  Advances in Cryptology – EUROCRYPT 2014, LNCS 8441, Springer, 2014, pp. 327–350,
  §4, equation (13), p. 338 (the extension fraction for a partial permutation).
* Lean API: `Equiv.Set.compl` identifies extensions with bijections of the complements.
-/

public section

namespace Cslib.Crypto.Framework.LazySampling

open Finset Cslib.Probability.PMF

open scoped Classical in
/-- **Probability that a random permutation extends a partial assignment.** Let `T` be a table on
a finite type of size $N$ with decidable equality, with $k$ recorded inputs (`T a` is `some` at
exactly $k$ points).
The number of permutations consistent with `T` is at most $N!/(N)_k$ (an exact natural-number
quotient), and their probability under a uniform permutation is at most $1/(N)_k$, where $(N)_k$
is the falling factorial. If `T` is injective on its recorded inputs, the count is
$(N-k)! = N!/(N)_k$ and the probability is $1/(N)_k$. If distinct recorded inputs share an output,
both the count and probability are zero. An empty table has $k=0$ and $(N)_0=1$, including when
$N=0$. See Chen and Steinberger, *Tight Security Bounds for Key-Alternating Ciphers*, §4,
equation (13), p. 338, for the extension fraction in the distinct-output case. -/
theorem permutation_extension_count_and_probability {A : Type*} [Fintype A] [DecidableEq A]
    (T : Table A A) :
    let D : Set A := {a | (T a).isSome}
    let k := Fintype.card D
    let N := Fintype.card A
    let E := consistentSet permEv T
    let p := winProb ((uniformOfFintype (Equiv.Perm A)).map fun π => decide (π ∈ E))
    E.card ≤ N.factorial / N.descFactorial k ∧ p ≤ 1 / (N.descFactorial k : ℝ) ∧
      (Set.InjOn T D → E.card = (N - k).factorial ∧ E.card = N.factorial / N.descFactorial k ∧
        p = 1 / (N.descFactorial k : ℝ)) ∧
      (¬Set.InjOn T D → E.card = 0 ∧ p = 0) := by
  intro D k N E p
  have hk : k ≤ N := Fintype.card_le_of_injective _ (@Subtype.val_injective A (· ∈ D))
  have hpos : 0 < N.descFactorial k := Nat.descFactorial_pos.2 hk
  have hfactor := Nat.factorial_mul_descFactorial hk
  have hquot : (N - k).factorial = N.factorial / N.descFactorial k := by
    rw [← hfactor, Nat.mul_div_cancel _ hpos]
  have hp : p = (E.card : ℝ) / N.factorial := by
    dsimp only [p]
    rw [winProb_map_uniform, Fintype.card_perm]
    simp [N]
  let y (a : D) : A := (T a).get a.property
  have hy (a : D) : some (y a) = T a := Option.some_get _
  have hmem (π : Equiv.Perm A) : π ∈ E ↔ ∀ a : D, π a = y a := by
    change π ∈ consistentSet permEv T ↔ _
    rw [mem_consistentSet]
    constructor
    · intro h a
      exact h a (y a) (hy a).symm
    · intro h a b hab
      have ha : a ∈ D := by change (T a).isSome; simp [hab]
      have hb : y ⟨a, ha⟩ = b := Option.some.inj ((hy ⟨a, ha⟩).trans hab)
      exact (h ⟨a, ha⟩).trans hb
  by_cases hT : Set.InjOn T D
  · have hinj : Function.Injective y := by
      intro a b hab
      apply Subtype.ext
      exact hT a.property b.property ((hy a).symm.trans ((congrArg some hab).trans (hy b)))
    let e := Equiv.ofInjective y hinj
    have hcard : E.card = (N - k).factorial := by
      let ef : (↥E) ≃ {π : Equiv.Perm A // ∀ a : D, π a = y a} :=
        Equiv.subtypeEquivRight hmem
      let ec := Equiv.Set.compl (s := D) (t := Set.range y) e
      let ec' : (Dᶜ : Set A) ≃ ((Set.range y)ᶜ : Set A) := e.toCompl
      rw [← Fintype.card_coe, Fintype.card_congr (ef.trans ec), Fintype.card_equiv ec',
        Fintype.card_compl_set]
    have hratio : p = 1 / (N.descFactorial k : ℝ) := by
      have hne : ((N - k).factorial : ℝ) ≠ 0 := by positivity
      rw [hp, hcard, ← hfactor, Nat.cast_mul, ← div_div, div_self hne]
    exact ⟨(hcard.trans hquot).le, hratio.le, fun _ => ⟨hcard, hcard.trans hquot, hratio⟩,
      fun h => (h hT).elim⟩
  · have hcard : E.card = 0 := by
      apply Finset.card_eq_zero.2
      apply Finset.eq_empty_iff_forall_notMem.2
      intro π hπ
      have hagree := (hmem π).1 hπ
      apply hT
      intro a ha b hb hab
      have hyab : y ⟨a, ha⟩ = y ⟨b, hb⟩ :=
        Option.some.inj ((hy ⟨a, ha⟩).trans (hab.trans (hy ⟨b, hb⟩).symm))
      exact π.injective ((hagree ⟨a, ha⟩).trans (hyab.trans (hagree ⟨b, hb⟩).symm))
    have hp₀ : p = 0 := by rw [hp, hcard, Nat.cast_zero, zero_div]
    exact ⟨hcard ▸ Nat.zero_le _, hp₀ ▸ by positivity, fun h => (hT h).elim,
      fun _ => ⟨hcard, hp₀⟩⟩

end Cslib.Crypto.Framework.LazySampling
