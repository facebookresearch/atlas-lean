/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
import CSLibExt.Crypto.Framework.RewindingBoundedAtoms
import Mathlib.Probability.ProbabilityMassFunction.Integrals


/-!
# Rewinding bounds for discrete state and answer laws

`sq_sub_mul_le_winProb_rewind` proves both
rewinding bounds for arbitrary PMF state and answer laws and a finite, state-dependent
challenge law whose atoms have real mass at most `κ`. The proof maps independent answers
to their success bits using the private helper `winProb_and` and applies the measure-theoretic
bounded-atom bound to the PMF's measure with the discrete measurable structure.

## Main results

* `sq_sub_mul_le_winProb_rewind`:
  `ε ^ 2 - κ * ε ≤ δ` and `ε ≤ κ + Real.sqrt δ`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  §19.1, Lemma 19.2 and Exercise 19.5(a), extended to state-dependent challenge laws by the
  bounded-atom conditioning argument.
-/

public section

namespace WantedExt.Probability.RewindingBoundedAtoms

open Cslib.Crypto.Framework MeasureTheory

private theorem winProb_and {α β : Type*} (p : PMF α) (q : PMF β)
    (f : α → Bool) (g : β → Bool) (b : Bool) :
    winProb (p.bind fun a => q.map fun a' => f a && g a' && b) =
      if b then winProb (p.map f) * winProb (q.map g) else 0 := by
  have hmap : (p.bind fun a => q.map fun a' => f a && g a' && b) =
      (p.map f).bind fun x => (q.map g).map fun y => x && y && b := by
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hmap, winProb, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_mul, winProb]

/-- **Rewinding bound for PMF state and answer laws with bounded challenge atoms.** The first stage
samples a shared state from `X`, the challenge has the state-dependent law `C s`, and the second
stage samples an answer from `answer s t`. A run succeeds when `ok s t a` is true. If every atom of
`C s` has mass at most `κ` for each state, the one-run success probability `ε` and the probability
`δ` of two successful runs with distinct challenges satisfy `ε ^ 2 - κ * ε ≤ δ` and
`ε ≤ κ + Real.sqrt δ`. The two runs are independent conditional on the shared state; each samples
its own challenge and a fresh answer conditional on that challenge.

For uniform challenges, `κ = 1 / Fintype.card T` gives `ε ^ 2 - ε / Fintype.card T ≤ δ`.
As in the discrete framework, the state and answer laws are arbitrary `PMF`s; only the
challenge type is required to be finite.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
§19.1, Lemma 19.2 and Exercise 19.5(a), extended to state-dependent challenge laws by the
bounded-atom conditioning argument. The uniform deterministic case is
`Cslib.Crypto.Framework.sq_sub_div_card_le_winProb_rewind`. -/
public theorem sq_sub_mul_le_winProb_rewind {S T A : Type*} [Fintype T] [DecidableEq T]
    (X : PMF S) (C : S → PMF T) (answer : S → T → PMF A) (ok : S → T → A → Bool)
    (κ : ℝ) (hκ : ∀ s t, (C s t).toReal ≤ κ) :
    let ε := winProb (X.bind fun s => (C s).bind fun t => (answer s t).map (ok s t))
    let δ := winProb (X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
      (answer s t).bind fun a => (answer s t').map fun a' =>
        ok s t a && ok s t' a' && decide (t ≠ t'))
    ε ^ 2 - κ * ε ≤ δ ∧ ε ≤ κ + Real.sqrt δ := by
  let : MeasurableSpace S := ⊤
  let G (s : S) (t : T) := (answer s t).map (ok s t)
  have hmean (F : S → PMF Bool) :
      (∫ s, winProb (F s) ∂X.toMeasure) = winProb (X.bind F) := by
    have hi : Integrable (fun s => winProb (F s)) X.toMeasure :=
      Integrable.of_mem_Icc 0 1 (measurable_from_top.aemeasurable)
        (Filter.Eventually.of_forall fun s => ⟨winProb_nonneg _, winProb_le_one _⟩)
    rw [PMF.integral_eq_tsum X _ hi, winProb_bind]
    rfl
  have hpair (s : S) :
      winProb ((C s).bind fun t => (C s).bind fun t' =>
        (answer s t).bind fun a => (answer s t').map fun a' =>
          ok s t a && ok s t' a' && decide (t ≠ t')) =
        ∑ t, ∑ t' ∈ Finset.univ.erase t,
          ((C s t).toReal * winProb (G s t)) *
            ((C s t').toReal * winProb (G s t')) := by
    rw [winProb_bind, tsum_fintype]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [winProb_bind, tsum_fintype]
    simp_rw [winProb_and]
    rw [Finset.mul_sum]
    rw [← Finset.sum_erase (s := Finset.univ)
      (a := t) (f := fun t' => (C s t).toReal *
        ((C s t').toReal * if decide (t ≠ t') then
          winProb (G s t) * winProb (G s t') else 0)) (by simp)]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    have hne : t ≠ t' := Ne.symm (Finset.mem_erase.mp ht').1
    simp [hne, G]
    ring
  have h := sq_sub_mul_le_winProb_rewind_of_atom_le X.toMeasure C G κ
    (fun _ => measurable_from_top) (fun _ => measurable_from_top)
    (Filter.Eventually.of_forall hκ)
  dsimp only at h ⊢
  have he (s : S) : (∑ t, (C s t).toReal * winProb (G s t)) =
      winProb ((C s).bind fun t => G s t) := by
    rw [winProb_bind, tsum_fintype]
  simp_rw [he, ← hpair] at h
  simpa only [hmean, G] using h

end WantedExt.Probability.RewindingBoundedAtoms
