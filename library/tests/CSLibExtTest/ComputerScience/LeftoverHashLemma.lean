/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LeftoverHashLemma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Leftover hash lemma tests

The tests apply `Cslib.Crypto.LeftoverHash.leftoverHash` to an injective hash on two points
and a source with masses `3 / 4` and `1 / 4`. The one-source and two-source bounds are below
one. The empty-source test also checks the case where the vulnerability hypothesis is vacuous.

## Main results

- `CSLibExtTest.ComputerScience.LeftoverHashLemma.oneSource`: the single-source bound.
- `CSLibExtTest.ComputerScience.LeftoverHashLemma.twoSources`: the product-source bound.
- `CSLibExtTest.ComputerScience.LeftoverHashLemma.noSources`: the empty-source bound.

D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 8.10.4, Theorem 8.11 (numbered the same in version 0.4, 2017, Section 8.10.4).
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.LeftoverHashLemma

open Cslib.Crypto.BoundedUniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF ENNReal

private noncomputable def source : PMF (Fin 2) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (if s = 0 then 3 / 4 else 1 / 4)) (by
    rw [Fin.sum_univ_two]
    change ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def joint (m : ℕ) : PMF (Fin m → Fin 2) :=
  PMF.ofFintype (fun s => ∏ i, source (s i)) (by
    rw [← Fintype.prod_sum]
    have h : ∑ s, source s = 1 := by simpa only [tsum_fintype] using source.tsum_coe
    simp only [h, Finset.prod_const_one])

private theorem source_bound : vulnerability source ≤ (3 / 4 : ℝ) := by
  unfold vulnerability
  apply Finset.sup'_le
  intro s _
  fin_cases s <;> norm_num [source, PMF.ofFintype_apply]

private theorem hash_bound : IsBoundedUniversal (fun (_ : Fin 2) (s : Fin 2) => s)
    ((1 + (-1 : ℝ)) / Fintype.card (Fin 2)) := by
  refine ⟨inferInstance, by norm_num, ?_⟩
  intro x y hxy
  simp [collisionProbability, hxy]

/-- `CSLibExtTest.ComputerScience.LeftoverHashLemma.oneSource` applies the theorem to a biased
source on two points, with a bound strictly below one. -/
private theorem oneSource :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun k =>
      (joint 1).map fun s => (k, fun i => s i))
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × (Fin 1 → Fin 2))) ≤
      1 / 2 * Real.sqrt (1 / 2) := by
  have h := Cslib.Crypto.LeftoverHash.leftoverHash
    (fun (_ : Fin 2) (s : Fin 2) => s) (-1) (3 / 4) hash_bound
    (fun _ : Fin 1 => source) (fun _ => source_bound) (joint 1)
    (fun _ => PMF.ofFintype_apply _ _)
  convert h using 1
  norm_num

/-- `CSLibExtTest.ComputerScience.LeftoverHashLemma.twoSources` applies the theorem to two
independent biased sources sharing a two-point key, with a bound strictly below one. -/
private theorem twoSources :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun k =>
      (joint 2).map fun s => (k, fun i => s i))
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × (Fin 2 → Fin 2))) ≤
      Real.sqrt (1 / 2) := by
  have h := Cslib.Crypto.LeftoverHash.leftoverHash
    (fun (_ : Fin 2) (s : Fin 2) => s) (-1) (3 / 4) hash_bound
    (fun _ : Fin 2 => source) (fun _ => source_bound) (joint 2)
    (fun _ => PMF.ofFintype_apply _ _)
  convert h using 1
  norm_num

/-- `CSLibExtTest.ComputerScience.LeftoverHashLemma.noSources` checks that no source bound is
needed when there are no sources, even when the square-root argument is negative. -/
private theorem noSources :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2)).bind fun k =>
      (joint 0).map fun s => (k, fun i => s i))
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × (Fin 0 → Fin 2))) ≤ 0 := by
  have h := Cslib.Crypto.LeftoverHash.leftoverHash
    (fun (_ : Fin 2) (s : Fin 2) => s) (-1) (-3) hash_bound
    (fun _ : Fin 0 => source) (fun i => Fin.elim0 i) (joint 0)
    (fun _ => PMF.ofFintype_apply _ _)
  simpa using h

end CSLibExtTest.ComputerScience.LeftoverHashLemma

end
