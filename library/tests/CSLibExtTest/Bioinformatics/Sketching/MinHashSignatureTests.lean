/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.MinHashSignature
public meta import CSLibExt.Bioinformatics.Sketching.MinHashSignature
import Mathlib.Tactic.NormNum

/-!
# Min-hash signature tests

Executed fixtures: the min-hash `h_π(Q)` is the element of `Q` with the least image under `π`.
By enumeration of all tuples of permutations, the number of tuples under which the signatures of
`Q` and `Q'` agree in exactly `k` coordinates is the binomial count
`N^s · C(s, k) J^k (1 - J)^(s - k)` for the `N` permutations of the universe: on `Fin 3`
(`N = 6`) with `J = 1/3` and `s = 2, 3`, and on `Fin 4` (`N = 24`) with `J = 1/2` and `s = 2`.
Instances: on the product space of two independent uniform permutations of `Fin 3`, the law
`Bin(2, 1/3)` gives exactly one agreement probability `4/9`, as the enumeration does
(`16` of the `36` pairs); and the theorem applies to `q`-grams over a four-letter alphabet,
ordered lexicographically.
-/

namespace Cslib.Bioinformatics.Sketching.MinHash

open Finset MeasureTheory ProbabilityTheory

/-! ### The min-hash of a set -/

-- `swap 0 2` sends `0 ↦ 2`, `1 ↦ 1`, `2 ↦ 0`.
#guard minHashElem (Equiv.swap 0 2) ({0, 1} : Finset (Fin 3)) ⟨0, by decide⟩ = 1
#guard minHashElem (Equiv.swap 0 2) ({1, 2} : Finset (Fin 3)) ⟨1, by decide⟩ = 2
#guard minHashElem (Equiv.swap 0 2) ({0, 1, 2} : Finset (Fin 3)) ⟨0, by decide⟩ = 2
#guard minHashElem 1 ({1, 2} : Finset (Fin 3)) ⟨1, by decide⟩ = 1
#guard minHashElem (Equiv.swap 0 2) ({0} : Finset (Fin 3)) ⟨0, by decide⟩ = 0

/-! ### The number of agreeing coordinates, by enumeration -/

/-- The number of `s`-tuples of permutations of `Fin 3` under which the signatures of `{0, 1}` and
`{1, 2}` (Jaccard coefficient `1/3`) agree in exactly `k` coordinates. -/
def agreements₃ (s k : ℕ) : ℕ :=
  #{π : Fin s → Equiv.Perm (Fin 3) |
    signatureAgreements π (Q := {0, 1}) (Q' := {1, 2}) ⟨0, by decide⟩ ⟨1, by decide⟩ = k}

-- `s = 2`: `36 · (4/9, 4/9, 1/9)`.
#guard agreements₃ 2 0 = 16
#guard agreements₃ 2 1 = 16
#guard agreements₃ 2 2 = 4
-- `s = 3`: `216 · (8/27, 12/27, 6/27, 1/27)`.
#guard agreements₃ 3 0 = 64
#guard agreements₃ 3 1 = 96
#guard agreements₃ 3 2 = 48
#guard agreements₃ 3 3 = 8

/-- The number of pairs of permutations of `Fin 4` under which the signatures of `{0, 1, 2}` and
`{1, 2, 3}` (Jaccard coefficient `1/2`) agree in exactly `k` coordinates. -/
def agreements₄ (k : ℕ) : ℕ :=
  #{π : Fin 2 → Equiv.Perm (Fin 4) |
    signatureAgreements π (Q := {0, 1, 2}) (Q' := {1, 2, 3}) ⟨0, by decide⟩ ⟨1, by decide⟩ = k}

-- `576 · (1/4, 1/2, 1/4)`.
#guard agreements₄ 0 = 144
#guard agreements₄ 1 = 288
#guard agreements₄ 2 = 144

/-! ### The binomial law on a product space -/

section Probability

/-- The discrete measurable structure on the permutations of `Fin 3`. -/
local instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

local instance : MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

-- Two independent uniform permutations of `Fin 3`, the coordinates of the product space: the
-- signatures of `{0, 1}` and `{1, 2}` agree in exactly one coordinate with probability
-- `Bin(2, 1/3){1} = 2 · (1/3) · (2/3) = 4/9`.
example :
    (Measure.pi fun _ : Fin 2 => uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))).real
      {ω | signatureAgreements ω (Q := {0, 1}) (Q' := {1, 2}) ⟨0, by decide⟩ ⟨1, by decide⟩ = 1} =
      4 / 9 := by
  have hJ : ((⟨1 / 3, by norm_num, by norm_num⟩ : unitInterval) : ℝ) =
      (({0, 1} ∩ {1, 2} : Finset (Fin 3)).card : ℝ) / ({0, 1} ∪ {1, 2} : Finset (Fin 3)).card := by
    rw [show ({0, 1} ∩ {1, 2} : Finset (Fin 3)).card = 1 by decide,
      show ({0, 1} ∪ {1, 2} : Finset (Fin 3)).card = 3 by decide]
    norm_num
  have hlaw := (hasLaw_signatureAgreements_binomial
    (π := fun r (ω : Fin 2 → Equiv.Perm (Fin 3)) => ω r)
    (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id)
    (fun r => (measurePreserving_eval
      (fun _ : Fin 2 => uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))) r).hasLaw)
    ⟨0, by decide⟩ ⟨1, by decide⟩ hJ).1
  rw [hlaw.measureReal_eq (p := (· = 1)) .of_discrete, Set.ofPred_eq_eq_singleton,
    binomial_real_singleton]
  norm_num

end Probability

/-! ### The page's universe: `q`-grams over a four-letter alphabet -/

-- `Σ = {A, C, G, T}` coded as `Fin 4`, and `Σ^q` ordered lexicographically.
example (q : ℕ) [MeasurableSpace (Equiv.Perm (Lex (Fin q → Fin 4)))]
    [MeasurableSingletonClass (Equiv.Perm (Lex (Fin q → Fin 4)))]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ}
    {π : Fin s → Ω → Equiv.Perm (Lex (Fin q → Fin 4))} (hindep : iIndepFun π P)
    (hunif : ∀ r, HasLaw (π r) (uniformOn Set.univ) P)
    {Q Q' : Finset (Lex (Fin q → Fin 4))} (hQ : Q.Nonempty) (hQ' : Q'.Nonempty)
    {J : unitInterval} (hJ : (J : ℝ) = ((Q ∩ Q').card : ℝ) / (Q ∪ Q').card) (hs : 0 < s) :
    HasLaw (fun ω => signatureAgreements (fun r => π r ω) hQ hQ') (binomial s J) P ∧
      ∫ ω, (signatureAgreements (fun r => π r ω) hQ hQ' : ℝ) / s ∂P = (J : ℝ) ∧
      Var[fun ω => (signatureAgreements (fun r => π r ω) hQ hQ' : ℝ) / s; P] =
        (J : ℝ) * (1 - (J : ℝ)) / s :=
  have h := hasLaw_signatureAgreements_binomial hindep hunif hQ hQ' hJ
  ⟨h.1, h.2 hs⟩

end Cslib.Bioinformatics.Sketching.MinHash
