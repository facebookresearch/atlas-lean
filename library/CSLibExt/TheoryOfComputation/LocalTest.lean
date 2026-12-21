/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import CSLibExt.Complexity.PCP.LocalTest

/-!
# Local test identities

`LocalTestWanted.local_test_wanted` relates uniform acceptance to counting seeds,
computes trace length and seed entropy, and identifies the BLR acceptance probability.
-/

@[expose] public section

namespace LocalTestWanted

open scoped BigOperators

/-- For a binary proof `π` on the `n`-dimensional sign cube, the seed is a pair `(x, y)`.
Query `x`, `y` and their coordinatewise product `x y`. With `s(true) = 1` and `s(false) = -1`,
accept exactly when `s(π(x)) s(π(y)) = s(π(x y))`. -/
noncomputable def blrLocalTest (n : ℕ) :
    LocalTest (BooleanCube.BoolCube n) Bool
      (BooleanCube.BoolCube n × BooleanCube.BoolCube n) (Fin 3) where
  query := fun ri => if ri.2 = 0 then ri.1.1 else if ri.2 = 1 then ri.1.2
    else BooleanCube.cubeMul ri.1.1 ri.1.2
  decision := fun _ a => decide
    (BooleanCube.cubeVal (a 0) * BooleanCube.cubeVal (a 1) = BooleanCube.cubeVal (a 2))

section Helpers

open MeasureTheory

variable {P Γ R Q : Type*} [Fintype R] [Nonempty R]

private theorem acceptance_eq (T : LocalTest P Γ R Q) (π : P → Γ) :
    T.acceptanceProb π =
      (∑ r : R, if T.decision r (fun i => π (T.query (r, i))) then (1 : ℝ) else 0) /
        Fintype.card R := by
  let : MeasurableSpace R := ⊤
  let : MeasurableSingletonClass R := ⟨fun _ => trivial⟩
  unfold LocalTest.acceptanceProb
  rw [Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_univ, Finset.sum_boole]
  congr 3
  ext r
  simp only [Finset.mem_filter]
  rfl

private theorem seed_information (R : Type*) [Fintype R] [Nonempty R] :
    uniformSeedInformation R = Real.logb 2 (Fintype.card R) := by
  let : MeasurableSpace R := ⊤
  let : MeasurableSingletonClass R := ⟨fun _ => trivial⟩
  have h : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformSeedInformation, Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ _), Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.logb_inv, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul, neg_neg]

end Helpers

/-- **Local test identities.** For finite proof positions and alphabet, and finite nonempty
seed and query spaces, a test passes on a seed exactly when its decision rule accepts the
indexed proof answers. Its uniform acceptance probability is the fraction of accepting seeds.
The query trace has `|Q|` entries, counting repeated positions. The Shannon entropy of the
uniform seed is `log₂ |R|` bits. The acceptance probability of `blrLocalTest` equals the BLR
acceptance probability `BooleanCube.blrAcceptProb` of the proof with Boolean outputs converted
by `BooleanCube.cubeVal`.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009; I. Dinur, "The PCP Theorem by Gap Amplification", *Journal of the ACM*
54(3), 2007. -/
public theorem local_test_wanted :
    (∀ {P Γ R Q : Type*} [Fintype P] [Fintype Γ] [Fintype R] [Nonempty R]
      [Fintype Q] [Nonempty Q] (T : LocalTest P Γ R Q) (π : P → Γ),
      (∀ r, T.passes π r ↔ T.decision r (fun i => π (T.query (r, i))) = true) ∧
      T.acceptanceProb π =
        (∑ r : R, if T.decision r (fun i => π (T.query (r, i))) then (1 : ℝ) else 0) /
          Fintype.card R ∧
      (∀ r, (T.queryTrace r).length = Fintype.card Q) ∧
      uniformSeedInformation R = Real.logb 2 (Fintype.card R)) ∧
    (∀ (n : ℕ) (π : BooleanCube.BoolCube n → Bool),
      (blrLocalTest n).acceptanceProb π =
        BooleanCube.blrAcceptProb (fun x => BooleanCube.cubeVal (π x)))
    := by
  constructor
  · intro P Γ R Q _ _ _ _ _ _ T π
    exact ⟨fun _ => Iff.rfl, acceptance_eq T π, fun _ => List.length_ofFn, seed_information R⟩
  · intro n π
    rw [acceptance_eq, ← Fintype.expect_eq_sum_div_card, ← Finset.univ_product_univ,
      Finset.expect_product]
    simp [blrLocalTest, BooleanCube.blrAcceptProb]

end LocalTestWanted
