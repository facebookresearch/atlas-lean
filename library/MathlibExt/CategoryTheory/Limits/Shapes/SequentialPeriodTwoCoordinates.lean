/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoModules
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public meta import Mathlib.Tactic

/-!
# Actual coordinates and period two of triangular inverse limits

The second coordinate of a coherent middle element is constant. The first
coordinate satisfies \(a_n=t(a_{n+1})+w_n(c)\). The difference
\(a_n-a_{n+2}\) is therefore a coherent element of the original homogeneous
left tower.

When the actual left limit is zero, this difference vanishes. Every middle
limit element is then genuinely two-periodic; no expected period relation or
limit-model isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodTwo

variable {R : Type uR} [Ring R]

/-- **Actual first coordinate of a limit element.** For the original
\(M,N,t,w_0,w_1\) tower, compose its chosen limit leg at \(n\) with the
actual projection \(M\times N\to M\).

Source: derived here. -/
def firstCoordinate (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) : limit (tower M N t w₀ w₁) ⟶ M :=
  limit.π (tower M N t w₀ w₁) (op n) ≫ first M N

/-- **Actual second coordinate.** Compose the same chosen middle-limit
leg with \(M\times N\to N\), retaining the original limit object.

Source: derived here. -/
def secondCoordinate (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) : limit (tower M N t w₀ w₁) ⟶ N :=
  limit.π (tower M N t w₀ w₁) (op n) ≫ second M N

/-- **Original triangular recurrence.** For every actual middle-limit
element \(x\), its coordinates satisfy
\(a_n=t(a_{n+1})+w_{n\bmod2}(c_{n+1})\), by the native successor limit square.

Source: derived here. -/
theorem firstCoordinate_recurrence (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) (x : limit (tower M N t w₀ w₁)) :
    (firstCoordinate M N t w₀ w₁ n).hom x =
      t.hom ((firstCoordinate M N t w₀ w₁ (n + 1)).hom x) +
        (word w₀ w₁ n).hom ((secondCoordinate M N t w₀ w₁ (n + 1)).hom x) := by
  have hw := limit.w (tower M N t w₀ w₁) (homOfLE (Nat.le_succ n)).op
  rw [tower_step] at hw
  have hv := congrArg
    (fun f : limit (tower M N t w₀ w₁) ⟶ middle M N => f.hom x) hw
  change (t.hom ((limit.π (tower M N t w₀ w₁) (op (n + 1))).hom x).1 +
    (word w₀ w₁ n).hom ((limit.π (tower M N t w₀ w₁) (op (n + 1))).hom x).2,
      ((limit.π (tower M N t w₀ w₁) (op (n + 1))).hom x).2) =
    (limit.π (tower M N t w₀ w₁) (op n)).hom x at hv
  exact (congrArg Prod.fst hv).symm

/-- **Second-coordinate successor coherence.** For the same actual
\(x\), its second coordinate is unchanged by each successor bond.

Source: derived here. -/
theorem secondCoordinate_recurrence (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) (x : limit (tower M N t w₀ w₁)) :
    (secondCoordinate M N t w₀ w₁ n).hom x =
      (secondCoordinate M N t w₀ w₁ (n + 1)).hom x := by
  have hw := limit.w (tower M N t w₀ w₁) (homOfLE (Nat.le_succ n)).op
  rw [tower_step] at hw
  have hv := congrArg
    (fun f : limit (tower M N t w₀ w₁) ⟶ middle M N => f.hom x) hw
  exact (congrArg Prod.snd hv).symm

/-- **The actual second coordinate is constant.** For all \(n\), the
second coordinate of the original middle-limit element equals its index-zero
coordinate. This follows from successor coherence, not an imposed outcome.

Source: derived here. -/
theorem secondCoordinate_constant (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) (x : limit (tower M N t w₀ w₁)) :
    (secondCoordinate M N t w₀ w₁ n).hom x =
      (secondCoordinate M N t w₀ w₁ 0).hom x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (secondCoordinate_recurrence M N t w₀ w₁ n x).symm.trans ih

/-- **The actual two-step first-coordinate difference.** At index \(n\),
subtract the first-coordinate leg at \(n+2\) from the leg at \(n\).
This is an original linear map from the middle limit to \(M\).

Source: derived here. -/
def firstDifference (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) : limit (tower M N t w₀ w₁) ⟶ M :=
  firstCoordinate M N t w₀ w₁ n - firstCoordinate M N t w₀ w₁ (n + 2)

/-- **The difference obeys the homogeneous left recurrence.** For the
actual \(x\), \(a_n-a_{n+2}=t(a_{n+1}-a_{n+3})\). Word periodicity and
constancy of the second coordinate cancel the two inhomogeneous terms.

Source: derived here. -/
theorem firstDifference_recurrence (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) (x : limit (tower M N t w₀ w₁)) :
    (firstDifference M N t w₀ w₁ n).hom x =
      t.hom ((firstDifference M N t w₀ w₁ (n + 1)).hom x) := by
  change (firstCoordinate M N t w₀ w₁ n).hom x -
    (firstCoordinate M N t w₀ w₁ (n + 2)).hom x =
    t.hom ((firstCoordinate M N t w₀ w₁ (n + 1)).hom x -
      (firstCoordinate M N t w₀ w₁ (n + 3)).hom x)
  rw [firstCoordinate_recurrence M N t w₀ w₁ n x,
    firstCoordinate_recurrence M N t w₀ w₁ (n + 2) x,
    secondCoordinate_constant M N t w₀ w₁ (n + 1) x,
    secondCoordinate_constant M N t w₀ w₁ (n + 3) x,
    word_add_two, map_sub]
  abel

/-- **The difference gives an actual left product map.** Assemble the
first differences into the countable product of the original homogeneous left
tower, keeping the actual middle limit as the test object.

Source: derived here. -/
def differenceProduct (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    limit (tower M N t w₀ w₁) ⟶ sequentialProduct (leftTower M t) :=
  Pi.lift (firstDifference M N t w₀ w₁)

/-- **Projection of the difference product.** At \(n\), the assembled
map has exactly the original first-coordinate difference \(a_n-a_{n+2}\).

Source: derived here. -/
@[reassoc]
theorem differenceProduct_π (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) :
    differenceProduct M N t w₀ w₁ ≫ Pi.π (fun _ : ℕ => M) n =
      firstDifference M N t w₀ w₁ n :=
  Pi.lift_comp_π _ n

/-- **The difference product is coherent.** Its original signed
sequential difference is zero, because each component obeys the homogeneous
left recurrence. No zero-left-limit hypothesis is used for this step.

Source: derived here. -/
theorem differenceProduct_difference (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) :
    differenceProduct M N t w₀ w₁ ≫ sequentialDifference (leftTower M t) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    ← Category.assoc, differenceProduct_π, differenceProduct_π, leftTower_step, zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (firstDifference M N t w₀ w₁ n).hom x -
    t.hom ((firstDifference M N t w₀ w₁ (n + 1)).hom x) = 0
  rw [firstDifference_recurrence, sub_self]

/-- **Zero left limit kills the actual difference product.** If the
chosen homogeneous left limit is zero, the coherent difference product
factors through that zero object and therefore vanishes.

Source: derived here. -/
theorem differenceProduct_zero (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) :
    differenceProduct M N t w₀ w₁ = 0 := by
  let k := (sequentialLimitShortComplex_exact (leftTower M t)).lift
    (differenceProduct M N t w₀ w₁) (differenceProduct_difference M N t w₀ w₁)
  have hk : k = 0 := hleft.eq_zero_of_tgt k
  have he : k ≫ sequentialLimitToProduct (leftTower M t) =
      differenceProduct M N t w₀ w₁ :=
    (sequentialLimitShortComplex_exact (leftTower M t)).lift_f _ _
  rw [hk, zero_comp] at he
  exact he.symm

/-- **Actual first-coordinate period two.** Under the explicit zero
left-limit hypothesis, every first-coordinate leg agrees with its two-step
shift, for every actual middle-limit element.

Source: derived here. -/
theorem firstCoordinate_periodic (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) (n : ℕ)
    (x : limit (tower M N t w₀ w₁)) :
    (firstCoordinate M N t w₀ w₁ n).hom x =
      (firstCoordinate M N t w₀ w₁ (n + 2)).hom x := by
  have hd : firstDifference M N t w₀ w₁ n = 0 := by
    rw [← differenceProduct_π M N t w₀ w₁ n,
      differenceProduct_zero M N t w₀ w₁ hleft, zero_comp]
  have hv := congrArg (fun f : limit (tower M N t w₀ w₁) ⟶ M => f.hom x) hd
  change (firstCoordinate M N t w₀ w₁ n).hom x -
    (firstCoordinate M N t w₀ w₁ (n + 2)).hom x = 0 at hv
  exact sub_eq_zero.mp hv

/-- **Actual middle-limit leg period two.** Under the same zero-left
hypothesis, the two actual middle-limit legs at \(n\) and \(n+2\) are equal
as linear maps, with both coordinates retained.

Source: derived here. -/
theorem limit_leg_periodic (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) (n : ℕ) :
    limit.π (tower M N t w₀ w₁) (op n) =
      limit.π (tower M N t w₀ w₁) (op (n + 2)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact firstCoordinate_periodic M N t w₀ w₁ hleft n x
  · exact (secondCoordinate_constant M N t w₀ w₁ n x).trans
      (secondCoordinate_constant M N t w₀ w₁ (n + 2) x).symm

end CategoryTheory.Limits.PeriodTwo
