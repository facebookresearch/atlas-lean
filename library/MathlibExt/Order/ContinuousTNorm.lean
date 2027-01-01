/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval

/-! # Continuous t-norms that agree with a rescaled product on an initial segment -/

@[expose] public section

namespace WantedExt.Logic.FuzzyDescriptionLogicWanted

/-- A continuous t-norm is a jointly continuous binary operation on the real interval [0,1] that is
associative, commutative, monotone in both arguments, and has 1 as its unit. -/
structure ContinuousTNorm where
  tensor : unitInterval → unitInterval → unitInterval
  associative : ∀ x y z, tensor (tensor x y) z = tensor x (tensor y z)
  commutative : ∀ x y, tensor x y = tensor y x
  monotone : ∀ x x' y y', x ≤ x' → y ≤ y' → tensor x y ≤ tensor x' y'
  unit : ∀ x, tensor x 1 = x
  continuous : Continuous (Function.uncurry tensor)

namespace ContinuousTNorm

/-- **The product t-norm.** Ordinary real multiplication restricted to $[0,1]$ is a
continuous t-norm.

Source: [F. Baader and R. Peñaloza, *On the undecidability of fuzzy description logics with GCIs
and product t-norm* (FroCoS 2011, §2, Table 1, authors' copy p. 5)][baaderPenaloza2011fuzzy]. -/
noncomputable def product : ContinuousTNorm where
  tensor := (· * ·)
  associative := mul_assoc
  commutative := mul_comm
  monotone := fun _ _ _ _ hx hy ↦
    mul_le_mul hx hy (by exact bot_le) (by exact bot_le)
  unit := mul_one
  continuous := by
    change Continuous (fun p : unitInterval × unitInterval ↦ p.1 * p.2)
    apply Continuous.subtype_mk
    change Continuous (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * (p.2 : ℝ))
    fun_prop

/-- **Rescaled product on an initial segment.** For a continuous t-norm $T$ and $q\in[0,1]$,
require $0<q$ and $T(x,y)=xy/q$ for all $x,y\in[0,q]$. This is the working local condition
provided by the first conclusion of Lemma 3 for a t-norm that $q$-starts with product. It
does not assert the existence of an ordered-sum decomposition as in Definition 2.

Source: [F. Baader and R. Peñaloza, *On the undecidability of fuzzy description logics with GCIs
and product t-norm* (FroCoS 2011, §2, Definition 2 and Lemma 3,
authors' copy p. 6)][baaderPenaloza2011fuzzy]. -/
def HasProductOnInitialSegment (T : ContinuousTNorm) (q : unitInterval) : Prop :=
  0 < q ∧ ∀ x y : unitInterval, x ≤ q → y ≤ q →
    ((T.tensor x y : unitInterval) : ℝ) = (x : ℝ) * (y : ℝ) / (q : ℝ)

/-- **Rescaled multiplication on the initial segment.** If a t-norm has the product formula
on $[0,q]$ for positive $q$, its value on each pair in that segment is $xy/q$.

Source: [F. Baader and R. Peñaloza, *On the undecidability of fuzzy description logics with GCIs
and product t-norm* (FroCoS 2011, §2, Lemma 3, first conclusion,
authors' copy p. 6)][baaderPenaloza2011fuzzy]. -/
theorem HasProductOnInitialSegment.tensor_eq {T : ContinuousTNorm} {q x y : unitInterval}
    (h : T.HasProductOnInitialSegment q) (hx : x ≤ q) (hy : y ≤ q) :
    ((T.tensor x y : unitInterval) : ℝ) = (x : ℝ) * (y : ℝ) / (q : ℝ) :=
  h.2 x y hx hy

/-- **The product t-norm satisfies the initial-segment formula at one.** At $q=1$ the rescaled
product formula on $[0,q]$ is ordinary multiplication on the whole unit interval.

Source: [F. Baader and R. Peñaloza, *On the undecidability of fuzzy description logics with GCIs
and product t-norm* (FroCoS 2011, §2, Table 1 and the first formula of Lemma 3,
authors' copy pp. 5–6)][baaderPenaloza2011fuzzy]. -/
theorem product_hasProductOnInitialSegment_one : product.HasProductOnInitialSegment 1 := by
  refine ⟨zero_lt_one, fun x y _ _ ↦ ?_⟩
  change (x : ℝ) * (y : ℝ) = (x : ℝ) * (y : ℝ) / 1
  exact (div_one _).symm

end ContinuousTNorm

end WantedExt.Logic.FuzzyDescriptionLogicWanted
