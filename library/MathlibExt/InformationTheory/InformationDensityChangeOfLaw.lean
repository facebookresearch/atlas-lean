/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

namespace InformationTheory

/-- **Conditioning–unconditioning identities for information density.** For a finite joint
law $p$, expectations under the independent product of its marginals restricted to positive
joint-mass pairs equal expectations under $p$ reweighted by $e^{-i(x;y)}$, where on these
pairs $i(x;y)=\ln[p(x,y)/(p_X(x)p_Y(y))]$. The same equality holds in each row of positive
input probability, with $Y$ drawn from its marginal on one side and conditionally on that
input on the other. No full-support assumption is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of 16 August 2024, §18.1, Proposition 18.3, pp. 352–353, (18.3)–(18.4).
The row identity is stated there for nonnegative tests; arbitrary real tests on finite
alphabets are covered here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem informationDensity_change_of_law {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF (X × Y)) (f : X → Y → ℝ) :
    let a := fun x => ((p.map Prod.fst) x).toReal
    let b := fun y => ((p.map Prod.snd) y).toReal
    let q := fun x y => (p (x,y)).toReal
    let w := fun x y => Real.exp (-Real.log (q x y / (a x * b y)))
    (∑ x, ∑ y, if 0 < q x y then a x * b y * f x y else 0) =
      (∑ x, ∑ y, q x y * w x y * f x y) ∧
    ∀ x, 0 < a x → (∑ y, if 0 < q x y then b y * f x y else 0) =
      ∑ y, (q x y / a x) * w x y * f x y := by
  dsimp only
  have hpt (x : X) (y : Y) (h : 0 < (p (x,y)).toReal) :
      Real.exp (-Real.log ((p (x,y)).toReal /
        (((p.map Prod.fst) x).toReal * ((p.map Prod.snd) y).toReal))) =
        (((p.map Prod.fst) x).toReal * ((p.map Prod.snd) y).toReal) / (p (x,y)).toReal := by
    have ha := h.trans_le (toReal_le_map_apply p Prod.fst (x,y))
    have hb := h.trans_le (toReal_le_map_apply p Prod.snd (x,y))
    rw [Real.exp_neg, Real.exp_log (div_pos h (mul_pos ha hb)), inv_div]
  constructor
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [hpt x y h]; field_simp
    · have hz := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
      simp [hz]
  · intro x hx
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [hpt x y h]; field_simp
    · have hz := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
      simp [hz]

end InformationTheory
