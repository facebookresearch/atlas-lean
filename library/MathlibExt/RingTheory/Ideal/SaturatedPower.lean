/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Saturated powers of an ideal

For ideals `U` and `V` of a commutative ring `C` and a natural number `j`, the `j`th saturated power
`U^j :_C V^∞` of `U` with respect to `V` is the union over `t ≥ 1` of the colon ideals
`U^j :_C V^t = {c ∈ C : c V^t ⊆ U^j}`.

## Main definitions

* `Ideal.saturatedPow U V j`: the `j`th saturated power of `U` with respect to `V`.

## Main results

* `Ideal.monotone_colon_pow`: the colon ideals `U^j :_C V^t` increase with `t`.
* `Ideal.mem_saturatedPow_iff`: an element lies in `U^j :_C V^∞` exactly when it lies in
  `U^j :_C V^t` for some `t ≥ 1`.
* `Ideal.saturatedPow_zero`: for `j = 0` the saturated power is the whole ring.

## References

* [H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for saturated and
  symbolic powers of sums of ideals* (arXiv:2112.09338v1: Definition 1.1, p. 2; proof of
  Proposition 3.1, p. 7)][haBinomialV1], published as [H. T. Hà, A. V. Jayanthan, A. Kumar and
  H. D. Nguyen, *Binomial expansion for saturated and symbolic powers of sums of
  ideals*][ha2023binomial] (not read; unverified).
-/

public section

namespace Ideal

variable {C : Type*} [CommRing C]

/-- **Saturated power of an ideal.** Let `C` be a commutative ring and `U`, `V` ideals of `C`. For
a natural number `j`, the `j`th saturated power of `U` with respect to `V` is the union

`U^j :_C V^∞ = ⋃_{t ≥ 1} {c ∈ C : c V^t ⊆ U^j}`,

where `U^j` and `V^t` are ordinary ideal powers and `U^0 = C`. The sets in the union are the colon
ideals `U^j :_C V^t`, which increase with `t` (`monotone_colon_pow`), and the union is an ideal of
`C` (`mem_saturatedPow_iff`). For `j = 0` it is `C` (`saturatedPow_zero`).

The source defines the saturated power for positive `j`; here `j` is any natural number, a
generalization, with `U^0 = C` as the source uses it in the proof of Proposition 3.1. In Lean the
saturated power is the supremum over `t : ℕ` of the colon ideals
`(U ^ j).colon (V ^ (t + 1))` (`Submodule.colon`), the index `t` standing for the exponent
`t + 1 ≥ 1`.

Source: [H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for saturated
and symbolic powers of sums of ideals* (arXiv:2112.09338v1: Definition 1.1, p. 2, the saturated
power; proof of Proposition 3.1, p. 7, its use for the exponent `0`)][haBinomialV1], published as
[H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for saturated and
symbolic powers of sums of ideals*][ha2023binomial] (not read; unverified). -/
def saturatedPow (U V : Ideal C) (j : ℕ) : Ideal C :=
  ⨆ t : ℕ, (U ^ j).colon ((V ^ (t + 1) : Ideal C) : Set C)

/-- **The colon ideals of a saturated power increase.** Let `C` be a commutative ring, `U` and `V`
ideals of `C` and `j` a natural number. The colon ideals `U^j :_C V^t = {c ∈ C : c V^t ⊆ U^j}`
increase with the natural number `t`. This is a corollary of `Submodule.colon_mono` and
`Ideal.pow_le_pow_right`.

Source: [H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for saturated
and symbolic powers of sums of ideals* (arXiv:2112.09338v1: Definition 1.1, p. 2)][haBinomialV1],
published as [H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for
saturated and symbolic powers of sums of ideals*][ha2023binomial] (not read; unverified), for the
colon ideals; the ATLAS roadmap page *Saturated power of an ideal*, which calls their union
ascending. The monotonicity is derived here. -/
theorem monotone_colon_pow (U V : Ideal C) (j : ℕ) :
    Monotone fun t : ℕ ↦ (U ^ j).colon ((V ^ t : Ideal C) : Set C) :=
  fun _ _ h ↦ Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)

/-- **Membership in a saturated power.** Let `C` be a commutative ring, `U` and `V` ideals of `C`
and `j` a natural number. An element `c ∈ C` lies in the saturated power `U^j :_C V^∞`
(`saturatedPow`) exactly when there is an integer `t ≥ 1` with `c v ∈ U^j` for every `v ∈ V^t`.

Source: [H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for saturated
and symbolic powers of sums of ideals* (arXiv:2112.09338v1: Definition 1.1, p. 2)][haBinomialV1],
published as [H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, *Binomial expansion for
saturated and symbolic powers of sums of ideals*][ha2023binomial] (not read; unverified). -/
theorem mem_saturatedPow_iff {U V : Ideal C} {j : ℕ} {c : C} :
    c ∈ U.saturatedPow V j ↔ ∃ t, 1 ≤ t ∧ ∀ v ∈ V ^ t, c * v ∈ U ^ j := by
  have hdir : Directed (· ≤ ·)
      fun t : ℕ ↦ (U ^ j).colon ((V ^ (t + 1) : Ideal C) : Set C) :=
    ((monotone_colon_pow U V j).comp fun _ _ h ↦ Nat.succ_le_succ h).directed_le
  rw [saturatedPow, Submodule.mem_iSup_of_directed _ hdir]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, Nat.succ_pos t, fun v hv ↦ Submodule.mem_colon.mp ht v hv⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact ⟨s, Submodule.mem_colon.mpr fun v hv ↦ h v hv⟩

/-- **The zeroth saturated power is the whole ring.** Let `C` be a commutative ring and `U`, `V`
ideals of `C`. With `U^0 = C`, the saturated power `U^0 :_C V^∞` (`saturatedPow`) is `C`.

Source: derived here. -/
theorem saturatedPow_zero (U V : Ideal C) : U.saturatedPow V 0 = ⊤ := by
  simp [saturatedPow, Submodule.top_colon]

end Ideal
