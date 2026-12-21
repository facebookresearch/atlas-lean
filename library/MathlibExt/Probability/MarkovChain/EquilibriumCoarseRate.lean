/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # Equilibrium-weighted rates between finite sets

The source and target may be indexed by different types. Normalization is always on
the source. For a constant rate between matching indices only, the rate between sets is
determined by their overlap, with no disjointness or partition assumption.
-/

@[expose] public section

namespace FiniteKinetics

variable {X Y X' Y' : Type*}

/-- For a real weight `w` on `X` and a finite set `s`, the conditional weight of `x` is
`w x / (∑ i ∈ s, w i)` on `s` and zero off `s`. A zero total gives zero everywhere;
for nonnegative weights with positive total this is a probability distribution.

Sources: Kühnl, Stadler and Will, *Tractable RNA–ligand interaction kinetics* (2017),
Methods, conditional microstate probability; generalized here to arbitrary real weights. -/
noncomputable def conditionalWeight (w : X → ℝ) (s : Finset X) (x : X) : ℝ := by
  classical
  exact if x ∈ s then w x / ∑ i ∈ s, w i else 0

/-- For real weights `w` on `X`, rates `k : X → Y → ℝ` and finite sets `s, t`,
the coarse rate is the sum over `x ∈ s` of its conditional weight in `s` times
`∑ y ∈ t, k x y`. It is zero when the source has total weight zero or the target is empty.

Sources: Kühnl, Stadler and Will, *Tractable RNA–ligand interaction kinetics* (2017),
Methods, definition of macrorate; the weighted sum here also admits signed inputs. -/
noncomputable def coarseRate (w : X → ℝ) (k : X → Y → ℝ) (s : Finset X) (t : Finset Y) : ℝ :=
  ∑ x ∈ s, conditionalWeight w s x * ∑ y ∈ t, k x y

/-- For any embedding `e : X ↪ X'`, weights `w` on `X'`, finite `s` and `x : X`,
the conditional weight of `e x` in `s.map e` equals that of `x` under `w ∘ e` in `s`,
including off the set and at zero total weight.

Sources: Derived here by reindexing the conditional probability in Kühnl, Stadler and Will,
*Tractable RNA–ligand interaction kinetics* (2017), Methods and Lemma 1. -/
theorem conditionalWeight_map (e : X ↪ X') (w : X' → ℝ) (s : Finset X) (x : X) :
    conditionalWeight w (s.map e) (e x) = conditionalWeight (fun i => w (e i)) s x := by
  classical
  simp only [conditionalWeight, Finset.mem_map', Finset.sum_map]

/-- Multiplying all real weights on `X` by the same nonzero real `c` leaves the
conditional weight at every `x` in every finite source `s` unchanged, even at zero total.

Sources: Kühnl, Stadler and Will, *Tractable RNA–ligand interaction kinetics* (2017),
Lemma 1, cancellation of the common Boltzmann factor; generalized here. -/
theorem conditionalWeight_mul (w : X → ℝ) {c : ℝ} (hc : c ≠ 0) (s : Finset X) (x : X) :
    conditionalWeight (fun i => w i * c) s x = conditionalWeight w s x := by
  classical
  simp only [conditionalWeight, ← Finset.sum_mul, mul_div_mul_right _ _ hc]

/-- Let `s, t` be finite sets in a type `X` with decidable equality (`DecidableEq X`),
`w` any real weights on `X`, and `c` a real constant. If matching indices have rate `c`
and all other pairs have rate zero, the coarse rate is `c` times the ratio of the weight
of `s ∩ t` to that of `s`. Division by zero gives zero.

Sources: Kühnl, Stadler and Will, *Tractable RNA–ligand interaction kinetics* (2017),
Lemma 3; derived here for arbitrary real weights and diagonal rate. -/
theorem coarseRate_diagonal [DecidableEq X] (w : X → ℝ) (c : ℝ) (s t : Finset X) :
    coarseRate w (fun x y => if x = y then c else 0) s t =
      c * ((∑ x ∈ s ∩ t, w x) / ∑ x ∈ s, w x) := by
  classical
  unfold coarseRate
  calc
    _ = ∑ x ∈ s, if x ∈ t then w x * (∑ i ∈ s, w i)⁻¹ * c else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases ht : x ∈ t <;> simp [conditionalWeight, hx, ht, div_eq_mul_inv]
    _ = _ := by
      rw [Finset.sum_ite_mem, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_mul_inv, mul_comm c]

end FiniteKinetics
