/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NoRegretDynamics

/-!
# Closure properties of smooth games

For a finite player type with decidable equality, smoothness is preserved by nonnegative
scaling, restriction of each player's strategies to a subtype, and addition of costs at
common smoothness parameters. Costs may be signed in these three rules. For pointwise
nonnegative costs, smoothness also persists when both parameters are increased, and the
product game with summed costs takes the coordinatewise maxima of the two pairs of
parameters. The sum rule uses the diagonal of the product at common parameters.

The statements allow player-dependent strategy types, without finiteness or nonemptiness
assumptions on them, and impose no separate sign condition on the smoothness parameters.

## References

* Samuel Merten, Alexander Bagnall and Gordon Stewart, *Verified Learning Without Regret:
  From Algorithmic Game Theory to Distributed Systems with Mechanized Complexity Guarantees*,
  Programming Languages and Systems (ESOP 2018), LNCS 10801 (2018), pp. 561–588,
  §4, Definition 1, Figure 4 and §4.1, pp. 570–572. https://doi.org/10.1007/978-3-319-89884-1_20
* Tim Roughgarden, *Intrinsic Robustness of the Price of Anarchy*, Journal of the ACM
  62(5) (2015), Article 32, Definition 2.1. https://doi.org/10.1145/2806883
-/

public section

namespace MathlibExt.GameTheory.NoRegretDynamics

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : ι → Type*}
  {c : ι → (∀ i, A i) → ℝ} {d : ι → (∀ i, B i) → ℝ} {lam mu lam' mu' : ℝ}

private theorem isSmooth_precomp (h : IsSmooth c lam mu) (f : ∀ i, B i → A i) :
    IsSmooth (fun i s ↦ c i (Pi.map f s)) lam mu := by
  intro s t
  simpa only [socialCost, Pi.map_update, Pi.map_apply] using h (Pi.map f s) (Pi.map f t)

private theorem isSmooth_prod (hc : IsSmooth c lam mu) (hd : IsSmooth d lam mu) :
    IsSmooth (fun i (s : ∀ j, A j × B j) ↦
      c i (Pi.map (fun _ ↦ Prod.fst) s) + d i (Pi.map (fun _ ↦ Prod.snd) s)) lam mu := by
  intro s t
  have h₁ := hc (Pi.map (fun _ ↦ Prod.fst) s) (Pi.map (fun _ ↦ Prod.fst) t)
  have h₂ := hd (Pi.map (fun _ ↦ Prod.snd) s) (Pi.map (fun _ ↦ Prod.snd) t)
  simp only [socialCost, Pi.map_apply] at h₁ h₂
  simp only [socialCost, Pi.map_update, Finset.sum_add_distrib, mul_add]
  linarith only [h₁, h₂]

/-- **Nonnegative scaling preserves smoothness.** For finitely many players with decidable
 equality and arbitrary strategy types and real costs, multiplying each cost by `α ≥ 0`
 preserves `(lam, mu)`-smoothness, including for `α = 0`. This is `ScalarSmooth` of
 Merten, Bagnall and Stewart (2018), Figure 4. -/
theorem IsSmooth.nonneg_smul (h : IsSmooth c lam mu) {α : ℝ} (hα : 0 ≤ α) :
    IsSmooth (fun i s ↦ α * c i s) lam mu := by
  intro s t
  simp only [socialCost, ← Finset.mul_sum]
  simpa only [socialCost, mul_add, mul_left_comm α] using mul_le_mul_of_nonneg_left (h s t) hα

/-- **Restricting strategies preserves smoothness.** For finitely many players with decidable
 equality, restricting player `i` to strategies satisfying `p i` and evaluating its original
 real cost on the underlying profile preserves `(lam, mu)`-smoothness. No restricted type
 needs to be inhabited. This is `SigmaSmooth` of Merten, Bagnall and Stewart (2018), Figure 4,
 allowing the predicate to depend on the player. -/
theorem IsSmooth.restrict_strategies (h : IsSmooth c lam mu) (p : ∀ i, A i → Prop) :
    IsSmooth (fun i (s : ∀ j, {a : A j // p j a}) ↦ c i (Pi.map (fun _ ↦ Subtype.val) s))
      lam mu :=
  isSmooth_precomp h (fun _ ↦ Subtype.val)

/-- **Enlarging the smoothness parameters.** For finitely many players with decidable equality,
 arbitrary strategy types, and pointwise nonnegative costs, `(lam, mu)`-smoothness implies
 `(lam', mu')`-smoothness when `lam ≤ lam'` and `mu ≤ mu'`. See Merten, Bagnall and Stewart
 (2018), §4.1, p. 572. -/
theorem IsSmooth.mono_of_nonneg (h : IsSmooth c lam mu) (hc : ∀ i s, 0 ≤ c i s)
    (hlam : lam ≤ lam') (hmu : mu ≤ mu') : IsSmooth c lam' mu' := by
  intro s t
  have hcost (a : ∀ i, A i) : 0 ≤ socialCost c a := Finset.sum_nonneg fun i _ ↦ hc i a
  exact (h s t).trans (add_le_add (mul_le_mul_of_nonneg_right hlam (hcost t))
    (mul_le_mul_of_nonneg_right hmu (hcost s)))

/-- **Simultaneous composition of smooth games.** On the same finite player type with decidable
 equality, take the product of each player's two strategy types and add its two costs evaluated
 on the respective projected profiles. If the component costs are pointwise nonnegative and
 the games are `(lam, mu)`- and `(lam', mu')`-smooth, the product is
 `(max lam lam', max mu mu')`-smooth. This is `ProductSmooth` of Merten, Bagnall and Stewart
 (2018), Figure 4 and §4.1. -/
theorem IsSmooth.prod_max (hc : IsSmooth c lam mu) (hd : IsSmooth d lam' mu')
    (hc₀ : ∀ i s, 0 ≤ c i s) (hd₀ : ∀ i s, 0 ≤ d i s) :
    IsSmooth (fun i (s : ∀ j, A j × B j) ↦
      c i (Pi.map (fun _ ↦ Prod.fst) s) + d i (Pi.map (fun _ ↦ Prod.snd) s))
      (max lam lam') (max mu mu') :=
  isSmooth_prod (hc.mono_of_nonneg hc₀ (le_max_left ..) (le_max_left ..))
    (hd.mono_of_nonneg hd₀ (le_max_right ..) (le_max_right ..))

/-- **Adding smooth costs on the same strategy types.** On a finite player type with decidable
 equality, two `(lam, mu)`-smooth real cost functions on the same family of strategy types
 have `(lam, mu)`-smooth pointwise sum, even for signed costs. The product is restricted
 along the diagonal strategy map `a ↦ (a, a)`, as in the derived combinator of Merten,
 Bagnall and Stewart (2018), §4.1, p. 572. -/
theorem IsSmooth.add_cost {c' : ι → (∀ i, A i) → ℝ} (h : IsSmooth c lam mu)
    (h' : IsSmooth c' lam mu) : IsSmooth (fun i s ↦ c i s + c' i s) lam mu :=
  isSmooth_precomp (isSmooth_prod h h') (fun _ a ↦ (a, a))

end MathlibExt.GameTheory.NoRegretDynamics
