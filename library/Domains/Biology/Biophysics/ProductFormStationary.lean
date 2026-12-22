/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Product-form stationary measures for non-mass-action kinetics

For a reaction network whose deterministic mass-action system admits a positive
complex-balanced equilibrium `c`, the stochastic model with Anderson–Cotter
intensities has the product-form stationary measure `productWeight α θ c`
(`productWeight_stationary_of_isComplexBalanced`). Each species' denominator
telescopes against its load factors (`denom_split`), intensities of unavailable
reactions vanish (`load_eq_zero_of_lt`), and the master equation regroups by
complex balance (`ReactionNetwork.sum_rate_mul_prod_eq`). A summable weight
normalizes to a stationary distribution. The case `α = 1` is the
Anderson–Craciun–Kurtz form.

## References

* D. F. Anderson and S. L. Cotter, "Product-form stationary distributions for
  deficiency zero networks with non-mass action kinetics", Bull. Math. Biol. 78
  (2016), Assumption 1, Eq. (8), Theorem 2 and its proof,
  DOI: 10.1007/s11538-016-0220-y.
* D. F. Anderson, G. Craciun and T. G. Kurtz, "Product-form stationary
  distributions for deficiency zero chemical reaction networks",
  Bull. Math. Biol. 72 (2010), DOI: 10.1007/s11538-010-9517-4.
-/

@[expose] public section

namespace WantedExt.Biology.ProductFormStationaryWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The Anderson–Cotter product weight
`∏ s, c s ^ x s / ∏ j < x s / α s, θ s (x s - j * α s)` (Anderson–Cotter 2016, Eq. (10)), with
natural-number division in the bound `x s / α s` and an empty denominator product equal to one;
`α s = 0` gives an empty product, and a zero denominator gives zero. -/
noncomputable def productWeight {S : Type*} [Fintype S] (α : S → ℕ)
    (θ : S → ℕ → ℝ) (c : S → ℝ) (x : S → ℕ) : ℝ :=
  ∏ s, c s ^ x s / ∏ j ∈ Finset.range (x s / α s), θ s (x s - j * α s)

/-- A nonnegative stationary measure in the global-balance sense: a constant solution of the
master equation for jumps `N.fire r x` at rates `intensity r x`. Incoming reactions are indexed by
`N.prod r ≤ x`, with predecessor `N.unfire r x`; the state space is all of `S → ℕ`. -/
def IsStationaryMeasure {S ρ : Type*} [Fintype ρ] (N : ReactionNetwork S ρ)
    (intensity : ρ → (S → ℕ) → ℝ) (π : (S → ℕ) → ℝ) : Prop := by
  classical
  exact (∀ x, 0 ≤ π x) ∧ ∀ x,
    π x * ∑ r, intensity r x =
      ∑ r ∈ Finset.univ.filter (fun r => N.prod r ≤ x),
        π (N.unfire r x) * intensity r (N.unfire r x)

/-- From `(j + 1) * α ≤ m`, the load argument `m - j * α` is at least `α`. -/
private theorem le_sub_mul_of_le_add {α m j : ℕ} (h : (j + 1) * α ≤ m) :
    α ≤ m - j * α := by
  have e : (j + 1) * α = j * α + α := by ring
  have h4 : j * α + α ≤ m := by omega
  have h5 : α + j * α ≤ m := by omega
  exact Nat.le_sub_of_add_le h5

/-- Denominator indices stay at or above `α`: for `j < m / α`, `α ≤ m - j * α`. -/
private theorem le_sub_mul_of_lt_div {α m j : ℕ} (hj : j < m / α) :
    α ≤ m - j * α := by
  apply le_sub_mul_of_le_add
  have h3 : j + 1 ≤ m / α := by omega
  have h2 : (j + 1) * α ≤ m / α * α :=
    mul_le_mul_of_nonneg_right h3 (Nat.zero_le α)
  exact le_trans h2 (Nat.div_mul_le_self m α)

/-- The Anderson–Cotter denominator is positive: every factor sits at or above `α`. -/
private theorem denom_pos {α : ℕ} {θ : ℕ → ℝ}
    (hθ : ∀ z, α ≤ z → 0 < θ z) (m : ℕ) :
    0 < ∏ j ∈ Finset.range (m / α), θ (m - j * α) := by
  apply Finset.prod_pos
  intro j hj
  exact hθ _ (le_sub_mul_of_lt_div (Finset.mem_range.1 hj))

/-- Load factors over a multiple of `α` are positive on reachable states. -/
private theorem load_pos {α : ℕ} {θ : ℕ → ℝ} (hα : 1 ≤ α)
    (hθ : ∀ z, α ≤ z → 0 < θ z) (ν m : ℕ) (hdvd : α ∣ ν) (hle : ν ≤ m) :
    0 < ∏ j ∈ Finset.range (ν / α), θ (m - j * α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  obtain ⟨q, hq⟩ := hdvd
  have hνq : ν / α = q := by
    rw [hq, mul_comm α q]
    exact Nat.mul_div_cancel q hα0
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_range, hνq] at hj
  apply hθ
  have h3 : j + 1 ≤ q := by omega
  have h2 : (j + 1) * α ≤ q * α :=
    mul_le_mul_of_nonneg_right h3 (Nat.zero_le α)
  have e3 : q * α = ν := by
    rw [hq]
    ring
  have h1 : (j + 1) * α ≤ ν := by omega
  exact le_sub_mul_of_le_add (le_trans h1 hle)

/-- The denominator splits into load factors and the shifted denominator. -/
private theorem denom_split {α : ℕ} {θ : ℕ → ℝ} (hα : 1 ≤ α) (ν m : ℕ)
    (hdvd : α ∣ ν) (hle : ν ≤ m) :
    ∏ j ∈ Finset.range (m / α), θ (m - j * α)
      = (∏ j ∈ Finset.range (ν / α), θ (m - j * α))
        * ∏ j ∈ Finset.range ((m - ν) / α), θ ((m - ν) - j * α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  obtain ⟨q, hq⟩ := hdvd
  have hνq : ν / α = q := by
    rw [hq, mul_comm α q]
    exact Nat.mul_div_cancel q hα0
  have hsum : m / α = q + (m - ν) / α := by
    have hmeq : m = (m - ν) + q * α := by
      have h1 : m = (m - ν) + ν := (Nat.sub_add_cancel hle).symm
      have h2 : ν = q * α := by
        rw [hq]
        ring
      omega
    conv_lhs => rw [hmeq]
    rw [Nat.add_mul_div_right _ _ hα0]
    exact add_comm ((m - ν) / α) q
  rw [hsum, hνq, Finset.prod_range_add _ q ((m - ν) / α)]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  congr 1
  have e1 : (q + t) * α = ν + t * α := by
    rw [hq]
    ring
  rw [e1, ← Nat.sub_sub]

/-- Load factors vanish below the required count: some factor hits `θ` under `α`. -/
private theorem load_eq_zero_of_lt {α : ℕ} {θ : ℕ → ℝ} (hα : 1 ≤ α)
    (hθ0 : ∀ z, z < α → θ z = 0) (ν m : ℕ) (hdvd : α ∣ ν) (hlt : m < ν) :
    ∏ j ∈ Finset.range (ν / α), θ (m - j * α) = 0 := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  obtain ⟨q, hq⟩ := hdvd
  have hνq : ν / α = q := by
    rw [hq, mul_comm α q]
    exact Nat.mul_div_cancel q hα0
  have hqα : (ν / α) * α = ν := by
    rw [hνq, hq]
    ring
  have hjlt : m / α < q := by
    rw [← hνq, Nat.div_lt_iff_lt_mul hα0, hqα]
    exact hlt
  have hmem : m / α ∈ Finset.range (ν / α) := Finset.mem_range.2 (by rwa [hνq])
  refine Finset.prod_eq_zero hmem ?_
  change θ (m - m / α * α) = 0
  have hmod : m - m / α * α = m % α := by
    have h := Nat.mod_add_div m α
    have hcomm : α * (m / α) = m / α * α := mul_comm _ _
    omega
  rw [hmod]
  exact hθ0 _ (Nat.mod_lt m hα0)

/-- A weight times its load factors telescopes to the shifted denominator. -/
private theorem weight_mul_load_eq {S : Type*} [Fintype S] (α : S → ℕ)
    (θ : S → ℕ → ℝ) (c : S → ℝ) (hα1 : ∀ s, 1 ≤ α s)
    (hθpos : ∀ s z, α s ≤ z → 0 < θ s z) (κ0 : ℝ) (y ν : S → ℕ)
    (hdvd : ∀ s, α s ∣ ν s) (hle : ∀ s, ν s ≤ y s) :
    (∏ s, c s ^ y s / ∏ j ∈ Finset.range (y s / α s), θ s (y s - j * α s)) *
        (κ0 * ∏ s, ∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s))
      = κ0 * ∏ s, c s ^ y s /
        ∏ j ∈ Finset.range ((y s - ν s) / α s), θ s ((y s - ν s) - j * α s) := by
  have hfactor : ∀ s, c s ^ y s / (∏ j ∈ Finset.range (y s / α s), θ s (y s - j * α s)) *
      (∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s))
      = c s ^ y s / ∏ j ∈ Finset.range ((y s - ν s) / α s), θ s ((y s - ν s) - j * α s) := by
    intro s
    have hsplit := denom_split (θ := θ s) (hα1 s) (ν s) (y s) (hdvd s) (hle s)
    have hLne : (∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s)) ≠ 0 :=
      ne_of_gt (load_pos (hα1 s) (hθpos s) (ν s) (y s) (hdvd s) (hle s))
    have hDne : (∏ j ∈ Finset.range ((y s - ν s) / α s), θ s ((y s - ν s) - j * α s)) ≠ 0 :=
      ne_of_gt (denom_pos (hθpos s) (y s - ν s))
    have hLDne : (∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s)) *
        (∏ j ∈ Finset.range ((y s - ν s) / α s), θ s ((y s - ν s) - j * α s)) ≠ 0 :=
      mul_ne_zero hLne hDne
    rw [hsplit]
    field_simp
  have hcomb : (∏ s, c s ^ y s / ∏ j ∈ Finset.range (y s / α s), θ s (y s - j * α s)) *
      (∏ s, ∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s))
      = ∏ s, c s ^ y s /
        ∏ j ∈ Finset.range ((y s - ν s) / α s), θ s ((y s - ν s) - j * α s) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => hfactor s
  calc (∏ s, c s ^ y s / ∏ j ∈ Finset.range (y s / α s), θ s (y s - j * α s)) *
        (κ0 * ∏ s, ∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s))
      = κ0 * ((∏ s, c s ^ y s / ∏ j ∈ Finset.range (y s / α s), θ s (y s - j * α s)) *
        ∏ s, ∏ j ∈ Finset.range (ν s / α s), θ s (y s - j * α s)) := by ring
    _ = κ0 * ∏ s, c s ^ y s /
        ∏ j ∈ Finset.range ((y s - ν s) / α s), θ s ((y s - ν s) - j * α s) := by rw [hcomb]

/-- **Product-form stationary measures for non-mass-action kinetics** (Anderson–Cotter).
For finitely many species and reactions, let `α s` be the gcd of the reactant coefficients
when it exceeds one, and one otherwise (including gcd zero for a species never consumed).
Suppose `θ s z` vanishes for `z < α s` and is positive for `α s ≤ z`, and the intensities are
`κ r * ∏ s, ∏ j < src r s / α s, θ s (x s - j * α s)`. Natural subtraction extends the
formula to unavailable reactants: negative arguments become zero, where `θ` vanishes.
If the same positive rate constants `κ` admit a positive complex-balanced concentration `c`
for the deterministic mass-action system, then `productWeight α θ c` is a stationary measure
on all molecule-count states. Whenever these weights are summable, their total `Z` is positive,
and division by `Z` gives a stationary probability distribution, expressed by nonnegativity,
global balance and `HasSum` one. Stationarity here is the source's master-equation formulation.

The case `α s = 1` is the Anderson–Craciun–Kurtz form; taking `θ s z = z` gives mass action.
For weakly reversible deficiency-zero networks, the complex-balance hypothesis is supplied by
`ReactionNetwork.exists_pos_isComplexBalanced`.

Sources: D. F. Anderson and S. L. Cotter, "Product-form stationary distributions for deficiency
zero networks with non-mass action kinetics", Bull. Math. Biol. 78 (2016), Assumption 1,
Eq. (8), Theorem 2 and its proof, DOI: 10.1007/s11538-016-0220-y; D. F. Anderson,
G. Craciun and T. G. Kurtz, "Product-form stationary distributions for deficiency zero chemical
reaction networks", Bull. Math. Biol. 72 (2010), DOI: 10.1007/s11538-010-9517-4. -/
public theorem productWeight_stationary_of_isComplexBalanced {S ρ : Type*}
    [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (α : S → ℕ)
    (hα : ∀ s, α s = max 1 (Finset.univ.gcd fun r => N.src r s))
    (θ : S → ℕ → ℝ) (hθzero : ∀ s z, z < α s → θ s z = 0)
    (hθpos : ∀ s z, α s ≤ z → 0 < θ s z)
    (κ : ρ → ℝ) (hκ : ∀ r, 0 < κ r) (intensity : ρ → (S → ℕ) → ℝ)
    (hIntensity : ∀ r x, intensity r x = κ r *
      ∏ s, ∏ j ∈ Finset.range (N.src r s / α s), θ s (x s - j * α s))
    (c : S → ℝ) (hc : ∀ s, 0 < c s) (hcb : N.IsComplexBalanced κ c) :
    IsStationaryMeasure N intensity (productWeight α θ c) ∧
      (Summable (productWeight α θ c) →
        let Z := ∑' x, productWeight α θ c x
        0 < Z ∧ IsStationaryMeasure N intensity (fun x => productWeight α θ c x / Z) ∧
          HasSum (fun x => productWeight α θ c x / Z) 1) := by
  classical
  have _ := hκ
  have hα1 : ∀ s, 1 ≤ α s := by
    intro s
    rw [hα s]
    exact le_max_left _ _
  have hαdvd : ∀ s r, α s ∣ N.src r s := by
    intro s r
    rw [hα s]
    by_cases hg : Finset.univ.gcd (fun r => N.src r s) = 0
    · rw [hg, max_eq_left zero_le_one]
      exact one_dvd _
    · rw [max_eq_right (Nat.pos_of_ne_zero hg)]
      exact Finset.gcd_dvd (Finset.mem_univ r)
  have hπnn : ∀ x, 0 ≤ productWeight α θ c x := by
    intro x
    simp only [productWeight]
    apply Finset.prod_nonneg
    intro s _
    exact div_nonneg (pow_nonneg (hc s).le (x s)) (denom_pos (hθpos s) (x s)).le
  have hbal : ∀ x, productWeight α θ c x * ∑ r, intensity r x =
      ∑ r ∈ @Finset.filter ρ (fun r => N.prod r ≤ x)
        (fun r => Classical.propDecidable _) Finset.univ,
        productWeight α θ c (N.unfire r x) * intensity r (N.unfire r x) := by
    intro x
    set G : (S → ℕ) → ℝ := fun η =>
      if η ≤ x then ∏ s, c s ^ (x s - η s) /
        ∏ j ∈ Finset.range ((x s - η s) / α s), θ s ((x s - η s) - j * α s)
      else 0 with hG
    have hsrc : ∀ r, productWeight α θ c x * intensity r x
        = N.rate κ c r * G (N.src r) := by
      intro r
      by_cases hr : N.src r ≤ x
      · have hle : ∀ s, N.src r s ≤ x s := Pi.le_def.1 hr
        simp only [hIntensity r x, hG, ite_eq_left hr, productWeight, ReactionNetwork.rate]
        have hL1 := weight_mul_load_eq α θ c hα1 hθpos (κ r) x (N.src r)
          (fun s => hαdvd s r) hle
        rw [hL1]
        have hpow : ∀ s, c s ^ N.src r s * c s ^ (x s - N.src r s) = c s ^ x s := by
          intro s
          rw [← pow_add, Nat.add_sub_cancel' (hle s)]
        have hfactorR : ∀ s, c s ^ N.src r s *
            (c s ^ (x s - N.src r s) /
              ∏ j ∈ Finset.range ((x s - N.src r s) / α s), θ s ((x s - N.src r s) - j * α s))
            = c s ^ x s /
              ∏ j ∈ Finset.range ((x s - N.src r s) / α s), θ s ((x s - N.src r s) - j * α s) := by
          intro s
          rw [← mul_div_assoc, hpow s]
        have hRHS : (κ r * ∏ s, c s ^ N.src r s) *
            ∏ s, c s ^ (x s - N.src r s) /
              ∏ j ∈ Finset.range ((x s - N.src r s) / α s), θ s ((x s - N.src r s) - j * α s)
            = κ r * ∏ s, c s ^ x s /
              ∏ j ∈ Finset.range ((x s - N.src r s) / α s), θ s ((x s - N.src r s) - j * α s) := by
          have h3 : (∏ s, c s ^ N.src r s) *
              ∏ s, c s ^ (x s - N.src r s) /
                ∏ j ∈ Finset.range ((x s - N.src r s) / α s), θ s ((x s - N.src r s) - j * α s)
              = ∏ s, c s ^ x s /
                ∏ j ∈ Finset.range ((x s - N.src r s) / α s),
                  θ s ((x s - N.src r s) - j * α s) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun s _ => hfactorR s
          rw [mul_assoc, h3]
        rw [hRHS]
      · have hG0 : G (N.src r) = 0 := by
          simp only [hG, ite_eq_right hr]
        have hInt0 : intensity r x = 0 := by
          rw [hIntensity r x]
          have hex : ∃ s, x s < N.src r s := by
            by_contra hcon
            apply hr
            intro s
            exact le_of_not_gt fun hs => hcon ⟨s, hs⟩
          obtain ⟨s, hs⟩ := hex
          have hLs0 : (∏ j ∈ Finset.range (N.src r s / α s), θ s (x s - j * α s)) = 0 :=
            load_eq_zero_of_lt (hα1 s) (hθzero s) _ _ (hαdvd s r) hs
          rw [Finset.prod_eq_zero (Finset.mem_univ s) hLs0, mul_zero]
        rw [hInt0, hG0, mul_zero, mul_zero]
    have hprod : ∀ r, N.prod r ≤ x →
        productWeight α θ c (N.unfire r x) * intensity r (N.unfire r x)
          = N.rate κ c r * G (N.prod r) := by
      intro r hr
      rw [hIntensity r (N.unfire r x)]
      simp only [hG, ite_eq_left hr, productWeight, ReactionNetwork.rate]
      set y := N.unfire r x with hy_def
      have hy : ∀ s, y s = x s - N.prod r s + N.src r s := by
        intro s
        simp only [hy_def, ReactionNetwork.unfire]
      have hleY : ∀ s, N.src r s ≤ y s := by
        intro s
        rw [hy s]
        exact Nat.le_add_left _ _
      have hL1 := weight_mul_load_eq α θ c hα1 hθpos (κ r) y (N.src r)
        (fun s => hαdvd s r) hleY
      rw [hL1]
      have hysub : ∀ s, y s - N.src r s = x s - N.prod r s := by
        intro s
        rw [hy s, Nat.add_sub_cancel]
      have hshift : (∏ s, c s ^ y s /
          ∏ j ∈ Finset.range ((y s - N.src r s) / α s), θ s ((y s - N.src r s) - j * α s))
          = ∏ s, c s ^ y s /
            ∏ j ∈ Finset.range ((x s - N.prod r s) / α s), θ s ((x s - N.prod r s) - j * α s) := by
        apply Finset.prod_congr rfl
        intro s _
        rw [hysub s]
      rw [hshift]
      have hypow : ∀ s, c s ^ N.src r s * c s ^ (x s - N.prod r s) = c s ^ y s := by
        intro s
        rw [hy s, ← pow_add, add_comm (N.src r s) _]
      have hfactorR : ∀ s, c s ^ N.src r s *
          (c s ^ (x s - N.prod r s) /
            ∏ j ∈ Finset.range ((x s - N.prod r s) / α s), θ s ((x s - N.prod r s) - j * α s))
          = c s ^ y s /
            ∏ j ∈ Finset.range ((x s - N.prod r s) / α s), θ s ((x s - N.prod r s) - j * α s) := by
        intro s
        rw [← mul_div_assoc, hypow s]
      have hRHS : (κ r * ∏ s, c s ^ N.src r s) *
          ∏ s, c s ^ (x s - N.prod r s) /
            ∏ j ∈ Finset.range ((x s - N.prod r s) / α s), θ s ((x s - N.prod r s) - j * α s)
          = κ r * ∏ s, c s ^ y s /
            ∏ j ∈ Finset.range ((x s - N.prod r s) / α s), θ s ((x s - N.prod r s) - j * α s) := by
        have h3 : (∏ s, c s ^ N.src r s) *
            ∏ s, c s ^ (x s - N.prod r s) /
              ∏ j ∈ Finset.range ((x s - N.prod r s) / α s), θ s ((x s - N.prod r s) - j * α s)
            = ∏ s, c s ^ y s /
              ∏ j ∈ Finset.range ((x s - N.prod r s) / α s),
                θ s ((x s - N.prod r s) - j * α s) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun s _ => hfactorR s
        rw [mul_assoc, h3]
      rw [hRHS]
    have hsum1 : (∑ r, productWeight α θ c x * intensity r x)
        = ∑ r, N.rate κ c r * G (N.src r) :=
      Finset.sum_congr rfl fun r _ => hsrc r
    have hfib : (∑ r, N.rate κ c r * G (N.src r))
        = ∑ r, N.rate κ c r * G (N.prod r) :=
      (N.sum_rate_mul_prod_eq hcb G).symm
    rw [Finset.mul_sum, hsum1, hfib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : N.prod r ≤ x
    · rw [ite_eq_left hr]
      exact (hprod r hr).symm
    · rw [ite_eq_right hr]
      have hG0 : G (N.prod r) = 0 := by
        simp only [hG, ite_eq_right hr]
      rw [hG0, mul_zero]
  refine ⟨?_, ?_⟩
  · exact ⟨hπnn, hbal⟩
  · intro hsum
    change 0 < ∑' x, productWeight α θ c x ∧
      IsStationaryMeasure N intensity
        (fun x => productWeight α θ c x / ∑' x, productWeight α θ c x) ∧
      HasSum (fun x => productWeight α θ c x / ∑' x, productWeight α θ c x) 1
    have hπ0 : productWeight α θ c (fun _ => 0) = 1 := by
      simp [productWeight]
    have hZge : productWeight α θ c (fun _ => 0) ≤ ∑' x, productWeight α θ c x :=
      le_hasSum hsum.hasSum _ fun j _ => hπnn j
    have hZpos : 0 < ∑' x, productWeight α θ c x :=
      lt_of_lt_of_le (by rw [hπ0]; exact zero_lt_one) hZge
    have hZne : (∑' x, productWeight α θ c x) ≠ 0 := ne_of_gt hZpos
    refine ⟨hZpos, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x
        exact div_nonneg (hπnn x) hZpos.le
      · intro x
        change productWeight α θ c x / (∑' x, productWeight α θ c x) * ∑ r, intensity r x =
          ∑ r ∈ @Finset.filter ρ (fun r => N.prod r ≤ x)
            (fun r => Classical.propDecidable _) Finset.univ,
            productWeight α θ c (N.unfire r x) / (∑' x, productWeight α θ c x) *
              intensity r (N.unfire r x)
        have h := hbal x
        have hL : productWeight α θ c x / (∑' x, productWeight α θ c x) * ∑ r, intensity r x
            = (productWeight α θ c x * ∑ r, intensity r x) / ∑' x, productWeight α θ c x :=
          div_mul_eq_mul_div _ _ _
        rw [hL, h, div_eq_inv_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [div_eq_inv_mul]
        exact (mul_assoc _ _ _).symm
    · have hdiv := hsum.hasSum.div_const (∑' x, productWeight α θ c x)
      rw [div_self hZne] at hdiv
      exact hdiv

end WantedExt.Biology.ProductFormStationaryWanted
