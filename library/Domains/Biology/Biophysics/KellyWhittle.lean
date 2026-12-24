/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.ProductFormStationary
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi

/-!
# Kelly–Whittle kinetics

The unit-stride product weights have a finite normalizing constant when each association
rate tends to infinity. Global balance of these weights implies deterministic complex
balance, without any growth assumption on the association rates.
-/

public section

open Finset Filter
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open WantedExt.Biology.ProductFormStationaryWanted

namespace Domains.Biology.KellyWhittle

/-- The one-species weight $c^n/(θ(n)⋯θ(1))$ for real $c$ and $θ : ℕ → ℝ$.
An empty product is one and division by zero gives zero. -/
noncomputable def factor (θ : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  c ^ n / ∏ j ∈ range n, θ (n - j)

-- Computation rules for clients of the module.
@[simp] theorem factor_zero (θ : ℕ → ℝ) (c : ℝ) : factor θ c 0 = 1 := by
  simp [factor]

private theorem factor_pos {θ : ℕ → ℝ} {c : ℝ} (hθ : ∀ n, 0 < n → 0 < θ n)
    (hc : 0 < c) (n : ℕ) : 0 < factor θ c n := by
  refine div_pos (pow_pos hc _) (prod_pos fun j hj => hθ _ ?_)
  exact Nat.sub_pos_of_lt (mem_range.mp hj)

/-- For a positive concentration and association rates positive on positive counts, the
ratio of the weight at $n+1$ to the weight at $n$ is $c/θ(n+1)$. -/
theorem factor_ratio {θ : ℕ → ℝ} {c : ℝ} (hθ : ∀ n, 0 < n → 0 < θ n)
    (hc : 0 < c) (n : ℕ) : factor θ c (n + 1) / factor θ c n = c / θ (n + 1) := by
  have h : factor θ c (n + 1) = factor θ c n * (c / θ (n + 1)) := by
    simp only [factor, prod_range_succ', Nat.add_sub_add_right, Nat.sub_zero, pow_succ,
      div_mul_div_comm]
  rw [h, mul_comm, mul_div_cancel_right₀ _ (factor_pos hθ hc n).ne']

/-- For a positive concentration, the one-species weights are summable if the association
rate is positive on positive counts and tends to infinity. -/
theorem summable_factor {θ : ℕ → ℝ} {c : ℝ} (hθ : ∀ n, 0 < n → 0 < θ n)
    (hc : 0 < c) (hlim : Tendsto θ atTop atTop) : Summable (factor θ c) := by
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one
    (Eventually.of_forall fun n => (factor_pos hθ hc n).ne') ?_
  simp only [Real.norm_of_nonneg (factor_pos hθ hc _).le, factor_ratio hθ hc]
  exact tendsto_const_nhds.div_atTop (hlim.comp (tendsto_add_atTop_nat 1))

variable {S ρ : Type*}

/-- Kelly–Whittle data for species $S$ and reactions $ρ$: a reaction network, positive
rate constants and association rates that vanish at zero and are positive above zero. -/
structure Kinetics (S ρ : Type*) where
  /-- Source and product complexes. -/
  network : ReactionNetwork S ρ
  /-- Reaction rate constants. -/
  κ : ρ → ℝ
  /-- Association rates indexed by species and count. -/
  θ : S → ℕ → ℝ
  rate_pos : ∀ r, 0 < κ r
  zero : ∀ s, θ s 0 = 0
  pos : ∀ s n, 0 < n → 0 < θ s n

namespace Kinetics

variable [Fintype S] (K : Kinetics S ρ) {c : S → ℝ}

/-- The stochastic network on finitely many species with propensity
$κ_r ∏_s ∏_{j < y_{rs}} θ_s(x_s-j)$ at count vector $x$, where $y_r$ is the source
of reaction $r$. Subtraction truncates at zero, so missing reactants give zero propensity.
An empty product is one. -/
noncomputable def toStochasticCRN : StochasticCRN S ρ where
  network := K.network
  propensity r x := K.κ r * ∏ s, ∏ j ∈ range (K.network.src r s), K.θ s (x s - j)
  propensity_nonneg r x := by
    refine mul_nonneg (K.rate_pos r).le (prod_nonneg fun s _ => prod_nonneg fun j _ => ?_)
    rcases Nat.eq_zero_or_pos (x s - j) with h | h
    · rw [h, K.zero]
    · exact (K.pos s _ h).le
  propensity_eq_zero r x h := by
    obtain ⟨s, hs⟩ := not_forall.mp (mt Pi.le_def.mpr h)
    rw [prod_eq_zero (mem_univ s) (prod_eq_zero (mem_range.mpr (not_le.mp hs))
      (by rw [Nat.sub_self, K.zero])), mul_zero]

@[simp] theorem toStochasticCRN_network : K.toStochasticCRN.network = K.network := by
  simp [toStochasticCRN]

theorem toStochasticCRN_propensity (r : ρ) (x : S → ℕ) :
    K.toStochasticCRN.propensity r x =
      K.κ r * ∏ s, ∏ j ∈ range (K.network.src r s), K.θ s (x s - j) := by
  simp [toStochasticCRN]

/-- At positive concentrations the unit-stride product weight is positive at every count
vector over finitely many species, including the empty vector for no species. -/
theorem productWeight_pos (hc : ∀ s, 0 < c s) (x : S → ℕ) :
    0 < productWeight 1 K.θ c x := by
  simp only [productWeight, Pi.one_apply, Nat.div_one, mul_one]
  exact prod_pos fun s _ => factor_pos (K.pos s) (hc s) (x s)

/-- For finitely many species at positive concentrations, if every association rate tends
to infinity then the sum of the unit-stride weights over all count vectors is the product
of the one-species sums (one for the empty set of species). -/
theorem hasSum_productWeight (hc : ∀ s, 0 < c s) (hlim : ∀ s, Tendsto (K.θ s) atTop atTop) :
    HasSum (productWeight 1 K.θ c) (∏ s, ∑' n, factor (K.θ s) (c s) n) := by
  have h := MetaMathlibExt.hasSum_prod_pi (f := fun s => factor (K.θ s) (c s))
    (fun s n => (factor_pos (K.pos s) (hc s) n).le)
    (fun s => (summable_factor (K.pos s) (hc s) (hlim s)).hasSum)
  unfold productWeight
  simpa only [Pi.one_apply, Nat.div_one, mul_one, factor] using h

omit [Fintype S] in
private theorem factor_mul_load (s : S) (a : ℝ) (m n : ℕ) :
    factor (K.θ s) a (n + m) * (∏ j ∈ range m, K.θ s (n + m - j)) =
      a ^ m * factor (K.θ s) a n := by
  have h : 0 < ∏ j ∈ range m, K.θ s (n + m - j) := by
    refine prod_pos fun j hj => K.pos s _ ?_
    have := mem_range.mp hj
    omega
  unfold factor
  rw [show range (n + m) = range (m + n) by rw [add_comm], prod_range_add]
  simp only [show ∀ j, n + m - (m + j) = n - j from fun j => by omega, pow_add]
  rw [← div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ h.ne', mul_comm (a ^ n), mul_div_assoc]

private theorem flux (c : S → ℝ) (r : ρ) (x : S → ℕ) :
    productWeight 1 K.θ c (x + K.network.src r) *
        K.toStochasticCRN.propensity r (x + K.network.src r) =
      K.network.rate K.κ c r * productWeight 1 K.θ c x := by
  simp only [productWeight, Pi.one_apply, Nat.div_one, mul_one, Pi.add_apply, toStochasticCRN,
    ReactionNetwork.rate]
  rw [mul_left_comm, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  exact congrArg (K.κ r * ·) (prod_congr rfl fun s _ => K.factor_mul_load s _ _ _)

variable [Fintype ρ]

/-- Over finite species and reactions, if the unit-stride weights at real concentrations
have sum $Z$, their products with the total propensity have sum $Z$ times the sum of the
deterministic mass-action rates. Self-loops count; with no reactions the sum is zero. -/
theorem hasSum_productWeight_mul_totalRate {Z : ℝ} (h : HasSum (productWeight 1 K.θ c) Z) :
    HasSum (fun x => productWeight 1 K.θ c x * K.toStochasticCRN.totalRate x)
      ((∑ r, K.network.rate K.κ c r) * Z) := by
  simp only [StochasticCRN.totalRate, mul_sum, sum_mul]
  refine hasSum_sum (f := fun r x => productWeight 1 K.θ c x * K.toStochasticCRN.propensity r x)
    (a := fun r => K.network.rate K.κ c r * Z) fun r _ => ?_
  refine ((add_left_injective (K.network.src r)).hasSum_iff ?_).mp ?_
  · intro x hx
    have hn : ¬ K.network.src r ≤ x := fun he => hx ⟨x - K.network.src r,
      funext fun s => Nat.sub_add_cancel (he s)⟩
    rw [K.toStochasticCRN.propensity_eq_zero r x hn, mul_zero]
  · simpa only [Function.comp_def, K.flux] using h.mul_left (K.network.rate K.κ c r)

private theorem balance_kernel (h : IsStationaryMeasure K.network K.toStochasticCRN.propensity
    (productWeight 1 K.θ c)) (x : S → ℕ) :
    let g := fun z : S → ℕ => if z ≤ x then productWeight 1 K.θ c (x - z) else 0
    ∑ r, K.network.rate K.κ c r * g (K.network.src r) =
      ∑ r, K.network.rate K.κ c r * g (K.network.prod r) := by
  classical
  dsimp only
  have hx := h.2 x
  rw [mul_sum, sum_filter] at hx
  refine Eq.trans ?_ (hx.trans ?_)
  · refine sum_congr rfl fun r _ => ?_
    by_cases hr : K.network.src r ≤ x
    · have he : x - K.network.src r + K.network.src r = x :=
        funext fun s => Nat.sub_add_cancel (hr s)
      rw [ite_eq_left hr, ← K.flux, he]
    · rw [ite_eq_right hr, K.toStochasticCRN.propensity_eq_zero r x hr, mul_zero, mul_zero]
  · refine sum_congr rfl fun r _ => ?_
    by_cases hr : K.network.prod r ≤ x
    · simp only [ite_eq_left hr]
      exact K.flux c r (x - K.network.prod r)
    · simp [hr]

/-- For finitely many species and reactions, global balance of the unit-stride weights on
all count vectors forces equality of the incoming and outgoing mass-action rates at each
complex. This holds for any real concentration vector, in particular with zero entries,
without a limit assumption on the association rates. -/
theorem isComplexBalanced_of_stationary (h : IsStationaryMeasure K.network
    K.toStochasticCRN.propensity (productWeight 1 K.θ c)) : K.network.IsComplexBalanced K.κ c := by
  classical
  intro x
  induction x using (wellFounded_lt (α := S → ℕ)).induction with
  | h x ih =>
    -- The global balance equations are triangular in the coordinatewise order.
    let T := insert x (univ.image K.network.src ∪ univ.image K.network.prod)
    let g := fun z : S → ℕ => if z ≤ x then productWeight 1 K.θ c (x - z) else 0
    let a := K.network.rate K.κ c
    have group (f : ρ → S → ℕ) (hf : ∀ r ∈ univ, f r ∈ T) :
        (∑ r, a r * g (f r)) = ∑ z ∈ T, (∑ r ∈ univ.filter (fun r => f r = z), a r) * g z := by
      rw [← sum_fiberwise_of_maps_to hf]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
    have he := K.balance_kernel h x
    change (∑ r, a r * g (K.network.src r)) = ∑ r, a r * g (K.network.prod r) at he
    rw [group K.network.src (by simp [T]), group K.network.prod (by simp [T]),
      ← sub_eq_zero, ← sum_sub_distrib, sum_eq_single x] at he
    · have hg : g x = 1 := by simp [g, productWeight]
      rw [hg, mul_one, mul_one, sub_eq_zero] at he
      exact he
    · intro z _ hne
      by_cases hz : z ≤ x
      · exact sub_eq_zero.mpr (congrArg (· * g z) (ih z (lt_of_le_of_ne hz hne)))
      · simp [g, hz]
    · simp [T]

-- One extra self-loop makes every reactant gcd one, even if the original network
-- consumes a species only in batches. Its two contributions to balance cancel.
omit [Fintype S] [Fintype ρ] in
private def padded : Kinetics S (Option ρ) where
  network := ⟨fun r => r.elim 1 K.network.src, fun r => r.elim 1 K.network.prod⟩
  κ r := r.elim 1 K.κ
  θ := K.θ
  rate_pos r := by cases r with
    | none => exact one_pos
    | some r => exact K.rate_pos r
  zero := K.zero
  pos := K.pos

private theorem remove_loop {π : (S → ℕ) → ℝ}
    (h : IsStationaryMeasure K.padded.network K.padded.toStochasticCRN.propensity π) :
    IsStationaryMeasure K.network K.toStochasticCRN.propensity π := by
  classical
  refine ⟨h.1, fun x => ?_⟩
  have hx := h.2 x
  rw [Fintype.sum_option, mul_add, sum_filter, Fintype.sum_option] at hx
  rw [sum_filter]
  by_cases hx' : K.padded.network.prod none ≤ x
  · have he : K.padded.network.unfire none x = x := funext fun s => Nat.sub_add_cancel (hx' s)
    rw [ite_eq_left hx', he] at hx
    exact add_left_cancel hx
  · rw [ite_eq_right hx', K.padded.toStochasticCRN.propensity_eq_zero none x hx', mul_zero] at hx
    exact add_left_cancel hx

/-- On a finite network with a positive complex-balanced concentration vector and association
rates tending to infinity, the unit-stride weights have a positive finite sum. Dividing by
that sum gives a probability distribution satisfying global balance on all count vectors.
No restriction on the gcd of the source coefficients is required. -/
theorem normalized_stationary (hc : ∀ s, 0 < c s) (hlim : ∀ s, Tendsto (K.θ s) atTop atTop)
    (hcb : K.network.IsComplexBalanced K.κ c) :
    let π := productWeight 1 K.θ c
    let Z := ∑' x, π x
    0 < Z ∧ IsStationaryMeasure K.network K.toStochasticCRN.propensity (fun x => π x / Z) ∧
      HasSum (fun x => π x / Z) 1 := by
  classical
  have hα : ∀ s, (1 : S → ℕ) s = max 1 (univ.gcd fun r => K.padded.network.src r s) := by
    intro s
    have hd : (univ.gcd fun r => K.padded.network.src r s) ∣ 1 :=
      gcd_dvd (f := fun r => K.padded.network.src r s) (mem_univ none)
    rw [Nat.dvd_one.mp hd, max_self, Pi.one_apply]
  have hp : K.padded.network.IsComplexBalanced K.padded.κ c := by
    intro z
    have hz := hcb z
    simp only [sum_filter] at hz ⊢
    rw [Fintype.sum_option, Fintype.sum_option]
    exact congrArg (_ + ·) hz
  have h := productWeight_stationary_of_isComplexBalanced K.padded.network 1 hα K.θ
    (fun s z hz => by rw [Nat.lt_one_iff.mp hz, K.zero]) K.pos K.padded.κ K.padded.rate_pos
    K.padded.toStochasticCRN.propensity
    (fun r x => by simp only [toStochasticCRN, Pi.one_apply, Nat.div_one, mul_one]; rfl) c hc hp
  obtain ⟨hZ, hstat, hsum⟩ := h.2 (K.hasSum_productWeight hc hlim).summable
  exact ⟨hZ, K.remove_loop hstat, hsum⟩

end Kinetics

end Domains.Biology.KellyWhittle
