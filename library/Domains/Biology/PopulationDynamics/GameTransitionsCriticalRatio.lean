/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import MathlibExt.Probability.MarkovChain.TwoStateStationaryMass
import MathlibExt.Analysis.IntervalIntegral.AffineScaleComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical benefit-to-cost ratio with global game transitions

Su, McAvoy, Wang and Nowak use a pair and diffusion approximation on a large random regular
population under weak selection. On the fast time scale every edge updates, and its limiting
game distribution depends on the two endpoint actions. On the slow time scale the cooperator
frequency has the first-order drift of SI Eqs. 44–45 or 67–68 with the effective game of Eq. 88.
We compare the two *fixation integrals* of this approximation, not the exact hitting probabilities
on every finite regular graph. No fixation inequality or structure-coefficient rule is assumed.

Dividing twice the drift by the variance cancels the common factor `x(1-x)` and leaves an affine
function of frequency. Its midpoint determines which end of the scale integral has more mass.
Hence only the limiting benefits on mixed and mutually cooperative edges enter the threshold.
Game zero in Lean is game one of the paper. The `Fin n` correction terms range over all the
remaining games, so a single game gives an empty correction.
-/

@[expose] public section

open Filter Topology Set
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb scaleFunction scaleDensity)

namespace Domains.Biology.PopulationDynamics.GameTransitions

/-- A global donation game has `n+1` states with `0 < c < bᵢ ≤ b₀`. For `s = 0,1,2`
cooperators on the edge, `transition s` is its stochastic matrix. Every row of its powers
converges to the same probability distribution `law s` (one aperiodic recurrent class;
transient states are allowed). The payoffs in state `i` are `(bᵢ-c,-c,bᵢ,0)`.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Model and
Materials and Methods, “Calculation of ξᵢ”, https://doi.org/10.1073/pnas.1908936116. -/
structure DonationGame (n : ℕ) where
  /-- The cooperator pays `cost > 0`.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Model. -/
  cost : ℝ
  /-- Game `i` awards `benefit i` to the partner of a cooperator.

Sources: Su et al., *Evolutionary dynamics with game transitions*, SI Eq. 54. -/
  benefit : Fin (n + 1) → ℝ
  /-- All cooperation costs are strictly positive.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Model. -/
  cost_pos : 0 < cost
  /-- The partner receives more than the donor pays in every game.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Results. -/
  cost_lt_benefit : ∀ i, cost < benefit i
  /-- No game awards a greater benefit than the reference game.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Eq. 4. -/
  benefit_le_first : ∀ i, benefit i ≤ benefit 0
  /-- `transition s` is the row-stochastic edge-game transition matrix after `s` cooperators.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Materials and Methods. -/
  transition : Fin 3 → StochasticMatrix n
  /-- `law s` is the limiting edge-game probability vector for `s` cooperators.

Sources: Su et al., *Evolutionary dynamics with game transitions*, SI §3B. -/
  law : Fin 3 → StochasticMatrix.Distribution n
  /-- Each row of the powers of the chain for `s` cooperators converges to `law s`.

Sources: Su et al., *Evolutionary dynamics with game transitions*, SI §3B. -/
  mixes : ∀ s i j, Tendsto (fun t => (transition s).matPow t i j) atTop (𝓝 ((law s).val j))

/-- Death–birth replaces a uniformly chosen player by a fitness-weighted neighbor; birth–death
lets a fitness-weighted player replace a uniformly chosen neighbor; pairwise comparison lets a
uniformly chosen player copy a random neighbor by the logistic payoff-comparison rule.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Model and
Results, “Game transitions between 2 states”, https://doi.org/10.1073/pnas.1908936116. -/
inductive UpdateRule where
  /-- Uniform death followed by fitness-proportionate reproduction among the neighbors.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Model. -/
  | deathBirth
  /-- Fitness-proportionate birth followed by replacement of a uniformly selected neighbor.

Sources: Su et al., *Evolutionary dynamics with game transitions*, Results. -/
  | birthDeath
  /-- A uniform focal player and neighbor are compared by the Fermi copying probability.

Sources: Su et al., *Evolutionary dynamics with game transitions*, SI Eq. 66. -/
  | pairwiseComparison
  deriving DecidableEq

/-- Expected benefit on an edge with `s` cooperators after fast equilibration: the limit as
`t → ∞` of `∑ᵢ P(s)^t(0,i) bᵢ`. The common-row-limit hypothesis of `DonationGame` makes the
choice of the reference starting game immaterial.

Sources: Su et al., *Evolutionary dynamics with game transitions*, SI Appendix §3B, Eq. 88,
https://doi.org/10.1073/pnas.1908936116. -/
noncomputable def edgeBenefit {n : ℕ} (G : DonationGame n) (s : Fin 3) : ℝ :=
  limUnder atTop fun t : ℕ => ∑ i, (G.transition s).matPow t 0 i * G.benefit i

private theorem edgeBenefit_eq {n : ℕ} (G : DonationGame n) (s : Fin 3) :
    edgeBenefit G s = ∑ i, (G.law s).val i * G.benefit i :=
  (tendsto_finsetSum Finset.univ fun i _ => (G.mixes s 0 i).mul_const (G.benefit i)).limUnder_eq

-- After cancellation of x(1-x), 2 drift / variance is N δ times this affine function.
-- R,S,T are the effective payoffs (P = 0); SI Eqs. 39, 44–45, 67–68, 88.
private noncomputable def gradient (r : UpdateRule) (k R S T x : ℝ) : ℝ :=
  match r with
  | .deathBirth => ((k + 1) * (1 + (k - 2) * x) * R +
      (k ^ 2 - k - 1 - (k - 2) * (k + 1) * x) * S - (1 + (k - 2) * (k + 1) * x) * T) / k
  | .birthDeath | .pairwiseComparison =>
      (1 + (k - 2) * x) * R + (1 + (k - 2) * (1 - x)) * S - (1 + (k - 2) * x) * T

/-- Drift and variance rate in the weak-selection pair approximation on a random regular graph
(`N` large, `k > 2`, `δ > 0` small). For cooperator frequency `x`, put `q=((k-2)x+1)/(k-1)`,
`A=xq`, `B=(k-2)x(1-x)/(k-1)` (oriented CC and CD frequencies). The effective payoffs are
`R,S,T,0`. For death–birth the drift is `δ/(kN)` times
`(k-2)(k+1)(1-x)AR + (k²-k-1-(k-2)(k+1)x)BS - (1+(k-2)(k+1)x)BT`, with variance `2B/N²`.
On mixed edges the cooperator's mean payoff minus the defector's is
`D=(k-1)(qR+(1-q)S)+S-((k-2)x+1)T`. Birth–death gives `(δBD/N,2B/N²)`, pairwise comparison
half these rates. The diffusion comparison requires `k > 2`: at `k = 2` the mixed-edge frequency
`B` and both moments vanish, so the drift/variance ratio gives no selection criterion for cycles.
The formulas use real division, including division by zero as zero outside the model regime.

Sources: Su et al., *Evolutionary dynamics with game transitions*, SI Appendix Eqs. 3, 39,
44–45, 66–68, 88. The birth–death drift subtracts the payoffs of the two possible parents across
a mixed edge; its neutral copying probability is twice that of pairwise comparison. -/
noncomputable def pairMoments (r : UpdateRule) (N k δ R S T x : ℝ) : ℝ × ℝ :=
  let q := ((k - 2) * x + 1) / (k - 1)
  let A := x * q
  let B := (k - 2) * x * (1 - x) / (k - 1)
  let D := (k - 1) * (q * R + (1 - q) * S) + S - ((k - 2) * x + 1) * T
  match r with
  | .deathBirth => (δ / (k * N) * ((k - 2) * (k + 1) * (1 - x) * A * R +
      (k ^ 2 - k - 1 - (k - 2) * (k + 1) * x) * B * S -
      (1 + (k - 2) * (k + 1) * x) * B * T), 2 * B / N ^ 2)
  | .birthDeath => (δ / N * B * D, 2 * B / N ^ 2)
  | .pairwiseComparison => (δ / (2 * N) * B * D, B / N ^ 2)

private theorem drift_ratio (r : UpdateRule) {N k : ℝ} (hN : 0 < N) (hk : 2 < k)
    (δ R S T : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let m := pairMoments r N k δ R S T t
    2 * m.1 / m.2 = N * δ * gradient r k R S T t := by
  intro m
  have hk₀ : k ≠ 0 := by linarith
  have hk₁ : k - 1 ≠ 0 := by linarith
  have hk₂ : k - 2 ≠ 0 := by linarith
  have ht₁ := (sub_pos.mpr ht.2).ne'
  cases r <;> dsimp [m, pairMoments, gradient] <;>
    field_simp [hN.ne', hk₀, hk₁, hk₂, ht.1.ne', ht₁] <;> ring

/-- Analytic cooperator fixation function in the large-population, first-order diffusion of the
regular-graph model with `N` players, degree `k > 2`, selection intensity `δ > 0` small, and
global game transitions. Write `R = E₂[b]-c`, `S = -c`, `T = E₁[b]`, `P = 0`, where `Eₛ[b]`
is the limit of the expected edge benefit under iteration of `transition s`. In units where the
variance is `v(x)=x(1-x)`, the drift is `Nδ v(x) L(x)/2`. For death–birth,
`k L(x) = (k+1)(1+(k-2)x)R + (k²-k-1-(k-2)(k+1)x)S - (1+(k-2)(k+1)x)T`;
for birth–death or pairwise comparison, `L(x) = (1+(k-2)x)(R-T) + (1+(k-2)(1-x))S`.
The value at `x ∈ [0,1]` is the integral of `exp(-∫₀ʸ 2 drift/v)` from `0` to `x`, divided by
the same integral to `1`. Outside the model regime this is only the totalized analytic formula.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, SI Appendix
Eqs. 39, 44–50, 67–68, 88–94, https://doi.org/10.1073/pnas.1908936116. -/
noncomputable def cooperatorFixation {n : ℕ} (G : DonationGame n) (r : UpdateRule)
    (N k : ℕ) (δ x : ℝ) : ℝ :=
  let M := pairMoments r N k δ (edgeBenefit G 2 - G.cost) (-G.cost) (edgeBenefit G 1)
  fixationProb (fun t => (M t).1) (fun t => (M t).2) x

private theorem fixation_iff_gradient {n N k : ℕ} (G : DonationGame n) (r : UpdateRule)
    (hN : 2 ≤ N) (hk : 2 < k) {δ : ℝ} (hδ : 0 < δ) :
    1 - cooperatorFixation G r N k δ (1 - 1 / N) < cooperatorFixation G r N k δ (1 / N) ↔
      0 < gradient r k (edgeBenefit G 2 - G.cost) (-G.cost) (edgeBenefit G 1) 0 +
        gradient r k (edgeBenefit G 2 - G.cost) (-G.cost) (edgeBenefit G 1) 1 := by
  let M := pairMoments r N k δ (edgeBenefit G 2 - G.cost) (-G.cost) (edgeBenefit G 1)
  let L := gradient r k (edgeBenefit G 2 - G.cost) (-G.cost) (edgeBenefit G 1)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hkr : (2 : ℝ) < k := by exact_mod_cast hk
  have ha (t : ℝ) : L t = L 0 * (1 - t) + L 1 * t := by
    cases r <;> dsimp [L, gradient] <;> ring
  have h := intervalIntegral.one_sub_scaleRatio_lt_iff_of_affine
    (g := fun t => 2 * (M t).1 / (M t).2)
    (a := N * δ * L 0) (b := N * δ * L 1) (x := 1 / N) (by
      intro t ht
      calc
        _ = N * δ * L t := drift_ratio r hp hkr δ _ _ _ ht
        _ = _ := by rw [ha t]; ring)
    (one_div_pos.mpr hp) ((div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)).2 (by linarith))
  change (1 - cooperatorFixation G r N k δ (1 - 1 / N) < cooperatorFixation G r N k δ (1 / N)) ↔
    0 < N * δ * L 0 + N * δ * L 1 at h
  exact h.trans (by rw [← mul_add, mul_pos_iff_of_pos_left (mul_pos hp hδ)])

private theorem weighted_gap {n : ℕ} (u : StochasticMatrix.Distribution n)
    (b : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, u.val i.succ * (b 0 - b i.succ) = b 0 - ∑ i, u.val i * b i := by
  calc
    _ = ∑ i, u.val i * (b 0 - b i) := by rw [Fin.sum_univ_succ]; simp
    _ = _ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, u.sum_one, one_mul]

private theorem correction_eq {n : ℕ} (G : DonationGame n) (a d : ℝ) :
    ∑ i : Fin n, (a * (G.law 1).val i.succ - d * (G.law 2).val i.succ) *
        ((G.benefit 0 - G.benefit i.succ) / G.cost) =
      (a * (G.benefit 0 - edgeBenefit G 1) - d * (G.benefit 0 - edgeBenefit G 2)) / G.cost := by
  rw [edgeBenefit_eq, edgeBenefit_eq, ← weighted_gap, ← weighted_gap]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Critical benefit-to-cost ratio under death–birth updating.** In a global donation game
with states `0,…,n`, `bᵢ > c > 0`, `b₀ ≥ bᵢ`, and one common limiting row `u(s)` for all starts
of each edge chain `P(s)`, compare the cooperator and defector fixation integrals from a single
mutant (`x=1/N`). For `N ≥ 2`, degree `k > 2`, and `δ > 0` in the reduced weak-selection model,
`ρ_C > ρ_D` iff `b₀/c > k - ∑ᵢ ξᵢ (b₀-bᵢ)/c` over nonreference states `i=1,…,n`, with
`ξᵢ = (k-1)uᵢ(1)/2 - (k+1)uᵢ(2)/2`. At `k = 2` both moments vanish and the comparison does
not apply. The finite-network interpretation uses small selection and `N ≫ k`; the equivalence
concerns the scale integrals, not exact finite-chain probabilities.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Eq. 4,
Materials and Methods and SI Appendix §3B, Eqs. 88–90, https://doi.org/10.1073/pnas.1908936116. -/
theorem deathBirth_critical_ratio {n N k : ℕ} (G : DonationGame n) (hN : 2 ≤ N) (hk : 2 < k)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - cooperatorFixation G .deathBirth N k δ (1 - 1 / N) <
        cooperatorFixation G .deathBirth N k δ (1 / N) ↔
      k - ∑ i : Fin n, (((k : ℝ) - 1) / 2 * (G.law 1).val i.succ -
        ((k : ℝ) + 1) / 2 * (G.law 2).val i.succ) * ((G.benefit 0 - G.benefit i.succ) / G.cost) <
        G.benefit 0 / G.cost := by
  rw [fixation_iff_gradient G .deathBirth hN hk hδ, correction_eq]
  have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he (U V C : ℝ) : gradient .deathBirth k (V - C) (-C) U 0 +
      gradient .deathBirth k (V - C) (-C) U 1 = (k + 1 : ℝ) * V - (k - 1 : ℝ) * U - 2 * k * C := by
    dsimp [gradient]
    field_simp [hkp.ne']
    ring
  rw [he, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ G.cost_pos]
  constructor <;> intro h <;> linarith only [h]

/-- **Benefit-gap rule under birth–death and pairwise comparison.** In a global donation game
with `bᵢ > c > 0`, focal benefit `b₀ ≥ bᵢ`, and a common limiting row `u(s)` for each conditional
edge chain, take `N ≥ 2`, `k > 2`, `δ > 0` and either indicated update. In the weak-selection,
large-regular-population diffusion, the single cooperator has a larger fixation integral than
the single defector iff `∑ᵢ (uᵢ(1)-uᵢ(2))/2 · (b₀-bᵢ)/c > 1`, over all nonreference states.
Although the threshold expression does not contain `k`, cycles (`k = 2`) require a separate
argument: the pair approximation used for both update rules has zero variance there.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Eq. 5,
Materials and Methods and SI Appendix §3B, Eqs. 93–94, https://doi.org/10.1073/pnas.1908936116. -/
theorem birthDeath_or_pairwise_critical_ratio {n N k : ℕ} (G : DonationGame n)
    {r : UpdateRule} (hr : r = .birthDeath ∨ r = .pairwiseComparison) (hN : 2 ≤ N) (hk : 2 < k)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - cooperatorFixation G r N k δ (1 - 1 / N) < cooperatorFixation G r N k δ (1 / N) ↔
      1 < ∑ i : Fin n, (((G.law 1).val i.succ - (G.law 2).val i.succ) / 2) *
        ((G.benefit 0 - G.benefit i.succ) / G.cost) := by
  rw [fixation_iff_gradient G r hN hk hδ]
  have he (i : Fin n) : ((G.law 1).val i.succ - (G.law 2).val i.succ) / 2 =
      1 / 2 * (G.law 1).val i.succ - 1 / 2 * (G.law 2).val i.succ := by ring
  simp_rw [he]
  rw [correction_eq, lt_div_iff₀ G.cost_pos, one_mul]
  have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hgrad (U V C : ℝ) : gradient r k (V - C) (-C) U 0 + gradient r k (V - C) (-C) U 1 =
      k * (V - U - 2 * C) := by
    rcases hr with rfl | rfl <;> dsimp [gradient] <;> ring
  rw [hgrad, mul_pos_iff_of_pos_left hkp]
  constructor <;> intro h <;> linarith only [h]

-- A state-independent row selects game two with its specified probability.
private theorem second_mass_of_reset (G : DonationGame 1) (s : Fin 3) {p : ℝ}
    (hp : ∀ i, (G.transition s).prob i 1 = p) : (G.law s).val 1 = p := by
  have h := (G.transition s).isStationary_of_tendsto_row (G.mixes s 0) 1
  simpa only [hp, ← Finset.sum_mul, (G.law s).sum_one, one_mul] using h.symm

/-- **State-independent two-game threshold.** In a two-state global donation game with
`b₀ ≥ b₁ > c > 0` and common limiting rows, suppose that, irrespective of the starting game,
a mixed pair moves to game two with probability `q` and a cooperating pair with probability `p`.
For `N ≥ 2`, `k > 2` and positive `δ`, the single-cooperator death–birth fixation integral exceeds
the single-defector one iff `b₀/c > k - ((k-1)q/2 - (k+1)p/2)(b₀-b₁)/c`.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Eqs. 1, 3,
https://doi.org/10.1073/pnas.1908936116. -/
theorem deathBirth_two_state_independent {N k : ℕ} (G : DonationGame 1) {p q δ : ℝ}
    (hq : ∀ i, (G.transition 1).prob i 1 = q) (hp : ∀ i, (G.transition 2).prob i 1 = p)
    (hN : 2 ≤ N) (hk : 2 < k) (hδ : 0 < δ) :
    1 - cooperatorFixation G .deathBirth N k δ (1 - 1 / N) <
        cooperatorFixation G .deathBirth N k δ (1 / N) ↔
      k - (((k : ℝ) - 1) / 2 * q - ((k : ℝ) + 1) / 2 * p) *
        ((G.benefit 0 - G.benefit 1) / G.cost) < G.benefit 0 / G.cost := by
  rw [deathBirth_critical_ratio G hN hk hδ, Fin.sum_univ_one]
  change (_ - (_ * (G.law 1).val 1 - _ * (G.law 2).val 1) * _ < _) ↔ _
  rw [second_mass_of_reset G 1 hq, second_mass_of_reset G 2 hp]
  rfl

/-- **Deterministic feedback threshold for birth–death or pairwise comparison.** For `N ≥ 2`,
`k > 2`, positive `δ` and a two-state global donation game with `b₀ ≥ b₁ > c > 0` and common
limiting rows, assume a mixed pair always enters game two and a cooperating pair always enters
game one. Under either update the single-cooperator fixation integral exceeds the single-defector
one exactly when `b₀-b₁ > 2c`, irrespective of what happens after mutual defection.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Eq. 2,
https://doi.org/10.1073/pnas.1908936116. -/
theorem benefit_gap_gt_twice_cost {N k : ℕ} (G : DonationGame 1) {r : UpdateRule}
    (hr : r = .birthDeath ∨ r = .pairwiseComparison) (hq : ∀ i, (G.transition 1).prob i 1 = 1)
    (hp : ∀ i, (G.transition 2).prob i 1 = 0) (hN : 2 ≤ N) (hk : 2 < k) {δ : ℝ} (hδ : 0 < δ) :
    1 - cooperatorFixation G r N k δ (1 - 1 / N) < cooperatorFixation G r N k δ (1 / N) ↔
      2 * G.cost < G.benefit 0 - G.benefit 1 := by
  rw [birthDeath_or_pairwise_critical_ratio G hr hN hk hδ, Fin.sum_univ_one]
  change (1 < (((G.law 1).val 1 - (G.law 2).val 1) / 2) *
    ((G.benefit 0 - G.benefit 1) / G.cost)) ↔ _
  rw [second_mass_of_reset G 1 hq, second_mass_of_reset G 2 hp, sub_zero, ← mul_div_assoc,
    lt_div_iff₀ G.cost_pos, one_mul]
  constructor <;> intro h <;> linarith only [h]

end Domains.Biology.PopulationDynamics.GameTransitions
