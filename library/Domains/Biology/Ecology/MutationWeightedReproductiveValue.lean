/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbelResolvent
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Domains.Economics.InputOutput.LeontiefNeumann
import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutation-weighted reproductive value

A population of fixed size `N` occupies the sites `Fin N` and is updated by replacement events.
Under neutral drift, `e i j = e°_ij` is the probability that the individual at site `i` replaces
the one at site `j` in one step, and `d°_i = ∑ⱼ e°_ji` is the probability that the individual at
`i` dies (`deathProb e i`). Each offspring mutates with probability `u`, `0 < u ≤ 1`.

When every `d°_i` is positive, tracing the parent of the individual at `i` backwards in time
gives the *ancestral walk* `A i j = e°_ji / d°_i` (`ancestralWalk e`), a stochastic matrix. The
classical reproductive value is `πᵢ = zᵢ / d°_i` for a stationary distribution `z` of `A`, which
is unique when some site can propagate its offspring to every site. Following the lineage of the
individual at `j` backwards, each step is mutation-free with probability `1 - u`, so the first
mutation on it falls at site `i` with weight `∑ₜ u (1 - u)ᵗ (Aᵗ)ⱼᵢ = u ((1 - (1 - u) A)⁻¹)ⱼᵢ`.
The average over a uniformly chosen start is `z^mut` (`meanFirstMutationWeight e u`), and the
mutation-weighted reproductive value is `π^mut_i = z^mut_i / d°_i`
(`mutationWeightedReproductiveValue e u`).

## Main definitions

* `ancestralWalk e`: the ancestral walk `A i j = e j i / d°_i`.
* `meanFirstMutationWeight e u`: `z^mut_i = (1 / N) ∑ⱼ u ((1 - (1 - u) A)⁻¹)ⱼᵢ`.
* `mutationWeightedReproductiveValue e u`: `π^mut_i = z^mut_i / d°_i`.

## Main results

* `mutationWeightedReproductiveValue_spec`: for nonnegative replacement weights `e` on
  `N ≥ 1` sites with every `d°_i = ∑ⱼ e j i` positive (in the model, the probability that the
  individual at `i` dies), `A` is stochastic; if some site can propagate its offspring to every
  site (through replacements of positive probability), `A` has exactly one stationary
  distribution `z`; `πᵢ = zᵢ / d°_i` solves the balance equation
  `πᵢ = (1 - d°_i) πᵢ + ∑ⱼ e°_ij πⱼ`; for `0 < u ≤ 1` the series `∑ₜ u (1 - u)ᵗ (Aᵗ)ⱼᵢ`
  converges to `u ((1 - (1 - u) A)⁻¹)ⱼᵢ`, whose rows, and `z^mut`, are probability
  distributions; when some site propagates to every site, `z^mut → z` and `π^mut → π` as
  `u → 0⁺`; at `u = 1`, `z^mut` is uniform and `π^mut_i = 1 / (N d°_i)`, and these are the limits
  as `u → 1` from below.

The limit `u → 0⁺` is the Abel limit of the ancestral walk
(`MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsGT_zero`), which needs
no aperiodicity; the uniqueness of `z` rests on the maximum principle `Matrix.eq_of_harmonic`.
The convergence of the series is the Neumann series of `(1 - u) A`, whose row sums are
`1 - u < 1` (`MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one`).

## References

* A. McAvoy and J. Wakeley, *Evaluating the structure-coefficient theorem of evolutionary game
  theory*, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119,
  <https://doi.org/10.1073/pnas.2119656119>, section "Modeling population dynamics" (Eq. (6),
  `e_ij` and `d_i`), section "Reproductive value and identity by descent" (Eqs. (7) and (8)), and
  SI Appendix, section SI.1.
-/

@[expose] public section

open Filter Matrix Topology

namespace Domains.Biology.Ecology.MutationWeightedReproductiveValue

variable {N : ℕ}

/-- **Death probability of a site.** For replacement weights $e$, the total weight
$d^\circ_i = \sum_k e_{ki}$ of the replacements of the individual at site $i$. When $e_{ji}$ is the
probability that the individual at $j$ replaces the one at $i$ in one step, $d^\circ_i$ is the
probability that the individual at $i$ dies in that step.

Source: as defined on the repository page `ancestral-walk.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits
A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119 (section "Reproductive
value and identity by descent" (`Aᵢⱼ = e°ⱼᵢ / d°ᵢ`)), and gives no full reference for it (not read;
unverified). -/
def deathProb (e : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j, e j i

/-- **Ancestral walk of a neutral replacement model.** For replacement weights
`e : Matrix (Fin N) (Fin N) ℝ`, `ancestralWalk e i j = e j i / d°_i`, where
`d°_i = ∑ₖ e k i` (`deathProb e i`), with Lean's convention `x / 0 = 0`. The source reads
`A i j` as the probability that the parent of the individual at `i` sat at `j`, given that `i`
died; that reading takes `e j i` to be the probability that the individual at `j` replaces the
one at `i` in one step, and `d°_i > 0`.

Source: A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, section
"Reproductive value and identity by descent" (`Aᵢⱼ = e°ⱼᵢ / d°ᵢ`). -/
noncomputable def ancestralWalk (e : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => e j i / deathProb e i

/-- **Mean first-mutation weights of a neutral replacement model.** For replacement weights
`e : Matrix (Fin N) (Fin N) ℝ` and `u : ℝ`, with `A = ancestralWalk e`,
`meanFirstMutationWeight e u i = (1 / N) ∑ⱼ u ((1 - (1 - u) • A)⁻¹) j i`: the average over the
sites `j` of the `(j, i)` entry of `u (1 - (1 - u) A)⁻¹`. Here `⁻¹` is Mathlib's matrix inverse,
which is `0` on a singular matrix, and `1 / N = 0` when `N = 0`.

Source: A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, Eq. (8)
(`z^mut`). -/
noncomputable def meanFirstMutationWeight (e : Matrix (Fin N) (Fin N) ℝ) (u : ℝ) :
    Fin N → ℝ :=
  fun i => 1 / (N : ℝ) * ∑ j, (u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i

/-- **Mutation-weighted reproductive value.** For replacement weights
`e : Matrix (Fin N) (Fin N) ℝ` and `u : ℝ`, the mutation-weighted reproductive value of site
`i` is `π^mut_i = z^mut_i / d°_i`, where `z^mut = meanFirstMutationWeight e u` and
`d°_i = ∑ⱼ e j i` (`deathProb e i`), with Lean's convention `x / 0 = 0`.

Source: A. McAvoy and J. Wakeley, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, section
"Reproductive value and identity by descent" (`π^mut_i := z^mut_i / d°_i`). -/
noncomputable def mutationWeightedReproductiveValue (e : Matrix (Fin N) (Fin N) ℝ) (u : ℝ) :
    Fin N → ℝ :=
  fun i => meanFirstMutationWeight e u i / deathProb e i

-- The ancestral walk of nonnegative replacement weights with positive death weights is
-- stochastic.
theorem ancestralWalk_mem_rowStochastic {e : Matrix (Fin N) (Fin N) ℝ} (he : ∀ i j, 0 ≤ e i j)
    (hd : ∀ i, 0 < deathProb e i) : ancestralWalk e ∈ rowStochastic ℝ (Fin N) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => div_nonneg (he j i) (hd i).le, fun i => ?_⟩
  simp only [ancestralWalk, of_apply]
  rw [← Finset.sum_div]
  exact div_self (hd i).ne'

-- If `d°` is positive, a chain of positive replacement weights from `k` to `j` is a path of
-- positive ancestral-walk probabilities from `j` to `k`.
theorem reflTransGen_ancestralWalk {e : Matrix (Fin N) (Fin N) ℝ}
    (hd : ∀ i, 0 < deathProb e i) {k j : Fin N}
    (hkj : Relation.ReflTransGen (fun a b => 0 < e a b) k j) :
    Relation.ReflTransGen (fun a b => 0 < ancestralWalk e a b) j k := by
  have hle : (Function.swap fun a b => 0 < e a b) ≤ fun a b => 0 < ancestralWalk e a b := by
    intro a b hab
    simp only [ancestralWalk, of_apply]
    exact div_pos hab (hd a)
  exact Relation.ReflTransGen.mono hle _ _ (Relation.reflTransGen_swap.2 hkj)

-- For nonnegative replacement weights with positive `d°` and `0 < u ≤ 1`, the resolvent
-- `u (1 - (1 - u) A)⁻¹` of the ancestral walk is the sum of the series `∑ₜ u (1 - u)ᵗ Aᵗ`,
-- entrywise, by the Neumann series of `(1 - u) A`, whose row sums are `1 - u < 1`.
theorem hasSum_ancestralWalk_pow {e : Matrix (Fin N) (Fin N) ℝ} (he : ∀ i j, 0 ≤ e i j)
    (hd : ∀ i, 0 < deathProb e i) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (j i : Fin N) :
    HasSum (fun t : ℕ => u * (1 - u) ^ t * (ancestralWalk e ^ t) j i)
      ((u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i) := by
  have hA := ancestralWalk_mem_rowStochastic he hd
  have hB0 : ∀ a b, 0 ≤ ((1 - u) • ancestralWalk e) a b := fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) (nonneg_of_mem_rowStochastic hA)
  have hBrow : ∀ a, ∑ b, ((1 - u) • ancestralWalk e) a b < 1 := fun a => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic hA, mul_one]
    linarith
  have hsum := MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one hB0 hBrow
  have hentry : HasSum (fun t : ℕ => (((1 - u) • ancestralWalk e) ^ t) j i)
      ((1 - (1 - u) • ancestralWalk e)⁻¹ j i) :=
    Pi.hasSum.1 (Pi.hasSum.1 hsum j) i
  rw [Matrix.smul_apply, smul_eq_mul]
  convert hentry.mul_left u using 1
  funext t
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- **Ancestral-walk properties of the mutation-weighted reproductive value.** Let
`e : Matrix (Fin N) (Fin N) ℝ` be nonnegative, with `N ≥ 1`; in the model, `e i j` is the
probability that the individual at site `i` replaces the one at site `j` in one step. Suppose that
every `d°_i = ∑ⱼ e j i` (`deathProb e i`; in the model, the probability that the individual at
`i` dies) is positive, and let `A = ancestralWalk e`, `z^mut = meanFirstMutationWeight e` and
`π^mut = mutationWeightedReproductiveValue e`. Then:

1. `A` is stochastic: `A i j ≥ 0` and `∑ⱼ A i j = 1`.
2. If some site `k` can propagate its offspring to every site, that is, every site `j` is reached
   from `k` by a chain of replacements of positive probability
   (`Relation.ReflTransGen (fun a b => 0 < e a b) k j`), then `A` has exactly one stationary
   distribution: one `z` with `z ≥ 0`, `∑ᵢ zᵢ = 1` and `zᵢ = ∑ⱼ zⱼ A j i`.
3. For every `z` with `zᵢ = ∑ⱼ zⱼ A j i` for all `i`, the classical reproductive value
   `πᵢ = zᵢ / d°_i` solves `πᵢ = (1 - d°_i) πᵢ + ∑ⱼ e i j πⱼ`.
4. For `0 < u ≤ 1` and all sites `j`, `i`, the series `∑ₜ u (1 - u)ᵗ (Aᵗ) j i` converges to
   `u ((1 - (1 - u) A)⁻¹) j i`.
5. For `0 < u ≤ 1`, every row of `u (1 - (1 - u) A)⁻¹` is a probability distribution: its
   entries are nonnegative and sum to `1`.
6. For `0 < u ≤ 1`, `z^mut u` is a probability distribution: `z^mut u i ≥ 0` and
   `∑ᵢ z^mut u i = 1`.
7. If some site propagates its offspring to every site, as in 2, and `z` is the stationary
   distribution of `A`, then `z^mut u → z` and `π^mut u → (zᵢ / d°_i)ᵢ` as `u → 0⁺`.
8. At `u = 1`, `z^mut 1 i = 1 / N` and `π^mut 1 i = 1 / (N d°_i)`, and `z^mut u → (1 / N)ᵢ`
   and `π^mut u → (1 / (N d°_i))ᵢ` as `u → 1` with `u ≤ 1`.

Source: A. McAvoy and J. Wakeley, *Evaluating the structure-coefficient theorem of evolutionary
game theory*, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, section "Reproductive value and
identity by descent", Eqs. (7) and (8) and the limits stated after them. The propagation
hypothesis reads their condition, in the section "Modeling population dynamics", that at least
one individual can propagate its offspring throughout the population, as chains of replacements
of positive probability. Items 2 and 7 use `MathlibExt.Probability.AbelResolvent`, and the
uniqueness in item 2 rests on the maximum principle `Matrix.eq_of_harmonic`; item 4 is the
Neumann series `MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one` for `(1 - u) A`. -/
theorem mutationWeightedReproductiveValue_spec [NeZero N] {e : Matrix (Fin N) (Fin N) ℝ}
    (he : ∀ i j, 0 ≤ e i j) (hd : ∀ i, 0 < deathProb e i) :
    ((∀ i j, 0 ≤ ancestralWalk e i j) ∧ ∀ i, ∑ j, ancestralWalk e i j = 1) ∧
    ((∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < e a b) k j) →
      ∃! z : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧
        ∀ i, z i = ∑ j, z j * ancestralWalk e j i) ∧
    (∀ z : Fin N → ℝ, (∀ i, z i = ∑ j, z j * ancestralWalk e j i) → ∀ i,
      z i / deathProb e i =
        (1 - deathProb e i) * (z i / deathProb e i) + ∑ j, e i j * (z j / deathProb e j)) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j i,
      HasSum (fun t : ℕ => u * (1 - u) ^ t * (ancestralWalk e ^ t) j i)
        ((u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i)) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j,
      (∀ i, 0 ≤ (u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i) ∧
        ∑ i, (u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i = 1) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 →
      (∀ i, 0 ≤ meanFirstMutationWeight e u i) ∧ ∑ i, meanFirstMutationWeight e u i = 1) ∧
    ((∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < e a b) k j) →
      ∀ z : Fin N → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 →
        (∀ i, z i = ∑ j, z j * ancestralWalk e j i) →
        Tendsto (meanFirstMutationWeight e) (𝓝[>] 0) (𝓝 z) ∧
        Tendsto (mutationWeightedReproductiveValue e) (𝓝[>] 0)
          (𝓝 fun i => z i / deathProb e i)) ∧
    (meanFirstMutationWeight e 1 = (fun _ => 1 / (N : ℝ)) ∧
      mutationWeightedReproductiveValue e 1 = (fun i => 1 / (N * deathProb e i)) ∧
      Tendsto (meanFirstMutationWeight e) (𝓝[≤] 1) (𝓝 fun _ => 1 / (N : ℝ)) ∧
      Tendsto (mutationWeightedReproductiveValue e) (𝓝[≤] 1)
        (𝓝 fun i => 1 / (N * deathProb e i))) := by
  have hA := ancestralWalk_mem_rowStochastic he hd
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  -- the stationarity equations in the page's form
  have hiff : ∀ w : Fin N → ℝ, w ᵥ* ancestralWalk e = w ↔
      ∀ i, w i = ∑ j, w j * ancestralWalk e j i := by
    intro w
    constructor
    · intro hw i
      rw [← congrFun hw i]
      simp [vecMul, dotProduct]
    · intro hw
      funext i
      rw [hw i]
      simp [vecMul, dotProduct]
  -- uniqueness of the stationary distribution from a propagating site
  have huniq : (∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < e a b) k j) →
      ∃! z : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧ z ᵥ* ancestralWalk e = z := by
    rintro ⟨k, hk⟩
    exact MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable hA
      (r := k) fun j => (Matrix.exists_pow_apply_pos_iff_reflTransGen
        (fun a b => nonneg_of_mem_rowStochastic hA) j k).2 (reflTransGen_ancestralWalk hd (hk j))
  -- the sum of `z^mut` over the sites
  have hsum_entry : ∀ (M : Matrix (Fin N) (Fin N) ℝ), M ∈ rowStochastic ℝ (Fin N) →
      ∑ i, 1 / (N : ℝ) * ∑ j, M j i = 1 := by
    intro M hM
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_row_of_mem_rowStochastic hM]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  -- the value at `u = 1`
  have hR1 : (1 : ℝ) • (1 - (1 - 1 : ℝ) • ancestralWalk e)⁻¹ = 1 := by simp
  have hz1 : meanFirstMutationWeight e 1 = fun _ => 1 / (N : ℝ) := by
    funext i
    simp only [meanFirstMutationWeight, hR1, Matrix.one_apply]
    simp
  -- entrywise limits of `z^mut` from limits of the resolvent
  have hlim : ∀ {l : Filter ℝ} {T : Matrix (Fin N) (Fin N) ℝ},
      Tendsto (fun u : ℝ => u • (1 - (1 - u) • ancestralWalk e)⁻¹) l (𝓝 T) →
      Tendsto (meanFirstMutationWeight e) l (𝓝 fun i => 1 / (N : ℝ) * ∑ j, T j i) := by
    intro l T hT
    refine tendsto_pi_nhds.2 fun i => ?_
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => ?_)
    exact ((continuous_id.matrix_elem j i).tendsto T).comp hT
  refine ⟨mem_rowStochastic_iff_sum.1 hA, fun hk => ?_, ?_, fun u hu0 hu1 j i =>
    hasSum_ancestralWalk_pow he hd hu0 hu1 j i, fun u hu0 hu1 j => ?_, fun u hu0 hu1 => ?_,
    fun hk z hz0 hz1 hzA' => ?_, hz1, ?_, ?_, ?_⟩
  · -- 2: unique stationary distribution
    obtain ⟨z, hz, hzu⟩ := huniq hk
    refine ⟨z, ⟨hz.1, hz.2.1, (hiff z).1 hz.2.2⟩, fun w hw => hzu w ⟨hw.1, hw.2.1, ?_⟩⟩
    exact (hiff w).2 hw.2.2
  · -- 3: the balance equation of the classical reproductive value
    intro z hz i
    have hzi : z i = ∑ j, e i j * (z j / deathProb e j) := by
      rw [hz i]
      simp only [ancestralWalk, of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hdi := (hd i).ne'
    rw [← hzi]
    field_simp
    ring
  · -- 5: rows of the resolvent are probability distributions
    have hR := MathlibExt.Probability.AbelResolvent.smul_inv_one_sub_smul_mem_rowStochastic hA
      hu0 hu1
    exact ⟨fun i => nonneg_of_mem_rowStochastic hR, sum_row_of_mem_rowStochastic hR j⟩
  · -- 6: `z^mut` is a probability distribution
    have hR := MathlibExt.Probability.AbelResolvent.smul_inv_one_sub_smul_mem_rowStochastic hA
      hu0 hu1
    refine ⟨fun i => ?_, hsum_entry _ hR⟩
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => nonneg_of_mem_rowStochastic hR)
  · -- 7: the limits as `u → 0⁺`
    have hzA := (hiff z).2 hzA'
    obtain ⟨z₀, hz₀, hz₀u⟩ := huniq hk
    have hzz : z = z₀ := hz₀u z ⟨hz0, hz1, hzA⟩
    have hT := MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsGT_zero hA
      (π := z) fun w hw0 hw1 hwA => (hz₀u w ⟨hw0, hw1, hwA⟩).trans hzz.symm
    have hzmut : Tendsto (meanFirstMutationWeight e) (𝓝[>] 0) (𝓝 z) := by
      convert hlim hT using 2 with i
      simp only [of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    refine ⟨hzmut, tendsto_pi_nhds.2 fun i => ?_⟩
    exact ((continuous_apply i).tendsto z |>.comp hzmut).div_const _
  · -- 8: the value of `π^mut` at `u = 1`
    funext i
    simp only [mutationWeightedReproductiveValue, hz1]
    rw [div_div]
  · -- 8: the limit of `z^mut` as `u → 1`
    convert hlim (MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsLE_one
      hA) using 2 with i
    simp [Matrix.one_apply]
  · -- 8: the limit of `π^mut` as `u → 1`
    have hz : Tendsto (meanFirstMutationWeight e) (𝓝[≤] 1) (𝓝 fun _ => 1 / (N : ℝ)) := by
      convert hlim (MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsLE_one
        hA) using 2 with i
      simp [Matrix.one_apply]
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := ((continuous_apply i).tendsto _ |>.comp hz).div_const (deathProb e i)
    simp only [Function.comp_def, div_div] at h
    exact h

end Domains.Biology.Ecology.MutationWeightedReproductiveValue
