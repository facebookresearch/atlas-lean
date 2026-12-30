/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.IdentificationCharacteristicTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finding the best of K coins when one is better by ε needs about K/ε² flips

**Question.** Among $K$ coins, one lands heads with probability $1/2 + \varepsilon$ and the others
with probability $1/2$. A procedure flips the coins one at a time, chooses when to stop and names a
coin. How many flips must it make on average to name the better coin with error at most $\delta$?

* `oneAhead`: the Bernoulli instance with arm $0$ of mean $1/2 + \varepsilon$ and $K - 1$ arms of
  mean $1/2$.
* `ofReal_le_characteristicTime`: for $K \ge 2$ and $0 < \varepsilon \le 1/4$, its characteristic
  time is at least $3(K - 1)/(8\varepsilon^2)$.
* `ofReal_mul_le_expectedStop`: every procedure that names the best arm with error at most
  $\delta < 1/2$ on every Bernoulli instance takes on this instance at least
  $3(K - 1)\,\mathrm{kl}(\delta, 1 - \delta)/(8\varepsilon^2)$ samples on average, with
  $\mathrm{kl}$ the binary relative entropy.

**Reading.** The bound counts about $1/\varepsilon^2$ samples for each of the $K - 1$ worse arms:
raising any of them slightly above $1/2 + \varepsilon$ would make it the best.

## References

* S. Mannor and J. N. Tsitsiklis, *The sample complexity of exploration in the multi-armed bandit
  problem*, Journal of Machine Learning Research 5 (2004), 623–648.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.BestArmOneAhead

open MeasureTheory ProbabilityTheory Finset Filter Topology
open MathlibExt.InformationTheory (binaryRelativeEntropy binaryRelativeEntropy_eq_ofReal
  binaryRelativeEntropy_eq_zero_iff)
open scoped ENNReal

variable {K : ℕ}

/-- **One arm ahead by ε.** For $K \ge 1$ arms and $0 < \varepsilon \le 1/4$, the Bernoulli
instance in which arm $0$ has success probability $1/2 + \varepsilon$ and every other arm has
success probability $1/2$; its best arm is arm $0$.

Source: S. Mannor and J. N. Tsitsiklis, *The sample complexity of exploration in the multi-armed
bandit problem*, Journal of Machine Learning Research 5 (2004), in substance. -/
noncomputable def oneAhead (K : ℕ) [NeZero K] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    BernoulliIdentificationInstance K where
  prob a := if a = 0 then ⟨1 / 2 + ε, by constructor <;> linarith⟩ else ⟨1 / 2, by norm_num⟩
  interior a := by split_ifs <;> constructor <;> simp <;> linarith
  best := 0
  uniqueBest a ha := by
    simp only [ha, ↓reduceIte]
    exact Subtype.mk_lt_mk.2 (by linarith)

-- The divergence of the probability `1/2` from `1/2 + h`, as a real number.
private noncomputable def div (h : ℝ) : ℝ :=
  1 / 2 * Real.log (1 / 2 / (1 / 2 + h)) + (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - (1 / 2 + h)))

-- The divergence of `1/2` from `1/2 + h`.
private theorem binaryRelativeEntropy_half {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1 / 2) :
    binaryRelativeEntropy ⟨1 / 2, by norm_num⟩ ⟨1 / 2 + h, by constructor <;> linarith⟩ =
      ENNReal.ofReal (div h) := by
  rw [binaryRelativeEntropy_eq_ofReal]
  · rfl
  · intro hp
    have := congrArg Subtype.val hp
    simp at this
    linarith
  · intro hp
    have := congrArg Subtype.val hp
    simp at this
    linarith

-- The divergence is at most `8 ε ^ 2 / 3` for `0 < ε ≤ 1/4`.
private theorem div_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : div ε ≤ 8 * ε ^ 2 / 3 := by
  have h1 : 0 < 1 / 2 + ε := by linarith
  have h2 : 0 < 1 - (1 / 2 + ε) := by linarith
  have hq : 0 < 1 - 4 * ε ^ 2 := by nlinarith
  have hprod : 1 / 2 / (1 / 2 + ε) * ((1 - 1 / 2) / (1 - (1 / 2 + ε))) = 1 / (1 - 4 * ε ^ 2) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' hq.ne']
    ring
  have hlog : Real.log (1 / 2 / (1 / 2 + ε)) + Real.log ((1 - 1 / 2) / (1 - (1 / 2 + ε))) ≤
      1 / (1 - 4 * ε ^ 2) - 1 := by
    rw [← Real.log_mul (by positivity) (by positivity), hprod]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hfrac : 1 / (1 - 4 * ε ^ 2) - 1 ≤ 16 * ε ^ 2 / 3 := by
    rw [div_sub_one hq.ne', div_le_div_iff₀ hq (by norm_num)]
    have hs : ε ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ε)]
  unfold div
  linarith

-- The divergence is continuous at every `0 ≤ ε < 1/2`.
private theorem continuousAt_div {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) : ContinuousAt div ε := by
  unfold div
  have ha : (1 / 2 + ε) ≠ 0 := by linarith
  have hb : (1 - (1 / 2 + ε)) ≠ 0 := by linarith
  have hc : 1 / 2 / (1 / 2 + ε) ≠ 0 := div_ne_zero (by norm_num) ha
  have hd : (1 - 1 / 2) / (1 - (1 / 2 + ε)) ≠ 0 := div_ne_zero (by norm_num) hb
  fun_prop (disch := assumption)

-- The arm `b` raised to the success probability `1/2 + h`, which makes it the best.
private noncomputable def raise [NeZero K] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (b : Fin K)
    {h : ℝ} (hh : ε < h) (hh' : h < 1 / 2) : BernoulliIdentificationInstance K where
  prob a := if a = b then ⟨1 / 2 + h, by constructor <;> linarith⟩ else (oneAhead K hε hε').prob a
  interior a := by
    split_ifs
    · constructor <;> simp <;> linarith
    · exact (oneAhead K hε hε').interior a
  best := b
  uniqueBest a ha := by
    simp only [ha, ↓reduceIte, oneAhead]
    split_ifs <;> exact Subtype.mk_lt_mk.2 (by linarith)

-- Some arm other than `0` has weight at most `1 / (K - 1)`.
private theorem exists_le_inv [NeZero K] (hK : 2 ≤ K) (w : PMF (Fin K)) :
    ∃ b : Fin K, b ≠ 0 ∧ w b ≤ ((K - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  by_contra hcon
  push Not at hcon
  have hne : ((univ : Finset (Fin K)).erase 0).Nonempty :=
    ⟨⟨1, by omega⟩, mem_erase.2 ⟨fun h => by simp [Fin.ext_iff] at h, mem_univ _⟩⟩
  have hlt := ENNReal.sum_lt_sum_of_nonempty hne fun b hb => hcon b (ne_of_mem_erase hb)
  have hcard : ((univ : Finset (Fin K)).erase 0).card = K - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [sum_const, hcard, nsmul_eq_mul, ENNReal.mul_inv_cancel (by norm_cast; omega)
    (ENNReal.natCast_ne_top _)] at hlt
  have hle : ∑ b ∈ (univ : Finset (Fin K)).erase 0, w b ≤ 1 := by
    calc ∑ b ∈ (univ : Finset (Fin K)).erase 0, w b ≤ ∑ b, w b :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = 1 := by
          have := w.tsum_coe
          rwa [tsum_fintype] at this
  exact absurd hlt (not_lt.2 hle)

-- Against every sampling vector, some alternative has information rate at most
-- `8 ε ^ 2 / (3 (K - 1))`.
private theorem rate_le [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (w : PMF (Fin K)) :
    ⨅ l : {l : BernoulliIdentificationInstance K // l.best ≠ (oneAhead K hε hε').best},
        ∑ a, w a * binaryRelativeEntropy ((oneAhead K hε hε').prob a) (l.val.prob a) ≤
      ENNReal.ofReal (8 * ε ^ 2 / (3 * (K - 1))) := by
  classical
  obtain ⟨b, hb0, hwb⟩ := exists_le_inv hK w
  set μ := oneAhead K hε hε'
  have hμb : μ.prob b = ⟨1 / 2, by norm_num⟩ := by simp [μ, oneAhead, hb0]
  -- every raise of `b` above `1/2 + ε` bounds the infimum
  have hraise : ∀ h, ε < h → h < 1 / 2 →
      ⨅ l : {l : BernoulliIdentificationInstance K // l.best ≠ μ.best},
        ∑ a, w a * binaryRelativeEntropy (μ.prob a) (l.val.prob a) ≤
          w b * ENNReal.ofReal (div h) := by
    intro h hh hh'
    let l := raise hε hε' b hh hh'
    have hl : l.best ≠ μ.best := hb0
    refine (iInf_le _ ⟨l, hl⟩).trans (le_of_eq ?_)
    rw [sum_eq_single b]
    · congr 1
      rw [hμb]
      have : l.prob b = ⟨1 / 2 + h, by constructor <;> linarith⟩ := by simp [l, raise]
      rw [this, binaryRelativeEntropy_half (by linarith) hh']
    · intro a _ hab
      have : l.prob a = μ.prob a := by simp [l, raise, hab, μ]
      simp only
      rw [this, (binaryRelativeEntropy_eq_zero_iff _ _).2 rfl, mul_zero]
    · simp
  -- let the raise tend to `1/2 + ε`
  have hlim : Tendsto (fun h => w b * ENNReal.ofReal (div h)) (𝓝[>] ε)
      (𝓝 (w b * ENNReal.ofReal (div ε))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuousAt_div hε.le (by linarith)).tendsto.mono_left nhdsWithin_le_nhds))
      (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (w.coe_le_one b)))
  have hinf := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show ε < 1 / 2 by linarith)] with h hh
    exact hraise h hh.1 hh.2)
  refine hinf.trans ?_
  have hK1 : (0 : ℝ) < K - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hcast : ((K - 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (K - 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hK1, ← ENNReal.ofReal_natCast, Nat.cast_sub (by omega),
      Nat.cast_one]
  calc w b * ENNReal.ofReal (div ε)
      ≤ ENNReal.ofReal (1 / (K - 1)) * ENNReal.ofReal (8 * ε ^ 2 / 3) :=
        mul_le_mul' (hcast ▸ hwb) (ENNReal.ofReal_le_ofReal (div_le hε hε'))
    _ = ENNReal.ofReal (8 * ε ^ 2 / (3 * (K - 1))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **For K ≥ 2 and 0 < ε ≤ 1/4, the instance with one arm ahead by ε has characteristic time at
least 3(K − 1)/(8ε²).** Let $K \ge 2$ and $0 < \varepsilon \le 1/4$. For the Bernoulli instance
with arm $0$ of success probability $1/2 + \varepsilon$ and $K - 1$ arms of success probability
$1/2$, the characteristic time of best-arm identification is at least $3(K - 1)/(8\varepsilon^2)$.

Source: S. Mannor and J. N. Tsitsiklis, *The sample complexity of exploration in the multi-armed
bandit problem*, Journal of Machine Learning Research 5 (2004), in substance; the constant is
derived here. -/
theorem ofReal_le_characteristicTime [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ENNReal.ofReal (3 * (K - 1) / (8 * ε ^ 2)) ≤ (oneAhead K hε hε').characteristicTime := by
  have hK1 : (0 : ℝ) < K - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hpos : 0 < 8 * ε ^ 2 / (3 * (K - 1)) := by positivity
  have heq : 3 * ((K : ℝ) - 1) / (8 * ε ^ 2) = (8 * ε ^ 2 / (3 * (K - 1)))⁻¹ := by
    rw [inv_div]
  rw [heq, ENNReal.ofReal_inv_of_pos hpos]
  unfold BernoulliIdentificationInstance.characteristicTime identificationCharacteristicTime
  exact ENNReal.inv_le_inv.2 (iSup_le fun w => rate_le hK hε hε' w)

/-- **For K ≥ 2 and 0 < ε ≤ 1/4, on the Bernoulli instance with one arm of mean 1/2 + ε and K − 1
arms of mean 1/2, every procedure that names the best arm with error at most δ on every Bernoulli
instance, for 0 < δ < 1/2, takes at least 3(K − 1) kl(δ, 1 − δ)/(8ε²) samples on average.**
Let $K \ge 2$, $0 < \varepsilon \le 1/4$ and $0 < \delta < 1/2$. Let a sampling policy, a
stopping time and a recommendation name the best arm with error at most $\delta$ on every
Bernoulli instance with interior success probabilities and a unique best arm. Then on the instance
with arm $0$ of success probability $1/2 + \varepsilon$ and $K - 1$ arms of success probability
$1/2$, the expected number of samples is at least

$$\frac{3 (K - 1)}{8 \varepsilon^2}\, \mathrm{kl}(\delta, 1 - \delta),$$

with $\mathrm{kl}$ the binary relative entropy in nats.

Source: S. Mannor and J. N. Tsitsiklis, *The sample complexity of exploration in the multi-armed
bandit problem*, Journal of Machine Learning Research 5 (2004), in substance; the constant is
derived here. -/
theorem ofReal_mul_le_expectedStop [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) {π : Policy K} {τ : Trajectory K → WithTop ℕ}
    {recommend : Trajectory K → Fin K} {δ : unitInterval}
    (ok : IsCorrectBernoulliIdentification π τ recommend δ) (h0 : 0 < (δ : ℝ))
    (hhalf : (δ : ℝ) < 1 / 2) :
    ENNReal.ofReal (3 * (K - 1) / (8 * ε ^ 2)) * binaryRelativeEntropy δ (unitInterval.symm δ) ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (oneAhead K hε hε').bandit π :=
  (mul_le_mul_left (ofReal_le_characteristicTime hK hε hε') _).trans
    (characteristicTime_mul_binaryRelativeEntropy_le_expectedStop _ ok h0 hhalf)

end Cslib.MachineLearning.Bandit.BestArmOneAhead
