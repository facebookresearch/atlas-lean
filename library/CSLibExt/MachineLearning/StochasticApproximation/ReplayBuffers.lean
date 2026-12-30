/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Streaming.ReservoirSampling
public import CSLibExt.MachineLearning.GeneralizationBounds.SGDStability
public import MathlibExt.InformationTheory.LayeredInnerListConcatenation
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# How often a replay buffer uses each transition: first in, first out, or reservoir

A replay buffer of capacity $B$ stores transitions; at each step one transition arrives and $k$
transitions are drawn from the buffer, uniformly, with replacement and independently of each other.
A first-in-first-out buffer keeps the last $\min(m, B)$ of $m$ arrivals; a reservoir buffer keeps a
uniform sample of $\min(m, B)$ among all $m$ arrivals. How many times is a transition used, how many
are never used, and which share of the replay comes from data older than a given time?

**A full first-in-first-out buffer.** In a full buffer of capacity $B \ge 1$, the transition that
arrived $s$ steps before the current one has age $s$. The draws of the $B$ steps of its stay are
numbered $t = s k + i$ (step $s$, draw $i < k$); draw $t$ uses the transition exactly when it picks
the age $\lfloor t/k \rfloor$, so its number of uses is the number of draws $t < kB$ that agree with
$\lfloor t/k \rfloor$.

* `hitCount_binomial`: for $B \ge 1$ and $n$ independent draws, each uniform on $B$ slots, the
  number of draws that hit fixed targets has the binomial law $\mathrm{Bin}(n, 1/B)$.
* `fifo_uses`: for $B \ge 1$ and $k$ draws per step, all $kB$ draws of the stay independent and
  uniform on the $B$ slots of a full first-in-first-out buffer, a transition is used $k$ times on
  average during its stay, with variance $k(1 - 1/B)$, and never with probability $(1 - 1/B)^{kB}$.
* `fifo_never_bounds`: for $B \ge 2$ and every $k$,
  $e^{-kB/(B - 1)} \le (1 - 1/B)^{kB} \le e^{-k}$.
* `drawFrom`, `reservoirDraw`, `fifoDraw`: one draw after $m$ arrivals, numbered
  $0, \dots, m - 1$, uniform on the $\min(m, B)$ positions kept by reservoir sampling of capacity
  $B$, or on the last $\min(m, B)$ arrivals, for $B, m \ge 1$.
* `reservoirDraw_apply`: for $B \ge 1$ and $m \ge 1$, a draw from the reservoir picks each of the
  $m$ arrivals with probability $1/m$.
* `reservoir_mem`: for $1 \le B \le m$, every arrival $j < m$ is in the reservoir with probability
  $B/m$.
* `fifoDraw_apply`: for $B \ge 1$ and $m \ge 1$, a first-in-first-out draw picks each of the last
  $\min(m, B)$ arrivals with probability $1/\min(m, B)$.
* `old_share`: for $B \ge 1$, $m \ge 1$ and $\tau \le m$, a draw comes from the arrivals before
  $\tau$ with probability $\tau/m$ from the reservoir, and $(\tau - (m - B)^+)^+/\min(m, B)$ from
  the first-in-first-out buffer.
* `expected_uses`: for $B \ge 1$, the probabilities that the $k$ draws of the steps
  $j + 1, \dots, T$ pick arrival $j$ add up to $k \sum_{m = j + 1}^{T} 1/m$ for the reservoir,
  and to $k$ for the first-in-first-out buffer when $j \ge B - 1$ and $T \ge j + B$.

**Reading.** With $k$ draws per step from a full first-in-first-out buffer of capacity $B \ge 1$,
all the draws of the stay of a transition being independent and uniform on the $B$ slots, the
transition is used $\mathrm{Bin}(kB, 1/B)$ times during its stay, $k$ on average, and never with
probability $(1 - 1/B)^{kB}$, which lies between $e^{-kB/(B - 1)}$ and $e^{-k}$ for $B \ge 2$. From
a reservoir of any capacity $B \ge 1$, every draw after $m \ge 1$ arrivals is uniform on all of
them: the probabilities that the $k$ draws of the steps up to $T$ pick arrival $j$ add up to
$k \sum_{m = j + 1}^{T} 1/m$, and a draw at a step $m \ge 1$, $m \ge \tau$, comes from the arrivals
before $\tau$ with probability $\tau/m$, while a first-in-first-out draw does so with probability
$0$ once $m \ge \tau + B$.

## References

* L.-J. Lin, *Self-improving reactive agents based on reinforcement learning, planning and
  teaching*, Machine Learning 8, 1992.
* V. Mnih et al., *Human-level control through deep reinforcement learning*, Nature 518, 2015.
* J. S. Vitter, *Random sampling with a reservoir*, ACM Transactions on Mathematical Software 11,
  1985.
* D. Isele and A. Cosgun, *Selective experience replay for lifelong learning*, AAAI Conference on
  Artificial Intelligence, 2018.
* D. Rolnick, A. Ahuja, J. Schwarz, T. Lillicrap and G. Wayne, *Experience replay for continual
  learning*, Advances in Neural Information Processing Systems 32 (NeurIPS), 2019.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.StochasticApproximation.ReplayBuffers

open Cslib.Algorithms.Lean.ReservoirSampling
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply)
open CSLibExt.MachineLearning.GeneralizationBounds (indexMeasure)
open MathlibExt.InformationTheory.LayeredInnerListConcatenation (agree)

/-- **Uniform draw from a finite set.** The uniform law on a nonempty finite set of arrivals,
and the point mass at $0$ for the empty set.

Source: introduced here, as notation. -/
noncomputable def drawFrom (s : Finset ℕ) : PMF ℕ :=
  if h : s.Nonempty then uniformOfFinset s h else PMF.pure 0

/-- **Draw from a reservoir.** After $m \ge 1$ arrivals, numbered $0, \dots, m - 1$, one draw
uniform on the $\min(m, B)$ positions kept by reservoir sampling of capacity $B \ge 1$. When $B = 0$
or $m = 0$ no position is kept, and the value is the point mass at $0$.

Source: the reservoir of J. S. Vitter, *Random sampling with a reservoir*, ACM Transactions on
Mathematical Software 11, 1985, with a uniform draw from it, as in the replay buffers of D. Isele
and A. Cosgun, *Selective experience replay for lifelong learning*, AAAI Conference on Artificial
Intelligence, 2018; D. Rolnick, A. Ahuja, J. Schwarz, T. Lillicrap and G. Wayne, *Experience replay
for continual learning*, Advances in Neural Information Processing Systems 32 (NeurIPS), 2019. -/
noncomputable def reservoirDraw (B m : ℕ) : PMF ℕ :=
  (positions B m).bind drawFrom

/-- **Draw from a first-in-first-out buffer.** After $m \ge 1$ arrivals, numbered
$0, \dots, m - 1$, one draw uniform on the last $\min(m, B)$ arrivals,
$m - \min(m, B), \dots, m - 1$, for a capacity $B \ge 1$. When $B = 0$ or $m = 0$ no arrival is
kept, and the value is the point mass at $0$.

Source: the first-in-first-out buffer of experience replay: L.-J. Lin, *Self-improving reactive
agents based on reinforcement learning, planning and teaching*, Machine Learning 8, 1992; V. Mnih et
al., *Human-level control through deep reinforcement learning*, Nature 518, 2015. -/
noncomputable def fifoDraw (B m : ℕ) : PMF ℕ :=
  drawFrom (Ico (m - B) m)

/-- **For $n$ independent draws, each uniform on $B \ge 1$ slots, the number of draws that hit their
target slots has the binomial law with parameters $n$ and $1/B$.** Let $B \ge 1$, let $n$ draws be
independent and uniform on $B$ slots, and let $g$ fix a target slot for every draw. Then the number
of draws that agree with their target has the binomial law $\mathrm{Bin}(n, 1/B)$; for $j \le n$ it
equals $j$ with probability $\binom{n}{j} (1/B)^j (1 - 1/B)^{n - j}$, and for $j > n$ with
probability $0$.

Source: derived here. -/
theorem hitCount_binomial {n B : ℕ} [NeZero B] (g : Fin n → Fin B) :
    HasLaw (fun a => agree a g) (binomial n ⟨1 / B, by
      constructor <;> [positivity; exact div_le_one_of_le₀ (by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne B)) (by positivity)]⟩)
      (indexMeasure B n) ∧
    ∀ j : ℕ, (indexMeasure B n).real {a | agree a g = j} =
      n.choose j * (1 / B : ℝ) ^ j * (1 - 1 / B) ^ (n - j) := by
  have : Nonempty (Fin B) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne B)⟩⟩
  have hν : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin B))) :=
    isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  set E : Fin n → Set (Fin n → Fin B) := fun t => {a | a t = g t} with hEdef
  have hE : ∀ t, MeasurableSet (E t) := fun t => measurable_pi_apply t (measurableSet_singleton _)
  have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne B
  have hsingle : ∀ x : Fin B, uniformOn (Set.univ : Set (Fin B)) {x} = (B : ℝ≥0∞)⁻¹ := fun x => by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  have hEt : ∀ t, indexMeasure B n (E t) = (B : ℝ≥0∞)⁻¹ := fun t => by
    have : E t = Set.univ.pi (fun u => if u = t then {g t} else Set.univ) := by
      ext a
      simp only [hEdef, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h u
        by_cases hu : u = t
        · subst hu; simp [h]
        · simp [hu]
      · intro h
        simpa using h t
    rw [this, indexMeasure, Measure.pi_pi]
    rw [Finset.prod_eq_single t (fun u _ hu => by simp [hu, measure_univ]) (by simp)]
    simp [hsingle]
  have hind : iIndepSet E (indexMeasure B n) := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro S
    have : (⋂ t ∈ S, E t) = Set.univ.pi (fun u => if u ∈ S then {g u} else Set.univ) := by
      ext a
      simp only [hEdef, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h u
        by_cases hu : u ∈ S
        · simp [hu, h u hu]
        · simp [hu]
      · intro h u hu
        simpa [hu] using h u
    rw [this, indexMeasure, Measure.pi_pi]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun u => u ∈ S)]
    rw [Finset.prod_eq_one (s := univ.filter fun u => u ∉ S) (fun u hu => by
      simp only [Finset.mem_filter] at hu; simp [hu.2, measure_univ]), mul_one]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [ite_eq_left hu, hsingle, ← hEt u, indexMeasure]
  have hq : ∀ t, (indexMeasure B n).real (E t) = 1 / B := fun t => by
    rw [measureReal_def, hEt t, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hcount : ∀ a : Fin n → Fin B, agree a g = {t | a ∈ E t}.ncard := fun a => by
    simp [agree, hEdef, Set.ncard_eq_toFinset_card']
  simp_rw [hcount]
  exact ⟨hind.hasLaw_ncard_binomial hE hq, fun j => hind.measureReal_ncard_eq hE hq j⟩

/-- **When the $k$ draws of each of the $B$ steps of the stay of a transition in a full
first-in-first-out buffer of capacity $B \ge 1$ are all independent and uniform on the $B$ slots,
the transition is used $k$ times on average during its stay, and never with probability
$(1 - 1/B)^{kB}$.** Let $B \ge 1$, and let the $kB$ draws of the $B$ steps of the stay of a
transition be independent and uniform on the $B$ slots of the buffer. Number them $t = s k + i$ for
the step $s < B$ and the draw $i < k$: draw $t$ uses the transition exactly when it picks its age
$\lfloor t/k \rfloor$ at that step. Then the transition is used $k$ times on average, the variance
of its number of uses is $k(1 - 1/B)$, and it is never used with probability $(1 - 1/B)^{kB}$.

Source: the first-in-first-out buffer is that of experience replay: L.-J. Lin, *Self-improving
reactive agents based on reinforcement learning, planning and teaching*, Machine Learning 8, 1992;
V. Mnih et al., *Human-level control through deep reinforcement learning*, Nature 518, 2015. Derived
here: the mean, the variance and the probability. -/
theorem fifo_uses {B : ℕ} [NeZero B] (k : ℕ) :
    (∫ a, (agree a (Fin.divNat (n := k)) : ℝ) ∂indexMeasure B (B * k)) = k ∧
    variance (fun a => (agree a (Fin.divNat (n := k)) : ℝ)) (indexMeasure B (B * k)) =
      k * (1 - 1 / B) ∧
    (indexMeasure B (B * k)).real {a | agree a (Fin.divNat (n := k)) = 0} =
      (1 - 1 / B : ℝ) ^ (B * k) := by
  obtain ⟨hlaw, hmass⟩ := hitCount_binomial (n := B * k) (Fin.divNat (n := k))
  have hreal := (hasLaw_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
    |>.fun_comp hlaw)
  have hB : (B : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne B
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_of_hasLaw_binomial hreal]
    push_cast
    field_simp
  · rw [variance_of_hasLaw_binomial hreal]
    push_cast
    field_simp
  · rw [hmass 0]
    simp

/-- **For $B \ge 2$ and every $k$, $e^{-kB/(B - 1)} \le (1 - 1/B)^{kB} \le e^{-k}$.** Let $B \ge 2$
and $k$ be natural numbers. The number $(1 - 1/B)^{kB}$ is at least $e^{-kB/(B - 1)}$ and at most
$e^{-k}$. For $kB$ independent uniform draws on $B$ slots it is the probability that none hits its
target.

Source: written here from the bound $(1 - t/n)^n \le e^{-t}$ for $t \le n$. -/
theorem fifo_never_bounds {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Real.exp (-(k * B / (B - 1))) ≤ (1 - 1 / B : ℝ) ^ (B * k) ∧
    (1 - 1 / B : ℝ) ^ (B * k) ≤ Real.exp (-k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hB1 : (1 : ℝ) < B := by exact_mod_cast hB
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : (0 : ℝ) < (B : ℝ) - 1 := by linarith
  have hx : (0 : ℝ) < 1 - 1 / B := by rw [sub_pos, div_lt_one (by linarith)]; exact hB1
  constructor
  · have h := Real.one_add_div_pow_le_exp (m := B * k) (x := k * B / (B - 1))
      (by have : 0 ≤ (k : ℝ) * B / (B - 1) := by positivity
          have : (0 : ℝ) ≤ (B * k : ℕ) := Nat.cast_nonneg _
          linarith)
    have hbase : 1 + (k : ℝ) * B / (B - 1) / (B * k : ℕ) = (1 - 1 / (B : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [hbase, inv_pow] at h
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (pow_pos hx _) h
  · have h := Real.one_sub_div_pow_le_exp_neg (n := B * k) (t := k)
      (by push_cast; nlinarith)
    have hbase : 1 - (k : ℝ) / (B * k : ℕ) = 1 - 1 / B := by
      push_cast
      field_simp
    rwa [hbase] at h

-- Before the reservoir is full, it holds every position (a private lemma of the reservoir
-- module, repeated here).
private lemma positions_of_le {B m : ℕ} (h : m ≤ B) : positions B m = PMF.pure (range m) := by
  induction m with
  | zero => simp [positions]
  | succ m ih => simp [positions, show m < B by omega, ih (by omega), range_add_one, PMF.pure_map]

-- The number of `B`-subsets of `{0, …, m - 1}` that contain a given `j < m`.
private lemma card_filter_mem_powersetCard {B m j : ℕ} (hB : 1 ≤ B) (hj : j < m) :
    ((powersetCard B (range m)).filter (j ∈ ·)).card = (m - 1).choose (B - 1) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  have hjs : j ∉ (range m).erase j := Finset.notMem_erase j _
  have hins : range m = insert j ((range m).erase j) := (Finset.insert_erase (mem_range.2 hj)).symm
  rw [hins, powersetCard_succ_insert hjs, Finset.filter_union]
  have h1 : (powersetCard (B' + 1) ((range m).erase j)).filter (j ∈ ·) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun S hS hjS => hjs ?_
    exact (mem_powersetCard.1 hS).1 hjS
  have h2 : ((powersetCard B' ((range m).erase j)).image (insert j)).filter (j ∈ ·) =
      (powersetCard B' ((range m).erase j)).image (insert j) :=
    Finset.filter_true_of_mem fun S hS => by
      obtain ⟨T, -, rfl⟩ := mem_image.1 hS
      exact mem_insert_self j T
  rw [h1, h2, Finset.empty_union, card_image_of_injOn, card_powersetCard,
    card_erase_of_mem (mem_range.2 hj), card_range]
  · rfl
  intro T hT T' hT' hTT'
  have hjT : j ∉ T := fun h => hjs ((mem_powersetCard.1 hT).1 h)
  have hjT' : j ∉ T' := fun h => hjs ((mem_powersetCard.1 hT').1 h)
  have := congrArg (fun S => S.erase j) hTT'
  simpa [Finset.erase_insert hjT, Finset.erase_insert hjT'] using this

-- `m C(m - 1, B - 1) = B C(m, B)` for `1 ≤ B ≤ m`, as reals.
private lemma choose_identity {B m : ℕ} (hB : 1 ≤ B) (hm : B ≤ m) :
    (m : ℝ) * ((m - 1).choose (B - 1) : ℕ) = B * (m.choose B : ℕ) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have := Nat.add_one_mul_choose_eq m' B'
  simp only [Nat.add_sub_cancel]
  have h2 : ((m' + 1 : ℕ) : ℝ) * (m'.choose B' : ℕ) =
      ((m' + 1).choose (B' + 1) : ℕ) * ((B' + 1 : ℕ) : ℝ) := by exact_mod_cast this
  rw [h2]
  ring

-- A draw from a nonempty finite set, as reals.
private lemma drawFrom_apply {S : Finset ℕ} (hS : S.Nonempty) (j : ℕ) :
    (drawFrom S j).toReal = if j ∈ S then 1 / (S.card : ℝ) else 0 := by
  rw [drawFrom, dite_eq_left hS, uniformOfFinset_apply]
  split_ifs <;> simp

/-- **After $m \ge 1$ arrivals, a uniform draw from a reservoir of capacity $B \ge 1$ picks each of
the $m$ arrivals with probability $1/m$.** For $B \ge 1$ and $m \ge 1$, a draw from the reservoir of
capacity $B$ after $m$ arrivals picks arrival $j$ with probability $1/m$ if $j < m$, and $0$
otherwise.

Source: derived here. -/
theorem reservoirDraw_apply {B m : ℕ} (hB : 1 ≤ B) (hm : 1 ≤ m) (j : ℕ) :
    (reservoirDraw B m j).toReal = if j < m then 1 / (m : ℝ) else 0 := by
  rcases le_total m B with h | h
  · rw [reservoirDraw, positions_of_le h, PMF.pure_bind,
      drawFrom_apply (nonempty_range_iff.2 (by omega)), card_range]
    simp only [mem_range]
  · have hne : ((range m).powersetCard B).Nonempty :=
      powersetCard_nonempty.mpr (by simpa using h)
    have hC : (0 : ℝ) < (m.choose B : ℕ) := by exact_mod_cast Nat.choose_pos h
    rw [reservoirDraw, positions_uniform h, PMF.bind_apply, tsum_eq_sum (s := powersetCard B
      (range m)) (fun S hS => by rw [uniformOfFinset_apply, ite_eq_right hS, zero_mul]),
      ENNReal.toReal_sum (fun S _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    have hterm : ∀ S ∈ powersetCard B (range m),
        (uniformOfFinset ((range m).powersetCard B) hne S * drawFrom S j).toReal =
          (1 / (m.choose B : ℕ) : ℝ) * (if j ∈ S then 1 / (B : ℝ) else 0) := fun S hS => by
      have hcard := (mem_powersetCard.1 hS).2
      have hSne : S.Nonempty := card_pos.1 (by omega)
      rw [ENNReal.toReal_mul, drawFrom_apply hSne, hcard, uniformOfFinset_apply, ite_eq_left hS,
        card_powersetCard, card_range]
      simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    split_ifs with hj
    · rw [card_filter_mem_powersetCard hB hj]
      have hid := choose_identity hB h
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
      field_simp
      linarith
    · rw [Finset.filter_false_of_mem fun S hS hjS => hj (mem_range.1
        ((mem_powersetCard.1 hS).1 hjS)), card_empty]
      simp

/-- **After $m$ arrivals, each arrival is in the reservoir of capacity $B$, $1 \le B \le m$, with
probability $B/m$.** For $1 \le B \le m$ and $j < m$, the positions kept by reservoir sampling of
capacity $B$ after $m$ arrivals contain $j$ with probability $B/m$.

Source: derived here. -/
theorem reservoir_mem {B m j : ℕ} (hB : 1 ≤ B) (hBm : B ≤ m) (hj : j < m) :
    ∑' s, (positions B m s).toReal * (if j ∈ s then 1 else 0) = B / m := by
  have hne : ((range m).powersetCard B).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hBm)
  rw [positions_uniform hBm, tsum_eq_sum (s := powersetCard B (range m))
    (fun S hS => by rw [uniformOfFinset_apply, ite_eq_right hS, ENNReal.toReal_zero, zero_mul])]
  rw [Finset.sum_congr rfl fun S hS => by rw [uniformOfFinset_apply, ite_eq_left hS],
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_mem_powersetCard hB hj, card_powersetCard, card_range]
  have hid := choose_identity hB hBm
  have hC : (0 : ℝ) < (m.choose B : ℕ) := by exact_mod_cast Nat.choose_pos hBm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp
  linarith

/-- **After $m \ge 1$ arrivals, a uniform draw from a first-in-first-out buffer of capacity
$B \ge 1$ is uniform on the last $\min(m, B)$ arrivals.** For $B \ge 1$ and $m \ge 1$, a draw from
the first-in-first-out buffer of capacity $B$ after $m$ arrivals picks arrival $j$ with probability
$1/\min(m, B)$ if $m - B \le j < m$ (subtraction truncated at $0$), and $0$ otherwise.

Source: derived here. -/
theorem fifoDraw_apply {B m : ℕ} (hB : 1 ≤ B) (hm : 1 ≤ m) (j : ℕ) :
    (fifoDraw B m j).toReal = if m - B ≤ j ∧ j < m then 1 / ((min m B : ℕ) : ℝ) else 0 := by
  have hne : (Ico (m - B) m).Nonempty := nonempty_Ico.2 (by omega)
  rw [fifoDraw, drawFrom_apply hne, Nat.card_Ico, show m - (m - B) = min m B by omega]
  simp only [mem_Ico]

/-- **After $m \ge 1$ arrivals, a draw comes from the first $\tau \le m$ arrivals with probability
$\tau/m$ from a reservoir, and with probability $(\tau - (m - B)^+)^+/\min(m, B)$ from a
first-in-first-out buffer, both of capacity $B \ge 1$.** For $B \ge 1$, $m \ge 1$ and $\tau \le m$,
a draw after $m$ arrivals comes from the arrivals $0, \dots, \tau - 1$ with probability $\tau/m$
from the reservoir of capacity $B$, and with probability $(\tau - (m - B))/\min(m, B)$, the
subtractions truncated at $0$, from the first-in-first-out buffer of capacity $B$.

Source: derived here. -/
theorem old_share {B m τ : ℕ} (hB : 1 ≤ B) (hm : 1 ≤ m) (hτ : τ ≤ m) :
    ∑ j ∈ range τ, (reservoirDraw B m j).toReal = τ / m ∧
    ∑ j ∈ range τ, (fifoDraw B m j).toReal = (τ - (m - B) : ℕ) / ((min m B : ℕ) : ℝ) := by
  constructor
  · rw [Finset.sum_congr rfl fun j hj => by
      rw [reservoirDraw_apply hB hm, ite_eq_left (by have := mem_range.1 hj; omega)]]
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  · rw [Finset.sum_congr rfl (g := fun j => if m - B ≤ j then 1 / ((min m B : ℕ) : ℝ) else 0)
      fun j hj => by
        rw [fifoDraw_apply hB hm]
        exact if_congr (by have := mem_range.1 hj; omega) rfl rfl]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show (range τ).filter (fun j => m - B ≤ j) = Ico (m - B) τ by ext j; simp; omega,
      Nat.card_Ico]
    ring

/-- **For a capacity $B \ge 1$ and $k$ draws per step, the probabilities that the draws of the steps
$j + 1, \dots, T$ pick arrival $j$ add up to $k \sum_{m = j + 1}^{T} 1/m$ for a reservoir, and to
$k$ for a first-in-first-out buffer that is full when $j$ arrives and $T \ge j + B$.** For
$B \ge 1$, $k$ draws per step and arrivals $j$, $T$: the probabilities that the $k$ draws of the
steps $m = j + 1, \dots, T$ pick arrival $j$ add up to $k \sum_{m = j + 1}^{T} 1/m$ for the
reservoir of capacity $B$, and to $k$ for the first-in-first-out buffer of capacity $B$ when
$j \ge B - 1$ and $T \ge j + B$.

Source: derived here. -/
theorem expected_uses {B : ℕ} (hB : 1 ≤ B) (k j T : ℕ) :
    ∑ m ∈ Ioc j T, k * (reservoirDraw B m j).toReal = k * ∑ m ∈ Ioc j T, (1 / m : ℝ) ∧
    (B ≤ j + 1 → j + B ≤ T → ∑ m ∈ Ioc j T, k * (fifoDraw B m j).toReal = k) := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := mem_Ioc.1 hm
    rw [reservoirDraw_apply hB (by omega), ite_eq_left (by omega)]
  · intro hjB hT
    rw [Finset.sum_congr rfl (g := fun m => if m ≤ j + B then (k : ℝ) * (1 / (B : ℝ)) else 0)
      fun m hm => by
        have := mem_Ioc.1 hm
        rw [fifoDraw_apply hB (by omega), mul_ite, mul_zero]
        exact if_congr (by omega) (by rw [show min m B = B by omega]) rfl]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show (Ioc j T).filter (fun m => m ≤ j + B) = Ioc j (j + B) by ext m; simp; omega,
      Nat.card_Ioc, show j + B - j = B by omega]
    have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    field_simp

end Cslib.MachineLearning.StochasticApproximation.ReplayBuffers
