/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Topology.Instances.ENat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restart schedules for a fixed completion deadline

The objective is the probability of missing a deadline, not the expected completion time. A
budget is split into positive integer blocks; a task that finishes exactly at its block limit
succeeds. The composition records the entire schedule along the branch where every run fails.
-/

namespace ProbabilityTheory.DeadlineRestart

open Finset Filter MeasureTheory Set
open scoped Topology

/-- **Completion time under a finite restart schedule.** In each block, use a fresh runtime.
If it exceeds the block length, pay that length and try the next block. A tie is a success;
exhausting the schedule gives infinite completion time.

Sources:
- M. Luby, A. Sinclair and D. Zuckerman, [*Optimal Speedup of Las Vegas Algorithms*, §1, p. 1](https://people.eecs.berkeley.edu/~sinclair/vegas.pdf#page=2), model independent runs with a sequence of cutoff times. Their Theorem 3 optimizes expected time, not the chance of meeting a given deadline.
- I. Eliazar and S. Reuveni, [*Tail-behavior roadmap for sharp restart*, §§2–3, (2)](https://arxiv.org/pdf/2004.09289v2#page=5), treat a repeated timer. Here trials stop at the end of the finite schedule. -/
@[expose] public noncomputable def finish : List ℕ → (ℕ → ℕ∞) → ℕ∞
  | [], _ => ⊤
  | b :: l, x => if x 0 ≤ b then x 0 else b + finish l (fun i ↦ x (i + 1))

private lemma miss_iff (l : List ℕ) (x : ℕ → ℕ∞) :
    (l.sum : ℕ∞) < finish l x ↔ ∀ i : Fin l.length, (l.get i : ℕ∞) < x i := by
  induction l generalizing x with
  | nil => simp [finish]
  | cons b l ih =>
    simp only [finish, List.sum_cons, Nat.cast_add, List.length_cons, Fin.forall_fin_succ,
      List.get_cons_zero, Fin.val_zero, Fin.val_succ]
    split_ifs with h
    · simp only [not_lt_of_ge h, false_and, iff_false]
      exact not_lt_of_ge (h.trans (le_add_right le_rfl))
    · rw [ENat.add_lt_add_iff_left (ENat.natCast_ne_top b)]
      simp only [lt_of_not_ge h, true_and]
      exact ih (fun i ↦ x (i + 1))

/-- **Miss probability for a prescribed integer budget split.** If $q(b)$ is the probability
of failing to finish one fresh run by time $b$, multiply $q(b)$ over the blocks. The empty
schedule has miss probability one.

Sources:
- Luby, Sinclair and Zuckerman, [§§1–2](https://people.eecs.berkeley.edu/~sinclair/vegas.pdf#page=2), for independent runs with successive time limits.
- H. Wu, [*Randomization and Restart Strategies*, §4.3.1, Theorem 4.6, pp. 38–39](https://cs.uwaterloo.ca/~vanbeek/Publications/wu.pdf#page=48), gives the completion probability for equal integer cutoffs and a leftover block. The product here allows every block to have its own length. -/
@[expose] public def scheduleTail (q : ℕ → ℝ) {n : ℕ} (c : Composition n) : ℝ :=
  (c.blocks.map q).prod

/-- **Deadline tail for independent attempts.** For independent runtimes with a common
integer-time survival function $q$, the miss probability for a schedule is the product of
its one-block tails. No density or finite-mean assumption is needed.

Source: Eliazar and Reuveni, [§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5),
for the periodic schedule and a residual block; arbitrary compositions are included here. -/
public theorem measureReal_miss_eq_scheduleTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ∞} (hi : iIndepFun X μ) (q : ℕ → ℝ)
    (hq : ∀ (i b : ℕ), μ.real (X i ⁻¹' Ioi (b : ℕ∞)) = q b) {n : ℕ} (c : Composition n) :
    μ.real {ω | (n : ℕ∞) < finish c.blocks (fun i ↦ X i ω)} = scheduleTail q c := by
  have event : {ω | (n : ℕ∞) < finish c.blocks (fun i ↦ X i ω)} =
      ⋂ i ∈ (univ : Finset (Fin c.length)), X i ⁻¹' Ioi (c.blocksFun i : ℕ∞) := by
    ext ω; simpa [Composition.blocksFun] using (miss_iff c.blocks (fun i ↦ X i ω))
  rw [event, measureReal_def, (iIndepFun.precomp Fin.val_injective hi).measure_inter_preimage_eq_mul
    univ (fun i _ ↦ (Ioi (c.blocksFun i : ℕ∞)).to_countable.measurableSet), ENNReal.toReal_prod]
  change (∏ i : Fin c.length, μ.real (X i ⁻¹' Ioi (c.blocksFun i : ℕ∞))) = _
  simp only [hq]; rw [scheduleTail, ← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  rfl

/-- **Optimal deadline tail.** Among all compositions of $n$ units of time, take the least
probability of failing to finish. Every restart is instantaneous and each new run is fresh.

Source: defined here for optimization of the deadline survival probability in Eliazar and
Reuveni, [§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
@[expose] public noncomputable def deadlineTail (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  univ.inf' univ_nonempty (scheduleTail q : Composition n → ℝ)

private lemma best_le (q : ℕ → ℝ) {n : ℕ} (c : Composition n) :
    deadlineTail q n ≤ scheduleTail q c := inf'_le _ (mem_univ c)

private lemma le_best {q : ℕ → ℝ} {n : ℕ} {a : ℝ} (h : ∀ c : Composition n, a ≤ scheduleTail q c) :
    a ≤ deadlineTail q n := le_inf' _ _ (fun c _ ↦ h c)

private lemma nonneg_tail {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) {n : ℕ} (c : Composition n) :
    0 ≤ scheduleTail q c := by
  apply List.prod_nonneg; intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact hq _

private lemma nonneg_best {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) (n : ℕ) : 0 ≤ deadlineTail q n :=
  le_best (nonneg_tail hq)

private lemma best_zero (q : ℕ → ℝ) : deadlineTail q 0 = 1 := by
  have eq (c : Composition 0) : scheduleTail q c = 1 := by
    simp [scheduleTail, c.blocks_eq_nil.mpr rfl]
  exact le_antisymm ((best_le q (Composition.ones 0)).trans_eq (eq _)) (le_best (fun c ↦ (eq c).ge))

private lemma single_tail (q : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    scheduleTail q (Composition.single n hn) = q n := by simp [scheduleTail]

private lemma joined (q : ℕ → ℝ) {n m : ℕ} (c : Composition n) (d : Composition m) :
    scheduleTail q (c.append d) = scheduleTail q c * scheduleTail q d := by
  simp [scheduleTail, Composition.append]

/-- **A deterministic deadline optimizer exists.** For each integer budget $n$ at least one
composition attains the optimal miss probability, including the empty schedule at zero.

Source: proved here for the survival product of Eliazar and Reuveni,
[§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem exists_scheduleTail_eq_deadlineTail (q : ℕ → ℝ) (n : ℕ) :
    ∃ c : Composition n, scheduleTail q c = deadlineTail q n := by
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
    (scheduleTail q : Composition n → ℝ)
  exact ⟨c, hc.symm⟩

/-- **First-block recursion for the deadline frontier.** At budget $n+1$, choose a first
block of size $j+1$ and use the optimal tail for the remaining $n-j$ units. The minimum
over $0\le j\le n$ is exactly the unrestricted optimal tail.

Source: proved here for the survival product of Eliazar and Reuveni,
[§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem deadlineTail_succ (q : ℕ → ℝ) (hq : ∀ b, 0 ≤ q b) (n : ℕ) :
    deadlineTail q (n + 1) = univ.inf' univ_nonempty
      (fun j : Fin (n + 1) ↦ q (j.val + 1) * deadlineTail q (n - j.val)) := by
  apply le_antisymm
  · apply le_inf'; intro j _
    obtain ⟨d, hd⟩ := exists_scheduleTail_eq_deadlineTail q (n - j.val)
    have he : j.val + 1 + (n - j.val) = n + 1 := by omega
    calc deadlineTail q (n + 1) = deadlineTail q (j.val + 1 + (n - j.val)) := congrArg _ he.symm
         _ ≤ _ := (best_le q ((Composition.single (j.val + 1) (by omega)).append d)).trans_eq
           (by rw [joined, single_tail, hd])
  · obtain ⟨c, hc⟩ := exists_scheduleTail_eq_deadlineTail q (n + 1)
    rw [← hc]; rcases c with ⟨l, hp, hs⟩
    cases l with
    | nil => simp at hs
    | cons b l =>
      have hb : 0 < b := hp List.mem_cons_self
      let j : Fin (n + 1) := ⟨b - 1, by simp only [List.sum_cons] at hs; omega⟩
      let d : Composition (n - j.val) := ⟨l, fun h ↦ hp (List.mem_cons_of_mem b h), by
        simp only [List.sum_cons] at hs; dsimp [j]; omega⟩
      have key := inf'_le (fun k : Fin (n + 1) ↦ q (k.val + 1) * deadlineTail q (n - k.val))
        (mem_univ j)
      refine key.trans ?_
      have ej : j.val + 1 = b := by dsimp [j]; omega
      rw [ej]; exact mul_le_mul_of_nonneg_left (best_le q d) (hq b)

/-- **Submultiplicativity of optimal deadline misses.** For budgets $m$ and $n$, the optimal
miss probability satisfies $F(m+n)\le F(m)F(n)$.

Source: proved here for the survival product of Eliazar and Reuveni,
[§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem deadlineTail_submultiplicative (q : ℕ → ℝ) : Submultiplicative (deadlineTail q) := by
  intro n m
  obtain ⟨c, hc⟩ := exists_scheduleTail_eq_deadlineTail q n
  obtain ⟨d, hd⟩ := exists_scheduleTail_eq_deadlineTail q m
  exact (best_le q (c.append d)).trans_eq (by rw [joined, hc, hd])

/-- **Greatest submultiplicative lower bound on the one-run tail.** If a nonnegative
submultiplicative sequence $g$ satisfies $g(0)\le1$ and $g(b)\le q(b)$ at every positive
block length, then $g(n)\le F(n)$ for every budget $n$. Conversely $F$ itself satisfies
both bounds.

Source: proved here by optimizing the restart survival product of Eliazar and Reuveni,
[§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem le_deadlineTail_iff {q g : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) (hg : ∀ b, 0 ≤ g b)
    (sub : Submultiplicative g) : (∀ n, g n ≤ deadlineTail q n) ↔
      g 0 ≤ 1 ∧ ∀ b, 0 < b → g b ≤ q b := by
  constructor
  · intro h; refine ⟨(h 0).trans_eq (best_zero q), fun b hb ↦ ?_⟩
    exact (h b).trans ((best_le q (Composition.single b hb)).trans_eq (single_tail q hb))
  · rintro ⟨h0, h⟩ n; apply le_best; intro c
    induction c using Composition.recOnSingleAppend with
    | zero => simpa [scheduleTail, Composition.ones] using h0
    | single_append k m c ih =>
      rw [joined, single_tail]; exact (sub _ _).trans
        (mul_le_mul (h _ (Nat.succ_pos k)) ih (hg m) (hq _))

/-- **Best single-block root survival.** For each positive integer length $b$, take the
$b$-th root of its miss probability $q(b)$, then take the infimum over lengths. This scale
includes zero tails and need not be achieved by any particular block.

Source: Eliazar and Reuveni,
[§§3, 5, (2), (10), pp. 5, 10](https://arxiv.org/pdf/2004.09289v2#page=10),
relate the asymptotic decay for a fixed period to its survival probability. Optimization over
integer lengths is defined here. -/
@[expose] public noncomputable def rootRate (q : ℕ → ℝ) : ℝ :=
  sInf ((fun b : ℕ ↦ q b ^ (b : ℝ)⁻¹) '' Ici 1)

private lemma rate_bound {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) {b : ℕ} (hb : 0 < b) :
    rootRate q ≤ q b ^ (b : ℝ)⁻¹ := by
  unfold rootRate
  refine csInf_le ?_ ⟨b, hb, rfl⟩
  exact ⟨0, fun _ ⟨i, _, hi⟩ ↦ hi ▸ Real.rpow_nonneg (hq i) _⟩

private lemma rate_nonneg {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) : 0 ≤ rootRate q := by
  unfold rootRate
  refine le_csInf ?_ ?_
  · exact ⟨_, 1, by simp, rfl⟩
  · rintro _ ⟨i, _, rfl⟩; exact Real.rpow_nonneg (hq i) _

private lemma lower (q : ℕ → ℝ) (hq : ∀ b, 0 ≤ q b) (n : ℕ) :
    (rootRate q) ^ n ≤ deadlineTail q n := by
  apply (le_deadlineTail_iff hq (fun n ↦ pow_nonneg (rate_nonneg hq) n)
    (fun i j ↦ (pow_add _ i j).le)).2 _ n
  refine ⟨by simp, fun b hb ↦ ?_⟩
  exact (pow_le_pow_left₀ (rate_nonneg hq) (rate_bound hq hb) b).trans_eq
    (Real.rpow_inv_natCast_pow (hq b) hb.ne')

/-- **Asymptotic deadline decay under arbitrary restart schedules.** The $n$-th root of
the smallest miss probability tends to $\inf_{b\ge1}q(b)^{1/b}$. Thus allowing the block
lengths to vary cannot improve on the infimum of the exponential scales of constant periods.
The limit holds even when some tails vanish or no best period exists.

Source: Eliazar and Reuveni, [§5, p. 10, (8)–(10)](https://arxiv.org/pdf/2004.09289v2#page=10),
study fixed-period asymptotics using hazard rates. The optimized integer-time root limit
is obtained here by the multiplicative form of Fekete’s lemma. -/
public theorem tendsto_deadlineTail_root (q : ℕ → ℝ) (hq : ∀ b, 0 ≤ q b) :
    Tendsto (fun n : ℕ ↦ deadlineTail q n ^ (n : ℝ)⁻¹) atTop (𝓝 (rootRate q)) := by
  let sub := deadlineTail_submultiplicative q
  have hlim := sub.tendsto_lim (nonneg_best hq)
  suffices E : sub.lim = rootRate q by rwa [E] at hlim
  apply le_antisymm
  · unfold rootRate
    refine le_csInf ?_ ?_
    · exact ⟨_, 1, by simp, rfl⟩
    rintro _ ⟨b, hb, rfl⟩
    have pos : 0 < b := hb
    refine (sub.lim_le_rpow (nonneg_best hq) pos.ne').trans ?_
    exact Real.rpow_le_rpow (nonneg_best hq b)
      ((best_le q (Composition.single b pos)).trans_eq (single_tail q pos)) (by positivity)
  · unfold Submultiplicative.lim
    refine le_csInf ?_ ?_
    · exact ⟨_, 1, by simp, rfl⟩
    rintro _ ⟨b, hb, rfl⟩
    have pos : 0 < b := hb
    have h := Real.rpow_le_rpow (pow_nonneg (rate_nonneg hq) b) (lower q hq b)
      (inv_nonneg.mpr (Nat.cast_nonneg b : 0 ≤ (b : ℝ)))
    simpa [← Real.rpow_natCast_mul, rate_nonneg hq, pos.ne'] using h

/-- **Exact optimality at multiples of a best period.** If a positive length $b$ achieves
the optimal root scale, then at every budget $mb$ the optimal miss probability is $q(b)^m$.
Repeating that length is therefore optimal at these budgets, not just in exponential rate.

Source: Eliazar and Reuveni, [§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5),
for the fixed-period product; its finite-horizon optimality here is derived. -/
public theorem deadlineTail_mul_of_best_period (q : ℕ → ℝ) (hq : ∀ b, 0 ≤ q b) {b : ℕ}
    (hb : 0 < b) (attains : q b ^ (b : ℝ)⁻¹ = rootRate q) (m : ℕ) :
    deadlineTail q (m * b) = q b ^ m := by
  have base : rootRate q ^ b = q b := by rw [← attains, Real.rpow_inv_natCast_pow (hq b) hb.ne']
  apply le_antisymm
  · have h := (deadlineTail_submultiplicative q).apply_mul_add_le m b 0 (nonneg_best hq b)
    rw [add_zero, best_zero, mul_one] at h
    have bound := (best_le q (Composition.single b hb)).trans_eq (single_tail q hb)
    exact h.trans (pow_le_pow_left₀ (nonneg_best hq _) bound _)
  · simpa only [Nat.mul_comm m b, pow_mul, base] using lower q hq (m * b)

/-- **An independent lottery over schedules cannot improve the deadline tail.** Under a
probability distribution on compositions, the average miss probability is at least the
deterministic minimum. Equality holds exactly when all positive-weight schedules attain it.

Source: proved here for the restart survival product in Eliazar and Reuveni,
[§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem lottery_tail_optimality (q : ℕ → ℝ) {n : ℕ} (p : Composition n → ℝ)
    (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) :
    deadlineTail q n ≤ ∑ c, p c * scheduleTail q c ∧
      ((∑ c, p c * scheduleTail q c) = deadlineTail q n ↔
        ∀ c, 0 < p c → scheduleTail q c = deadlineTail q n) := by
  let v := deadlineTail q n
  have pos (c : Composition n) : 0 ≤ p c * (scheduleTail q c - v) :=
    mul_nonneg (hp c) (sub_nonneg.mpr (best_le q c))
  have diff : ∑ c, p c * (scheduleTail q c - v) = (∑ c, p c * scheduleTail q c) - v := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  refine ⟨sub_nonneg.mp (diff ▸ sum_nonneg (fun c _ ↦ pos c)), ?_⟩
  constructor
  · intro he c hc; have z := (sum_eq_zero_iff_of_nonneg (fun c _ ↦ pos c)).mp
      (diff.trans (sub_eq_zero.mpr he)) c (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hc.ne')
  · intro opt; apply sub_eq_zero.mp; rw [← diff]
    apply sum_eq_zero; intro c _; by_cases z : p c = 0
    · simp [z]
    · simp [opt c (lt_of_le_of_ne (hp c) (Ne.symm z)), v]

/-- **Failure probability with a random deadline schedule.** A schedule $C$ of total
budget $n$ is sampled independently of the entire stream of mutually independent runtimes
with common tail $q$. Its miss probability is the average of the individual schedule tails
against the law of $C$. The block lengths
within $C$ need not be independent.

Source: Eliazar and Reuveni, [§3, p. 5, (2)](https://arxiv.org/pdf/2004.09289v2#page=5),
for the fixed-period survival product. The independent schedule lottery is proved here. -/
public theorem measureReal_miss_random_schedule {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ∞} (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (q : ℕ → ℝ)
    (hq : ∀ (i b : ℕ), μ.real (X i ⁻¹' Ioi (b : ℕ∞)) = q b) {n : ℕ}
    [MeasurableSpace (Composition n)] [MeasurableSingletonClass (Composition n)]
    (C : Ω → Composition n) (hC : Measurable C) (ind : IndepFun C (fun ω i ↦ X i ω) μ) :
    μ.real {ω | (n : ℕ∞) < finish (C ω).blocks (fun i ↦ X i ω)} =
      ∑ c : Composition n, μ.real (C ⁻¹' {c}) * scheduleTail q c := by
  classical
  have := hi.isProbabilityMeasure
  let S (c : Composition n) : Set (ℕ → ℕ∞) := {x | (n : ℕ∞) < finish c.blocks x}
  have meas (c : Composition n) : MeasurableSet (S c) := by
    have h : S c = ⋂ i : Fin c.length, (fun x : ℕ → ℕ∞ ↦ x i) ⁻¹' Ioi (c.blocksFun i : ℕ∞) := by
      ext x; simpa [S, Composition.blocksFun] using miss_iff c.blocks x
    rw [h]; exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply _)
      (Set.Ioi (c.blocksFun i : ℕ∞)).to_countable.measurableSet
  let Y (ω : Ω) (i : ℕ) := X i ω
  let A (c : Composition n) := (C ⁻¹' {c}) ∩ Y ⁻¹' S c
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro c d ne; apply Set.disjoint_left.mpr; intro ω hc hd
    exact ne (hc.1.symm.trans hd.1)
  have Am (c : Composition n) : MeasurableSet (A c) :=
    (hC (measurableSet_singleton _)).inter ((show Measurable Y from Measurable.of_eval hm) (meas c))
  have ev : {ω | (n : ℕ∞) < finish (C ω).blocks (fun i ↦ X i ω)} = ⋃ c, A c := by
    ext ω; simp [A, S, Y]
  rw [ev, measureReal_iUnion_fintype disj Am]
  apply sum_congr rfl; intro c _
  have eq := ind.measure_inter_preimage_eq_mul {c} (S c) (measurableSet_singleton c) (meas c)
  rw [show μ.real (A c) = μ.real (C ⁻¹' {c}) * μ.real (Y ⁻¹' S c) from
    (congrArg ENNReal.toReal eq).trans ENNReal.toReal_mul]
  rw [show μ.real (Y ⁻¹' S c) = scheduleTail q c from measureReal_miss_eq_scheduleTail hi q hq c]

/-- **Test for absence of a deadline benefit.** For a nonnegative tail with $q(0)=1$,
uninterrupted execution is optimal at every integer budget if and only if
$q(m+n)\le q(m)q(n)$ for every pair of lengths. Thus an improvement somewhere can already
be witnessed by a single split at some deadline.

Source: Eliazar and Reuveni, [§4, pp. 7–9](https://arxiv.org/pdf/2004.09289v2#page=8),
give fixed-period comparisons from monotone hazards. The discrete all-budget equivalence
is proved here without assuming hazard monotonicity. -/
public theorem deadlineTail_eq_iff (q : ℕ → ℝ) (hq : ∀ b, 0 ≤ q b) (h0 : q 0 = 1) :
    deadlineTail q = q ↔ Submultiplicative q := by
  constructor
  · intro h; exact h ▸ deadlineTail_submultiplicative q
  · intro sub; funext n
    have lb := (le_deadlineTail_iff hq hq sub).2 ⟨h0.le, fun _ _ ↦ le_rfl⟩ n
    cases n with
    | zero => rw [best_zero, h0]
    | succ n => exact le_antisymm ((best_le q (Composition.single _ (Nat.succ_pos n))).trans_eq
        (single_tail q _)) lb

/-- **Periodic schedule with a final residual block.** Use as many full blocks of length
$b>0$ as fit in the integer budget $n$, followed by one shorter block only if time remains.

Source: Eliazar and Reuveni, [§3, p. 5, before (2)](https://arxiv.org/pdf/2004.09289v2#page=5). -/
@[expose] public def periodicPlan (n b : ℕ) (hb : 0 < b) : Composition n where
  blocks := List.replicate (n / b) b ++ if n % b = 0 then [] else [n % b]
  blocks_pos := by
    intro j hj; rcases List.mem_append.mp hj with h | h
    · exact (List.eq_of_mem_replicate h) ▸ hb
    · split at h <;> simp_all; omega
  blocks_sum := by
    have E : n / b * b + n % b = n := by simpa [Nat.mul_comm] using Nat.div_add_mod n b
    rw [List.sum_append, List.sum_replicate]; split <;> simp_all

/-- **Periodic deadline survival.** At horizon $n$, a period $b$ gives miss probability
$q(b)^{\lfloor n/b\rfloor}$ times the tail at the residual length. If the remainder is zero
there is no extra trial and its factor is one.

Sources:
- H. Wu, [Theorem 4.6, pp. 38–39](https://cs.uwaterloo.ca/~vanbeek/Publications/wu.pdf#page=49), and J.-H. Lorenz, [*Completion Probabilities and Parallel Restart Strategies under an Imposed Deadline*, Theorem 3.1, (1)](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0164605), for the fixed cutoff and its residual block on one processor.
- Eliazar and Reuveni, [§3, (2)](https://arxiv.org/pdf/2004.09289v2#page=5), for the continuous-time survival product. In the integer model a tie finishes on time and a zero remainder adds no trial. -/
public theorem scheduleTail_periodic (q : ℕ → ℝ) (n b : ℕ) (hb : 0 < b) :
    scheduleTail q (periodicPlan n b hb) =
      q b ^ (n / b) * (if n % b = 0 then 1 else q (n % b)) := by
  simp only [scheduleTail, periodicPlan, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate]; split <;> simp

end ProbabilityTheory.DeadlineRestart
