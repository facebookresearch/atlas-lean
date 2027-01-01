/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipeline schedules of p, m ≥ 1 stages and micro-batches take at least (m + p − 1)(f + g) slots

How idle is a pipeline-parallel training step, whatever the order of the passes? A model is split
into $p \ge 1$ stages $s < p$, and a batch into $m \ge 1$ micro-batches $k < m$. Each micro-batch
has a forward pass of $f$ time slots and a backward pass of $g$ time slots at every stage, and times
are natural numbers. A schedule gives the start time of every pass and obeys three precedence rules:
the forward pass at stage $s + 1$ starts after the one at stage $s$ ends; the backward pass at stage
$s$ starts after the one at stage $s + 1$ ends; and the backward pass at the last stage starts after
the forward pass there ends. Each stage runs one pass at a time. The step ends with the last pass;
for $p, m \ge 1$ the number $m + p - 1$ below is a natural subtraction without truncation. For
$p, m \ge 1$, every schedule takes at least $(m + p - 1)(f + g)$ slots and the GPipe schedule
exactly that; for passes with $f + g \ge 1$, every schedule leaves at least the share
$(p - 1)/(m + p - 1)$ of the stage-slots it holds idle, and GPipe exactly this share.

* `IsPipelineSchedule`, `stepTime`: the schedules, given by the start times of the passes, and the
  end of the last pass.
* `gpipeForward`, `gpipeBackward`: the GPipe schedule, all forward passes in a wave, then all
  backward passes.
* `le_stepTime`: for $p, m \ge 1$, every schedule takes at least $(m + p - 1)(f + g)$ slots.
* `isPipelineSchedule_gpipe`, `stepTime_gpipe`: for $p \ge 1$ the GPipe schedule obeys the rules,
  and for $p, m \ge 1$ it takes $(m + p - 1)(f + g)$ slots.
* `idleShare_le`: for $p, m \ge 1$ and $f + g \ge 1$, the idle share $(pT - pm(f + g))/(pT)$ of a
  schedule with step time $T$ is at least $(p - 1)/(m + p - 1)$, with equality for GPipe.

**Reading.** For $p, m \ge 1$ stages and micro-batches, passes of $f$ and $g$ slots, the three
precedence rules and one pass at a time per stage, no order of the passes ends the step before
$(m + p - 1)(f + g)$, and GPipe reaches this time. For $f + g \ge 1$, the idle share of the
stage-slots held is at least $(p - 1)/(m + p - 1)$ for every schedule, with equality for GPipe: with
$8$ stages and $8$ micro-batches of passes of one slot it is at least $7/15$.

## References

* Y. Huang, Y. Cheng, A. Bapna, O. Firat, M. X. Chen, D. Chen, H. Lee, J. Ngiam, Q. V. Le, Y. Wu and
  Z. Chen, *GPipe: Efficient training of giant neural networks using pipeline parallelism*, Advances
  in Neural Information Processing Systems 32 (NeurIPS 2019).
* D. Narayanan, M. Shoeybi, J. Casper, P. LeGresley, M. Patwary, V. Korthikanti, D. Vainbrand, P.
  Kashinkunti, J. Bernauer, B. Catanzaro, A. Phanishayee and M. Zaharia, *Efficient large-scale
  language model training on GPU clusters using Megatron-LM*, International Conference for High
  Performance Computing, Networking, Storage and Analysis (SC), 2021.
-/

@[expose] public section

namespace Cslib.MachineLearning.PipelineBubble

open Finset

/-- **Pipeline schedule of $p$ stages and $m$ micro-batches: three precedence rules and one pass at
a time per stage.** For $p$ stages, $m$ micro-batches, forward passes of $f$ slots and backward
passes of $g$ slots, the start times $t_f(s, k)$ of the forward passes and $t_b(s, k)$ of the
backward passes form a schedule when, for all stages $s < p$ and micro-batches $k, l < m$: the
forward pass at stage $s + 1$ starts after the one at stage $s$ ends; the backward pass at stage $s$
starts after the one at stage $s + 1$ ends; the backward pass at the last stage $p - 1$ starts after
the forward pass there ends; and the sets of slots $\{u : t \le u < t + f\}$ and
$\{u : t \le u < t + g\}$ of the passes at one stage, $t$ their start times, are pairwise disjoint,
so each stage runs one pass at a time. The subtraction $p - 1$ of natural numbers is truncated at
$0$, so that for $p = 0$ the third rule concerns the stage $0$.

Source: introduced here as notation. -/
structure IsPipelineSchedule (p m f g : ℕ) (tf tb : ℕ → ℕ → ℕ) : Prop where
  forward_next : ∀ s k, s + 1 < p → k < m → tf s k + f ≤ tf (s + 1) k
  backward_prev : ∀ s k, s + 1 < p → k < m → tb (s + 1) k + g ≤ tb s k
  turn : ∀ k, k < m → tf (p - 1) k + f ≤ tb (p - 1) k
  forward_disjoint : ∀ s k l, s < p → k < m → l < m → k ≠ l →
    Disjoint (Ico (tf s k) (tf s k + f)) (Ico (tf s l) (tf s l + f))
  backward_disjoint : ∀ s k l, s < p → k < m → l < m → k ≠ l →
    Disjoint (Ico (tb s k) (tb s k + g)) (Ico (tb s l) (tb s l + g))
  mixed_disjoint : ∀ s k l, s < p → k < m → l < m →
    Disjoint (Ico (tf s k) (tf s k + f)) (Ico (tb s l) (tb s l + g))

/-- **Step time: the end of the last pass.** For $p$ stages, $m$ micro-batches, passes of $f$ and
$g$ slots and start times $t_f$ and $t_b$, the end of the last pass,
$\max_{s < p,\, k < m} \max(t_f(s, k) + f, t_b(s, k) + g)$; the maximum over the empty set, for
$p = 0$ or $m = 0$, is $0$.

Source: introduced here as notation. -/
def stepTime (p m f g : ℕ) (tf tb : ℕ → ℕ → ℕ) : ℕ :=
  (range p ×ˢ range m).sup fun x => max (tf x.1 x.2 + f) (tb x.1 x.2 + g)

/-- **Forward passes of GPipe: the pass of micro-batch $k$ at stage $s$ starts at $(s + k) f$.** For
forward passes of $f$ slots, the forward pass of micro-batch $k$ at stage $s$ starts at $(s + k) f$:
the forward passes move through the stages in a wave.

Source: the schedule of Y. Huang, Y. Cheng, A. Bapna, O. Firat, M. X. Chen, D. Chen, H. Lee, J.
Ngiam, Q. V. Le, Y. Wu and Z. Chen, *GPipe: Efficient training of giant neural networks using
pipeline parallelism*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019); written
here as notation. -/
def gpipeForward (f : ℕ) (s k : ℕ) : ℕ := (s + k) * f

/-- **Backward passes of GPipe: the pass of micro-batch $k$ at stage $s$ starts at
$(m + p - 1) f + (k + p - 1 - s) g$.** For $p$ stages, $m$ micro-batches and passes of $f$ and $g$
slots, the backward pass of micro-batch $k$ at stage $s$ starts at
$(m + p - 1) f + (k + p - 1 - s) g$: the backward passes start when all forward passes have ended
and move back through the stages in a wave. The subtractions of natural numbers are truncated at
$0$; for $s < p$ and $k < m$ no truncation occurs.

Source: the schedule of Y. Huang, Y. Cheng, A. Bapna, O. Firat, M. X. Chen, D. Chen, H. Lee, J.
Ngiam, Q. V. Le, Y. Wu and Z. Chen, *GPipe: Efficient training of giant neural networks using
pipeline parallelism*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019); written
here as notation. -/
def gpipeBackward (p m f g : ℕ) (s k : ℕ) : ℕ := (m + p - 1) * f + (k + p - 1 - s) * g

section Proofs

variable {p m f g : ℕ} {tf tb : ℕ → ℕ → ℕ}

-- every pass ends by the step time
private lemma end_le_stepTime {s k : ℕ} (hs : s < p) (hk : k < m) :
    tf s k + f ≤ stepTime p m f g tf tb ∧ tb s k + g ≤ stepTime p m f g tf tb := by
  have hmem : (s, k) ∈ range p ×ˢ range m := mem_product.2 ⟨mem_range.2 hs, mem_range.2 hk⟩
  have h := Finset.le_sup (f := fun x : ℕ × ℕ => max (tf x.1 x.2 + f) (tb x.1 x.2 + g)) hmem
  exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

-- forward passes start no earlier than `s f` at stage `s`
private lemma forward_ge (h : IsPipelineSchedule p m f g tf tb) {k : ℕ} (hk : k < m) :
    ∀ s, s < p → s * f ≤ tf s k := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have := h.forward_next s k hs hk
    have := ih (by omega)
    nlinarith

-- the backward pass at stage `s` starts at least `(p - 1 - s) g` after the one at the last stage
private lemma backward_ge (h : IsPipelineSchedule p m f g tf tb) {k : ℕ} (hk : k < m) :
    ∀ d, d < p → tb (p - 1) k + d * g ≤ tb (p - 1 - d) k := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := h.backward_prev (p - 1 - (d + 1)) k (by omega) hk
    rw [show p - 1 - (d + 1) + 1 = p - 1 - d by omega] at h2
    nlinarith

end Proofs

/-- **For $p \ge 1$ stages and $m \ge 1$ micro-batches, every pipeline schedule with passes of $f$
and $g$ slots, the three precedence rules and one pass at a time per stage takes at least
$(m + p - 1)(f + g)$ slots.** Let $p, m \ge 1$ and let $t_f, t_b$ be the start times of a pipeline
schedule. Then its step time is at least $(m + p - 1)(f + g)$.

Source: derived here, with its proof. -/
theorem le_stepTime {p m f g : ℕ} {tf tb : ℕ → ℕ → ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (h : IsPipelineSchedule p m f g tf tb) : (m + p - 1) * (f + g) ≤ stepTime p m f g tf tb := by
  set L := p - 1 with hL
  have hLp : L < p := by omega
  -- the last end at the last stage is the end of a backward pass
  obtain ⟨k₀, hk₀, hmax⟩ := (range m).exists_max_image (fun k => tb L k + g)
    (nonempty_range_iff.2 (by omega))
  set E := tb L k₀ + g with hE
  have hfwd : ∀ k ∈ range m, Ico (tf L k) (tf L k + f) ⊆ Ico (L * f) E := by
    intro k hk
    have h1 := forward_ge h (mem_range.1 hk) L hLp
    have h2 := h.turn k (mem_range.1 hk)
    rw [← hL] at h2
    have h3 := hmax k hk
    intro t ht
    simp only [mem_Ico] at ht ⊢
    omega
  have hbwd : ∀ k ∈ range m, Ico (tb L k) (tb L k + g) ⊆ Ico (L * f) E := by
    intro k hk
    have h1 := forward_ge h (mem_range.1 hk) L hLp
    have h2 := h.turn k (mem_range.1 hk)
    rw [← hL] at h2
    have h3 := hmax k hk
    intro t ht
    simp only [mem_Ico] at ht ⊢
    omega
  -- the passes at the last stage have disjoint sets of slots
  have hA : ((range m).biUnion fun k => Ico (tf L k) (tf L k + f)).card = m * f := by
    rw [card_biUnion (fun k hk l hl hkl =>
      h.forward_disjoint L k l hLp (mem_range.1 hk) (mem_range.1 hl) hkl)]
    simp
  have hB : ((range m).biUnion fun k => Ico (tb L k) (tb L k + g)).card = m * g := by
    rw [card_biUnion (fun k hk l hl hkl =>
      h.backward_disjoint L k l hLp (mem_range.1 hk) (mem_range.1 hl) hkl)]
    simp
  have hdisj : Disjoint ((range m).biUnion fun k => Ico (tf L k) (tf L k + f))
      ((range m).biUnion fun k => Ico (tb L k) (tb L k + g)) :=
    (disjoint_biUnion_left _ _ _).2 fun k hk => (disjoint_biUnion_right _ _ _).2 fun l hl =>
      h.mixed_disjoint L k l hLp (mem_range.1 hk) (mem_range.1 hl)
  have hcard : m * f + m * g ≤ E - L * f := by
    rw [← hA, ← hB, ← card_union_of_disjoint hdisj, ← Nat.card_Ico]
    exact card_le_card (union_subset (biUnion_subset.2 hfwd) (biUnion_subset.2 hbwd))
  have hEge : L * f ≤ E := by
    have h1 := forward_ge h (mem_range.1 hk₀) L hLp
    have h2 := h.turn k₀ (mem_range.1 hk₀)
    rw [← hL] at h2
    omega
  -- the backward passes of that micro-batch down to the first stage
  have hchain := backward_ge h (mem_range.1 hk₀) L (by omega)
  rw [show p - 1 - L = 0 by omega, ← hL] at hchain
  have hend := (end_le_stepTime (p := p) (m := m) (f := f) (g := g) (tf := tf) (tb := tb)
    (s := 0) (k := k₀) (by omega) (mem_range.1 hk₀)).2
  have hexp : (m + p - 1) * (f + g) = m * f + m * g + L * f + L * g := by
    rw [show m + p - 1 = m + L by omega]
    ring
  rw [hexp]
  have := Nat.sub_add_cancel hEge
  omega

/-- **For $p \ge 1$ stages, the GPipe start times obey the three precedence rules and run one pass
at a time per stage.** Let $p \ge 1$ and let $m, f, g$ be natural numbers. Then the start times
$(s + k) f$ of the forward passes and $(m + p - 1) f + (k + p - 1 - s) g$ of the backward passes
form a pipeline schedule.

Source: the schedule of Y. Huang, Y. Cheng, A. Bapna, O. Firat, M. X. Chen, D. Chen, H. Lee, J.
Ngiam, Q. V. Le, Y. Wu and Z. Chen, *GPipe: Efficient training of giant neural networks using
pipeline parallelism*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019). Derived
here: this statement and its proof. -/
theorem isPipelineSchedule_gpipe {p : ℕ} (m f g : ℕ) (hp : 1 ≤ p) :
    IsPipelineSchedule p m f g (gpipeForward f) (gpipeBackward p m f g) := by
  -- two intervals of slots, one ending before the other starts, are disjoint
  have hdis : ∀ a b c d : ℕ, b ≤ c → Disjoint (Ico a b) (Ico c d) := fun a b c d h =>
    disjoint_left.2 fun x hx hy => by
      simp only [mem_Ico] at hx hy
      omega
  refine ⟨fun s k _ _ => ?_, fun s k hs _ => ?_, fun k hk => ?_, fun s k l _ _ _ hkl => ?_,
    fun s k l hs _ _ hkl => ?_, fun s k l hs hk _ => ?_⟩
  · simp only [gpipeForward]
    exact le_of_eq (by ring)
  · simp only [gpipeBackward]
    rw [show k + p - 1 - s = (k + p - 1 - (s + 1)) + 1 by omega]
    exact le_of_eq (by ring)
  · simp only [gpipeForward, gpipeBackward]
    rw [show k + p - 1 - (p - 1) = k by omega]
    have : (p - 1 + k + 1) * f ≤ (m + p - 1) * f := Nat.mul_le_mul_right _ (by omega)
    have e : (p - 1 + k) * f + f = (p - 1 + k + 1) * f := by ring
    omega
  · simp only [gpipeForward]
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have : (s + k + 1) * f ≤ (s + l) * f := Nat.mul_le_mul_right _ (by omega)
      have e : (s + k) * f + f = (s + k + 1) * f := by ring
      exact hdis _ _ _ _ (by omega)
    · have : (s + l + 1) * f ≤ (s + k) * f := Nat.mul_le_mul_right _ (by omega)
      have e : (s + l) * f + f = (s + l + 1) * f := by ring
      exact (hdis _ _ _ _ (by omega)).symm
  · simp only [gpipeBackward]
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have : (k + p - 1 - s + 1) * g ≤ (l + p - 1 - s) * g := Nat.mul_le_mul_right _ (by omega)
      have e : (k + p - 1 - s) * g + g = (k + p - 1 - s + 1) * g := by ring
      exact hdis _ _ _ _ (by omega)
    · have : (l + p - 1 - s + 1) * g ≤ (k + p - 1 - s) * g := Nat.mul_le_mul_right _ (by omega)
      have e : (l + p - 1 - s) * g + g = (l + p - 1 - s + 1) * g := by ring
      exact (hdis _ _ _ _ (by omega)).symm
  · simp only [gpipeForward, gpipeBackward]
    have : (s + k + 1) * f ≤ (m + p - 1) * f := Nat.mul_le_mul_right _ (by omega)
    have e : (s + k) * f + f = (s + k + 1) * f := by ring
    exact hdis _ _ _ _ (by omega)

/-- **For $p \ge 1$ stages and $m \ge 1$ micro-batches, the GPipe schedule takes exactly
$(m + p - 1)(f + g)$ slots.** Let $p, m \ge 1$ and let $f, g$ be natural numbers. Then the step time
of the GPipe schedule is $(m + p - 1)(f + g)$.

Source: the schedule and its bubble are those of Y. Huang, Y. Cheng, A. Bapna, O. Firat, M. X. Chen,
D. Chen, H. Lee, J. Ngiam, Q. V. Le, Y. Wu and Z. Chen, *GPipe: Efficient training of giant neural
networks using pipeline parallelism*, Advances in Neural Information Processing Systems 32 (NeurIPS
2019). Derived here: this statement and its proof. -/
theorem stepTime_gpipe {p m : ℕ} (f g : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    stepTime p m f g (gpipeForward f) (gpipeBackward p m f g) = (m + p - 1) * (f + g) := by
  refine le_antisymm ?_ (le_stepTime hp hm (isPipelineSchedule_gpipe m f g hp))
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨hs, hk⟩ := mem_product.1 hx
  rw [mem_range] at hs hk
  simp only [gpipeForward, gpipeBackward]
  refine max_le ?_ ?_
  · have : (x.1 + x.2 + 1) * f ≤ (m + p - 1) * f := Nat.mul_le_mul_right _ (by omega)
    have e : (x.1 + x.2) * f + f = (x.1 + x.2 + 1) * f := by ring
    have e2 : (m + p - 1) * (f + g) = (m + p - 1) * f + (m + p - 1) * g := by ring
    have : 0 ≤ (m + p - 1) * g := Nat.zero_le _
    omega
  · have : (x.2 + p - 1 - x.1 + 1) * g ≤ (m + p - 1) * g := Nat.mul_le_mul_right _ (by omega)
    have e : (x.2 + p - 1 - x.1) * g + g = (x.2 + p - 1 - x.1 + 1) * g := by ring
    have e2 : (m + p - 1) * (f + g) = (m + p - 1) * f + (m + p - 1) * g := by ring
    omega

/-- **For $p \ge 1$ stages, $m \ge 1$ micro-batches and passes with $f + g \ge 1$ slots, every
pipeline schedule leaves at least the share $(p - 1)/(m + p - 1)$ of the stage-slots it holds idle,
and GPipe exactly this share.** The step holds $pT$ stage-slots, $T$ its step time, of which
$pm(f + g)$ are busy. Let $p, m \ge 1$, $f + g \ge 1$ and let $t_f, t_b$ be the start times of a
pipeline schedule with step time $T$. Then $(pT - pm(f + g))/(pT)$ is at least
$(p - 1)/(m + p - 1)$; and for the GPipe schedule it equals $(p - 1)/(m + p - 1)$.

Source: for the GPipe schedule, Y. Huang, Y. Cheng, A. Bapna, O. Firat, M. X. Chen, D. Chen, H. Lee,
J. Ngiam, Q. V. Le, Y. Wu and Z. Chen, *GPipe: Efficient training of giant neural networks using
pipeline parallelism*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), give the
bubble overhead as being of the order of $(p - 1)/(m + p - 1)$; D. Narayanan, M. Shoeybi, J. Casper,
P. LeGresley, M. Patwary, V. Korthikanti, D. Vainbrand, P. Kashinkunti, J. Bernauer, B. Catanzaro,
A. Phanishayee and M. Zaharia, *Efficient large-scale language model training on GPU clusters using
Megatron-LM*, International Conference for High Performance Computing, Networking, Storage and
Analysis (SC), 2021, give the ratio $(p - 1)/m$ of its idle time to its busy time. Derived here: the
bound for every schedule, the exact share for GPipe, and their proofs. -/
theorem idleShare_le {p m f g : ℕ} {tf tb : ℕ → ℕ → ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hfg : 1 ≤ f + g) (h : IsPipelineSchedule p m f g tf tb) :
    ((p - 1 : ℕ) : ℝ) / (m + p - 1 : ℕ) ≤
      ((p : ℝ) * stepTime p m f g tf tb - p * m * (f + g)) / (p * stepTime p m f g tf tb) ∧
    ((p - 1 : ℕ) : ℝ) / (m + p - 1 : ℕ) =
      ((p : ℝ) * stepTime p m f g (gpipeForward f) (gpipeBackward p m f g) - p * m * (f + g)) /
        (p * stepTime p m f g (gpipeForward f) (gpipeBackward p m f g)) := by
  have hmp : ((m + p - 1 : ℕ) : ℝ) = m + p - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp1 : ((p - 1 : ℕ) : ℝ) = p - 1 := by
    rw [Nat.cast_sub hp]
    push_cast
    ring
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfgR : (1 : ℝ) ≤ f + g := by exact_mod_cast hfg
  -- the step time of every schedule is at least `(m + p - 1)(f + g)`
  have key : ∀ T : ℝ, ((m : ℝ) + p - 1) * (f + g) ≤ T →
      ((p : ℝ) - 1) / (m + p - 1) ≤ (p * T - p * m * (f + g)) / (p * T) := by
    intro T hT
    have hT0 : 0 < T := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hT
    rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) hT0)]
    nlinarith [mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ p * m by positivity)]
  have ha : ((m : ℝ) + p - 1) * (f + g) ≤ stepTime p m f g tf tb := by
    have := le_stepTime hp hm h
    have h' : (((m + p - 1) * (f + g) : ℕ) : ℝ) ≤ stepTime p m f g tf tb := by exact_mod_cast this
    push_cast at h'
    rwa [hmp] at h'
  refine ⟨?_, ?_⟩
  · rw [hp1, hmp]
    exact key _ ha
  · rw [stepTime_gpipe f g hp hm, hp1, hmp]
    push_cast
    rw [hmp]
    have h1 : (m : ℝ) + p - 1 ≠ 0 := by linarith
    have h2 : (f : ℝ) + g ≠ 0 := by linarith
    have h3 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring

end Cslib.MachineLearning.PipelineBubble
