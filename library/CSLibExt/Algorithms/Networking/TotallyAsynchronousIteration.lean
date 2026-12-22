/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The totally asynchronous iteration model: absolutely summable variant

`IsAbsolutelySummableAsynchronousRun` is the absolutely summable variant of Bertsekas's
continuous-time buffer model for a self-map of a set of extended-real vectors. It gives an
exact accounting of buffer changes even when writes accumulate: the clipped change over
`(s, t]` is the sum of the clipped write jumps there. The unordered sum requires absolute
summability, which rule (3) in Bertsekas's §2 does not impose.

The schedule records the start and finish of each buffer write. Immediately before Assumption A
(p. 112), Bertsekas says there are no other assumptions on the length, timing, or sequencing
of the intervals. The variant does not require sequence indexing or local finiteness. The
completion times of each buffer are unbounded, and the input times of its writes escape every
bound as the completion times tend to infinity. Neither condition bounds the duration of
individual operations.

## Relation to the convergence proposition

The one-node, one-coordinate run in `TotallyAsynchronousIterationRightAccumulationTests`
starts with value zero under the map $x \mapsto \min(2x, 1)$ on finite values, which fixes 0 and 1.
Its computations on $[t_{n+1}, t_n]$, where $t_n = 1 + 2^{-n}$, write $2^{-n}$ at $t_n$.
The trace is continuous at time 1 and changes only at completions. Unit-length computations
from time 2 onward satisfy Assumption A while keeping the value at one. The run satisfies the
absolutely summable variant, and a literal reading of Bertsekas's §2 interval and update rules
does not exclude it. The sets $X^k = \{0\}$ satisfy Assumption B, but the trace leaves them,
so preservation at (19) fails. It converges to the different fixed point 1, not to 0 as selected
by these sets in (10). The changing writes after time 1 have no first completion.
Local finiteness (finitely many completions per buffer in each bounded interval) excludes this
trace; we do not prove a corrected convergence theorem here.

## References

* Dimitri P. Bertsekas, *Distributed asynchronous computation of fixed points*,
  Mathematical Programming **27** (1983), 107–120, §2, pp. 110–112, equations (7)–(8),
  rules (1)–(3) and Assumption A; §3, Assumption B and the convergence proposition.
-/

public section

namespace Cslib.Algorithms.Networking.AsynchronousIteration

open Filter Set
open scoped NNReal Topology

variable {I : Type*} {n : ℕ}

/-- **The totally asynchronous iteration model (absolutely summable variant).** For a
self-map `f` of a set `X` of extended-real vectors indexed by `I`, the fibers of
`owner : I → Fin n` are the coordinate blocks of the `n` nodes. Blocks may be empty.
`x t j i` is node `j`'s estimate of coordinate `i` at nonnegative real time `t`; the buffer
`Bⱼₘ` at `j` consists of the coordinates owned by `m`. The set `writes j m` records pairs
`(s, t)` of input and completion times for this buffer. Its update times are
`Prod.snd '' writes j m`; there is no sample time assigned at other times.

The run obeys these seven laws:

* Every write interval has positive length.
* Write intervals for the same buffer have disjoint interiors.
* A computation and an outgoing transmission at the same node may share endpoints, but their
  interiors are disjoint.
* A computation applies `f` to its start vector in `X` and writes the node's block of the result
  at completion (8).
* A transmission copies the sender's owned block from the start to the receiver at the end (7).
* For each node `j` and coordinate `i`, use only writes to `j`'s buffer for `i`, namely
  `writes j (owner i)`. For all real bounds `lo ≤ hi` and times `s ≤ t`, the clipped jumps of
  those writes completing in `(s, t]` sum absolutely to the clipped change of `i` at `j`.
* Assumption A: for each node `m` and time `a`, one window `[a, b]` with `b > a` contains a
  complete computation of `m` and a complete transmission from `m` to each other node.

Each jump is the difference between values clipped to `[lo, hi]` at completion and input time,
and the change is the difference of the clipped values at `t` and `s`. The clipped jump-sum
law encodes Bertsekas's rule (3): buffer changes are accounted for by
write completions. The unordered real sum adds absolute summability, which the source does
not require. This variant gives a model with exact jump accounting for accumulating writes,
not a hypothesis for fixed-point convergence. For example, jumps $(-1)^{n+1}/(n+1)$ for
$n \ge 1$ at $t_n = 1 - 1/(n+1)$, starting at zero, converge in time order but are not
allowed: their absolute values do not sum to a finite real even after clipping to $[0,1]$.

Values at completions are the new values, including when an operation starts at that time.
Initial buffers need not match across nodes; membership in `X` is required at computation
starts, not at every time. Time outside a node's computations and outgoing transmissions
is idle. Outgoing transmissions to different recipients may overlap, and receiving does
not interrupt computing or transmitting.

Source: Dimitri P. Bertsekas, *Distributed asynchronous computation of fixed points*,
Mathematical Programming **27** (1983), 107–120, §2, pp. 110–112, equations (7)–(8),
rule (3) and Assumption A. -/
structure IsAbsolutelySummableAsynchronousRun (owner : I → Fin n) (X : Set (I → EReal))
    (f : X → X) (x : ℝ≥0 → Fin n → I → EReal)
    (writes : Fin n → Fin n → Set (ℝ≥0 × ℝ≥0)) : Prop where
  /-- Every write interval has positive length. -/
  write_pos : ∀ j m p, p ∈ writes j m → p.1 < p.2
  /-- Intervals writing the same buffer have disjoint interiors but may share endpoints. -/
  buffer_separated : ∀ j m, (writes j m).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1
  /-- A node cannot compute and transmit at the same time, except at shared endpoints. -/
  compute_send_separated :
    ∀ j m, m ≠ j → ∀ p ∈ writes j j, ∀ q ∈ writes m j, p.2 ≤ q.1 ∨ q.2 ≤ p.1
  /-- A diagonal write computes from the input in `X` and installs the owned coordinates
  of the result at completion. -/
  compute : ∀ j s t, (s, t) ∈ writes j j →
    ∃ hs : x s j ∈ X, ∀ i, owner i = j → x t j i = (f ⟨x s j, hs⟩).val i
  /-- An off-diagonal write copies the sender's owned coordinates as sampled at the start. -/
  deliver : ∀ j m s t, j ≠ m → (s, t) ∈ writes j m → ∀ i, owner i = m → x t j i = x s m i
  /-- Clip a coordinate to any finite real interval `[lo, hi]` to avoid subtracting infinities.
  The resulting write jumps with completions in `(s, t]` sum absolutely to the clipped
  change across the window. -/
  clipped_jump_sum : ∀ j i (lo hi : ℝ), lo ≤ hi → ∀ s t, s ≤ t →
    let read (u : ℝ≥0) := (max (lo : EReal) (min (hi : EReal) (x u j i))).toReal
    HasSum (fun p : {p // p ∈ writes j (owner i) ∧ p.2 ∈ Ioc s t} ↦
      read p.val.2 - read p.val.1) (read t - read s)
  /-- For each sender `m` and time `a`, one window `[a, b]` with `b > a` contains a whole
  computation of `m` and a whole transmission from `m` to each other node (Assumption A). -/
  active : ∀ m a, ∃ b > a, ∀ j, ∃ p ∈ writes j m, a ≤ p.1 ∧ p.2 ≤ b

namespace IsAbsolutelySummableAsynchronousRun

variable {owner : I → Fin n} {X : Set (I → EReal)} {f : X → X}
  {x : ℝ≥0 → Fin n → I → EReal} {writes : Fin n → Fin n → Set (ℝ≥0 × ℝ≥0)}

private noncomputable def clipRead (lo hi : ℝ) (v : EReal) : ℝ :=
  (max (lo : EReal) (min (hi : EReal) v)).toReal

private theorem coe_clipRead {lo hi : ℝ} (hle : lo ≤ hi) (v : EReal) :
    (clipRead lo hi v : EReal) = max (lo : EReal) (min (hi : EReal) v) := by
  apply EReal.coe_toReal
  · exact ((max_le (EReal.coe_le_coe_iff.mpr hle) (min_le_left _ _)).trans_lt
      (EReal.coe_lt_top hi)).ne
  · exact ((EReal.bot_lt_coe lo).trans_le (le_max_left _ _)).ne'

-- Real clips between any two distinct extended-real values distinguish them.
private theorem eq_of_clipRead_eq {v w : EReal}
    (h : ∀ lo hi : ℝ, lo ≤ hi → clipRead lo hi v = clipRead lo hi w) : v = w := by
  have not_lt (a b : EReal) (hclip : ∀ lo hi : ℝ, lo ≤ hi → clipRead lo hi a = clipRead lo hi b) :
      ¬ a < b := by
    intro hab
    obtain ⟨lo, ha, hlo⟩ := EReal.lt_iff_exists_real_btwn.mp hab
    obtain ⟨hi, hhi, hb⟩ := EReal.lt_iff_exists_real_btwn.mp hlo
    have hle := EReal.coe_lt_coe_iff.mp hhi
    have he := congrArg (fun r : ℝ ↦ (r : EReal)) (hclip lo hi hle.le)
    rw [coe_clipRead hle.le, coe_clipRead hle.le, min_eq_right (ha.trans hhi).le,
      max_eq_left ha.le, min_eq_left hb.le, max_eq_right hhi.le] at he
    exact hhi.ne he
  exact le_antisymm (le_of_not_gt (not_lt w v fun lo hi hle ↦ (h lo hi hle).symm))
    (le_of_not_gt (not_lt v w h))

-- Convergence of every finite clip tests both sides of an order neighborhood in `EReal`.
private theorem tendsto_of_clipRead {α : Type*} {l : Filter α} {g : α → EReal} {v : EReal}
    (h : ∀ lo hi : ℝ, lo ≤ hi → Tendsto (fun u ↦ clipRead lo hi (g u)) l (𝓝 (clipRead lo hi v))) :
    Tendsto g l (𝓝 v) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨lo, hal, hlo⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    obtain ⟨hi, hlh, hhi⟩ := EReal.lt_iff_exists_real_btwn.mp hlo
    have hlt := EReal.coe_lt_coe_iff.mp hlh
    have hv : lo < clipRead lo hi v := by
      rw [← EReal.coe_lt_coe_iff, coe_clipRead hlt.le, min_eq_left hhi.le, max_eq_right hlh.le]
      exact hlh
    filter_upwards [(tendsto_order.mp (h lo hi hlt.le)).1 lo hv] with u hu
    rw [← EReal.coe_lt_coe_iff, coe_clipRead hlt.le] at hu
    exact (hal.trans ((lt_max_iff.mp hu).resolve_left (lt_irrefl _))).trans_le (min_le_right _ _)
  · intro b hb
    obtain ⟨hi, hhi, hhb⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    obtain ⟨lo, hlo, hlh⟩ := EReal.lt_iff_exists_real_btwn.mp hhi
    have hlt := EReal.coe_lt_coe_iff.mp hlh
    have hv : clipRead lo hi v < hi := by
      rw [← EReal.coe_lt_coe_iff, coe_clipRead hlt.le, min_eq_right hhi.le, max_eq_left hlo.le]
      exact hlh
    filter_upwards [(tendsto_order.mp (h lo hi hlt.le)).2 hi hv] with u hu
    rw [← EReal.coe_lt_coe_iff, coe_clipRead hlt.le] at hu
    have hmin := (le_max_right (lo : EReal) (min (hi : EReal) (g u))).trans_lt hu
    exact ((min_lt_iff.mp hmin).resolve_left (lt_irrefl _)).trans hhb

/-- In a run of the absolutely summable variant, a coordinate holds its value from `s` to `t`
if no value-changing write completes in `(s, t]`, even if no-op writes finish there. -/
theorem holds_between_changes (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j : Fin n) (i : I) {s t : ℝ≥0} (hst : s ≤ t)
    (hgap : Disjoint (Ioc s t) (Prod.snd '' {p ∈ writes j (owner i) | x p.1 j i ≠ x p.2 j i})) :
    x t j i = x s j i := by
  apply eq_of_clipRead_eq
  intro lo hi hle
  have hs := h.clipped_jump_sum j i lo hi hle s t hst
  change HasSum (fun p : {p // p ∈ writes j (owner i) ∧ p.2 ∈ Ioc s t} ↦
    clipRead lo hi (x p.val.2 j i) - clipRead lo hi (x p.val.1 j i))
    (clipRead lo hi (x t j i) - clipRead lo hi (x s j i)) at hs
  have hz (p : {p // p ∈ writes j (owner i) ∧ p.2 ∈ Ioc s t}) :
      clipRead lo hi (x p.val.2 j i) - clipRead lo hi (x p.val.1 j i) = 0 := by
    have he : x p.val.1 j i = x p.val.2 j i := by
      by_contra hne
      exact Set.disjoint_left.mp hgap p.prop.2 ⟨p.val, ⟨p.prop.1, hne⟩, rfl⟩
    rw [he, sub_self]
  rw [funext hz] at hs
  exact sub_eq_zero.mp (hs.unique hasSum_zero)

-- Each nonzero summand is eventually omitted, and the summable `|g|` dominates all windows.
private theorem tendsto_tsum_indicator_zero {α β : Type*} {l : Filter β} {g : α → ℝ}
    (hg : Summable g) (S : β → Set α)
    (havoid : ∀ p, g p ≠ 0 → ∀ᶠ u in l, p ∉ S u) :
    Tendsto (fun u ↦ ∑' p, (S u).indicator g p) l (𝓝 0) := by
  have ht (p : α) : Tendsto (fun u ↦ (S u).indicator g p) l (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    by_cases hp : g p = 0
    · exact .of_forall fun u ↦ by by_cases hm : p ∈ S u <;> simp [hm, hp]
    · exact (havoid p hp).mono fun _ hu ↦ (indicator_of_notMem hu g).symm
  have hbound (u : β) (p : α) : ‖(S u).indicator g p‖ ≤ |g p| := by
    by_cases hp : p ∈ S u <;> simp [hp, Real.norm_eq_abs, abs_nonneg]
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence hg.abs ht (.of_forall hbound)

private def writeWindow (W : Set (ℝ≥0 × ℝ≥0)) (s t : ℝ≥0) : Set (ℝ≥0 × ℝ≥0) :=
  {p ∈ W | p.2 ∈ Ioc s t}

-- All nearby windows are contained in one fixed window whose jump series is summable.
private theorem tendsto_window_sub_zero {l : Filter ℝ≥0} {read : ℝ≥0 → ℝ}
    {W : Set (ℝ≥0 × ℝ≥0)} {a b : ℝ≥0} {s t : ℝ≥0 → ℝ≥0} (hab : a ≤ b)
    (hsum : ∀ v w, v ≤ w → HasSum (fun p : writeWindow W v w ↦ read p.val.2 - read p.val.1)
      (read w - read v))
    (hsub : ∀ᶠ u in l, a ≤ s u ∧ s u ≤ t u ∧ t u ≤ b)
    (havoid : ∀ p ∈ writeWindow W a b, read p.2 ≠ read p.1 →
      ∀ᶠ u in l, p.2 ∉ Ioc (s u) (t u)) :
    Tendsto (fun u ↦ read (t u) - read (s u)) l (𝓝 0) := by
  let J (p : ℝ≥0 × ℝ≥0) := read p.2 - read p.1
  let g := (writeWindow W a b).indicator J
  have hg : Summable g := (hasSum_subtype_iff_indicator.mp (hsum a b hab)).summable
  have hav (p : ℝ≥0 × ℝ≥0) (hp : g p ≠ 0) : ∀ᶠ u in l, p ∉ writeWindow W (s u) (t u) := by
    have hm : p ∈ writeWindow W a b := by
      by_contra hm
      exact hp (indicator_of_notMem hm J)
    have hne : read p.2 ≠ read p.1 := fun he ↦ hp (by simp [g, hm, J, he])
    exact (havoid p hm hne).mono fun _ hu hw ↦ hu hw.2
  apply (tendsto_tsum_indicator_zero hg (fun u ↦ writeWindow W (s u) (t u)) hav).congr'
  filter_upwards [hsub] with u hu
  rw [← tsum_subtype, ← (hsum _ _ hu.2.1).tsum_eq]
  refine tsum_congr fun p ↦ indicator_of_mem ?_ J
  exact ⟨p.prop.1, hu.1.trans_lt p.prop.2.1, p.prop.2.2.trans hu.2.2⟩

/-- A coordinate of a run is right-continuous, including at write completions. -/
theorem right_continuous (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j : Fin n) (i : I) (t : ℝ≥0) : ContinuousWithinAt (fun u ↦ x u j i) (Ici t) t := by
  apply tendsto_of_clipRead
  intro lo hi hle
  let read (u : ℝ≥0) := clipRead lo hi (x u j i)
  have hzero : Tendsto (fun u ↦ read u - read t) (𝓝[Ici t] t) (𝓝 0) := by
    apply tendsto_window_sub_zero (W := writes j (owner i)) (a := t) (b := t + 1)
      (lt_add_of_pos_right t zero_lt_one).le (h.clipped_jump_sum j i lo hi hle)
    · filter_upwards [self_mem_nhdsWithin (s := Ici t),
        (eventually_lt_nhds (lt_add_of_pos_right t zero_lt_one)).filter_mono nhdsWithin_le_nhds]
        with u htu hub
      exact ⟨le_rfl, htu, hub.le⟩
    · intro p hp _
      exact ((eventually_lt_nhds hp.2.1).filter_mono nhdsWithin_le_nhds).mono
        fun _ hu hw ↦ hu.not_ge hw.2
  simpa only [add_zero, add_sub_cancel] using hzero.const_add (read t)

/-- A coordinate of a run is continuous from the left at any time with no value-changing
completion in that coordinate. -/
theorem left_continuous_of_no_change (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j : Fin n) (i : I) (t : ℝ≥0)
    (ht : t ∉ Prod.snd '' {p ∈ writes j (owner i) | x p.1 j i ≠ x p.2 j i}) :
    ContinuousWithinAt (fun u ↦ x u j i) (Iio t) t := by
  apply tendsto_of_clipRead
  intro lo hi hle
  let read (u : ℝ≥0) := clipRead lo hi (x u j i)
  have hzero : Tendsto (fun u ↦ read t - read u) (𝓝[Iio t] t) (𝓝 0) := by
    apply tendsto_window_sub_zero (W := writes j (owner i)) (a := 0) (b := t)
      bot_le (h.clipped_jump_sum j i lo hi hle)
    · filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hut
      exact ⟨bot_le, hut.le, le_rfl⟩
    · intro p hp hne
      have hpt : p.2 < t := hp.2.2.lt_of_ne fun he ↦
        ht ⟨p, ⟨hp.1, fun hx ↦ hne (congrArg (clipRead lo hi) hx.symm)⟩, he⟩
      exact ((eventually_gt_nhds hpt).filter_mono nhdsWithin_le_nhds).mono
        fun _ hu hw ↦ hu.not_gt hw.1
  simpa only [sub_zero, sub_sub_cancel] using hzero.const_sub (read t)

/-- **Updates occur infinitely often.** In a run of the absolutely summable variant, each
buffer has a write completion strictly later than any given nonnegative real time. -/
theorem update_times_unbounded (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j m : Fin n) (a : ℝ≥0) : ∃ t ∈ Prod.snd '' writes j m, a < t := by
  obtain ⟨b, _, hb⟩ := h.active m a
  obtain ⟨p, hp, hap, _⟩ := hb j
  exact ⟨p.2, ⟨p, hp, rfl⟩, hap.trans_lt (h.write_pos j m p hp)⟩

/-- **Uniqueness of the input time of a write.** In a run of the absolutely summable variant,
if a time is a write completion for a given buffer, it determines the input time uniquely. -/
theorem existsUnique_input_time (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    {j m : Fin n} {t : ℝ≥0} (ht : t ∈ Prod.snd '' writes j m) :
    ∃! s, (s, t) ∈ writes j m := by
  obtain ⟨⟨s, t'⟩, hp, rfl⟩ := ht
  refine ⟨s, hp, fun r hr ↦ ?_⟩
  by_contra hne
  have hne' : (r, t') ≠ (s, t') := fun heq ↦ hne (congrArg Prod.fst heq)
  rcases h.buffer_separated j m hr hp hne' with hrs | hsr
  · exact (h.write_pos j m (s, t') hp).not_ge hrs
  · exact (h.write_pos j m (r, t') hr).not_ge hsr

/-- **Input times diverge with write times.** For each buffer in a run of the absolutely
summable variant and each lower bound `a`, there is a finite cutoff `b > a` such that every
write finishing at or after `b` reads at time at least `a`. This is divergence of the sampled
timestamps, not of the elapsed delays. -/
theorem input_times_eventually_ge (h : IsAbsolutelySummableAsynchronousRun owner X f x writes)
    (j m : Fin n) (a : ℝ≥0) :
    ∃ b > a, ∀ p ∈ writes j m, b ≤ p.2 → a ≤ p.1 := by
  obtain ⟨b, hab, hb⟩ := h.active m a
  obtain ⟨q, hq, haq, hqb⟩ := hb j
  refine ⟨b, hab, fun p hp hbp ↦ ?_⟩
  by_cases heq : p = q
  · exact heq ▸ haq
  · rcases h.buffer_separated j m hp hq heq with hpq | hqp
    · exact ((h.write_pos j m q hq).not_ge (hqb.trans (hbp.trans hpq))).elim
    · exact (haq.trans (h.write_pos j m q hq).le).trans hqp

end IsAbsolutelySummableAsynchronousRun
end Cslib.Algorithms.Networking.AsynchronousIteration
