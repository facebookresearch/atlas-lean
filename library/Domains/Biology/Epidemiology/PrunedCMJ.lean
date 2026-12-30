/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

/-!
# Coupled pruning of Crump–Mode–Jagers trees

`Pruned.pruningOrder` compares observations of two prunings of the same random tree.
The comparison works for any law of nonexplosive trees, in particular when the lifetime
and the point process of contacts form independent, identically distributed histories
across individuals. The coupling needs only the resulting birth times and lifetimes.
-/

@[expose] public noncomputable section

namespace Pruned

open MeasureTheory Set
open scoped ENNReal NNReal

/-- A genealogical address, with the most recent child index first and `[]` the ancestor. -/
abbrev Addr := List ℕ

/-- The fraction immune at each nonnegative time, ordered pointwise. -/
abbrev Program := ℝ≥0 → Icc (0 : ℝ) 1

/-- A nonexplosive family tree with one ancestor. The children `j :: a` of `a` record its
contacts. An absent individual has birth time `∞`. -/
structure Tree where
  /-- Absolute birth times, with `∞` for missing births. -/
  birth : Addr → ℝ≥0∞
  /-- Duration of life from birth. -/
  life : Addr → ℝ≥0∞
  /-- The initial individual is present at time zero. -/
  root : birth [] = 0
  /-- Every actual child is born between its parent's birth and death, inclusively. -/
  born : ∀ j a, birth (j :: a) < ∞ →
    birth a ≤ birth (j :: a) ∧ birth (j :: a) ≤ birth a + life a
  /-- Only finitely many individuals have been born by any finite time. -/
  finite : ∀ t : ℝ≥0, {a | birth a ≤ t}.Finite

/-- A pruning retains the ancestor and contains only actual births with retained parents. -/
def Tree.Pruning (z : Tree) (s : Set Addr) : Prop :=
  [] ∈ s ∧ ∀ j a, j :: a ∈ s → z.birth (j :: a) < ∞ ∧ a ∈ s

/-- Retention on a fixed tree with marks `u`: keep the ancestor, then keep each actual
child of a retained parent exactly when its mark exceeds the cutoff at birth. -/
def live (z : Tree) (u : Addr → ℝ) (α : Program) : Addr → Prop
  | [] => True
  | j :: a => z.birth (j :: a) < ∞ ∧ (α (z.birth (j :: a)).toNNReal).val < u (j :: a) ∧
      live z u α a

/-- All retained addresses, including those of individuals who have since died. -/
def kept (z : Tree) (u : Addr → ℝ) (α : Program) : Set Addr := {a | live z u α a}

/-- Threshold deletion produces a pruning, even when some marks equal their cutoffs. -/
theorem kept_pruning (z : Tree) (u : Addr → ℝ) (α : Program) : z.Pruning (kept z u α) := by
  refine ⟨trivial, fun j a h => ?_⟩
  change live z u α (j :: a) at h
  rw [live] at h
  exact ⟨h.1, h.2.2⟩

/-- With the same marks, raising the cutoff at every time can only remove addresses. -/
theorem retain_anti (z : Tree) (u : Addr → ℝ) {α β : Program} (h : α ≤ β) :
    kept z u β ⊆ kept z u α := by
  intro a ha
  change live z u α a
  change live z u β a at ha
  induction a with
  | nil => trivial
  | cons j a ih =>
    rw [live] at ha ⊢
    exact ⟨ha.1, lt_of_le_of_lt (h _) ha.2.1, ih ha.2.2⟩

/-- A nonnegative, possibly infinite observation of a tree and its retained addresses. -/
abbrev Obs := Tree → Set Addr → ℝ≥0∞

/-- Removing individuals together with their descendants cannot increase the observation.
No comparison is required on sets that are not prunings. -/
def MonotonePruning (f : Obs) : Prop := ∀ z : Tree, MonotoneOn (f z) {s | z.Pruning s}

/-- Number alive at `t`, counting each retained individual from birth up to but not
including death. -/
def population (t : ℝ≥0) : Obs := fun z s =>
  {a ∈ s | z.birth a ≤ t ∧ (t : ℝ≥0∞) < z.birth a + z.life a}.encard

/-- The supremum of the numbers alive at finite times. -/
def peak : Obs := fun z s => ⨆ t, population t z s

/-- Retained births in `(0,t]`, excluding absent births. At `t = ∞` this counts the entire
outbreak after time zero, with value `∞` if there are infinitely many such births. -/
def birthCount (t : ℝ≥0∞) : Obs := fun z s =>
  {a ∈ s | 0 < z.birth a ∧ z.birth a ≤ t ∧ z.birth a < ∞}.encard

/-- First empty-population time, defined as the infimum of finite times with nobody alive.
The empty infimum is `∞`. -/
def extinct : Obs := fun z s =>
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | population t z s = 0})

/-- Indicator that the extinction time is strictly greater than `t`. -/
def survives (t : ℝ≥0) : Obs := fun z s => if (t : ℝ≥0∞) < extinct z s then 1 else 0

/-- The population at a fixed time is monotone with pruning. -/
theorem population_mono (t : ℝ≥0) : MonotonePruning (population t) := by
  intro z s _ s' _ h
  exact ENat.toENNReal_mono (encard_mono fun _ ha => ⟨h ha.1, ha.2⟩)

/-- The peak population is monotone with pruning, even if it is infinite. -/
theorem peak_mono : MonotonePruning peak := by
  intro z s hs s' hs' h
  exact iSup_mono fun t => population_mono t z hs hs' h

/-- The number of births after zero is monotone with pruning for every horizon,
including the total count. -/
theorem birthCount_mono (t : ℝ≥0∞) : MonotonePruning (birthCount t) := by
  intro z s _ s' _ h
  exact ENat.toENNReal_mono (encard_mono fun _ ha => ⟨h ha.1, ha.2⟩)

/-- The extinction time is monotone with pruning without assuming eventual extinction. -/
theorem extinct_mono : MonotonePruning extinct := by
  intro z s hs s' hs' h
  apply sInf_le_sInf
  apply image_mono
  intro t ht
  exact nonpos_iff_eq_zero.mp ((population_mono t z hs hs' h).trans_eq ht)

/-- The indicator of survival past any finite time is monotone with pruning. -/
theorem survives_mono (t : ℝ≥0) : MonotonePruning (survives t) := by
  intro z s hs s' hs' h
  unfold survives
  split_ifs with ht ht'
  · exact le_rfl
  · exact (ht' (ht.trans_le (extinct_mono z hs hs' h))).elim
  · exact zero_le_one
  · exact le_rfl

/-- A random family tree and an independent supply of i.i.d. uniform marks. The two
probability spaces are combined by product measure, using the same mark for an address
under every program. The root's mark is never tested. -/
structure Law (Ω U : Type*) [MeasurableSpace Ω] [MeasurableSpace U] where
  /-- Law of the randomness generating the original tree. -/
  μ : Measure Ω
  /-- Law of the auxiliary randomness generating the marks. -/
  ν : Measure U
  /-- The first law has mass one. -/
  prob : IsProbabilityMeasure μ
  /-- The second law has mass one. -/
  aux : IsProbabilityMeasure ν
  /-- Tree before deletion. -/
  tree : Ω → Tree
  /-- Every birth time is measurable. -/
  times : ∀ a, Measurable (fun ω => (tree ω).birth a)
  /-- Every lifetime is measurable. -/
  lifetimes : ∀ a, Measurable (fun ω => (tree ω).life a)
  /-- A mark for each potential birth. -/
  marks : U → Addr → ℝ
  /-- Each mark is a random variable. -/
  measurable : ∀ a, Measurable (fun u => marks u a)
  /-- The probability of a mark in `(x,y]` is the interval length for `0 ≤ x ≤ y ≤ 1`. -/
  uniform : ∀ a (x y : Icc (0 : ℝ) 1), x ≤ y →
    ν {u | x.val < marks u a ∧ marks u a ≤ y.val} = ENNReal.ofReal (y.val - x.val)
  /-- The marks are jointly independent across addresses. -/
  independent : ProbabilityTheory.iIndepFun (fun a u => marks u a) ν

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] (L : Law Ω U)

/-- The observation after applying program `α` to the sampled tree with the sampled marks. -/
def value (f : Obs) (α : Program) (w : Ω × U) : ℝ≥0∞ :=
  f (L.tree w.1) (kept (L.tree w.1) (L.marks w.2) α)

/-- Nonnegative expectation under the coupling, using the lower integral. -/
def mean (f : Obs) (α : Program) : ℝ≥0∞ := ∫⁻ w, value L f α w ∂L.μ.prod L.ν

/-- The distribution function at `x`: the measure of the sublevel event. This uses outer
measure if the set is not measurable. -/
def cdf (f : Obs) (α : Program) (x : ℝ≥0∞) : ℝ≥0∞ :=
  (L.μ.prod L.ν) {w | value L f α w ≤ x}

/-- Lower quantile at level `p`, with value `∞` if no finite threshold suffices. -/
def quant (f : Obs) (α : Program) (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {x | x < ∞ ∧ p ≤ cdf L f α x}

/-- The mean and quantiles at levels strictly between zero and one decrease weakly
from `α` to `β`, while every sublevel probability increases weakly. -/
def Ordered (f : Obs) (α β : Program) : Prop :=
  mean L f β ≤ mean L f α ∧ (∀ x, cdf L f α x ≤ cdf L f β x) ∧
    ∀ p ∈ Ioo (0 : ℝ≥0∞) 1, quant L f β p ≤ quant L f α p

private theorem ordered_of_mono {f : Obs} (hf : MonotonePruning f) {α β : Program} (h : α ≤ β) :
    Ordered L f α β := by
  have hv : value L f β ≤ value L f α := fun w =>
    hf _ (kept_pruning _ _ β) (kept_pruning _ _ α) (retain_anti _ _ h)
  have hc (x) : cdf L f α x ≤ cdf L f β x :=
    measure_mono fun w hw => (hv w).trans hw
  refine ⟨lintegral_mono hv, hc, fun p _ => sInf_le_sInf ?_⟩
  exact fun x hx => ⟨hx.1, hx.2.trans (hc x)⟩

/-- **Monotonicity of pruned CMJ functionals.** For a nonnegative, possibly infinite
functional monotone under pruning, a pointwise larger vaccination program gives a weakly
smaller mean, weakly larger distribution function at every threshold and weakly smaller
quantiles at every level in `(0,1)`. The same comparisons hold for extinction time from
one ancestor. They hold for any nonexplosive tree law, without requiring finite means.

Source: F. Ball, M. González, R. Martínez and M. Slavtchova-Bojkova, *Stochastic monotonicity
and continuity properties of functions defined on Crump-Mode-Jagers branching processes,
with application to vaccination in epidemic modelling*, Bernoulli 20 (2014), 2076–2101,
arXiv:1410.6020 (2014), §§2 and 3.1, Theorems 3.1, 3.3(a) and 3.4(a), Corollaries 3.1 and
3.3(a) (not read; unverified). -/
theorem pruningOrder (f : Obs) (hf : MonotonePruning f) (α β : Program) (h : α ≤ β) :
    Ordered L f α β ∧ Ordered L extinct α β :=
  ⟨ordered_of_mono L hf h, ordered_of_mono L extinct_mono h⟩

end Pruned
