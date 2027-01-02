/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Solomonoff.Machine
public import CSLibExt.Probability.WordCylinders
public import Mathlib.Data.Stream.Init
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Dynamics.ScottishBook116b
import MathlibExt.Dynamics.Ergodic.BernoulliEntropy

/-!
# Output events under independent fair input

A witness for an output prefix uses finitely many input bits. Its extensions form a
cylinder. The shortest witnesses along the input streams give a disjoint cover of the
output event. Universality forces some probability to be lost even at the first letter.
-/

@[expose] public section

namespace Cslib.Solomonoff

open MeasureTheory Set
open MathlibExt.Dynamics.ScottishBook116bWanted
open scoped ENNReal

/-- View the coordinates of a binary input as a stream for taking finite initial segments. -/
def asStream (ω : ℕ → Bool) : Stream' Bool := ω

/-- The product probability of independent uniform bits, given by `coinMeasure`. -/
noncomputable abbrev fair : Measure (ℕ → Bool) := coinMeasure

instance : IsProbabilityMeasure fair := by unfold fair coinMeasure; infer_instance

/-- The cylinder of inputs beginning with `p`, specializing
`Cslib.Automata.WordProbability.wordCylinder` to binary words. -/
abbrev cyl (p : List Bool) : Set (ℕ → Bool) :=
  Cslib.Automata.WordProbability.wordCylinder p

/-- Finite binary input cylinders are measurable by `MeasurableSet.iInter` applied to
the individual coordinate constraints. -/
theorem measurableSet_cyl (p : List Bool) : MeasurableSet (cyl p) :=
  MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)

/-- A length-`n` input cylinder has fair probability `(1/2)^n` by specializing
`MathlibExt.Dynamics.Ergodic.BernoulliEntropy.infinitePi_cylinder_word` to uniform bits. -/
theorem fair_cyl (p : List Bool) : fair.real (cyl p) = ((2 : ℝ)⁻¹) ^ p.length := by
  have eq : cyl p = {ω : ℕ → Bool | ∀ k : Fin p.length, ω k = p.get k} := by
    ext ω
    simp only [cyl, Cslib.Automata.WordProbability.wordCylinder, mem_iInter, mem_ofPred_eq]
  have half (b : Bool) : coinFlip {b} = (2 : ℝ≥0∞)⁻¹ := by
    cases b <;> simp [coinFlip]
  unfold Measure.real fair coinMeasure
  rw [eq, MathlibExt.Dynamics.Ergodic.BernoulliEntropy.infinitePi_cylinder_word]
  simp [half, ENNReal.toReal_pow]

/-- Cylinder membership is equality with the corresponding initial segment of the stream. -/
theorem mem_cyl {p : List Bool} {ω : ℕ → Bool} :
    ω ∈ cyl p ↔ p = Stream'.take p.length (asStream ω) := by
  simp only [cyl, Cslib.Automata.WordProbability.wordCylinder, mem_iInter, mem_ofPred_eq]
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [Stream'.take_get]
    exact (h ⟨i, hi⟩).symm
  · intro h i
    have e := congrArg (fun l => l[i.val]?) h
    rw [List.getElem?_eq_getElem i.isLt, Stream'.getElem?_take i.isLt] at e
    exact (Option.some.inj e).symm

/-- Extending a binary word restricts its input cylinder. -/
theorem cyl_anti {p q : List Bool} (h : p <+: q) : cyl q ⊆ cyl p := by
  intro ω hω
  rw [mem_cyl]
  have e : p = q.take p.length := List.prefix_iff_eq_take.mp h
  exact e.trans (by rw [mem_cyl.mp hω, Stream'.take_take, min_eq_right h.length_le])

variable {X : Type} [Primcodable X] (U : Machine X)

/-- Infinite inputs on which the output starts with `x`, specified by finite observations. -/
def event (x : List X) : Set (ℕ → Bool) :=
  ⋃ p : {p : List Bool // writes U p x}, cyl p.val

/-- Output prefix events are measurable by `MeasurableSet.iUnion` applied to their
countable cylinder description. -/
theorem measurableSet_event (x : List X) : MeasurableSet (event U x) :=
  MeasurableSet.iUnion (fun p => measurableSet_cyl p.val)

/-- An infinite input produces a prefix exactly when some finite initial segment does. -/
theorem mem_event {x : List X} {ω : ℕ → Bool} :
    ω ∈ event U x ↔ ∃ n, writes U (Stream'.take n (asStream ω)) x := by
  constructor
  · intro h
    obtain ⟨⟨p, hp⟩, hw⟩ := mem_iUnion.mp h
    exact ⟨p.length, (mem_cyl.mp hw) ▸ hp⟩
  · rintro ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨⟨_, hn⟩, mem_cyl.mpr (by simp)⟩

/-- For a universal machine, each simulated machine has one header that works on all
infinite inputs, with agreement on every finite output prefix. -/
theorem universal_stream (hu : Universal U) (T : Machine X) :
    ∃ q : List Bool, ∀ (ω : ℕ → Bool) x,
      (Stream'.appendStream' q (asStream ω)).get ∈ event U x ↔ ω ∈ event T x := by
  obtain ⟨q, hq⟩ := hu T
  refine ⟨q, fun ω x => ?_⟩
  rw [mem_event, mem_event]
  have he (s : Stream' Bool) : asStream s.get = s := rfl
  simp only [he]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (hq _ _).mp ?_⟩
    rw [Stream'.append_take]
    exact writes_mono U (Stream'.take_prefix_take_left _ _ _ (Nat.le_add_left _ _)) hn
  · rintro ⟨n, hn⟩
    exact ⟨q.length + n, by rw [← Stream'.append_take]; exact (hq _ _).mpr hn⟩

/-- A longer output prefix specifies a smaller event. -/
theorem event_anti {x y : List X} (h : x <+: y) : event U y ⊆ event U x := by
  intro ω hw
  obtain ⟨n, k, hk⟩ := (mem_event U).mp hw
  exact (mem_event U).mpr ⟨n, k, h.trans hk⟩

/-- Two different words of the same length cannot both start the output on a given stream. -/
theorem event_disjoint {x y : List X} (hl : x.length = y.length) (hne : x ≠ y) :
    Disjoint (event U x) (event U y) := by
  refine disjoint_left.mpr fun ω hx hy => hne ?_
  obtain ⟨j, hj⟩ := (mem_event U).mp hx
  obtain ⟨k, hk⟩ := (mem_event U).mp hy
  rcases writes_comparable U
      (writes_mono U (Stream'.take_prefix_take_left _ _ _ (le_max_left j k)) hj)
      (writes_mono U (Stream'.take_prefix_take_left _ _ _ (le_max_right j k)) hk) with h | h
  · exact h.eq_of_length hl
  · exact (h.eq_of_length hl.symm).symm

/-- Probability that the output of the fixed machine starts with `x` on fair random input. -/
noncomputable def prior (x : List X) : ℝ := (fair (event U x)).toReal

/-- If a finite program writes `x`, its cylinder mass is a lower bound on the prior of `x`
by `fair_cyl` and `measureReal_mono`. -/
theorem prior_lower {p : List Bool} {x : List X} (hp : writes U p x) :
    ((2 : ℝ)⁻¹) ^ p.length ≤ prior U x := by
  rw [← fair_cyl]
  exact measureReal_mono (subset_iUnion (fun q : {q // writes U q x} => cyl q.val) ⟨p, hp⟩)

/-- Programs producing a prefix `x` that no proper prefix of the program already produces. -/
def minimal (x : List X) : Set (List Bool) :=
  {p | writes U p x ∧ ∀ q : List Bool, q <+: p → q ≠ p → ¬ writes U q x}

/-- The minimal programs for a fixed output prefix are prefix-free. -/
theorem minimal_pairwise (x : List X) :
    (minimal U x).Pairwise (fun p q => ¬ p <+: q) := by
  intro p hp q hq hne hpq
  exact hq.2 p hpq hne hp.1

private theorem event_minimal (x : List X) :
    event U x = ⋃ p : minimal U x, cyl p.val := by
  classical
  refine Subset.antisymm (iUnion_subset fun ⟨p, hp⟩ => ?_)
    (iUnion_subset fun q => subset_iUnion (fun r : {r // writes U r x} => cyl r.val)
      ⟨q.val, q.property.1⟩)
  have h : ∃ m, ∃ q : List Bool, q <+: p ∧ writes U q x ∧ q.length = m :=
    ⟨_, p, List.prefix_refl _, hp, rfl⟩
  obtain ⟨q, hq, hx, hl⟩ := Nat.find_spec h
  have hm : q ∈ minimal U x := by
    refine ⟨hx, fun r hr hne hw => hne ?_⟩
    exact hr.eq_of_length_le (hl.trans_le (Nat.find_min' h ⟨r, hr.trans hq, hw, rfl⟩))
  exact (cyl_anti hq).trans (subset_iUnion (fun r : minimal U x => cyl r.val) ⟨q, hm⟩)

/-- The prior is the sum of the dyadic weights of all minimal programs. -/
theorem prior_eq_tsum (x : List X) :
    prior U x = ∑' p : minimal U x, ((2 : ℝ)⁻¹) ^ p.val.length := by
  have hd : Pairwise (fun p q : minimal U x => Disjoint (cyl p.val) (cyl q.val)) := by
    intro p q hne
    refine disjoint_left.mpr fun ω hp hq => ?_
    have e : p.val <+: q.val ∨ q.val <+: p.val := by
      rw [mem_cyl.mp hp, mem_cyl.mp hq]
      exact (le_total _ _).imp (Stream'.take_prefix_take_left _ _ _)
        (Stream'.take_prefix_take_left _ _ _)
    have hn : p.val ≠ q.val := fun h => hne (Subtype.ext h)
    exact e.elim (minimal_pairwise U x p.property q.property hn)
      (minimal_pairwise U x q.property p.property hn.symm)
  rw [prior, event_minimal, measure_iUnion hd (fun _ => measurableSet_cyl _),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact tsum_congr fun p => fair_cyl p.val

/-- A semimeasure on finite words takes values in the unit interval, starts with mass at
most one and dominates the sum over all one-letter extensions. -/
def Semi [Fintype X] (f : List X → ℝ) : Prop :=
  (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ f [] ≤ 1 ∧ ∀ x, ∑ a : X, f (x ++ [a]) ≤ f x

/-- A measure on finite words is a semimeasure with unit initial mass and equality at
every one-letter split. -/
def Mass [Fintype X] (f : List X → ℝ) : Prop :=
  Semi f ∧ f [] = 1 ∧ ∀ x, ∑ a : X, f (x ++ [a]) = f x

/-- A finite family of distinct words of equal length gives disjoint output events,
so their probabilities sum by `measureReal_iUnion_fintype`. -/
theorem prior_sum {ι : Type} [Fintype ι] (f : ι → List X) (hi : Function.Injective f)
    (hl : ∀ i j, (f i).length = (f j).length) :
    ∑ i, prior U (f i) = fair.real (⋃ i, event U (f i)) :=
  (measureReal_iUnion_fintype (fun i j h => event_disjoint U (hl i j) (hi.ne h))
    (fun _ => measurableSet_event U _)).symm

variable [Fintype X]

private theorem children (x : List X) :
    ∑ a : X, prior U (x ++ [a]) = fair.real (⋃ a : X, event U (x ++ [a])) :=
  prior_sum U _ (by intro a b h; simpa using h) (by simp)

/-- The output prefix probabilities of any monotone machine on a finite numbered
alphabet form a semimeasure. -/
theorem prior_semi : Semi (prior U) := by
  have le (x : List X) : prior U x ≤ 1 :=
    (measureReal_mono (μ := fair) (subset_univ (event U x))).trans_eq probReal_univ
  refine ⟨fun x => ⟨ENNReal.toReal_nonneg, le x⟩, le [], fun x => ?_⟩
  rw [children]
  exact measureReal_mono (iUnion_subset fun a => event_anti U (List.prefix_append x [a]))

/-- A universal machine on a finite numbered alphabet simulates a silent loop on a
positive-mass cylinder. Its output prefix probabilities therefore fail the measure law. -/
theorem prior_not_mass (hu : Universal U) : ¬ Mass (prior U) := by
  let T : Machine X := ⟨0, fun _ => (false, none, 0, 0), .const _⟩
  obtain ⟨q, hq⟩ := hu T
  have hd : Disjoint (⋃ a : X, event U ([] ++ [a])) (cyl q) := by
    refine disjoint_left.mpr fun ω hw hω => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.mp hw
    obtain ⟨n, hn⟩ := (mem_event U).mp ha
    have h : writes U (q ++ Stream'.take n ((asStream ω).drop q.length)) [a] := by
      rw [Stream'.append_take, mem_cyl.mp hω, Stream'.length_take, Stream'.append_take_drop]
      exact writes_mono U (Stream'.take_prefix_take_left _ _ _ (Nat.le_add_left _ _)) hn
    obtain ⟨k, hk⟩ := (hq _ _).mp h
    have fixed (p : List Bool) : tick T (0, p, []) = (0, p, []) := rfl
    simp [out, show T.initial = 0 from rfl, Function.iterate_fixed (fixed _)] at hk
  intro h
  have he := (children U []).symm.trans ((h.2.2 []).trans h.2.1)
  have hb := measureReal_mono (μ := fair) (subset_univ (_ ∪ _))
    (s₁ := (⋃ a : X, event U ([] ++ [a])) ∪ cyl q)
  rw [measureReal_union hd (measurableSet_cyl q), he, probReal_univ, fair_cyl] at hb
  exact (not_lt_of_ge hb) (lt_add_of_pos_right _ (by positivity))

end Cslib.Solomonoff
