/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Set.Lattice.Order

/-!
# Propositional DatalogMTL over rational time

These definitions specialize the metric atoms, rules and here-and-there semantics of
P. A. Wałęga, D. J. Tena Cucala, B. Cuenca Grau and E. V. Kostylev, *The Stable Model Semantics
of Datalog with Metric Temporal Operators*, TPLP 24(1), 2024, to nullary predicates. The source
is §§2–4, in particular Definitions 3.1, 3.2 and 3.5, of arXiv:2306.07625v1. Propositions have
natural-number names; every finite program is already ground. Interpretations range over the
whole rational timeline, not over discrete traces or just the timestamps in a dataset.
-/

@[expose] public section

namespace Cslib.Databases.DatalogMTL

/-- A finite endpoint consists of a rational bound and its inclusion flag (`true` for closed). -/
abbrev Endpoint := ℚ × Bool

/-- Lower-bound test, with `none` denoting negative infinity, which every time $t$ passes. A finite
endpoint $(l, c)$ is passed by $t$ when $l < t$, or when $c$ is `true` (closed) and $l = t$. -/
def above : Option Endpoint → ℚ → Prop
  | none, _ => True
  | some (l, closed), t => l < t ∨ (closed = true ∧ l = t)

/-- Upper-bound test, with `none` denoting positive infinity, which every time $t$ passes. A finite
endpoint $(u, c)$ is passed by $t$ when $t < u$, or when $c$ is `true` (closed) and $t = u$. -/
def below : Option Endpoint → ℚ → Prop
  | none, _ => True
  | some (u, closed), t => t < u ∨ (closed = true ∧ t = u)

/-- A nonempty interval of rationals with independently open, closed or infinite endpoints. -/
structure Interval where
  lower : Option Endpoint
  upper : Option Endpoint
  nonempty : ∃ t, above lower t ∧ below upper t

instance : Membership ℚ Interval := ⟨fun I t => above I.lower t ∧ below I.upper t⟩

/-- Metric operators take only nonnegative intervals; an unbounded upper endpoint is allowed. -/
structure Window extends Interval where
  nonneg : ∀ t ∈ toInterval, 0 ≤ t

/-- Dataset intervals have finite rational endpoints. Equal endpoints require two closed ends. -/
structure BoundedInterval where
  lo : ℚ
  hi : ℚ
  leftClosed : Bool
  rightClosed : Bool
  valid : lo < hi ∨ (lo = hi ∧ leftClosed = true ∧ rightClosed = true)

/-- Read a bounded data interval as an interval on the timeline. -/
def BoundedInterval.toInterval (I : BoundedInterval) : Interval where
  lower := some (I.lo, I.leftClosed)
  upper := some (I.hi, I.rightClosed)
  nonempty := by
    rcases I.valid with h | ⟨e, hl, hr⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between h
      exact ⟨t, Or.inl ht, Or.inl ht'⟩
    · exact ⟨I.lo, Or.inr ⟨hl, rfl⟩, Or.inr ⟨hr, e⟩⟩

/-- A bounded relational fact asserts a proposition throughout a bounded interval. -/
structure Fact where
  atom : ℕ
  span : BoundedInterval

/-- Metric atoms, with the six temporal operators of the propositional language. -/
inductive Metric where
  | top | bot | atom (p : ℕ)
  | pastSome (w : Window) (a : Metric) | futureSome (w : Window) (a : Metric)
  | pastAll (w : Window) (a : Metric) | futureAll (w : Window) (a : Metric)
  | since (w : Window) (a b : Metric) | until (w : Window) (a b : Metric)

/-- The propositions true at each rational time. No finite-support assumption is made. -/
abbrev Interpretation := ℚ → Set ℕ

/-- Satisfaction at a time $t$ in an interpretation $I$, where $w$ is the operator's window read as
an interval. `top` always holds and `bot` never holds; the atom of a proposition $p$ holds when
$p \in I(t)$. `pastSome` holds when its operand $a$ holds at some $s$ with $t - s \in w$, and
`futureSome` when $a$ holds at some $s$ with $s - t \in w$; `pastAll` holds when $a$ holds at every
$s$ with $t - s \in w$, and `futureAll` when $a$ holds at every $s$ with $s - t \in w$. `since`
holds when its right operand $b$ holds at some $s$ with $t - s \in w$ and its left operand $a$ holds
at every $u$ with $s < u < t$; `until` holds when $b$ holds at some $s$ with $s - t \in w$ and $a$
holds at every $u$ with $t < u < s$.

So since and until test the left operand only at strictly intermediate points; the witness for the
right operand may be the current time if the window contains zero. -/
def Metric.Holds (I : Interpretation) : Metric → ℚ → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom p, t => p ∈ I t
  | .pastSome w a, t => ∃ s, t - s ∈ w.toInterval ∧ a.Holds I s
  | .futureSome w a, t => ∃ s, s - t ∈ w.toInterval ∧ a.Holds I s
  | .pastAll w a, t => ∀ s, t - s ∈ w.toInterval → a.Holds I s
  | .futureAll w a, t => ∀ s, s - t ∈ w.toInterval → a.Holds I s
  | .since w a b, t => ∃ s, t - s ∈ w.toInterval ∧ b.Holds I s ∧
      ∀ u, s < u → u < t → a.Holds I u
  | .until w a b, t => ∃ s, s - t ∈ w.toInterval ∧ b.Holds I s ∧
      ∀ u, t < u → u < s → a.Holds I u

/-- Metric satisfaction is monotone in the interpretation (Proposition 3.3). This applies to
all nested metric atoms; default negation belongs to rule bodies, not this positive syntax. -/
theorem Metric.Holds.mono {I J : Interpretation} (h : I ≤ J) (a : Metric) (t : ℚ) :
    a.Holds I t → a.Holds J t := by
  induction a generalizing t with
  | top | bot => exact id
  | atom p => exact fun hp => h t hp
  | pastSome w a ih | futureSome w a ih =>
    rintro ⟨s, hs, ha⟩
    exact ⟨s, hs, ih s ha⟩
  | pastAll w a ih | futureAll w a ih => exact fun ha s hs => ih s (ha s hs)
  | since w a b iha ihb | «until» w a b iha ihb =>
    rintro ⟨s, hs, hb, ha⟩
    exact ⟨s, hs, ihb s hb, fun u hl hr => iha u (ha u hl hr)⟩

/-- Future diamonds, future boxes and until are forbidden anywhere in a forward rule body. -/
def Metric.PastOnly : Metric → Prop
  | .top | .bot | .atom _ => True
  | .pastSome _ a | .pastAll _ a => a.PastOnly
  | .since _ a b => a.PastOnly ∧ b.PastOnly
  | .futureSome .. | .futureAll .. | .until .. => False

/-- Heads may contain only boxes around truth, falsity, or a relational atom. -/
inductive Head where
  | top | bot | atom (p : ℕ)
  | pastAll (w : Window) (a : Head) | futureAll (w : Window) (a : Head)

/-- Interpret a head with the same metric satisfaction as the body atoms. -/
def Head.toMetric : Head → Metric
  | .top => .top
  | .bot => .bot
  | .atom p => .atom p
  | .pastAll w a => .pastAll w a.toMetric
  | .futureAll w a => .futureAll w a.toMetric

/-- Forward propagation excludes a past box even underneath a future box in the head. -/
def Head.FutureOnly : Head → Prop
  | .top | .bot | .atom _ => True
  | .pastAll .. => False
  | .futureAll _ a => a.FutureOnly

/-- A ground propositional rule with separate positive and default-negated body atoms. -/
structure Rule where
  head : Head
  pos : List Metric
  neg : List Metric

/-- A forward rule has a future-only head and past-only body atoms of either polarity. -/
def Rule.Forward (r : Rule) : Prop :=
  r.head.FutureOnly ∧ (∀ a ∈ r.pos, a.PastOnly) ∧ (∀ a ∈ r.neg, a.PastOnly)

/-- One half of the HT rule test at a time $t$, for interpretations $I$ and $T$: if every positive
body atom holds in $I$ at $t$ and no default-negated body atom holds in $T$ at $t$, then the head
holds in $I$ at $t$. Even in the here half, where $I$ is the here interpretation $H$, default
negation reads $T$. -/
def Rule.FiresCorrectly (r : Rule) (I T : Interpretation) (t : ℚ) : Prop :=
  (∀ a ∈ r.pos, a.Holds I t) → (∀ a ∈ r.neg, ¬ a.Holds T t) → r.head.toMetric.Holds I t

/-- Here-and-there models of a finite program and bounded dataset, with here interpretation $H$ and
there interpretation $T$. At every rational time $t$, every atom true in $H(t)$ is also true in
$T(t)$. Facts hold in $H$; rules are checked in both worlds at every time. Repeated facts and rules
have no semantic effect. -/
def HTModel (P : List Rule) (D : List Fact) (H T : Interpretation) : Prop :=
  H ≤ T ∧ (∀ f ∈ D, ∀ t ∈ f.span.toInterval, f.atom ∈ H t) ∧
    ∀ r ∈ P, ∀ t, r.FiresCorrectly H T t ∧ r.FiresCorrectly T T t

-- A box-only head is preserved in the common part of any nonempty family of interpretations.
private def commonWorld (C : Set Interpretation) : Interpretation :=
  fun t => {p | ∀ I ∈ C, p ∈ I t}

private theorem Head.holds_common {C : Set Interpretation} (hne : C.Nonempty) (a : Head) (t : ℚ)
    (h : ∀ I ∈ C, a.toMetric.Holds I t) : a.toMetric.Holds (commonWorld C) t := by
  induction a generalizing t with
  | top => trivial
  | bot => obtain ⟨I, hI⟩ := hne; exact h I hI
  | atom p => exact h
  | pastAll w a ih | futureAll w a ih =>
    intro s hs
    exact ih s fun I hI => h I hI s hs

/-- If the diagonal is an HT-model, there is a least here interpretation with that there world
(Theorem 3.4, propositional case). Intersect all admissible here worlds: positive bodies are
monotone, default negations depend only on `T`, and box-only heads survive the intersection. -/
theorem exists_isLeast_here {P : List Rule} {D : List Fact} {T : Interpretation}
    (hd : HTModel P D T T) : ∃ H, IsLeast {J | HTModel P D J T} H := by
  let C : Set Interpretation := {J | HTModel P D J T}
  have hT : T ∈ C := hd
  have sub (I : Interpretation) (hI : I ∈ C) : commonWorld C ≤ I := fun t _ hp => hp I hI
  refine ⟨commonWorld C, ⟨sub T hT, ?_, ?_⟩, fun I hI => sub I hI⟩
  · intro f hf t ht I hI
    exact hI.2.1 f hf t ht
  · intro r hr t
    refine ⟨?_, (hd.2.2 r hr t).2⟩
    intro pos neg
    apply r.head.holds_common ⟨T, hT⟩
    intro I hI
    exact (hI.2.2 r hr t).1 (fun a ha => Metric.Holds.mono (sub I hI) a t (pos a ha)) neg

/-- `T` is stable when it is the least here interpretation among the HT-models with there
interpretation `T` (Definition 3.5). Leastness includes validity of the diagonal `(T,T)`. -/
def Stable (P : List Rule) (D : List Fact) (T : Interpretation) : Prop :=
  IsLeast {H | HTModel P D H T} T

/-- Stable models are exactly diagonal HT-models with no strictly smaller admissible here world. -/
theorem stable_iff_no_smaller (P : List Rule) (D : List Fact) (T : Interpretation) :
    Stable P D T ↔ HTModel P D T T ∧ ¬ ∃ H, H < T ∧ HTModel P D H T := by
  constructor
  · rintro ⟨hd, least⟩
    exact ⟨hd, fun ⟨_, lt, hm⟩ => lt.not_ge (least hm)⟩
  · rintro ⟨hd, hn⟩
    refine ⟨hd, fun H hm => ?_⟩
    by_contra h
    exact hn ⟨H, lt_of_le_not_ge hm.1 h, hm⟩

/-- For a program with no default-negated body atoms, stable models are precisely the least
ordinary models (Theorem 3.7, propositional case). An ordinary model is its diagonal HT-model. -/
theorem stable_iff_isLeast_of_positive {P : List Rule} (hP : ∀ r ∈ P, r.neg = [])
    (D : List Fact) (T : Interpretation) :
    Stable P D T ↔ IsLeast {I | HTModel P D I I} T := by
  have shift {r : Rule} (h : r.neg = []) {I X Y : Interpretation} {t : ℚ}
      (hr : r.FiresCorrectly I X t) : r.FiresCorrectly I Y t :=
    fun pos _ => hr pos (by simp [h])
  constructor
  · intro hs
    refine ⟨hs.1, fun I hI => ?_⟩
    let C : Set Interpretation := {T, I}
    have each (J : Interpretation) (hJ : J ∈ C) : HTModel P D J J := by
      rcases hJ with rfl | rfl
      · exact hs.1
      · exact hI
    have sub (J : Interpretation) (hJ : J ∈ C) : commonWorld C ≤ J := fun t _ hp => hp J hJ
    refine le_trans (b := commonWorld C) (hs.2 ?_) (sub I (by simp [C]))
    refine ⟨sub T (by simp [C]), ?_, ?_⟩
    · intro f hf t ht J hJ
      exact (each J hJ).2.1 f hf t ht
    · intro r hr t
      refine ⟨?_, (hs.1.2.2 r hr t).2⟩
      intro pos _
      apply r.head.holds_common ⟨T, by simp [C]⟩
      intro J hJ
      exact ((each J hJ).2.2 r hr t).1
        (fun a ha => Metric.Holds.mono (sub J hJ) a t (pos a ha)) (by simp [hP r hr])
  · intro h
    refine ⟨h.1, fun H hm => h.2 ⟨le_rfl, hm.2.1, ?_⟩⟩
    intro r hr t
    have rule : r.FiresCorrectly H H t := shift (hP r hr) (hm.2.2 r hr t).1
    exact ⟨rule, rule⟩

/-- Reordering or repeating facts cannot change stability. -/
theorem stable_congr_data (P : List Rule) {D D' : List Fact} (h : ∀ f, f ∈ D ↔ f ∈ D')
    (T : Interpretation) : Stable P D T ↔ Stable P D' T := by
  have same (H : Interpretation) : HTModel P D H T ↔ HTModel P D' H T := by
    simp only [HTModel, h]
  have eq : {H | HTModel P D H T} = {H | HTModel P D' H T} := Set.ext same
  rw [Stable, Stable, eq]

end Cslib.Databases.DatalogMTL
