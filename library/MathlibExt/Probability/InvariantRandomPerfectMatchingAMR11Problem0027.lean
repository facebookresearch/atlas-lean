/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.Metrizable.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Invariant random perfect matchings of Cayley graphs

`invariantRandomPerfectMatching_holds` gives a translation-invariant law on perfect matchings of
the Cayley graph of an infinite group with a finite generating set. The proof minimizes the
probability that the identity is unmatched over invariant laws on partial matchings. Adding edges
between unmatched neighbors and exchanging components of two independent minimizers show that
distinct vertices are almost surely never both unmatched. Invariance and infinitude then force
each vertex to be matched almost surely.


## Attribution
Source: M. Abért, Some questions (2010), Question 27, https://www.renyi.hu/~abert/questions.pdf.
UnsolvedMath record UM-01200027 (`AMR-011-0027`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Probability.InvariantRandomPerfectMatchingAMR11Problem0027Wanted

/-- Left translation of an edge configuration: `(γ • ω) e = ω (γ⁻¹ • e)`. -/
def shiftConfig {Γ : Type*} [Group Γ] (γ : Γ) (ω : Sym2 Γ → Bool) : Sym2 Γ → Bool :=
  fun e => ω (Sym2.map (fun g => γ⁻¹ * g) e)

/-- Abért's Question 27, answered: every infinite connected Cayley graph
`SimpleGraph.mulCayley S` of a finitely generated group `Γ` admits a `Γ`-invariant random perfect
matching: a probability measure on edge configurations, invariant under left translation, whose
random edge set is almost surely the edge set of a perfect matching (Mathlib's
`Subgraph.IsPerfectMatching`). -/
def invariantRandomPerfectMatching : Prop :=
  ∀ (Γ : Type) [Group Γ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ → Infinite Γ →
    ∃ μ : MeasureTheory.Measure (Sym2 Γ → Bool), MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ γ : Γ, μ.map (shiftConfig γ) = μ) ∧
      ∀ᵐ ω ∂μ, ∃ M : (SimpleGraph.mulCayley (S : Set Γ)).Subgraph,
        M.IsPerfectMatching ∧ M.edgeSet = {e | ω e = true}

open MeasureTheory

variable {Γ : Type}

private abbrev PerfectConfig (G : SimpleGraph Γ) (ω : Sym2 Γ → Bool) : Prop :=
  (∀ x y, ω s(x, y) = true → G.Adj x y) ∧ ∀ x, ∃! y, ω s(x, y) = true

private theorem PerfectConfig.subgraph {G : SimpleGraph Γ} {ω : Sym2 Γ → Bool}
    (h : PerfectConfig G ω) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet = {e | ω e = true} := by
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj x y := ω s(x, y) = true
      adj_sub := h.1 _ _
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun x y hxy ↦ by rwa [Sym2.eq_swap]⟩ }
  refine ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr h.2, ?_⟩
  ext ⟨x, y⟩
  rfl

private theorem measurableSet_perfectConfig [Countable Γ] (G : SimpleGraph Γ) :
    MeasurableSet {ω | PerfectConfig G ω} := by
  unfold PerfectConfig ExistsUnique
  apply Measurable.setOf
  fun_prop

variable [Group Γ]

/-- An unmatched vertex is a fixed point of the partner involution. -/
private abbrev PartialMatching (S : Finset Γ) :=
  ↥{p : Γ → Γ | (∀ x, p x = x ∨ (SimpleGraph.mulCayley (S : Set Γ)).Adj x (p x)) ∧
    Function.Involutive p}

private def translate {S : Finset Γ} (γ : Γ) (p : PartialMatching S) : PartialMatching S :=
  ⟨fun x ↦ γ * p.1 (γ⁻¹ * x), by
    constructor
    · intro x
      rcases p.2.1 (γ⁻¹ * x) with h | h
      · exact Or.inl (by simpa using congrArg (γ * ·) h)
      · exact Or.inr (by simpa using (SimpleGraph.mulCayley_adj_mul_iff_right (d := γ)).mpr h)
    · intro x
      simp [p.2.2 (γ⁻¹ * x)]⟩

noncomputable section

variable {S : Finset Γ}

section Compactness

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

private instance instCompactMatchings (S : Finset Γ) : CompactSpace (PartialMatching S) := by
  classical
  apply (isCompact_iff_compactSpace (s := {p : Γ → Γ |
    (∀ x, p x = x ∨ (SimpleGraph.mulCayley (S : Set Γ)).Adj x (p x)) ∧ Function.Involutive p})).mp
  apply IsCompact.inter_right (s := {p : Γ → Γ |
    ∀ x, p x = x ∨ (SimpleGraph.mulCayley (S : Set Γ)).Adj x (p x)})
    (t := {p | Function.Involutive p})
  · apply isCompact_pi_infinite (s := fun x : Γ ↦ {y | y = x ∨
        (SimpleGraph.mulCayley (S : Set Γ)).Adj x y})
    intro x
    apply Set.Finite.isCompact
    apply ((S.finite_toSet.image (x * ·)).union
      ((S.finite_toSet.image (fun s ↦ x * s⁻¹)).insert x)).subset
    rintro y (rfl | h)
    · exact Or.inr (.inl rfl)
    · obtain ⟨_, g, hg, he | he⟩ := (SimpleGraph.mulCayley_adj' _ _ _).mp h
      · exact Or.inl ⟨g, hg, he⟩
      · exact Or.inr (.inr ⟨g, hg, (eq_mul_inv_iff_mul_eq.mpr he.symm).symm⟩)
  · change IsClosed {p : Γ → Γ | ∀ x, p (p x) = x}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    have ev : Continuous (fun z : (Γ → Γ) × Γ ↦ z.1 z.2) :=
      continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i
    exact isClosed_eq (ev.comp (continuous_id.prodMk (continuous_apply x))) continuous_const

private theorem continuous_translate (γ : Γ) :
    Continuous (translate (S := S) γ) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun x ↦ ?_
  exact (continuous_of_discreteTopology (f := fun y : Γ ↦ γ * y)).comp
    ((continuous_apply (γ⁻¹ * x)).comp continuous_subtype_val)

private abbrev exposed (x : Γ) : Set (PartialMatching S) := {p | p.1 x = x}

private theorem clopen_exposed (x : Γ) : IsClopen (exposed (S := S) x) :=
  (isClopen_discrete {x}).preimage ((continuous_apply x).comp continuous_subtype_val)

variable [MeasurableSpace Γ]

private def Stationary (μ : ProbabilityMeasure (PartialMatching S)) : Prop :=
  ∀ γ : Γ, μ.map (translate γ) = μ

private def Optimal (μ : ProbabilityMeasure (PartialMatching S)) : Prop :=
  Stationary μ ∧ ∀ ν : ProbabilityMeasure (PartialMatching S), Stationary ν →
    μ (exposed 1) ≤ ν (exposed 1)

variable [BorelSpace Γ]

private theorem exists_optimal [Countable Γ] (S : Finset Γ) :
    ∃ μ : ProbabilityMeasure (PartialMatching S), Optimal μ := by
  have closed : IsClosed {μ : ProbabilityMeasure (PartialMatching S) | Stationary μ} := by
    unfold Stationary
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun γ ↦ isClosed_eq
      (ProbabilityMeasure.continuous_map (continuous_translate γ)) continuous_id
  let empty : PartialMatching S := ⟨id, fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  have hne : Set.Nonempty {μ : ProbabilityMeasure (PartialMatching S) | Stationary μ} := by
    refine ⟨⟨Measure.dirac empty, inferInstance⟩, fun γ ↦ ?_⟩
    apply Subtype.ext
    change (Measure.dirac empty).map (translate γ) = Measure.dirac empty
    rw [Measure.map_dirac' (continuous_translate γ).measurable]
    congr 1
    exact Subtype.ext (funext fun x ↦ by simp [translate, empty])
  have hcont : Continuous (fun μ : ProbabilityMeasure (PartialMatching S) ↦ μ (exposed 1)) := by
    apply continuous_iff_continuousAt.mpr
    intro μ
    exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto continuousAt_id
      (clopen_exposed 1)
  obtain ⟨μ, hμ, hmin⟩ := closed.isCompact.exists_isMinOn hne hcont.continuousOn
  exact ⟨μ, hμ, fun _ hν ↦ hmin hν⟩

end Compactness

private def follow {α : Type*} (f : Bool → α → α) : List Bool → α → α
  | [], x => x
  | b :: w, x => f b (follow f w x)

private theorem follow_reverse {α : Type*} {f : Bool → α → α}
    (hf : ∀ b, Function.Involutive (f b)) {x y : α} {w : List Bool}
    (hw : follow f w x = y) : ∃ v, follow f v y = x := by
  have append (a b : List Bool) (z : α) :
      follow f (a ++ b) z = follow f a (follow f b z) := by
    induction a with
    | nil => rfl
    | cons i a ih => simp [follow, ih]
  subst y
  refine ⟨w.reverse, ?_⟩
  induction w with
  | nil => rfl
  | cons b w ih => simp [List.reverse_cons, append, follow, hf b _, ih]

private noncomputable def advance {α : Type*} (f : Bool → α → α) (u : α × Bool) : α × Bool :=
  open scoped Classical in
  if f u.2 u.1 = u.1 then u else (f u.2 u.1, !u.2)

/-- Starting at an endpoint exposed in one matching, the alternating walk visits the entire
component. Any vertex exposed in the other matching stops the walk. -/
private theorem otherEndpoint_unique {α : Type*} {f : Bool → α → α}
    (hf : ∀ b, Function.Involutive (f b)) {i : Bool} {y x z : α} (hy : f i y = y)
    (hx : f (!i) x = x) (hz : f (!i) z = z)
    (wx : ∃ w, follow f w y = x) (wz : ∃ w, follow f w y = z) : x = z := by
  classical
  let r (n : ℕ) := (advance f)^[n] (y, !i)
  have next (n : ℕ) : r (n + 1) = advance f (r n) :=
    Function.iterate_succ_apply' ..
  have back (n : ℕ) : (∃ k, (r k).1 = f (!(r n).2) (r n).1) ∧
      (f (!(r n).2) (r n).1 = (r n).1 → !(r n).2 = i) := by
    induction n with
    | zero => simpa [r, hy] using (show ∃ k, (r k).1 = y from ⟨0, rfl⟩)
    | succ n ih =>
      rw [next]
      by_cases h : f (r n).2 (r n).1 = (r n).1
      · simpa [advance, h] using ih
      · simp only [advance, h, ↓reduceIte, Bool.not_not, hf _ _]
        exact ⟨⟨n, rfl⟩, fun e ↦ (h e.symm).elim⟩
  have hit (w : List Bool) : ∃ n, (r n).1 = follow f w y := by
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons b w ih =>
      obtain ⟨n, hn⟩ := ih
      simp only [follow, ← hn]
      by_cases hb : b = (r n).2
      · subst b
        refine ⟨n + 1, ?_⟩
        rw [next]
        unfold advance
        split <;> simp_all
      · have eq : b = !(r n).2 := by revert hb; cases b <;> cases (r n).2 <;> decide
        exact eq ▸ (back n).1
  have terminal {a : α} (ha : f (!i) a = a) (w : ∃ w, follow f w y = a) :
      ∃ n, (r n).1 = a ∧ advance f (r n) = r n := by
    obtain ⟨w, rfl⟩ := w
    obtain ⟨n, hn⟩ := hit w
    rw [← hn] at ha
    have hb : (r n).2 = !i := by
      by_contra h
      have eq : (r n).2 = i := by revert h; cases (r n).2 <;> cases i <;> decide
      have h' := (back n).2 (eq ▸ ha)
      rw [eq] at h'
      cases i <;> contradiction
    exact ⟨n, hn, by simp [advance, hb, ha]⟩
  obtain ⟨n, hn, hn'⟩ := terminal hx wx
  obtain ⟨m, hm, hm'⟩ := terminal hz wz
  have stable {k : ℕ} (hk : advance f (r k) = r k) (j : ℕ) : r (k + j) = r k := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.add_succ, next, ih, hk]
  rw [← hn, ← hm, ← stable hn' m, ← stable hm' n, Nat.add_comm n m]

private structure Sample (Γ Ω : Type) [MeasurableSpace Ω] where
  law : ProbabilityMeasure Ω
  act : Γ → Ω → Ω
  preserves : ∀ g, MeasurePreserving (act g) law law

private def Sample.prod {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (A : Sample Γ Ω) (B : Sample Γ Λ) : Sample Γ (Ω × Λ) where
  law := ⟨(A.law : Measure Ω).prod B.law, inferInstance⟩
  act g := Prod.map (A.act g) (B.act g)
  preserves g := (A.preserves g).prod (B.preserves g)

private abbrev coin := Measure.uniformOfFinset (Finset.univ : Finset Bool)

private instance instCoinProbability : IsProbabilityMeasure coin :=
  ⟨by norm_num [coin, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

private noncomputable def marks : Sample Γ (Γ → Bool) where
  law := ⟨Measure.infinitePi (fun _ ↦ coin), inferInstance⟩
  act g l x := l (g⁻¹ * x)
  preserves g := ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (mul_right_injective g⁻¹)⟩

private theorem marks_separate {a b : Γ} (hab : a ≠ b) :
    ((marks (Γ := Γ)).law : Measure (Γ → Bool)) {l | l a = true ∧ l b = false} ≠ 0 := by
  let t : Set (Bool × Bool) := {true} ×ˢ {false}
  have mt : MeasurableSet t := (measurableSet_singleton _).prod (measurableSet_singleton _)
  have h : coin.prod coin t ≠ 0 := by
    rw [Measure.prod_prod]
    norm_num [coin]
  rw [← Measure.infinitePi_map_eval_prod (P := fun _ : Γ ↦ coin) hab,
    Measure.map_apply (by fun_prop) mt] at h
  exact h

section Stationarity

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]

private def matchingSample [Countable Γ] (μ : ProbabilityMeasure (PartialMatching S))
    (h : Stationary μ) : Sample Γ (PartialMatching S) where
  law := μ
  act := translate
  preserves g := ⟨(continuous_translate g).measurable, congrArg Subtype.val (h g)⟩

private theorem stationary_image [Countable Γ] {Ω : Type} [MeasurableSpace Ω] (A : Sample Γ Ω)
    {f : Ω → PartialMatching S} (mf : Measurable f)
    (equiv : ∀ g u, translate g (f u) = f (A.act g u)) : Stationary (A.law.map f) := by
  intro g
  apply Subtype.ext
  change (Measure.map _ ((A.law : Measure Ω).map f)) = _
  rw [Measure.map_map (continuous_translate g).measurable mf,
    show translate g ∘ f = f ∘ A.act g from funext (equiv g),
    ← Measure.map_map mf (A.preserves g).measurable, (A.preserves g).map_eq]
  rfl

end Stationarity

private def sides (p q : PartialMatching S) (b : Bool) : Γ → Γ := if b then q.1 else p.1

private theorem sides_involutive (p q : PartialMatching S) (b : Bool) :
    Function.Involutive (sides p q b) := by
  cases b
  · exact p.2.2
  · exact q.2.2

/-- Color a whole component of the union when it contains a marked vertex exposed by `q`. -/
private def Colored (p q : PartialMatching S) (l : Γ → Bool) (x : Γ) : Prop :=
  ∃ y, q.1 y = y ∧ l y = true ∧ ∃ w, follow (sides p q) w y = x

private theorem colored_step (p q : PartialMatching S) (l : Γ → Bool) (b : Bool) (x : Γ) :
    Colored p q l (sides p q b x) ↔ Colored p q l x := by
  have step (v : Γ) : Colored p q l v → Colored p q l (sides p q b v) := by
    rintro ⟨y, hy, hl, w, rfl⟩
    exact ⟨y, hy, hl, b :: w, rfl⟩
  exact ⟨fun h ↦ (sides_involutive p q b x) ▸ step _ h, step x⟩

private theorem colored_equivariant (g : Γ) (p q : PartialMatching S) (l : Γ → Bool) (x : Γ) :
    Colored (translate g p) (translate g q) (fun z ↦ l (g⁻¹ * z)) (g * x) ↔
      Colored p q l x := by
  have walk (w : List Bool) (y : Γ) :
      follow (sides (translate g p) (translate g q)) w (g * y) =
        g * follow (sides p q) w y := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [follow, ih]
      cases b <;> simp [sides, translate]
  unfold Colored
  rw [(Equiv.mulLeft g).surjective.exists]
  simp only [Equiv.coe_mulLeft, walk]
  simp [translate]

private abbrev Trials (S : Finset Γ) := (PartialMatching S × PartialMatching S) × (Γ → Bool)

private noncomputable def mix (b : Bool) (u : Trials S) : PartialMatching S := by
  classical
  let p := u.1.1
  let q := u.1.2
  let pick x := if Colored p q u.2 x then b else !b
  refine ⟨fun x ↦ sides p q (pick x) x, fun x ↦ ?_, fun x ↦ ?_⟩
  · change sides p q (pick x) x = x ∨ (SimpleGraph.mulCayley _).Adj x (sides p q (pick x) x)
    cases e : pick x
    · exact p.2.1 x
    · exact q.2.1 x
  · have h : pick (sides p q (pick x) x) = pick x := by
      simp only [pick, colored_step]
    change sides p q (pick (sides p q (pick x) x)) (sides p q (pick x) x) = x
    rw [h, sides_involutive p q (pick x) x]

private theorem mix_apply (b : Bool) (u : Trials S) (x : Γ) :
    (mix b u).1 x = (open scoped Classical in if Colored u.1.1 u.1.2 u.2 x
      then sides u.1.1 u.1.2 b x else sides u.1.1 u.1.2 (!b) x) := by
  classical
  by_cases h : Colored u.1.1 u.1.2 u.2 x <;> simp [mix, h]

private theorem measurable_partner [MeasurableSpace Γ] (x : Γ) :
    Measurable (fun p : PartialMatching S ↦ p.1 x) :=
  (measurable_pi_apply x).comp measurable_subtype_coe

section Measurability

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]

private theorem measurable_colored [Countable Γ] (x : Γ) :
    MeasurableSet {u : Trials S | Colored u.1.1 u.1.2 u.2 x} := by
  have walk (w : List Bool) (y : Γ) :
      Measurable (fun u : Trials S ↦ follow (sides u.1.1 u.1.2) w y) := by
    induction w with
    | nil => exact measurable_const
    | cons b w ih =>
      have ev : Measurable (fun z : (Γ → Γ) × Γ ↦ z.1 z.2) :=
        (continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i).measurable
      cases b <;> exact ev.comp (Measurable.prodMk (by fun_prop) ih)
  unfold Colored
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun y ↦ (measurableSet_eq_fun ((measurable_partner y).comp
    (measurable_snd.comp measurable_fst)) measurable_const).inter
    ((measurableSet_eq_fun ((measurable_pi_apply y).comp measurable_snd) measurable_const).inter
      (MeasurableSet.iUnion fun w ↦ measurableSet_eq_fun (walk w y) measurable_const))

private theorem measurable_mix [Countable Γ] (b : Bool) : Measurable (mix (S := S) b) := by
  classical
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro x
  change Measurable (fun u : Trials S ↦ (mix b u).1 x)
  simp only [mix_apply]
  apply Measurable.ite (measurable_colored x) <;> cases b <;>
    exact (measurable_pi_apply x).comp (by fun_prop)

end Measurability

private theorem mix_equivariant (b : Bool) (g : Γ) (u : Trials S) :
    translate g (mix b u) =
      mix b ((translate g u.1.1, translate g u.1.2), fun x ↦ u.2 (g⁻¹ * x)) := by
  classical
  apply Subtype.ext
  funext x
  obtain ⟨x, rfl⟩ := (Equiv.mulLeft g).surjective x
  change g * (mix b u).1 (g⁻¹ * (g * x)) = _
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mix_apply, colored_equivariant]
  split <;> cases b <;> simp [sides, translate]

/-- If `p` exposes two vertices, at least one lies outside the component of the vertex exposed by
`q`. Its component contains at most one vertex exposed by `q`, so a single mark can keep it
uncolored while the component of `y` is colored. -/
private theorem avoid_color {p q : PartialMatching S} {x z y : Γ} (hxz : x ≠ z)
    (hx : p.1 x = x) (hz : p.1 z = z) (hy : q.1 y = y) :
    ∃ v j, (v = x ∨ v = z) ∧ y ≠ j ∧
      ∀ l, l y = true → l j = false → ¬Colored p q l v := by
  let f := sides p q
  let reach (a b : Γ) := ∃ w, follow f w a = b
  have other : ¬(reach y x ∧ reach y z) := fun h ↦ hxz
    (otherEndpoint_unique (sides_involutive p q) (i := true) hy hx hz h.1 h.2)
  obtain ⟨v, hv, hp, hnr⟩ : ∃ v, (v = x ∨ v = z) ∧ p.1 v = v ∧ ¬reach y v := by
    by_cases h : reach y x
    · exact ⟨z, Or.inr rfl, hz, fun ht ↦ other ⟨h, ht⟩⟩
    · exact ⟨x, Or.inl rfl, hx, h⟩
  by_cases h : ∃ j, q.1 j = j ∧ reach j v
  · obtain ⟨j, hj, w, hw⟩ := h
    refine ⟨v, j, hv, fun e ↦ hnr (e ▸ ⟨w, hw⟩), ?_⟩
    rintro l _ hjl ⟨a, ha, hla, k, hk⟩
    have eq : j = a := otherEndpoint_unique (sides_involutive p q) (i := false) hp hj ha
      (follow_reverse (sides_involutive p q) hw) (follow_reverse (sides_involutive p q) hk)
    simp_all
  · refine ⟨v, v, hv, fun e ↦ hnr ⟨[], e⟩, ?_⟩
    rintro l _ _ ⟨a, ha, _, w, hw⟩
    exact h ⟨a, ha, w, hw⟩

section Exchange

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Countable Γ]

private abbrev trialsLaw (μ : ProbabilityMeasure (PartialMatching S)) (h : Stationary μ) :=
  ((matchingSample μ h).prod (matchingSample μ h)).prod marks

/-- Exchanging the two matchings on colored components preserves the total number of times each
vertex is exposed. Both resulting laws attain the original minimum. -/
private theorem optimal_mix (μ : ProbabilityMeasure (PartialMatching S)) (hμ : Optimal μ)
    (b : Bool) : Optimal ((trialsLaw μ hμ.1).law.map (mix b)) := by
  classical
  let A := trialsLaw μ hμ.1
  let ν (c : Bool) := A.law.map (mix c)
  have hs (c : Bool) : Stationary (ν c) :=
    stationary_image A (measurable_mix c) (mix_equivariant c)
  have hle (c : Bool) := hμ.2 (ν c) (hs c)
  suffices he : ν true (exposed 1) + ν false (exposed 1) = μ (exposed 1) + μ (exposed 1) by
    have h : ν b (exposed 1) = μ (exposed 1) := by
      apply le_antisymm _ (hle b)
      apply le_of_not_gt
      intro hlt
      cases b
      · exact (ne_of_gt (add_lt_add_of_le_of_lt (hle true) hlt)) he
      · exact (ne_of_gt (add_lt_add_of_lt_of_le hlt (hle false))) he
    refine ⟨hs b, fun η hη ↦ ?_⟩
    change ν b (exposed 1) ≤ _
    rw [h]
    exact hμ.2 η hη
  let H := exposed (S := S) 1
  have mh : MeasurableSet H := (clopen_exposed 1).isClosed.measurableSet
  let L (u : Trials S) := u.1.1
  let R (u : Trials S) := u.1.2
  have ml : MeasurePreserving L A.law μ := measurePreserving_fst.comp measurePreserving_fst
  have mr : MeasurePreserving R A.law μ := measurePreserving_snd.comp measurePreserving_fst
  have eqs (u : Trials S) :
      ((mix true u ∈ H ∨ mix false u ∈ H) ↔ L u ∈ H ∨ R u ∈ H) ∧
      ((mix true u ∈ H ∧ mix false u ∈ H) ↔ L u ∈ H ∧ R u ∈ H) := by
    change ((_ = (1 : Γ) ∨ _ = 1) ↔ _ = 1 ∨ _ = 1) ∧ ((_ = 1 ∧ _ = 1) ↔ _ = 1 ∧ _ = 1)
    by_cases h : Colored u.1.1 u.1.2 u.2 1 <;>
      simp [mix_apply, h, sides, L, R, or_comm, and_comm]
  have hu : mix true ⁻¹' H ∪ mix false ⁻¹' H = L ⁻¹' H ∪ R ⁻¹' H := Set.ext fun u ↦ (eqs u).1
  have hi : mix true ⁻¹' H ∩ mix false ⁻¹' H = L ⁻¹' H ∩ R ⁻¹' H := Set.ext fun u ↦ (eqs u).2
  change ν true H + ν false H = μ H + μ H
  apply ENNReal.coe_injective
  simp only [ENNReal.coe_add, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ν, ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_mix _) mh]
  rw [← measure_union_add_inter _ ((measurable_mix false) mh), hu, hi,
    measure_union_add_inter _ (mr.measurable mh), ml.measure_preimage mh.nullMeasurableSet,
    mr.measure_preimage mh.nullMeasurableSet]

private theorem exposed_translate (μ : ProbabilityMeasure (PartialMatching S)) (hμ : Stationary μ)
    (x y : Γ) : μ.toMeasure (exposed x) = μ.toMeasure (exposed y) := by
  have h := ((matchingSample μ hμ).preserves (y * x⁻¹)).measure_preimage
    (clopen_exposed (S := S) y).isClosed.measurableSet.nullMeasurableSet
  have eq : (translate (y * x⁻¹)) ⁻¹' exposed (S := S) y = exposed x := by
    ext p
    change (y * x⁻¹) * p.1 ((y * x⁻¹)⁻¹ * y) = y ↔ p.1 x = x
    simpa [mul_assoc, inv_mul_eq_one] using (eq_comm (a := x) (b := p.1 x))
  exact eq ▸ h

private def NoPair (S : Finset Γ) (x z : Γ) : Prop :=
  ∀ μ : ProbabilityMeasure (PartialMatching S), Optimal μ →
    ∀ᵐ p ∂(μ : Measure (PartialMatching S)), ¬(p.1 x = x ∧ p.1 z = z)

private theorem noPair_trans {x y z : Γ} (hxz : x ≠ z)
    (hxy : NoPair S x y) (hyz : NoPair S y z) : NoPair S x z := by
  classical
  intro μ hμ
  let A := trialsLaw μ hμ.1
  let ν := A.law.map (mix true)
  have ho : Optimal ν := optimal_mix μ hμ true
  have good : ∀ᵐ u ∂(A.law : Measure (Trials S)),
      ¬((mix true u).1 x = x ∧ (mix true u).1 y = y) ∧
      ¬((mix true u).1 y = y ∧ (mix true u).1 z = z) :=
    ae_of_ae_map (measurable_mix true).aemeasurable ((hxy ν ho).and (hyz ν ho))
  have nested := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod good)
  by_contra! hn
  obtain ⟨p, ⟨hx, hz⟩, hp⟩ := (hn.and_eventually nested).exists
  have pos : (μ : Measure (PartialMatching S)) (exposed x) ≠ 0 :=
    frequently_ae_iff.mp (hn.mono fun _ h ↦ h.1)
  rw [exposed_translate μ hμ.1 x y] at pos
  obtain ⟨q, hy, hq⟩ := ((frequently_ae_iff.mpr pos).and_eventually hp).exists
  obtain ⟨v, j, hv, hj, hl⟩ := avoid_color hxz hx hz hy
  obtain ⟨l, ⟨hly, hlj⟩, hgood⟩ :=
    ((frequently_ae_iff.mpr (marks_separate hj)).and_eventually hq).exists
  have cy : Colored p q l y := ⟨y, hy, hly, [], rfl⟩
  have cn := hl l hly hlj
  rcases hv with rfl | rfl
  · exact hgood.1 ⟨by simpa [mix_apply, cn, sides] using hx,
      by simpa [mix_apply, cy, sides] using hy⟩
  · exact hgood.2 ⟨by simpa [mix_apply, cy, sides] using hy,
      by simpa [mix_apply, cn, sides] using hz⟩

end Exchange

private abbrev MarkedMatching (S : Finset Γ) := PartialMatching S × (Γ → Bool)

/-- The edge from `x` to `x * g` can be added when both ends are exposed and their marks are
true and false in that order. All edges selected this way are disjoint. -/
private def Available (g : Γ) (u : MarkedMatching S) (x : Γ) : Prop :=
  u.1.1 x = x ∧ u.1.1 (x * g) = x * g ∧ u.2 x = true ∧ u.2 (x * g) = false

private noncomputable def filled (g : Γ) (u : MarkedMatching S) (x : Γ) : Γ :=
  open scoped Classical in
  if Available g u x then x * g else if Available g u (x * g⁻¹) then x * g⁻¹ else u.1.1 x

private theorem filled_forward {g x : Γ} {u : MarkedMatching S} (h : Available g u x) :
    filled g u x = x * g ∧ filled g u (x * g) = x := by
  have hn : ¬Available g u (x * g) := fun e ↦ Bool.noConfusion (h.2.2.2.symm.trans e.2.2.1)
  simp [filled, h, hn]

private theorem filled_eq_self {g x : Γ} {u : MarkedMatching S} (h : filled g u x = x) :
    u.1.1 x = x := by
  classical
  unfold filled at h
  split at h
  next e => exact e.1
  split at h
  next e => simpa using e.2.1
  exact h

private def fill {g : Γ} (adj : ∀ x : Γ, (SimpleGraph.mulCayley (S : Set Γ)).Adj x (x * g))
    (u : MarkedMatching S) : PartialMatching S := by
  classical
  refine ⟨filled g u, fun x ↦ ?_, fun x ↦ ?_⟩
  · unfold filled
    split
    · exact Or.inr (adj x)
    split
    · exact Or.inr (by simpa using (adj (x * g⁻¹)).symm)
    exact u.1.2.1 x
  · by_cases h : Available g u x
    · rw [(filled_forward h).1, (filled_forward h).2]
    by_cases k : Available g u (x * g⁻¹)
    · have eq := filled_forward k
      simpa using (show filled g u (filled g u ((x * g⁻¹) * g)) = (x * g⁻¹) * g by
        rw [eq.2, eq.1])
    have hx : filled g u x = u.1.1 x := by simp [filled, h, k]
    rw [hx]
    by_cases e : u.1.1 x = x
    · rwa [e, hx]
    have he (j : Γ) (hj : j = u.1.1 x) : u.1.1 j ≠ j := by
      subst j
      rw [u.1.2.2 x]
      exact Ne.symm e
    have hn : ¬Available g u (u.1.1 x) := fun h ↦ he _ rfl h.1
    have kn : ¬Available g u (u.1.1 x * g⁻¹) := fun h ↦ he _ (by simp) h.2.1
    simp [filled, hn, kn, u.1.2.2 x]

private theorem fill_equivariant {g : Γ}
    (adj : ∀ x : Γ, (SimpleGraph.mulCayley (S : Set Γ)).Adj x (x * g))
    (a : Γ) (u : MarkedMatching S) : translate a (fill adj u) =
      fill adj (translate a u.1, fun x ↦ u.2 (a⁻¹ * x)) := by
  classical
  have test (x : Γ) :
      Available g (translate a u.1, fun v ↦ u.2 (a⁻¹ * v)) (a * x) ↔ Available g u x := by
    simp only [Available, ← mul_assoc]
    simp [translate, mul_assoc]
  apply Subtype.ext
  funext x
  obtain ⟨x, rfl⟩ := (Equiv.mulLeft a).surjective x
  change a * filled g u (a⁻¹ * (a * x)) = filled g _ (a * x)
  simp only [inv_mul_cancel_left, filled, mul_assoc, test]
  split <;> simp_all [translate]

section Optimality

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Countable Γ]

private theorem measurable_fill {g : Γ}
    (adj : ∀ x : Γ, (SimpleGraph.mulCayley (S : Set Γ)).Adj x (x * g)) :
    Measurable (fill adj) := by
  classical
  have avail (x : Γ) : MeasurableSet {u : MarkedMatching S | Available g u x} := by
    unfold Available
    simp only [Set.ofPred_and]
    exact (measurableSet_eq_fun ((measurable_partner x).comp measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun ((measurable_partner _).comp measurable_fst) measurable_const).inter
        ((measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const)))
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro x
  change Measurable (fun u : MarkedMatching S ↦ filled g u x)
  unfold filled
  exact Measurable.ite (avail x) measurable_const
    (Measurable.ite (avail _) measurable_const ((measurable_partner x).comp measurable_fst))

private theorem noPair_adj {a b : Γ} (hab : (SimpleGraph.mulCayley (S : Set Γ)).Adj a b) :
    NoPair S a b := by
  classical
  intro μ hμ
  let A := (matchingSample μ hμ.1).prod marks
  let g := a⁻¹ * b
  have ag : a * g = b := by simp [g]
  have adj (x : Γ) : (SimpleGraph.mulCayley (S : Set Γ)).Adj x (x * g) := by
    simpa [g, mul_assoc] using
      (SimpleGraph.mulCayley_adj_mul_iff_right (d := x * a⁻¹)).mpr hab
  let ν := A.law.map (fill adj)
  have hs : Stationary ν := stationary_image A (measurable_fill adj) (fill_equivariant adj)
  let H := exposed (S := S) a
  have mh : MeasurableSet H := (clopen_exposed a).isClosed.measurableSet
  have hle : (μ : Measure (PartialMatching S)) H ≤ (ν : Measure (PartialMatching S)) H := by
    rw [exposed_translate μ hμ.1 a 1, exposed_translate ν hs a 1,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast hμ.2 ν hs
  have sub : fill adj ⁻¹' H ⊆ Prod.fst ⁻¹' H := fun _ h ↦ filled_eq_self h
  have null : (A.law : Measure (MarkedMatching S)) ((Prod.fst ⁻¹' H) \ (fill adj ⁻¹' H)) = 0 := by
    rw [measure_sdiff sub ((measurable_fill adj) mh).nullMeasurableSet (measure_ne_top _ _)]
    apply tsub_eq_zero_of_le
    have proj : MeasurePreserving (Prod.fst (β := Γ → Bool)) A.law.toMeasure μ.toMeasure :=
      measurePreserving_fst (μ := μ.toMeasure) (ν := (marks (Γ := Γ)).law.toMeasure)
    rw [proj.measure_preimage mh.nullMeasurableSet, ← Measure.map_apply (measurable_fill adj) mh]
    exact hle
  have almost : ∀ᵐ u ∂(A.law : Measure (MarkedMatching S)),
      u ∉ ((Prod.fst ⁻¹' H) \ (fill adj ⁻¹' H)) := measure_eq_zero_iff_ae_notMem.mp null
  have good := Measure.ae_ae_of_ae_prod almost
  by_contra! hn
  obtain ⟨p, ⟨ha, hb⟩, hp⟩ := (hn.and_eventually good).exists
  obtain ⟨l, ⟨ta, fb⟩, hl⟩ :=
    ((frequently_ae_iff.mpr (marks_separate hab.ne)).and_eventually hp).exists
  have e : Available g (p, l) a := ⟨ha, ag ▸ hb, ta, ag ▸ fb⟩
  exact hl ⟨ha, fun h ↦ hab.ne (((filled_forward e).1.symm.trans h).symm.trans ag)⟩

private theorem all_noPair (gen : Subgroup.closure (S : Set Γ) = ⊤) {a b : Γ} (hne : a ≠ b) :
    NoPair S a b := by
  let R (u v : Γ) := u = v ∨ NoPair S u v
  have tr {u v w : Γ} (h : R u v) (k : R v w) : R u w := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact Or.inr h
    by_cases e : u = w
    · exact Or.inl e
    · exact Or.inr (noPair_trans e h k)
  have step {u v : Γ} {s : Γ} (hs : s ∈ S) (h : u * s = v ∨ u = v * s) : R u v := by
    by_cases e : u = v
    · exact Or.inl e
    · exact Or.inr (noPair_adj ((SimpleGraph.mulCayley_adj' _ _ _).mpr ⟨e, s, hs, h⟩))
  have reach (v : Γ) (hv : v ∈ Subgroup.closure (S : Set Γ)) : R a (a * v) := by
    induction hv using Subgroup.closure_induction_right with
    | one => exact Or.inl (mul_one _).symm
    | mul_right x _ s hs ih => exact tr ih (step hs (Or.inl (mul_assoc a x s)))
    | mul_inv_cancel x _ s hs ih => exact tr ih (step hs (Or.inr (by simp [mul_assoc])))
  have r := reach (a⁻¹ * b) (by simp [gen])
  rw [mul_inv_cancel_left] at r
  exact r.resolve_left hne

private theorem optimal_perfect [Infinite Γ] (gen : Subgroup.closure (S : Set Γ) = ⊤)
    (μ : ProbabilityMeasure (PartialMatching S)) (hμ : Optimal μ) :
    ∀ᵐ p ∂(μ : Measure (PartialMatching S)), ∀ x, p.1 x ≠ x := by
  let m := μ.toMeasure
  have disj {x y : Γ} (hne : x ≠ y) : AEDisjoint m (exposed x) (exposed y) :=
    measure_eq_zero_iff_ae_notMem.mpr (all_noPair gen hne μ hμ)
  have total := measure_iUnion₀ (μ := m) (f := exposed (S := S)) (fun _ _ ↦ disj)
    (fun x ↦ (clopen_exposed x).isClosed.measurableSet.nullMeasurableSet)
  have zero (x : Γ) : m (exposed x) = 0 := by
    by_contra hn
    have eq (y : Γ) : m (exposed y) = m (exposed x) := exposed_translate μ hμ.1 y x
    rw [tsum_congr eq, ENNReal.tsum_const_eq_top_of_ne_zero hn] at total
    exact measure_ne_top _ _ total
  exact ae_all_iff.mpr fun x ↦ measure_eq_zero_iff_ae_notMem.mp (zero x)

end Optimality

private noncomputable def edgeConfig (p : PartialMatching S) (e : Sym2 Γ) : Bool :=
  open scoped Classical in
  decide (e ∈ Sym2.fromRel (r := fun x y ↦ p.1 x = y)
    ⟨fun x _ h ↦ h ▸ p.2.2 x⟩)

private theorem edgeConfig_mk (p : PartialMatching S) (x y : Γ) :
    edgeConfig p s(x, y) = true ↔ p.1 x = y := by
  classical
  simp [edgeConfig]

private theorem measurable_edgeConfig [MeasurableSpace Γ] [MeasurableSingletonClass Γ] :
    Measurable (edgeConfig (S := S)) := by
  apply Measurable.of_eval
  rintro ⟨x, y⟩
  apply measurable_to_bool
  change MeasurableSet {p | edgeConfig p s(x, y) = true}
  simp only [edgeConfig_mk]
  exact (measurable_partner x) (measurableSet_singleton y)

private theorem shift_edgeConfig (g : Γ) (p : PartialMatching S) :
    shiftConfig g (edgeConfig p) = edgeConfig (translate g p) := by
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    apply Bool.eq_iff_iff.mpr
    simp [shiftConfig, edgeConfig_mk, translate, eq_inv_mul_iff_mul_eq]

private theorem edgeConfig_perfect (p : PartialMatching S) (hp : ∀ x, p.1 x ≠ x) :
    PerfectConfig (SimpleGraph.mulCayley (S : Set Γ)) (edgeConfig p) := by
  simp only [PerfectConfig, edgeConfig_mk]
  exact ⟨fun x y e ↦ e ▸ (p.2.1 x).resolve_left (hp x),
    fun x ↦ ⟨p.1 x, rfl, fun _ h ↦ h.symm⟩⟩

end

/--
Resolved true: Csóka and Lippner proved that every Cayley graph of an infinite finitely generated
group admits an invariant random perfect matching (a factor of IID one in the non-amenable case).
Source: M. Abért, Some questions (2010), Question 27, https://www.renyi.hu/~abert/questions.pdf;
resolution: E. Csóka and G. Lippner, Invariant random perfect matchings in Cayley graphs, Groups
Geom. Dyn. 11 (2017), 211-243, arXiv:1211.2374, Corollary 1.3: "Every Cayley graph admits an
invariant random perfect matching" (Theorem 1.1: factor of IID perfect matchings for non-amenable
Cayley graphs; Theorem 1.2 with Conley–Kechris–Tucker-Drob for the amenable case), invariant random
subgraphs being Γ-invariant probability distributions on subgraphs of a locally finite Cayley graph
(Introduction), https://arxiv.org/abs/1211.2374.
-/
public theorem invariantRandomPerfectMatching_holds : invariantRandomPerfectMatching
    := by
  intro Γ _ S gen hinf
  let instTopology : TopologicalSpace Γ := ⊥
  have instDiscreteTopology : DiscreteTopology Γ := ⟨rfl⟩
  let instMeasurableSpace : MeasurableSpace Γ := ⊤
  have instDiscreteMeasurableSpace : DiscreteMeasurableSpace Γ := ⟨fun _ ↦ trivial⟩
  have surj : Function.Surjective (FreeGroup.lift ((↑) : S → Γ)) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    simpa using gen
  have instCountable : Countable Γ := surj.countable
  obtain ⟨μ, hμ⟩ := exists_optimal S
  let m := μ.toMeasure
  have hm := measurable_edgeConfig (S := S)
  refine ⟨m.map edgeConfig, inferInstance, ?_, ?_⟩
  · intro g
    have hs : Measurable (shiftConfig g) := by unfold shiftConfig; fun_prop
    rw [Measure.map_map hs hm,
      show shiftConfig g ∘ edgeConfig = edgeConfig ∘ translate (S := S) g from
        funext (shift_edgeConfig g), ← Measure.map_map hm (continuous_translate g).measurable,
      show m.map (translate g) = m from congrArg Subtype.val (hμ.1 g)]
  · apply Filter.Eventually.mono _ (fun _ h ↦ PerfectConfig.subgraph h)
    apply (ae_map_iff hm.aemeasurable (measurableSet_perfectConfig _)).mpr
    exact (optimal_perfect gen μ hμ).mono fun p hp ↦ edgeConfig_perfect p hp

end MathlibExt.Probability.InvariantRandomPerfectMatchingAMR11Problem0027Wanted
