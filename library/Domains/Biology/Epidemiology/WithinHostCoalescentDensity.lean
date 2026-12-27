/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Distributions.Exponential
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# Within-host genealogies of a fully observed transmission tree

The objects of Didelot, Gardy and Colijn's within-host coalescent model: a fully observed
transmission tree, the attachment coordinates of each host's genealogy, the partial genealogy
built by inserting dated leaves, the branch length available to a new lineage, and the
sequential attachment densities and their reference measures.

## References

* X. Didelot, J. Gardy and C. Colijn, "Bayesian inference of infectious disease transmission
  from whole-genome sequence data", Molecular Biology and Evolution 31(7) (2014), 1869–1879,
  Materials and Methods, Equations (2)–(3).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.Epidemiology.WithinHostCoalescentDensity

/-- **Fully observed transmission tree.** `n` hosts, one of them the root, each other host with
a parent (its infector), infection and removal ages increasing into the past with removal
younger than infection, every transmission from `i` to `j` strictly between the removal and
infection ages of `i` and younger than the infection of `i`, and for each host the list of the
hosts it infected, without repetition and ordered by increasing infection age. -/
structure TransmissionTree (n : ℕ) where
  /-- The root host. -/
  root : Fin n
  /-- The infector of each host; `none` exactly for the root. -/
  parent : Fin n → Option (Fin n)
  /-- The infection age of each host (ages increase into the past). -/
  infectionAge : Fin n → ℝ
  /-- The removal age of each host, at which its genome is sampled. -/
  removalAge : Fin n → ℝ
  /-- The hosts infected by each host, ordered by increasing infection age. -/
  children : Fin n → List (Fin n)
  parent_none : ∀ i, parent i = none ↔ i = root
  removal_lt_infection : ∀ i, removalAge i < infectionAge i
  transmission_between : ∀ i j, parent j = some i →
    removalAge i < infectionAge j ∧ infectionAge j < infectionAge i
  children_nodup : ∀ i, (children i).Nodup
  mem_children : ∀ i j, j ∈ children i ↔ parent j = some i
  children_ordered : ∀ i, (children i).Pairwise
    (fun j k => infectionAge j ≤ infectionAge k)

/-- **Attachment coordinates of a host genealogy.** For host `i`, one pair (edge index,
attachment age) for each outgoing transmission of `i`, in the order of `T.children i`. -/
abbrev HostGenealogy {n : ℕ} (T : TransmissionTree n) (i : Fin n) :=
  Fin (T.children i).length → ℕ × ℝ

/-- **Coloured genealogy.** One family of attachment coordinates for each host. -/
abbrev ColouredGenealogy {n : ℕ} (T : TransmissionTree n) :=
  (i : Fin n) → HostGenealogy T i

/-- **Age of a transmission leaf.** The age of leaf `j` of host `i`: the infection age of the
`j`-th host in `T.children i`. -/
def leafAge {n : ℕ} (T : TransmissionTree n) (i : Fin n)
    (j : Fin (T.children i).length) : ℝ :=
  T.infectionAge ((T.children i).get j)

/-- **Leaf insertion into a list of edges.** For edges given as (young age, old age) pairs and a
leaf `x = (d, (k, t))` with date `d`, edge index `k` and attachment age `t`: remove edge `k`,
say `(a, b)`, and append the three edges `(a, t)`, `(t, b)` and `(d, t)`. An index beyond the
list reads the edge `(0, 0)`. -/
def insertLeaf (edges : List (ℝ × ℝ)) (x : ℝ × (ℕ × ℝ)) : List (ℝ × ℝ) :=
  let edge := edges.getD x.2.1 (0, 0)
  edges.eraseIdx x.2.1 ++ [(edge.1, x.2.2), (x.2.2, edge.2), (x.1, x.2.2)]

/-- **Partial edges before leaf `j`.** Starting from the single edge
`(T.removalAge i, T.infectionAge i)`, insert with `insertLeaf` the leaves `0, …, j - 1` of host
`i`, each with its age `leafAge T i k` and its coordinates `G k`. -/
def partialEdges {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i)
    (j : Fin (T.children i).length) : List (ℝ × ℝ) :=
  ((List.ofFn (fun k => (leafAge T i k, G k))).take j.val).foldl insertLeaf
    [(T.removalAge i, T.infectionAge i)]

/-- **Admissible attachment coordinates of a host genealogy.** For every leaf `j`, its edge
index is an index of `partialEdges T i G j`, and its attachment age lies strictly after both the
leaf's age and the young end of that edge, and strictly before the edge's old end. -/
def Admissible {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i) : Prop :=
  ∀ j, let edges := partialEdges T i G j
    (G j).1 < edges.length ∧
    max (leafAge T i j) (edges.getD (G j).1 (0, 0)).1 < (G j).2 ∧
    (G j).2 < (edges.getD (G j).1 (0, 0)).2

/-- **Available branch length.** The total length of the parts of the edges `(a, b)` that lie
between the ages `d` and `t`: the sum of `max 0 (min t b - max d a)` over the edges. -/
noncomputable def availableLength (edges : List (ℝ × ℝ)) (d t : ℝ) : ℝ :=
  (edges.map (fun edge => max 0 (min t edge.2 - max d edge.1))).sum

/-- **Rescaled pair survival.** The probability, under `piMeasure 2`, that `τ` times the
two-lineage holding time `(KingmanTimes.ofPi 2).T 2` exceeds `a`. -/
noncomputable def pairSurvival (τ a : ℝ) : ℝ :=
  (piMeasure 2).real {ω | a < τ * (KingmanTimes.ofPi 2).T 2 ω}

/-- **Sequential attachment density of a host genealogy.** Zero unless `Admissible T i G`;
otherwise `ofReal (∏ j, τ⁻¹ * pairSurvival τ A_j / (1 - pairSurvival τ B_j))`, where `A_j` and
`B_j` are the `availableLength` of `partialEdges T i G j` from `leafAge T i j` to the
attachment age `(G j).2`, resp. to `T.infectionAge i`. -/
noncomputable def hostDensity {n : ℕ} (T : TransmissionTree n) (τ : ℝ) (i : Fin n)
    (G : HostGenealogy T i) : ℝ≥0∞ := by
  classical
  exact if Admissible T i G then ENNReal.ofReal
    (∏ j, τ⁻¹ * pairSurvival τ
      (availableLength (partialEdges T i G j) (leafAge T i j) (G j).2) /
      (1 - pairSurvival τ
        (availableLength (partialEdges T i G j) (leafAge T i j) (T.infectionAge i))))
    else 0

/-- **Reference measure of a host genealogy.** The product, over the leaves, of counting measure
on edge indices times Lebesgue measure on attachment ages. -/
noncomputable def hostReference {n : ℕ} (T : TransmissionTree n) (i : Fin n) :
    Measure (HostGenealogy T i) :=
  Measure.pi (fun _ => (Measure.count : Measure ℕ).prod (volume : Measure ℝ))

/-- **Reference measure of a coloured genealogy.** The product of the hosts' reference
measures. -/
noncomputable def genealogyReference {n : ℕ} (T : TransmissionTree n) :
    Measure (ColouredGenealogy T) :=
  Measure.pi (hostReference T)

/-- **Density of a coloured genealogy.** Zero unless `Admissible T i (G i)` for every host `i`;
otherwise `ofReal` of the product over hosts `i` and leaves `j` of
`τ⁻¹ * exp (-A_ij / τ) / (1 - exp (-B_ij / τ))`, where `A_ij` and `B_ij` are the
`availableLength` of `partialEdges T i (G i) j` from `leafAge T i j` to the attachment age
`(G i j).2`, resp. to `T.infectionAge i`. -/
noncomputable def genealogyDensity {n : ℕ} (T : TransmissionTree n) (τ : ℝ)
    (G : ColouredGenealogy T) : ℝ≥0∞ := by
  classical
  exact if ∀ i, Admissible T i (G i) then ENNReal.ofReal
    (∏ i, ∏ j, τ⁻¹ * Real.exp
      (-availableLength (partialEdges T i (G i) j) (leafAge T i j) (G i j).2 / τ) /
      (1 - Real.exp
        (-availableLength (partialEdges T i (G i) j) (leafAge T i j)
          (T.infectionAge i) / τ)))
    else 0

end Domains.Biology.Epidemiology.WithinHostCoalescentDensity

/-! ### The law of a coloured genealogy

Each host's sequential attachment density integrates to one: integrating out the last leaf of a
host, its attachment age `t` and edge index `k` range over the parts of the partial genealogy
after the leaf's date `d`; summing over the edges, the integrand
`τ⁻¹ exp (-A(t) / τ)` times the number of available edges is the derivative of
`-exp (-A(t) / τ)`, because the available length `A(t)` grows at the rate of the number of
available edges. So the integral is `1 - exp (-B / τ)`, which the normalisation cancels. The
leaves are integrated out in order by induction, the first leaf last. The product formula then
follows from `MeasureTheory.Measure.pi_withDensity`. -/

namespace WantedExt.Biology.WithinHostCoalescentDensityWanted

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Interval
open Domains.Biology.Epidemiology.WithinHostCoalescentDensity
open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- `pairSurvival τ a = exp (-a / τ)` for `τ > 0` and `a ≥ 0`: the two-lineage holding time of
Kingman's coalescent is exponential with rate one. -/
private lemma pairSurvival_eq {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) :
    pairSurvival τ a = Real.exp (-a / τ) := by
  have h2 : (2 : ℕ) ∈ Finset.Icc 2 2 := by simp
  have hlaw := (KingmanTimes.ofPi 2).hasLaw 2 h2
  rw [Nat.choose_self, Nat.cast_one] at hlaw
  have hset : {ω | a < τ * (KingmanTimes.ofPi 2).T 2 ω} =
      (KingmanTimes.ofPi 2).T 2 ⁻¹' Ioi (a / τ) := by
    ext ω
    change a < τ * _ ↔ a / τ < _
    rw [div_lt_iff₀ hτ, mul_comm]
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hcdf := cdf_expMeasure_eq (r := 1) one_pos (a / τ)
  rw [cdf_eq_real, ite_eq_left (div_nonneg ha hτ.le), one_mul] at hcdf
  unfold pairSurvival
  rw [hset, measureReal_def,
    ← Measure.map_apply₀ hlaw.aemeasurable measurableSet_Ioi.nullMeasurableSet, hlaw.map_eq,
    ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, hcdf, neg_div]
  ring

/-- The part of the edge `edge = (young end, old end)` lying between the ages `d` and `t`. -/
private noncomputable def edgeLen (d t : ℝ) (edge : ℝ × ℝ) : ℝ :=
  max 0 (min t edge.2 - max d edge.1)

/-- `1` when the age `t` lies on `edge` and after `d`, young end included; `0` otherwise. -/
private noncomputable def onEdge (d t : ℝ) (edge : ℝ × ℝ) : ℝ :=
  if max d edge.1 ≤ t ∧ t < edge.2 then 1 else 0

private lemma availableLength_eq (e : List (ℝ × ℝ)) (d t : ℝ) :
    availableLength e d t = (e.map (edgeLen d t)).sum := rfl

private lemma availableLength_nonneg (e : List (ℝ × ℝ)) (d t : ℝ) :
    0 ≤ availableLength e d t :=
  List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact le_max_left _ _

private lemma availableLength_self (e : List (ℝ × ℝ)) (d : ℝ) : availableLength e d d = 0 := by
  induction e with
  | nil => simp [availableLength]
  | cons edge e ih =>
    simp only [availableLength, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, max_eq_left (by linarith [min_le_left d edge.2, le_max_left d edge.1]), add_zero]

private lemma continuous_availableLength (e : List (ℝ × ℝ)) (d : ℝ) :
    Continuous fun t => availableLength e d t := by
  induction e with
  | nil => simpa [availableLength] using continuous_const
  | cons edge e ih =>
    simp only [availableLength, List.map_cons, List.sum_cons] at ih ⊢
    exact (continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)).add ih

/-- The right derivative of the length of one edge available after `d`. -/
private lemma hasDerivWithinAt_edgeLen (d t : ℝ) (edge : ℝ × ℝ) :
    HasDerivWithinAt (fun t => edgeLen d t edge) (onEdge d t edge) (Ioi t) t := by
  unfold edgeLen onEdge
  by_cases h1 : max d edge.1 ≤ t
  · by_cases h2 : t < edge.2
    · rw [ite_eq_left ⟨h1, h2⟩]
      have : HasDerivWithinAt (fun t' => t' - max d edge.1) 1 (Ioi t) t :=
        ((hasDerivAt_id t).sub_const _).hasDerivWithinAt
      refine this.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds h2)]
          with t' ht' hb
        rw [min_eq_left hb.le, max_eq_right (by linarith [mem_Ioi.1 ht'])]
      · rw [min_eq_left h2.le, max_eq_right (by linarith)]
    · rw [ite_eq_right (fun h => h2 h.2)]
      have : HasDerivWithinAt (fun _ : ℝ => max 0 (edge.2 - max d edge.1)) 0 (Ioi t) t :=
        hasDerivWithinAt_const _ _ _
      refine this.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t' ht'
        rw [min_eq_right (by linarith [mem_Ioi.1 ht', not_lt.1 h2])]
      · rw [min_eq_right (not_lt.1 h2)]
  · replace h1 := not_le.1 h1
    rw [ite_eq_right (fun h => (not_le.2 h1) h.1)]
    have : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ioi t) t := hasDerivWithinAt_const _ _ _
    refine this.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h1)] with t' ht'
      exact max_eq_left (by linarith [min_le_left t' edge.2])
    · exact max_eq_left (by linarith [min_le_left t edge.2])

/-- The right derivative of the available length is the number of available edges. -/
private lemma hasDerivWithinAt_availableLength (e : List (ℝ × ℝ)) (d t : ℝ) :
    HasDerivWithinAt (fun t => availableLength e d t) (e.map (onEdge d t)).sum (Ioi t) t := by
  induction e with
  | nil => simpa [availableLength] using hasDerivWithinAt_const t (Ioi t) (0 : ℝ)
  | cons edge e ih =>
    simp only [availableLength, List.map_cons, List.sum_cons] at ih ⊢
    exact (hasDerivWithinAt_edgeLen d t edge).add ih

private lemma intervalIntegrable_onEdge_sum (e : List (ℝ × ℝ)) (d a b : ℝ) :
    IntervalIntegrable (fun t => (e.map (onEdge d t)).sum) volume a b := by
  induction e with
  | nil => simp
  | cons edge e ih =>
    simp only [List.map_cons, List.sum_cons]
    refine IntervalIntegrable.add ?_ ih
    have : (fun t => onEdge d t edge) = (Ico (max d edge.1) edge.2).indicator fun _ => (1 : ℝ) := by
      funext t
      by_cases h : max d edge.1 ≤ t ∧ t < edge.2 <;> simp [onEdge, Set.indicator_apply, h]
    rw [this]
    exact intervalIntegrable_iff.2
      ((intervalIntegrable_iff.1 intervalIntegrable_const).indicator measurableSet_Ico)

private lemma list_sum_map_eq_sum_range {α : Type*} (e : List α) (x : α) (f : α → ℝ) :
    (e.map f).sum = ∑ k ∈ Finset.range e.length, f (e.getD k x) := by
  induction e with
  | nil => simp
  | cons y e ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private lemma getD_mem {e : List (ℝ × ℝ)} {k : ℕ} (hk : k < e.length) : e.getD k (0, 0) ∈ e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

/-- One leaf of date `d` with coordinates `x` is admissible on the edges `e`. -/
private def LeafOK (e : List (ℝ × ℝ)) (d : ℝ) (x : ℕ × ℝ) : Prop :=
  x.1 < e.length ∧ max d (e.getD x.1 (0, 0)).1 < x.2 ∧ x.2 < (e.getD x.1 (0, 0)).2

/-- The attachment density of one leaf of date `d` on the edges `e` of a host infected at `r`. -/
private noncomputable def leafFactor (τ r : ℝ) (e : List (ℝ × ℝ)) (d : ℝ) (x : ℕ × ℝ) :
    ℝ≥0∞ := by
  classical
  exact if LeafOK e d x then ENNReal.ofReal (τ⁻¹ * Real.exp (-availableLength e d x.2 / τ) /
    (1 - Real.exp (-availableLength e d r / τ))) else 0

/-- **One leaf integrates to one**, when no edge is older than `r` and some branch length is
available after the leaf's date. -/
private lemma lintegral_leafFactor {τ r d : ℝ} (hτ : 0 < τ) {e : List (ℝ × ℝ)}
    (he : ∀ edge ∈ e, edge.2 ≤ r) (hdr : d < r) (hB : 0 < availableLength e d r) :
    ∫⁻ x, leafFactor τ r e d x ∂((Measure.count : Measure ℕ).prod (volume : Measure ℝ)) = 1 := by
  have hDpos : 0 < 1 - Real.exp (-availableLength e d r / τ) := by
    have := Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hB) hτ)
    rw [Real.exp_zero] at this
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = τ⁻¹ / (1 - Real.exp (-availableLength e d r / τ)) := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; exact div_pos (inv_pos.2 hτ) hDpos
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => Real.exp (-availableLength e d t / τ) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]; exact Real.continuous_exp.comp ((continuous_availableLength e d).neg.div_const τ)
  have hgpos : ∀ t, 0 < g t := fun t => by rw [hg]; exact Real.exp_pos _
  have hfac : ∀ k t, leafFactor τ r e d (k, t) = if k < e.length then
      (Ioo (max d (e.getD k (0, 0)).1) (e.getD k (0, 0)).2).indicator
        (fun t => ENNReal.ofReal (κ * g t)) t else 0 := by
    intro k t
    simp only [leafFactor, LeafOK, Set.indicator_apply, mem_Ioo]
    by_cases hk : k < e.length
    · by_cases ht : max d (e.getD k (0, 0)).1 < t ∧ t < (e.getD k (0, 0)).2
      · simp only [hk, ht, and_self, ↓reduceIte, hκ, hg]
        congr 1
        ring
      · simp only [hk, ht, and_false, ↓reduceIte]
    · simp only [hk, false_and, ↓reduceIte]
  have hind : ∀ k, Measurable ((Ioo (max d (e.getD k (0, 0)).1) (e.getD k (0, 0)).2).indicator
      fun t => ENNReal.ofReal (κ * g t)) := fun k =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul hgc.measurable)).indicator
      measurableSet_Ioo
  have hmeas : Measurable fun x : ℕ × ℝ => leafFactor τ r e d x := by
    refine measurable_from_prod_countable_right fun k => ?_
    simp only [hfac]
    by_cases hk : k < e.length
    · simp only [hk, ↓reduceIte]; exact hind k
    · simp only [hk, ↓reduceIte]; exact measurable_const
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_count]
  rw [tsum_eq_sum (s := Finset.range e.length) (fun k hk => by
    have hk' : ¬ k < e.length := fun h => hk (Finset.mem_range.2 h)
    simp only [hfac, hk', ↓reduceIte, lintegral_zero])]
  have hsum : ∀ k ∈ Finset.range e.length, ∫⁻ t, leafFactor τ r e d (k, t) =
      ∫⁻ t, (Ioo (max d (e.getD k (0, 0)).1) (e.getD k (0, 0)).2).indicator
        (fun t => ENNReal.ofReal (κ * g t)) t := by
    intro k hk
    simp only [hfac, Finset.mem_range.1 hk, ↓reduceIte]
  rw [Finset.sum_congr rfl hsum, ← lintegral_finsetSum _ fun k _ => hind k]
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun t => ∑ k ∈ Finset.range e.length,
      (Ioo (max d (e.getD k (0, 0)).1) (e.getD k (0, 0)).2).indicator (fun t => κ * g t) t :=
    ⟨_, rfl⟩
  have hnn : ∀ t, 0 ≤ h t := fun t => by
    rw [hh]
    exact Finset.sum_nonneg fun k _ =>
      Set.indicator_nonneg (fun t _ => (mul_pos hκpos (hgpos t)).le) t
  have hpt : ∀ t, ∑ k ∈ Finset.range e.length,
      (Ioo (max d (e.getD k (0, 0)).1) (e.getD k (0, 0)).2).indicator
        (fun t => ENNReal.ofReal (κ * g t)) t = ENNReal.ofReal (h t) := by
    intro t
    rw [hh, ENNReal.ofReal_sum_of_nonneg fun k _ =>
      Set.indicator_nonneg (fun t _ => (mul_pos hκpos (hgpos t)).le) t]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  have hint : Integrable h := by
    rw [hh]
    exact integrable_finsetSum _ fun k _ =>
      ((continuous_const.mul hgc).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ← ENNReal.ofReal_one]
  congr 1
  -- the integral of `h`
  have hsupp : ∀ t, t ∉ Ioc d r → h t = 0 := by
    intro t ht
    rw [hh]
    refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun hmem => ht ⟨?_, ?_⟩) _
    · exact lt_of_le_of_lt (le_max_left _ _) hmem.1
    · exact (hmem.2.trans_le (he _ (getD_mem (Finset.mem_range.1 hk)))).le
  have hFTC : ∫ t in d..r, g t * (e.map (onEdge d t)).sum =
      τ * (1 - Real.exp (-availableLength e d r / τ)) := by
    have hderiv : ∀ t ∈ Ioo d r, HasDerivWithinAt (fun t => -τ * g t)
        (g t * (e.map (onEdge d t)).sum) (Ioi t) t := by
      intro t _
      have := (((hasDerivWithinAt_availableLength e d t).neg.div_const τ).exp).const_mul (-τ)
      simp only [hg]
      convert this using 1
      simp only [Pi.neg_apply]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t => -τ * g t) hdr.le
      (continuous_const.mul hgc).continuousOn hderiv
      ((intervalIntegrable_onEdge_sum e d d r).continuousOn_mul hgc.continuousOn)]
    simp only [hg, availableLength_self, neg_zero, zero_div, Real.exp_zero]
    ring
  have hae : ∀ᵐ t ∂volume, t ∈ Ι d r → h t = κ * (g t * (e.map (onEdge d t)).sum) := by
    have hfin : (((Finset.range e.length).image fun k => max d (e.getD k (0, 0)).1 : Finset ℝ) :
        Set ℝ).Countable := (Finset.finite_toSet _).countable
    filter_upwards [hfin.ae_notMem volume] with t ht _
    rw [hh, list_sum_map_eq_sum_range e (0, 0), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : max d (e.getD k (0, 0)).1 ≠ t := fun heq =>
      ht (by simp only [Finset.coe_image, mem_image, Finset.mem_coe]; exact ⟨k, hk, heq⟩)
    simp only [Set.indicator_apply, mem_Ioo, onEdge]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd ⟨h1.1.le, h1.2⟩ h2
    · exact absurd ⟨lt_of_le_of_ne h2.1 hne, h2.2⟩ h1
    · ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le hdr.le, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const_mul, hFTC, hκ, div_mul_eq_mul_div, ← mul_assoc,
    inv_mul_cancel₀ hτ.ne', one_mul, div_self hDpos.ne']

/-- The edges of an admissible partial genealogy of a host infected at `r`: every edge is
positive and no older than `r`, and some edge reaches `r`. -/
private def Good (r : ℝ) (e : List (ℝ × ℝ)) : Prop :=
  (∀ edge ∈ e, edge.1 < edge.2 ∧ edge.2 ≤ r) ∧ ∃ edge ∈ e, edge.2 = r

private lemma availableLength_pos {r d : ℝ} {e : List (ℝ × ℝ)} (he : Good r e) (hd : d < r) :
    0 < availableLength e d r := by
  obtain ⟨edge, hmem, hr⟩ := he.2
  have ha : edge.1 < r := hr ▸ (he.1 edge hmem).1
  have h1 : 0 < edgeLen d r edge := by
    unfold edgeLen
    rw [hr, min_self]
    exact lt_max_of_lt_right (sub_pos.2 (max_lt hd ha))
  rw [availableLength_eq]
  exact h1.trans_le (List.single_le_sum (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact le_max_left _ _) _ (List.mem_map_of_mem hmem))

private lemma good_insertLeaf {r d : ℝ} {e : List (ℝ × ℝ)} {x : ℕ × ℝ} (he : Good r e)
    (hx : LeafOK e d x) : Good r (insertLeaf e (d, x)) := by
  obtain ⟨hk, h1, h2⟩ := hx
  have hmem : e.getD x.1 (0, 0) ∈ e := getD_mem hk
  obtain ⟨-, hle⟩ := he.1 _ hmem
  have hd : d < x.2 := lt_of_le_of_lt (le_max_left _ _) h1
  have ha : (e.getD x.1 (0, 0)).1 < x.2 := lt_of_le_of_lt (le_max_right _ _) h1
  have hins : insertLeaf e (d, x) = e.eraseIdx x.1 ++ [((e.getD x.1 (0, 0)).1, x.2),
      (x.2, (e.getD x.1 (0, 0)).2), (d, x.2)] := rfl
  rw [hins]
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact he.1 y (List.mem_of_mem_eraseIdx hy)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨ha, (h2.trans_le hle).le⟩
      · exact ⟨h2, hle⟩
      · exact ⟨hd, (h2.trans_le hle).le⟩
  · obtain ⟨root, hroot, hr⟩ := he.2
    by_cases her : (e.getD x.1 (0, 0)).2 = r
    · exact ⟨(x.2, (e.getD x.1 (0, 0)).2), List.mem_append_right _ (by simp), her⟩
    · refine ⟨root, List.mem_append_left _ ?_, hr⟩
      obtain ⟨i, hi, hiroot⟩ := List.mem_iff_getElem.1 hroot
      refine List.mem_eraseIdx_iff_getElem.2 ⟨i, hi, fun hik => her ?_, hiroot⟩
      rw [← hik, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        hiroot, hr]

/-- The edges after inserting the first `j` leaves `(d k, G k)` into `e₀`. -/
private def edgesAfter {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ) (G : Fin m → ℕ × ℝ)
    (j : ℕ) : List (ℝ × ℝ) :=
  ((List.ofFn fun k => (d k, G k)).take j).foldl insertLeaf e₀

/-- The sequential attachment density of leaves `(d k, G k)` inserted into `e₀`. -/
private noncomputable def seqDensity (τ r : ℝ) {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ)
    (G : Fin m → ℕ × ℝ) : ℝ≥0∞ :=
  ∏ j : Fin m, leafFactor τ r (edgesAfter e₀ d G j) (d j) (G j)

private lemma edgesAfter_zero {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ) (G : Fin m → ℕ × ℝ) :
    edgesAfter e₀ d G 0 = e₀ := by
  simp [edgesAfter]

private lemma edgesAfter_cons {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin (m + 1) → ℝ) (x : ℕ × ℝ)
    (G : Fin m → ℕ × ℝ) (j : ℕ) :
    edgesAfter e₀ d (Fin.cons x G) (j + 1) =
      edgesAfter (insertLeaf e₀ (d 0, x)) (fun k => d k.succ) G j := by
  simp [edgesAfter, List.ofFn_succ]

private lemma edgesAfter_succ {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ) (G : Fin m → ℕ × ℝ)
    (j : ℕ) (hj : j < m) :
    edgesAfter e₀ d G (j + 1) = insertLeaf (edgesAfter e₀ d G j) (d ⟨j, hj⟩, G ⟨j, hj⟩) := by
  simp [edgesAfter, List.take_add_one, List.foldl_append, hj]

private lemma getD_insertLeaf (E : List (ℝ × ℝ)) (d : ℝ) (k : ℕ) (t : ℝ) (p : ℕ) :
    (insertLeaf E (d, (k, t))).getD p (0, 0) =
      if p < (E.eraseIdx k).length then E.getD (if p < k then p else p + 1) (0, 0)
      else [((E.getD k (0, 0)).1, t), (t, (E.getD k (0, 0)).2), (d, t)].getD
        (p - (E.eraseIdx k).length) (0, 0) := by
  simp only [insertLeaf, List.getD_eq_getElem?_getD]
  by_cases hp : p < (E.eraseIdx k).length
  · simp only [hp, ↓reduceIte]
    rw [List.getElem?_append_left hp, List.getElem?_eraseIdx]
    split_ifs <;> rfl
  · simp only [hp, ↓reduceIte]
    rw [List.getElem?_append_right (not_lt.1 hp)]

/-- For fixed edge indices, the edges after `j` insertions have a fixed number of entries, each
a measurable function of the attachment ages. -/
private lemma edgesAfter_shape {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ) (ks : Fin m → ℕ) :
    ∀ j, j ≤ m → ∃ L : ℕ,
      (∀ ts : Fin m → ℝ, (edgesAfter e₀ d (fun l => (ks l, ts l)) j).length = L) ∧
      ∀ p, Measurable fun ts : Fin m → ℝ =>
        (edgesAfter e₀ d (fun l => (ks l, ts l)) j).getD p (0, 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨e₀.length, fun ts => by rw [edgesAfter_zero],
      fun p => by simp only [edgesAfter_zero]; exact measurable_const⟩
  | succ j ih =>
    intro hj
    obtain ⟨L, hlen, hmeas⟩ := ih (Nat.le_of_succ_le hj)
    have hj' : j < m := hj
    refine ⟨(if ks ⟨j, hj'⟩ < L then L - 1 else L) + 3, fun ts => ?_, fun p => ?_⟩
    · rw [edgesAfter_succ _ _ _ _ hj']
      simp only [insertLeaf, List.length_append, List.length_eraseIdx, hlen, List.length_cons,
        List.length_nil]
    · have heq : ∀ ts : Fin m → ℝ, (edgesAfter e₀ d (fun l => (ks l, ts l)) (j + 1)).getD p (0, 0) =
          if p < (if ks ⟨j, hj'⟩ < L then L - 1 else L) then
            (edgesAfter e₀ d (fun l => (ks l, ts l)) j).getD
              (if p < ks ⟨j, hj'⟩ then p else p + 1) (0, 0)
          else [(((edgesAfter e₀ d (fun l => (ks l, ts l)) j).getD (ks ⟨j, hj'⟩) (0, 0)).1,
              ts ⟨j, hj'⟩), (ts ⟨j, hj'⟩,
              ((edgesAfter e₀ d (fun l => (ks l, ts l)) j).getD (ks ⟨j, hj'⟩) (0, 0)).2),
              (d ⟨j, hj'⟩, ts ⟨j, hj'⟩)].getD
            (p - (if ks ⟨j, hj'⟩ < L then L - 1 else L)) (0, 0) := by
        intro ts
        rw [edgesAfter_succ _ _ _ _ hj', getD_insertLeaf, List.length_eraseIdx, hlen]
      simp only [heq]
      by_cases hp : p < (if ks ⟨j, hj'⟩ < L then L - 1 else L)
      · simp only [hp, ↓reduceIte]
        exact hmeas _
      · simp only [hp, ↓reduceIte]
        generalize p - (if ks ⟨j, hj'⟩ < L then L - 1 else L) = q
        rcases q with _ | _ | _ | q
        · simp only [List.getD_cons_zero]
          exact (hmeas _).fst.prodMk (measurable_pi_apply _)
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          exact (measurable_pi_apply _).prodMk (hmeas _).snd
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          exact measurable_const.prodMk (measurable_pi_apply _)
        · simp only [List.getD_cons_succ, List.getD_nil]
          exact measurable_const

private lemma measurable_leafFactor_shape {m : ℕ} {τ r : ℝ} (E : (Fin m → ℝ) → List (ℝ × ℝ))
    (L : ℕ) (hlen : ∀ ts, (E ts).length = L)
    (hmeas : ∀ p, Measurable fun ts => (E ts).getD p (0, 0)) (dj : ℝ) (k : ℕ) (j : Fin m) :
    Measurable fun ts => leafFactor τ r (E ts) dj (k, ts j) := by
  have hA : ∀ t : (Fin m → ℝ) → ℝ, Measurable t →
      Measurable fun ts => availableLength (E ts) dj (t ts) := by
    intro t ht
    have : (fun ts => availableLength (E ts) dj (t ts)) =
        fun ts => ∑ p ∈ Finset.range L, edgeLen dj (t ts) ((E ts).getD p (0, 0)) := by
      funext ts
      rw [availableLength_eq, list_sum_map_eq_sum_range _ (0, 0), hlen]
    rw [this]
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.max ((ht.min (hmeas p).snd).sub (measurable_const.max (hmeas p).fst))
  have hset : MeasurableSet {ts | LeafOK (E ts) dj (k, ts j)} := by
    have : {ts | LeafOK (E ts) dj (k, ts j)} = {_ts | k < L} ∩
        ({ts | max dj ((E ts).getD k (0, 0)).1 < ts j} ∩
          {ts | ts j < ((E ts).getD k (0, 0)).2}) := by
      ext ts
      simp [LeafOK, hlen]
    rw [this]
    exact (MeasurableSet.const _).inter
      ((measurableSet_lt (measurable_const.max (hmeas k).fst) (measurable_pi_apply j)).inter
        (measurableSet_lt (measurable_pi_apply j) (hmeas k).snd))
  have hval : Measurable fun ts => ENNReal.ofReal (τ⁻¹ *
      Real.exp (-availableLength (E ts) dj (ts j) / τ) /
        (1 - Real.exp (-availableLength (E ts) dj r / τ))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (Real.measurable_exp.comp ((hA _ (measurable_pi_apply j)).neg.div_const τ))).div
        (measurable_const.sub (Real.measurable_exp.comp ((hA _ measurable_const).neg.div_const τ))))
  unfold leafFactor
  exact Measurable.ite hset hval measurable_const

private lemma measurable_seqDensity (τ r : ℝ) {m : ℕ} (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ) :
    Measurable (seqDensity τ r e₀ d) := by
  have hψ : Measurable fun G : Fin m → ℕ × ℝ => ((fun l => (G l).1, fun l => (G l).2) :
      (Fin m → ℕ) × (Fin m → ℝ)) :=
    (measurable_pi_iff.2 fun l => (measurable_pi_apply l).fst).prodMk
      (measurable_pi_iff.2 fun l => (measurable_pi_apply l).snd)
  have hF : Measurable fun q : (Fin m → ℕ) × (Fin m → ℝ) =>
      seqDensity τ r e₀ d (fun l => (q.1 l, q.2 l)) := by
    refine measurable_from_prod_countable_right fun ks => ?_
    refine Finset.measurable_prod _ fun j _ => ?_
    obtain ⟨L, hlen, hmeas⟩ := edgesAfter_shape e₀ d ks j j.isLt.le
    exact measurable_leafFactor_shape (fun ts => edgesAfter e₀ d (fun l => (ks l, ts l)) j) L hlen
      hmeas (d j) (ks j) j
  exact hF.comp hψ

/-- **The sequential attachment density integrates to one.** -/
private lemma lintegral_seqDensity {τ r : ℝ} (hτ : 0 < τ) (m : ℕ) :
    ∀ (e₀ : List (ℝ × ℝ)) (d : Fin m → ℝ), Good r e₀ → (∀ k, d k < r) →
      ∫⁻ G, seqDensity τ r e₀ d G ∂(Measure.pi fun _ : Fin m =>
        (Measure.count : Measure ℕ).prod (volume : Measure ℝ)) = 1 := by
  induction m with
  | zero =>
    intro e₀ d _ _
    rw [Measure.pi_of_empty]
    simp [seqDensity]
  | succ m ih =>
    intro e₀ d he hd
    obtain ⟨eqv, heqv⟩ : ∃ e : (Fin (m + 1) → ℕ × ℝ) ≃ᵐ (ℕ × ℝ) × (Fin m → ℕ × ℝ),
        e = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ × ℝ) 0 := ⟨_, rfl⟩
    have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (m + 1) =>
        (Measure.count : Measure ℕ).prod (volume : Measure ℝ))
        (((Measure.count : Measure ℕ).prod (volume : Measure ℝ)).prod
          (Measure.pi fun _ : Fin m => (Measure.count : Measure ℕ).prod (volume : Measure ℝ))) := by
      rw [heqv]
      exact measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (Measure.count : Measure ℕ).prod (volume : Measure ℝ)) 0
    have key := hmp.lintegral_comp_emb eqv.measurableEmbedding
      (fun q => seqDensity τ r e₀ d (eqv.symm q))
    simp only [MeasurableEquiv.symm_apply_apply] at key
    rw [key, lintegral_prod (fun q => seqDensity τ r e₀ d (eqv.symm q))
      ((measurable_seqDensity τ r e₀ d).comp eqv.symm.measurable).aemeasurable]
    have hsplit : ∀ x G', seqDensity τ r e₀ d (eqv.symm (x, G')) = leafFactor τ r e₀ (d 0) x *
        seqDensity τ r (insertLeaf e₀ (d 0, x)) (fun k => d k.succ) G' := by
      intro x G'
      have : eqv.symm (x, G') = Fin.cons x G' := by
        simp [heqv, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have h0 : leafFactor τ r (edgesAfter e₀ d (Fin.cons x G') ((0 : Fin (m + 1)) : ℕ)) (d 0)
          ((Fin.cons x G' : Fin (m + 1) → ℕ × ℝ) 0) = leafFactor τ r e₀ (d 0) x := by
        simp [edgesAfter_zero]
      rw [this, seqDensity, Fin.prod_univ_succ, h0, seqDensity]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.val_succ, edgesAfter_cons]
      simp
    have hinner : ∀ x, ∫⁻ G', seqDensity τ r e₀ d (eqv.symm (x, G')) ∂(Measure.pi
        fun _ : Fin m => (Measure.count : Measure ℕ).prod (volume : Measure ℝ)) =
          leafFactor τ r e₀ (d 0) x := by
      intro x
      simp only [hsplit]
      rw [lintegral_const_mul _ (measurable_seqDensity τ r _ _)]
      by_cases hx : LeafOK e₀ (d 0) x
      · rw [ih _ _ (good_insertLeaf he hx) (fun k => hd _), mul_one]
      · simp [leafFactor, hx]
    simp only [hinner]
    exact lintegral_leafFactor hτ (fun edge h => (he.1 edge h).2) (hd 0)
      (availableLength_pos he (hd 0))

private lemma pairSurvival_availableLength {τ : ℝ} (hτ : 0 < τ) (e : List (ℝ × ℝ)) (d t : ℝ) :
    pairSurvival τ (availableLength e d t) = Real.exp (-availableLength e d t / τ) :=
  pairSurvival_eq hτ (availableLength_nonneg e d t)

private lemma leafValue_nonneg {τ A B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) :
    0 ≤ τ⁻¹ * Real.exp (-A / τ) / (1 - Real.exp (-B / τ)) :=
  div_nonneg (mul_nonneg (inv_nonneg.2 hτ.le) (Real.exp_pos _).le)
    (sub_nonneg.2 (Real.exp_le_one_iff.2
      (by rw [neg_div]; exact neg_nonpos.2 (div_nonneg hB hτ.le))))

private lemma hostDensity_eq {n : ℕ} (T : TransmissionTree n) {τ : ℝ} (hτ : 0 < τ) (i : Fin n) :
    hostDensity T τ i =
      seqDensity τ (T.infectionAge i) [(T.removalAge i, T.infectionAge i)] (leafAge T i) := by
  funext G
  unfold hostDensity seqDensity
  simp only [pairSurvival_availableLength hτ]
  by_cases hadm : Admissible T i G
  · rw [ite_eq_left hadm, ENNReal.ofReal_prod_of_nonneg fun j _ =>
      leafValue_nonneg hτ (availableLength_nonneg _ _ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : LeafOK (edgesAfter [(T.removalAge i, T.infectionAge i)] (leafAge T i) G j)
        (leafAge T i j) (G j) := hadm j
    rw [leafFactor, ite_eq_left hj]
    rfl
  · rw [ite_eq_right hadm]
    obtain ⟨j, hj⟩ := not_forall.1 hadm
    have hj' : ¬ LeafOK (edgesAfter [(T.removalAge i, T.infectionAge i)] (leafAge T i) G j)
        (leafAge T i j) (G j) := hj
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [leafFactor, ite_eq_right hj'])).symm

private lemma genealogyDensity_eq {n : ℕ} (T : TransmissionTree n) {τ : ℝ} (hτ : 0 < τ)
    (G : ColouredGenealogy T) : genealogyDensity T τ G = ∏ i, hostDensity T τ i (G i) := by
  unfold genealogyDensity hostDensity
  simp only [pairSurvival_availableLength hτ]
  by_cases h : ∀ i, Admissible T i (G i)
  · rw [ite_eq_left h, ENNReal.ofReal_prod_of_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
      leafValue_nonneg hτ (availableLength_nonneg _ _ _)]
    exact Finset.prod_congr rfl fun i _ => by rw [ite_eq_left (h i)]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])).symm

private lemma good_init {s r : ℝ} (h : s < r) : Good r [(s, r)] :=
  ⟨by simp [h], ⟨(s, r), by simp, rfl⟩⟩

private lemma leafAge_lt {n : ℕ} (T : TransmissionTree n) (i : Fin n)
    (k : Fin (T.children i).length) :
    leafAge T i k < T.infectionAge i :=
  (T.transmission_between i _ ((T.mem_children i _).1 (List.get_mem _ _))).2

/-- **Within-host coalescent density of a coloured genealogy** (Didelot, Gardy and Colijn, 2014,
Equation (3)). For a fully observed transmission tree `T` on `n` hosts and `N_e, g > 0`, the
measures `hostReference T i` with density `hostDensity T (N_e * g) i` on the attachment coordinates
of each host `i` are probability measures, and their product is `genealogyReference T` with density
`genealogyDensity T (N_e * g)`. Both densities vanish off admissible coordinates (`Admissible`).
`hostDensity` uses the rescaled pair survival `pairSurvival`, defined from the two-lineage holding
time of `KingmanTimes.ofPi 2`; the explicit density is
`p(G | T, N_e g) = ∏ i, ∏ j=2,…,n_i, (N_e g)⁻¹ exp(-A_j/(N_e g)) / (1 - exp(-B_j/(N_e g)))`, where
`n_i = (T.children i).length + 1`, attachment coordinate `j` denotes source leaf `j + 2`, and `A_j`
and `B_j` are the available branch lengths of the partial genealogy to the attachment age and to the
infection age of host `i`. The reference measures are counting measure on attachment edges times
Lebesgue measure on attachment ages.

Source: X. Didelot, J. Gardy and C. Colijn, "Bayesian inference of infectious disease transmission
from whole-genome sequence data", Molecular Biology and Evolution 31(7) (2014), 1869–1879,
Materials and Methods, "Model for the Genealogical Process within Hosts" and "Bayesian
Decomposition", Equations (2)–(3), https://doi.org/10.1093/molbev/msu121. -/
theorem colouredGenealogyLaw {n : ℕ} (T : TransmissionTree n) (N_e g : ℝ)
    (hN_e : 0 < N_e) (hg : 0 < g) :
    (∀ i, IsProbabilityMeasure
      ((hostReference T i).withDensity (hostDensity T (N_e * g) i))) ∧
      Measure.pi (fun i => (hostReference T i).withDensity (hostDensity T (N_e * g) i)) =
        (genealogyReference T).withDensity (genealogyDensity T (N_e * g)) := by
  have hτ : 0 < N_e * g := mul_pos hN_e hg
  have hprob : ∀ i, IsProbabilityMeasure
      ((hostReference T i).withDensity (hostDensity T (N_e * g) i)) := by
    intro i
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hostDensity_eq T hτ i,
      hostReference]
    exact lintegral_seqDensity hτ _ _ _ (good_init (T.removal_lt_infection i)) (leafAge_lt T i)
  refine ⟨hprob, ?_⟩
  have : ∀ i, SigmaFinite ((hostReference T i).withDensity (hostDensity T (N_e * g) i)) :=
    fun i => by have := hprob i; infer_instance
  have : ∀ i, SigmaFinite (hostReference T i) := fun i => by unfold hostReference; infer_instance
  rw [Measure.pi_withDensity fun i => by
    rw [hostDensity_eq T hτ i]; exact measurable_seqDensity _ _ _ _, genealogyReference]
  congr 1
  funext G
  exact (genealogyDensity_eq T hτ G).symm

end WantedExt.Biology.WithinHostCoalescentDensityWanted
