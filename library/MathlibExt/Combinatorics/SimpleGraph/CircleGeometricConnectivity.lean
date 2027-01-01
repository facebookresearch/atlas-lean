/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Probability.RandomCircleArcs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connectivity of random geometric graphs on a circle

Take $n\ge1$ independent uniform labeled points on the circle of circumference one and a
radius $0<r<1$ for the connectivity and coverage interpretation. Join two labels when either
clockwise distance between their points is at most the radius $r$. A long gap after a label means
that its forward window $(0,r]$ contains no other point. We use
`ProbabilityTheory.RandomCircleArcs.startLaw` and its Stevens gap census.

With $n\ge1$ distinct locations and at least one long gap, cut the circle just after a gap and
linearly order the labels. No edge crosses the cut along its short arc. Each component
has a unique rightmost label, and these labels are exactly the gap endpoints. With no
gaps and $n\ge1$ the graph is connected around the circle. Thus the number of components is the
maximum of one and the gap count. This is an almost-sure identity: ties have probability
zero, but dropping distinctness in the deterministic statement would be false.

At $nr_n-\log n\to c$, the long-gap count has limiting Poisson masses with mean
$a=e^{-c}$. Connectivity combines its first two masses and has limit $(1+a)e^{-a}$;
coverage by the forward arcs has limit $e^{-a}$. The mean component count tends to
$a+e^{-a}$, by an exact first-moment identity rather than a distributional inference.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §10.2, p. 231,
for the geometric connection rule only. The graph on a circle uses shorter circular
distance in place of the Euclidean rule in the cube. The prescribed-gap and finite
atom probabilities are those of Stevens, via `RandomCircleArcs`. The component bridge
and the window results here are derived from them.
-/

noncomputable section
open MeasureTheory Finset Filter Topology SimpleGraph
open ProbabilityTheory.RandomCircleArcs
namespace MathlibExt.Combinatorics.CircleGeometricConnectivity
variable {n : ℕ}

/-- **Radius graph on the unit-circumference circle.** Either oriented circular
distance may witness adjacency. The cutoff is inclusive and loops are excluded.

Source: circle analogue of the geometric connection rule of Frieze–Karoński,
[§10.2, p. 231](https://www.math.cmu.edu/~af1p/Book.pdf#page=241). -/
@[expose] public def graph (r : ℝ) (x : Fin n → ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (Int.fract (x j - x i) ≤ r ∨ Int.fract (x i - x j) ≤ r)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Component count.** This counts connected components of the simple graph,
not uncovered portions of the circle.

Source: derived here for the circle version of the connection rule in
Frieze–Karoński, [§10.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=241). -/
@[expose] public def components (r : ℝ) (x : Fin n → ℝ) := Nat.card (graph r x).ConnectedComponent

-- Each component of a finite graph has one maximal vertex in any injective real ordering.
private def lastIn (G : SimpleGraph (Fin n)) (t : Fin n → ℝ) (i : Fin n) :=
  ∀ j, G.Reachable i j → t j ≤ t i

private lemma last_count (G : SimpleGraph (Fin n)) (t : Fin n → ℝ) (inj : Function.Injective t) :
    Nat.card G.ConnectedComponent = ({i | lastIn G t i} : Set _).ncard := by
  classical
  let f (i : {i // lastIn G t i}) := G.connectedComponentMk i.val
  have one : Function.Injective f := by
    intro a b h
    have r := ConnectedComponent.exact h
    apply Subtype.ext
    apply inj
    exact le_antisymm (b.2 _ r.symm) (a.2 _ r)
  have onto : Function.Surjective f := by
    intro c
    obtain ⟨i, rfl⟩ := c.exists_rep
    let S := univ.filter (fun j ↦ G.Reachable i j)
    have a : i ∈ S := mem_filter.mpr ⟨mem_univ _, .refl _⟩
    obtain ⟨j, hj, top⟩ := exists_max_image S t ⟨i, a⟩
    have ij := (mem_filter.mp hj).2
    exact ⟨⟨j, fun v h ↦ top _ (mem_filter.mpr ⟨mem_univ _, ij.trans h⟩)⟩,
        ConnectedComponent.sound ij.symm⟩
  rw [Set.ncard_ofPred]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨one, onto⟩)).symm

private lemma invariant {G : SimpleGraph (Fin n)} (P : Fin n → Prop) (step : ∀ u v, G.Adj u v →
    P u → P v) {i j} (r : G.Reachable i j) : P i → P j := by
  obtain ⟨p⟩ := r
  induction p with
  | nil =>
    exact id
  | cons e p ih =>
    exact fun hi ↦ ih (step _ _ e hi)

-- Rotating the circle moves the chosen right endpoint to coordinate 1.
private def coord (x : Fin n → ℝ) (g i : Fin n) := 1 - Int.fract (x g - x i)

private lemma coord_bounds (x : Fin n → ℝ) (g i : Fin n) : 0 < coord x g i ∧ coord x g i ≤ 1 :=
    ⟨sub_pos.mpr (Int.fract_lt_one _), sub_le_self _ (Int.fract_nonneg _)⟩

private lemma translate (x : Fin n → ℝ) (g i j : Fin n) :
    Int.fract (coord x g j - coord x g i) = Int.fract (x j - x i) := by
  unfold coord
  rw [show 1 - Int.fract (x g - x j) - (1 - Int.fract (x g - x i)) =
    Int.fract (x g - x i) - Int.fract (x g - x j) by ring, Int.fract_fract_sub, Int.fract_sub_fract]
  ring_nf

private lemma forward {u v : ℝ} (h : u < v) (b : v - u < 1) :
    Int.fract (v - u) = v - u ∧ Int.fract (u - v) = 1 - (v - u) := by
  refine ⟨Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h.le, b⟩, ?_⟩
  rw [← Int.fract_add_one (u - v), Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  ring

private lemma strict_frac {u v : ℝ} (a : u ∈ Set.Ico 0 1) (b : v ∈ Set.Ico 0 1) (ne : u ≠ v) :
    0 < Int.fract (v - u) := by
  rcases lt_or_gt_of_ne ne with h | h
  · rw [(forward h (by linarith [a.1, b.2])).1]
    linarith
  · rw [(forward h (by linarith [a.2, b.1])).2]
    linarith [a.2, b.1]

private lemma coord_inj {x : Fin n → ℝ} (x01 : ∀ i, x i ∈ Set.Ico 0 1) (inj : Function.Injective x)
    (g : Fin n) : Function.Injective (coord x g) := by
  intro i j e
  by_contra h
  have z := strict_frac (x01 i) (x01 j) (inj.ne h)
  rw [← translate x g i j, e, sub_self, Int.fract_zero] at z
  exact lt_irrefl _ z

private lemma readings (x : Fin n → ℝ) {g i j} (h : coord x g i < coord x g j) :
    Int.fract (x j - x i) = coord x g j - coord x g i ∧ Int.fract (x i - x j) =
        1 - (coord x g j - coord x g i) := by
      rw [← translate x g i j, ← translate x g j i]
      exact forward h (by linarith [(coord_bounds x g i).1, (coord_bounds x g j).2])

-- Cutting at a long gap eliminates the wrap-around alternative for every edge.
private lemma gap_bijection {x : Fin n → ℝ} (x01 : ∀ i, x i ∈ Set.Ico 0 1)
    (inj : Function.Injective x) {r : ℝ} (hr1 : r < 1) (g : Fin n) (gap : IsGapAfter r univ x g) :
    components r x = gapCount r x := by
  let t := coord x g
  let G := graph r x
  have ti := coord_inj x01 inj g
  have tg : t g = 1 := by
    simp [t, coord]
  have low (i) : r < t i := by
    by_cases e : i = g
    · simpa [e, tg] using hr1
    · have lt : t i < t g := lt_of_le_of_ne (tg ▸ (coord_bounds x g i).2) (ti.ne e)
      have z := gap i (mem_univ _)
      have read := (readings x lt).2
      change Int.fract (x i - x g) = 1 - (t g - t i) at read
      rw [tg, sub_sub_cancel] at read
      rw [read] at z
      exact lt_of_not_ge (fun le ↦ z ⟨(coord_bounds x g i).1, le⟩)
  have geo {i j} (h : t i < t j) : G.Adj i j ↔ t j - t i ≤ r := by
    have e := readings x h
    change i ≠ j ∧ (_ ∨ _) ↔ _
    rw [e.1, e.2]
    have back : r < 1 - (t j - t i) := by
      linarith [low i, (coord_bounds x g j).2]
    change i ≠ j ∧ (t j - t i ≤ r ∨ 1 - (t j - t i) ≤ r) ↔ _
    simp [show i ≠ j from fun z ↦ h.ne (congrArg t z), not_le.mpr back]
  have eq (i) : IsGapAfter r univ x i ↔ lastIn G t i := by
    constructor
    · intro stop j h
      apply invariant (G := G) (fun v ↦ t v ≤ t i) _ h le_rfl
      intro u v a hu
      by_contra! hv
      have huf := hu.trans_lt hv
      have dist := (geo huf).mp a
      have no := stop v (mem_univ _)
      apply no
      rw [(readings x hv).1]
      exact ⟨sub_pos.mpr hv, by linarith⟩
    · intro top j _ h
      rcases lt_trichotomy (t i) (t j) with l | e | l
      · have d := (readings x l).1
        exact l.not_ge (top j ((geo l).mpr (d ▸ h.2)).reachable)
      · have ij := ti e
        subst j
        simpa using h.1
      · have d := (readings x l).2
        have z := h.2
        rw [d] at z
        linarith [low j, (coord_bounds x g i).2]
  rw [components, last_count _ t ti, gapCount]
  congr 1
  ext i
  exact (eq i).symm

-- Without a gap, each nonterminal vertex reaches a larger coordinate, or the
-- wrap-around edge already makes the terminal vertex reachable.
private lemma no_gap_connected {x : Fin n → ℝ} (x01 : ∀ i, x i ∈ Set.Ico 0 1)
    (inj : Function.Injective x) {r : ℝ} (g : Fin n) (none : ∀ i, ¬ IsGapAfter r univ x i) :
    (graph r x).Connected := by
  let t := coord x g
  let G := graph r x
  have ti := coord_inj x01 inj g
  have tg : t g = 1 := by
    simp [t, coord]
  have up {i j} (h : t i < t j) (d : t j - t i ≤ r) : G.Adj i j :=
      ⟨fun e ↦ h.ne (congrArg t e), Or.inl ((readings x h).1 ▸ d)⟩
  have larger (i : Fin n) (ne : i ≠ g) : ∃ j, t i < t j ∧ G.Adj i j := by
    have no := none i
    unfold IsGapAfter at no
    push Not at no
    obtain ⟨j, _, h⟩ := no
    rcases lt_trichotomy (t i) (t j) with l | e | l
    · exact ⟨j, l, up l ((readings x l).1 ▸ h.2)⟩
    · obtain rfl := ti e
      simpa using h.1
    · have lt : t i < t g := lt_of_le_of_ne (tg ▸ (coord_bounds x g i).2) (ti.ne ne)
      have z := h.2
      rw [(readings x l).2] at z
      exact ⟨g, lt, up lt (by rw [tg]; linarith [(coord_bounds x g j).1])⟩
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨g, ?_⟩
  intro i
  classical
  let S := univ.filter fun j ↦ G.Reachable i j
  have a : i ∈ S := mem_filter.mpr ⟨mem_univ _, .refl _⟩
  obtain ⟨j, hj, maxi⟩ := exists_max_image S t ⟨i, a⟩
  have h := (mem_filter.mp hj).2
  by_cases e : j = g
  · exact e ▸ h.symm
  · obtain ⟨v, hv, edge⟩ := larger j e
    exact (hv.not_ge (maxi v (mem_filter.mpr ⟨mem_univ _, h.trans edge.reachable⟩))).elim

/-- **Components from long gaps.** For $n\ge1$ distinct points represented in $[0,1)$
and $r<1$, let $H$ count labels with no point in the clockwise window $(0,r]$ from
that label. The radius graph has $\max(1,H)$ components. One gap breaks the cyclic
chain but does not disconnect it. The nonempty assumption excludes the empty graph,
which has zero components.

Source: component bridge derived here; the gap observable is Stevens' census
formalized in `ProbabilityTheory.RandomCircleArcs`. -/
public theorem components_eq (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : r < 1) (x : Fin n → ℝ)
    (x01 : ∀ i, x i ∈ Set.Ico 0 1) (inj : Function.Injective x) :
    components r x = max 1 (gapCount r x) := by
  classical
  by_cases g : ∃ i, IsGapAfter r univ x i
  · obtain ⟨i, g⟩ := g
    have p : 1 ≤ gapCount r x := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, g⟩
    rw [max_eq_right p]
    exact gap_bijection x01 inj hr i g
  · have e : gapCount r x = 0 := by
      unfold gapCount
      rw [show {i | IsGapAfter r univ x i} = ∅ from Set.eq_empty_iff_forall_notMem.mpr (fun i h ↦
        g ⟨i, h⟩)]
      simp
    rw [e]
    simp only [sup_eq_left.mpr (Nat.zero_le 1)]
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr (no_gap_connected x01 inj ⟨0,
        hn⟩ (not_exists.mp g))

/-- **A single long gap still permits connectivity.** For $n\ge1$ distinct positions in
$[0,1)$ and a positive radius below one, connectivity means at most one
gap. Full coverage by the forward arcs means exactly zero gaps.

Source: the connectivity criterion is derived here. The coverage criterion is
`RandomCircleArcs.gapCount_eq_zero_iff` (Stevens' gap census). -/
public theorem connected_iff_at_most_one_gap (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r)
    (hr1 : r < 1) (x : Fin n → ℝ) (x01 : ∀ i, x i ∈ Set.Ico 0 1) (inj : Function.Injective x) :
    ((graph r x).Connected ↔ gapCount r x ≤ 1) ∧ (CoversCircle r univ x ↔ gapCount r x = 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, (gapCount_eq_zero_iff hr hr1 x).symm⟩
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff]
  change components r x = 1 ↔ _
  rw [components_eq n hn r hr1 x x01 inj]
  omega

private lemma tie_null {i j : Fin n} (ne : i ≠ j) :
    (volume : Measure (Fin n → ℝ)) {x | x i = x j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦
      ℝ) i) - (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)
  have eq : {x : Fin n → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext x
    simp [L, LinearMap.mem_ker, sub_eq_zero]
  rw [eq]
  apply Measure.addHaar_submodule
  intro h
  have test : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := by
    rw [h]
    trivial
  simp [LinearMap.mem_ker, L, ne.symm] at test

private lemma typical (n : ℕ) : ∀ᵐ x ∂startLaw (Fin n), (∀ i, x i ∈ Set.Ico 0 1) ∧
    Function.Injective x := by
  let B := Set.univ.pi (fun _ : Fin n ↦ Set.Ico (0 : ℝ) 1)
  have law : startLaw (Fin n) = (volume : Measure (Fin n → ℝ)).restrict B := by
    rw [startLaw, ← Measure.restrict_pi_pi, volume_pi]
  have supp : ∀ᵐ x ∂startLaw (Fin n), x ∈ B := by
    rw [law]
    exact ae_restrict_mem (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico))
  have distinct (i j : Fin n) : ∀ᵐ x ∂startLaw (Fin n), i ≠ j → x i ≠ x j := by
    by_cases e : i = j
    · exact Filter.Eventually.of_forall (fun _ h ↦ (h e).elim)
    · have u : ∀ᵐ x : Fin n → ℝ, x i ≠ x j := by
        rw [ae_iff]
        simpa using tie_null e
      rw [law]
      filter_upwards [ae_restrict_of_ae (s := B) u] with x h using fun _ ↦ h
  have all := ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (distinct i))
  filter_upwards [supp, all] with x b ne
  exact ⟨fun i ↦ b i trivial, fun i j eq ↦ not_ne_iff.mp (fun no ↦ ne i j no eq)⟩

/-- **Almost-sure component identity.** For $n\ge1$ independent uniform labels on the
unit circle and $r<1$, the locations are distinct almost surely. Their graph therefore
has $\max(1,H)$ components almost surely, where $H$ counts the long gaps.
The distinctness qualification matters
because tied labels can mark the same physical gap more than once.

Source: derived here from the deterministic component bridge under the uniform
circle law used in `RandomCircleArcs`. -/
public theorem ae_components (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : r < 1) :
    ∀ᵐ x ∂startLaw (Fin n), components r x = max 1 (gapCount r x) := by
  filter_upwards [typical n] with x h using components_eq n hn r hr x h.1 h.2

private abbrev M (n : ℕ) := startLaw (Fin n)

private def gaps (n : ℕ) (r : ℝ) (g : ℕ) := (startLaw (Fin n)).real {x | gapCount r x = g}

private lemma measurable_atom (n : ℕ) (r : ℝ) (g : ℕ) :
    MeasurableSet {x : Fin n → ℝ | gapCount r x = g} := by
  classical
  let P (i : Fin n) := {x | IsGapAfter r Finset.univ x i}
  have f (x : Fin n → ℝ) : gapCount r x = ∑ i : Fin n, (P i).indicator (1 : (Fin n → ℝ) → ℕ) x := by
    have e : {i | IsGapAfter r Finset.univ x i}=↑(Finset.univ.filter fun i ↦ x ∈ P i) := by
      ext
      simp [P]
    rw [gapCount, e, Set.ncard_coe_finset]
    simp [Set.indicator_apply]
  simp_rw [f]
  apply measurableSet_eq_fun _ measurable_const
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.indicator (measurableSet_setOf_isGapAfter ..)

private lemma conn_mass (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : r < 1) :
    (M n).real {x | (graph r x).Connected} = gaps n r 0 + gaps n r 1 := by
  have a : {x : Fin n → ℝ | (graph r x).Connected} =ᵐ[M n] {x | gapCount r x =
      0}∪{x | gapCount r x = 1} := by
    filter_upwards [ae_components n hn r hr] with x h
    change (graph r x).Connected ↔ gapCount r x = 0 ∨ gapCount r x = 1
    rw [← SimpleGraph.card_connectedComponent_eq_one_iff]
    change components r x = 1 ↔ _
    rw [h]
    omega
  rw [measureReal_congr a, measureReal_union _ (measurable_atom n r 1)]
  · rfl
  · rw [Set.disjoint_left]
    intro x h b
    change gapCount r x = 0 at h
    change gapCount r x = 1 at b
    omega

private def series (n : ℕ) (r : ℝ) (g : ℕ) :=
    (n.choose g : ℝ) * ∑ j ∈ Icc g (min n ⌊1 / r⌋₊), (-1 : ℝ) ^ (j - g) *
    ((n - g).choose (j - g) : ℝ) * (1 - j * r) ^ (n - 1)

/-- **Exact finite connectivity probability.** Both the zero-gap and one-gap
terms of Stevens' census contribute to connectivity; only the zero-gap term
contributes to coverage by the corresponding forward arcs.

Source: `RandomCircleArcs.measureReal_gapCount_eq` (Stevens); the graph
connectivity transfer is derived here. -/
public theorem finite_connectivity (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (startLaw (Fin n)).real {x | (graph r x).Connected} =
      ∑ g ∈ range 2, (n.choose g : ℝ) * ∑ j ∈ Icc g (min n ⌊1 / r⌋₊), (-1 : ℝ) ^ (j - g) *
          ((n - g).choose (j - g) : ℝ) * (1 - j * r) ^ (n - 1) := by
  rw [show (startLaw (Fin n)).real {x | (graph r x).Connected} = gaps n r 0 + gaps n r 1 from
    conn_mass n hn r hr1]
  change _ = ∑ g ∈ range 2, series n r g
  have e (g) : gaps n r g = series n r g := measureReal_gapCount_eq hn hr hr1 g
  rw [e, e, sum_range_succ, sum_range_succ]
  simp

private def marked (n : ℕ) (r : ℝ) (S : Finset (Fin n)) :=
    {x : Fin n → ℝ | ∀ i ∈ S, IsGapAfter r univ x i}

private lemma meas_marked (n : ℕ) (r : ℝ) (S : Finset (Fin n)) : MeasurableSet (marked n r S) := by
  have e : marked n r S=⋂ i ∈ S, {x | IsGapAfter r univ x i} := by
    ext
    simp [marked]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_setOf_isGapAfter ..

private lemma count_choose (n k : ℕ) (r : ℝ) (x : Fin n → ℝ) :
    ((gapCount r x).choose k : ℝ) = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    (marked n r S).indicator 1 x := by
  classical
  let G := univ.filter (fun i : Fin n ↦ IsGapAfter r univ x i)
  let K := (univ : Finset (Fin n)).powersetCard k
  have e : {i | IsGapAfter r univ x i}=↑G := by
    ext
    simp [G]
  have filt : K.filter (fun S ↦ x ∈ marked n r S) = G.powersetCard k := by
    ext S
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    simp only [subset_univ, true_and]
    change S.card = k ∧ (∀ i ∈ S, IsGapAfter r univ x i) ↔ S ⊆ G ∧ S.card = k
    have e : S ⊆ G ↔ ∀ i ∈ S, IsGapAfter r univ x i := by
      simp [G, Finset.subset_iff]
    rw [e, and_comm]
  rw [gapCount, e, Set.ncard_coe_finset]
  change _ = ∑ S ∈ K, (marked n r S).indicator 1 x
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole, filt, card_powersetCard]

private lemma integrable_choose (n k : ℕ) (r : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ ((gapCount r x).choose k : ℝ)) (M n) := by
  simp_rw [count_choose]
  apply integrable_finsetSum
  intro S _
  exact (integrable_const (1 : ℝ)).indicator (meas_marked ..)

private lemma moments (n k : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ x, ((gapCount r x).choose k : ℝ) ∂M n) = (n.choose k : ℝ) * (max (1 - k *
        r) 0) ^ (n - 1) := by
  have it (S : Finset (Fin n)) : Integrable ((marked n r S).indicator (1 : (Fin n → ℝ) →
      ℝ)) (M n) := (integrable_const (1 : ℝ)).indicator (meas_marked ..)
  simp_rw [count_choose]
  rw [integral_finsetSum _ (fun S _ ↦ it S)]
  simp_rw [integral_indicator_one (meas_marked n r _)]
  have h (S : Finset (Fin n)) (hs : S ∈ univ.powersetCard k) :
      (M n).real (marked n r S) = max (1 - k * r) 0 ^ (n - 1) := by
    unfold M marked
    rw [measureReal_def, startLaw_setOf_forall_isGapAfter hr (subset_univ S), ENNReal.toReal_pow,
      ENNReal.toReal_ofReal', (mem_powersetCard.mp hs).2, card_univ, Fintype.card_fin]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

/-- **Exact expected component count.** For $n\ge1$ independent uniform points and
$0<r<1$, the mean is $n(1-r)^{n-1}$ plus the probability of full coverage by the
forward arcs of length $r$. The first term counts long gaps in expectation; the
second counts the one connected component when there are no long gaps.

Source: derived here from Stevens' prescribed-gap law and the arc-coverage criterion. -/
public theorem mean_components (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∫ x, (components r x : ℝ) ∂startLaw (Fin n)) = n * (1 - r) ^ (n - 1) +
        (startLaw (Fin n)).real {x | CoversCircle r univ x} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let E := {x : Fin n → ℝ | gapCount r x = 0}
  have cover : {x : Fin n → ℝ | CoversCircle r univ x} = E :=
      Set.ext fun x ↦ (gapCount_eq_zero_iff hr hr1 x).symm
  have int : Integrable (fun x : Fin n → ℝ ↦ (gapCount r x : ℝ)) (M n) := by
    simpa only [Nat.choose_one_right] using integrable_choose n 1 r
  have mean := moments n 1 r hr
  simp only [Nat.choose_one_right, Nat.cast_one, one_mul,
    max_eq_left (sub_nonneg.mpr hr1.le)] at mean
  have em : MeasurableSet E := measurable_atom n r 0
  have ie : Integrable (E.indicator (1 : (Fin n → ℝ) → ℝ)) (M n) :=
      (integrable_const (1 : ℝ)).indicator em
  rw [cover, ← mean, ← integral_indicator_one (μ := startLaw (Fin n)) em, ← integral_add int ie]
  apply integral_congr_ae
  filter_upwards [ae_components n hn r hr1] with x eq
  rw [eq, Set.indicator_apply]
  change ((max 1 (gapCount r x) : ℕ) : ℝ) = (gapCount r x : ℝ) + (if x ∈ E then 1 else 0)
  by_cases e : gapCount r x = 0
  · simp [E, e]
  · simp [E, e, max_eq_right (show 1 ≤ gapCount r x by omega)]

private lemma scale {r : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n *
    r n - Real.log n) atTop (𝓝 c)) :
    Tendsto r atTop (𝓝 0) ∧ Tendsto (fun n : ℕ ↦ n * r n ^ 2) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 < r n ∧
        r n < 1 := by
  have logtop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have logN : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have log2 : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have zero : Tendsto r atTop (𝓝 0) := by
    have z := (h.mul tendsto_one_div_atTop_nhds_zero_nat).add logN
    norm_num at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
    ring
  have sq : Tendsto (fun n : ℕ ↦ n * r n ^ 2) atTop (𝓝 0) := by
    have z := (((h.pow 2).mul tendsto_one_div_atTop_nhds_zero_nat).add
        ((h.const_mul 2).mul logN)).add log2
    norm_num at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
    ring
  refine ⟨zero, sq, ?_⟩
  filter_upwards [h.eventually_const_lt (show c - 1 < c by linarith),
      logtop.eventually_gt_atTop (1 - c), zero.eventually_lt_const zero_lt_one] with n lo lg hi
  exact ⟨pos_of_mul_pos_right (by linarith : 0 < (n : ℝ) * r n) (Nat.cast_nonneg _), hi⟩

private def mom (n : ℕ) (r : ℝ) (k : ℕ) := ∫ x, ((gapCount r x).choose k : ℝ) ∂M n

-- Fixed-order binomial moments: the logarithmic remainder is bounded by a
-- multiple of n r², which vanishes in the window.
private lemma fixed_window {r : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n *
    r n - Real.log n) atTop (𝓝 c)) (k : ℕ) : Tendsto (fun n ↦ mom n (r n) k) atTop (𝓝 (Real.exp
    (-c) ^ k / k.factorial)) := by
  obtain ⟨r0, nr2, ev⟩ := scale h
  let b (n : ℕ) := k * r n
  have b0 : Tendsto b atTop (𝓝 0) := by
    simpa [b] using r0.const_mul (k : ℝ)
  have q1 : Tendsto (fun n ↦ 1 - b n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub b0
  have rem : Tendsto (fun n : ℕ ↦ n * (Real.log (1 - b n) + b n)) atTop (𝓝 0) := by
    have z := ((nr2.const_mul ((k : ℝ) ^ 2)).div q1 one_ne_zero).neg
    norm_num at z
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds
    · filter_upwards [q1.eventually_const_lt zero_lt_one] with n pos
      have a := Real.one_sub_inv_le_log_of_pos pos
      have d : -(b n) ^ 2 / (1 - b n) ≤ Real.log (1 - b n) + b n := by
        apply (div_le_iff₀ pos).mpr
        have e := mul_le_mul_of_nonneg_right a pos.le
        rw [sub_mul, one_mul, inv_mul_cancel₀ pos.ne'] at e
        nlinarith only [e]
      have v := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      change - (_ / (1 - b n)) ≤ _
      dsimp only [b] at v ⊢
      convert v using 1
      ring
    · filter_upwards [q1.eventually_const_lt zero_lt_one] with n pos
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (by linarith [Real.log_le_sub_one_of_pos pos])
  have ex := (h.const_mul (-(k : ℝ))).add rem
  rw [add_zero] at ex
  have power : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (1 - b n) ^ n) atTop (𝓝 (Real.exp (-c) ^ k)) := by
    rw [← Real.exp_nat_mul, show (k : ℝ) * (-c) = (-(k : ℝ)) * c by ring]
    apply ((Real.continuous_exp.tendsto _).comp ex).congr'
    filter_upwards [q1.eventually_const_lt zero_lt_one, eventually_gt_atTop 0] with n pos hn
    change Real.exp (-(k : ℝ) * ((n : ℝ) * r n - Real.log n) + (n : ℝ) * (Real.log (1 - b n) +
        b n)) = _
    rw [show - (k : ℝ) * ((n : ℝ) * r n - Real.log n) + (n : ℝ) * (Real.log (1 - b n) + b n) = k *
      Real.log n + n * Real.log (1 - b n) by dsimp only [b]; ring, Real.exp_add, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log pos, Real.exp_log (Nat.cast_pos.mpr hn)]
  have rat : Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 /
      (k.factorial : ℝ))) := by
    have z : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / n)) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn; field_simp)
    simpa [one_div, inv_pow, div_eq_mul_inv] using
        ProbabilityTheory.tendsto_choose_mul_pow_atTop k z
  have z := (rat.mul power).div q1 one_ne_zero
  rw [div_one, one_div_mul_eq_div] at z
  apply z.congr'
  filter_upwards [ev, q1.eventually_const_lt zero_lt_one, eventually_gt_atTop 0] with n rr pos hn
  unfold mom
  rw [moments _ _ _ rr.1, max_eq_left pos.le]
  change (n.choose k : ℝ) / (n : ℝ) ^ k * ((n : ℝ) ^ k * (1 - b n) ^ n) / (1 - b n) = _ *
      (1 - b n) ^ (n - 1)
  rw [pow_sub₀ _ pos.ne' hn]
  field_simp
  simp

-- Shifted alternating sums bound the atom at r from both sides.

private def sieve (r m x : ℕ) : ℝ :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * x.choose (r + j)

private lemma sieve_bound (r m x : ℕ) :
    sieve r (2 * m + 1) x ≤ (if x = r then 1 else 0) ∧
      (if x = r then 1 else 0) ≤ sieve r (2 * m) x := by
  have fact (t : ℕ) : sieve r t x = x.choose r * ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j *
      (x - r).choose j := by
    unfold sieve
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have e := Nat.choose_mul (n := x) (k := r + j) (s := r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    have g := congrArg Nat.cast (α := ℕ) (β := ℝ) e
    push_cast at g
    linear_combination (-1 : ℝ) ^ j * g
  rw [fact, fact]
  rcases lt_trichotomy x r with h | rfl | h
  · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [sum_range_succ', Nat.choose_zero_succ]
  · have step (j : ℕ) : (∑ t ∈ range (j + 1), (-1 : ℝ) ^ t * (x - r).choose t) = (-1 : ℝ) ^ j *
        (x - r - 1).choose j := by
      have eq : x - r = (x - r - 1) + 1 := by
        omega
      nth_rw 1 [eq]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := x - r - 1) (m := j))
    rw [step, step, ite_eq_right (Ne.symm h.ne)]
    simp only [pow_add, pow_mul, even_two, Even.neg_pow, one_pow, pow_one, mul_neg, mul_one,
      neg_mul, one_mul, Left.neg_nonpos_iff]
    constructor <;> positivity

private def part (r m n : ℕ) (a : ℝ) :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * mom n a (r + j)

private lemma bounds (r m n : ℕ) (a : ℝ) :
    part r (2 * m + 1) n a ≤ (M n).real {w | gapCount a w = r} ∧
        (M n).real {w | gapCount a w = r} ≤ part r (2 * m) n a := by
  let X (w : Fin n → ℝ) := gapCount a w
  have term (j) : Integrable (fun w : Fin n → ℝ ↦
      (-1 : ℝ) ^ j * (r + j).choose r * ((X w).choose (r + j) : ℝ)) (M n) :=
    (integrable_choose n (r + j) a).const_mul _
  have integrable (t) : Integrable (fun w ↦ sieve r t (X w)) (M n) :=
    integrable_finsetSum _ (fun j _ ↦ term j)
  have ex (m : ℕ) : part r m n a = ∫ w, sieve r m (X w) ∂M n := by
    simp only [sieve, integral_finsetSum _ (fun j _ ↦ term j), integral_const_mul]
    rfl
  let A := {w : Fin n → ℝ | X w = r}
  have id (w : Fin n → ℝ) : A.indicator (1 : (Fin n → ℝ) → ℝ) w = (if X w = r then 1 else 0) := by
    simp [A, Set.indicator_apply]
  change _ ≤ (M n).real A ∧ _ ≤ _
  have meas : MeasurableSet A := measurable_atom n a r
  have it : Integrable (A.indicator (1 : (Fin n → ℝ) → ℝ)) (M n) :=
      (integrable_const (1 : ℝ)).indicator meas
  rw [ex, ex, ← integral_indicator_one meas]
  constructor
  · apply integral_mono (integrable _) it
    intro w
    rw [id]
    exact (sieve_bound ..).1
  · apply integral_mono it (integrable _)
    intro w
    rw [id]
    exact (sieve_bound ..).2

private def atom (a : ℝ) (r : ℕ) := Real.exp (-a) * a ^ r / r.factorial

/-- **Poisson law for the number of long gaps.** At $nr_n-\log n\to c$, each
fixed mass tends to that of a Poisson variable with mean $e^{-c}$. This counts
gaps, not graph components, when the count is zero.

Source: derived here by applying a shifted binomial-moment sieve to Stevens'
prescribed-gap law in `RandomCircleArcs`. -/
public theorem gap_atoms (rads : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * rads n - Real.log n) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun n ↦ (startLaw (Fin n)).real {x | gapCount (rads n) x = r}) atTop
      (𝓝 (Real.exp (-Real.exp (-c)) * Real.exp (-c) ^ r / r.factorial)) := by
  let a := Real.exp (-c)
  let P (j : ℕ) := (a ^ r / r.factorial) * (∑ i ∈ range j, (-a) ^ i / i.factorial)
  have lim : Tendsto P atTop (𝓝 (atom a r)) := by
    have z := ((NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat).const_mul (a ^ r /
        (r.factorial : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at z
    have eq : atom a r = (a ^ r / (r.factorial : ℝ)) * Real.exp (-a) := by
      unfold atom
      ring
    rw [eq]
    exact z
  have fixed (m : ℕ) : Tendsto (fun n ↦ part r m n (rads n)) atTop (𝓝 (P (m + 1))) := by
    unfold P
    rw [mul_sum]
    apply tendsto_finsetSum
    intro j _
    have z := (fixed_window h (r + j)).const_mul ((-1 : ℝ) ^ j * (r + j).choose r)
    have factorial := Nat.choose_mul_factorial_mul_factorial (n := r + j) (k := r) (by omega)
    rw [Nat.add_sub_cancel_left] at factorial
    have eq : ((r + j).choose r : ℝ) * r.factorial * j.factorial = (r + j).factorial := by
      exact_mod_cast factorial
    have nz : (0 : ℝ) < (r + j).choose r := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ r + j)
    convert z using 1
    congr 1
    dsimp [a]
    rw [← eq, pow_add, neg_pow]
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp lim |>.1 b hb)
    filter_upwards [tendsto_order.mp (fixed (2 * m + 1)) |>.1 b (hm _ (by omega))] with n hn
    exact hn.trans_le (bounds ..).1
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp lim |>.2 b hb)
    filter_upwards [tendsto_order.mp (fixed (2 * m)) |>.2 b (hm _ (by omega))] with n hn
    exact (bounds ..).2.trans_lt hn

/-- **Component counts above one have the same masses as gap counts.** For $n\ge1$
independent uniform labels on the unit circle, $r<1$ and $j\ge2$, the probability of
exactly $j$ components equals that of exactly $j$ marked gaps. This is an equality of
probabilities, not a pointwise identity for arbitrary tied locations.

Source: derived here from the component bridge and the Stevens census. -/
public theorem component_atom_eq (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : r < 1) (j : ℕ) (hj : 2 ≤ j) :
    (startLaw (Fin n)).real {x | components r x = j} =
      (startLaw (Fin n)).real {x | gapCount r x = j} := by
  apply measureReal_congr
  filter_upwards [ae_components n hn r hr] with x h
  rw [h]
  omega

/-- **Connectivity versus coverage in the circle window.** At $nr_n-\log n\to c$,
put $a=e^{-c}$. Connectivity tends to $(1+a)e^{-a}$, whereas full coverage by
forward arcs of length $r_n$ tends only to $e^{-a}$. The difference is the
limiting probability of exactly one gap.

Source: derived here from Stevens' gap law and the deterministic component bridge.
Frieze–Karoński, [§10.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=241), supplies
the geometric connection rule, not this window. -/
public theorem connectivity_window (r : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * r n - Real.log n) atTop (𝓝 c)) :
    let a := Real.exp (-c)
    Tendsto (fun n ↦ (startLaw (Fin n)).real {x | (graph (r n) x).Connected}) atTop
        (𝓝 ((1 + a) * Real.exp (-a))) ∧
      Tendsto (fun n ↦ (startLaw (Fin n)).real {x | CoversCircle (r n) univ x}) atTop
        (𝓝 (Real.exp (-a))) := by
  intro a
  have z := gap_atoms r c h 0
  have o := gap_atoms r c h 1
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at z
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at o
  constructor
  · have b := z.add o
    rw [show Real.exp (-Real.exp (-c)) + Real.exp (-Real.exp (-c)) * Real.exp (-c) = (1 + a) *
      Real.exp (-a) by dsimp [a]; ring] at b
    apply b.congr'
    filter_upwards [(scale h).2.2, eventually_gt_atTop 0] with n rr hn
    exact (conn_mass n hn _ rr.2).symm
  · apply z.congr'
    filter_upwards [(scale h).2.2, eventually_gt_atTop 0] with n rr hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    congr 1
    ext x
    exact gapCount_eq_zero_iff rr.1 rr.2 x

/-- **Window law for component counts of at least two.** For independent uniform circle
points and $nr_n-\log n\to c$, set $a=e^{-c}$. For each fixed $j\ge2$, the probability
of exactly $j$ components tends to $e^{-a}a^j/j!$. The one-component probability
instead combines the zero- and one-gap atoms.

Source: derived here from the component bridge and Stevens' prescribed-gap law. -/
public theorem component_atoms (r : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * r n - Real.log n) atTop (𝓝 c)) (j : ℕ) (hj : 2 ≤ j) :
    let a := Real.exp (-c)
    Tendsto (fun n ↦ (startLaw (Fin n)).real {x | components (r n) x = j}) atTop
      (𝓝 (Real.exp (-a) * a ^ j / j.factorial)) := by
  apply (gap_atoms r c h j).congr'
  filter_upwards [(scale h).2.2, eventually_gt_atTop 0] with n rr hn
  exact (component_atom_eq n hn _ rr.2 j hj).symm

/-- **Expected number of components in the connectivity window.** For $n$ independent
uniform points on the unit circle with $nr_n-\log n\to c$, put $a=e^{-c}$. The mean
component count tends to $a+e^{-a}$. This follows from the exact finite expectation,
not just from the convergence of the individual component probabilities.

Source: derived here by combining the one-label Stevens probability with coverage. -/
public theorem mean_window (r : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * r n - Real.log n) atTop (𝓝 c)) :
    let a := Real.exp (-c)
    Tendsto (fun n ↦ ∫ x, (components (r n) x : ℝ) ∂startLaw (Fin n)) atTop
      (𝓝 (a + Real.exp (-a))) := by
  have f := fixed_window h 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at f
  have b := f.add (connectivity_window r c h).2
  apply b.congr'
  filter_upwards [(scale h).2.2, eventually_gt_atTop 0] with n rr hn
  unfold mom
  rw [moments _ _ _ rr.1, mean_components _ hn _ rr.1 rr.2]
  simp [max_eq_left (sub_nonneg.mpr rr.2.le)]

end MathlibExt.Combinatorics.CircleGeometricConnectivity
