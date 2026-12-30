/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.RSWBoxCrossingLower
import MathlibExt.Combinatorics.SimpleGraph.Lattice.RowArcSeparatingSet
import MathlibExt.Probability.Percolation.PcNontrivial
import MathlibExt.Probability.Percolation.Universality.BXPAllAspect
import MathlibExt.Probability.Percolation.Universality.FrameChangeIso

/-!
# Two-sided box-crossing bounds for critical bond percolation on `ℤ²`

## i. The dual rectangle

A left–right crossing separates the bottom and top rows of faces. The signed crossing counts
of the primal walk give a colouring that is constant along open dual paths. Thus a vertical
crossing of the dual rectangle rules out a horizontal crossing of the original rectangle.

## ii. Uniform bounds

`rsw_box_crossing_two_sided` applies `rsw_box_crossing_lower` to the original rectangle and,
after exchanging axes, to the dual rectangle. At primal width one the latter has just one row,
whose length is bounded in terms of the aspect ratio.

The bibliographic credits in the theorem statement are inherited (not read; unverified).
-/

namespace MathlibExt.Probability.Percolation.RSWCriticalBondWanted

open MeasureTheory StatMech StatMech.RSW.Box
open scoped NNReal
open StatMech.Lattice StatMech.Universality StatMech.Percolation Set

noncomputable section

/-- Unordered pairs indexing the bond configuration. -/
private abbrev Edge := Sym2 (Site 2)
/-- Bond configurations on the square lattice. -/
private abbrev Config := ConfigSpace Edge
/-- A predicate on integer labels of faces. -/
private abbrev Field := ℤ → ℤ → Prop

/-- Horizontal bond with left endpoint `(i,j)`. -/
private abbrev hor (i j : ℤ) : Edge := s(jsi_cell i j, jsi_cell (i + 1) j)
/-- Vertical bond with lower endpoint `(i,j)`. -/
private abbrev ver (i j : ℤ) : Edge := s(jsi_cell i j, jsi_cell i (j + 1))

variable {a b c d n w : ℤ} {ω : Config}

/-- Two-colouring of the faces, including an extra row on either side. A change of colour
across a primal bond requires that bond to be open. -/
private structure Faces (ω : Config) (a b c d : ℤ) (r : Field) : Prop where
  bot : ∀ i, a ≤ i → i < b → ¬ r i (c - 1)
  top : ∀ i, a ≤ i → i < b → r i d
  h : ∀ i j, a ≤ i → i < b → c ≤ j → j ≤ d → ω (hor i j) = false → (r i (j - 1) ↔ r i j)
  v : ∀ i j, a < i → i < b → c ≤ j → j < d → ω (ver i j) = false → (r (i - 1) j ↔ r i j)

/-- Indicator that `p` lies on column `i` at or below row `j`. -/
private def tip (p : Site 2) (i j : ℤ) : ℤ := if p 0 = i ∧ p 1 ≤ j then 1 else 0

/-- Boundary and closed-bond identities for the signed crossing counts of a walk from `p` to `q`
against the downward vertical rays from the faces. -/
private structure Flux (ω : Config) (c d : ℤ) (p q : Site 2) (u : ℤ → ℤ → ℤ) : Prop where
  bot : ∀ i, u i (c - 1) = 0
  top : ∀ i, u i d = (if p 0 ≤ i then 1 else 0) - (if q 0 ≤ i then 1 else 0)
  h : ∀ i j, ω (hor i j) = false → u i (j - 1) = u i j
  v : ∀ i j, ω (ver i j) = false → u i j - u (i - 1) j = tip p i j - tip q i j

private lemma Flux.rev {p q : Site 2} {u : ℤ → ℤ → ℤ} (h : Flux ω c d p q u) :
    Flux ω c d q p (fun i j => -u i j) where
  bot i := by rw [h.bot, neg_zero]
  top i := by rw [h.top, neg_sub]
  h i j he := by rw [h.h i j he]
  v i j he := by linarith [h.v i j he]

private lemma flux_hor {x y : ℤ} (hy : c ≤ y) (hy' : y ≤ d)
    (he : ω (hor x y) = true) :
    Flux ω c d (jsi_cell x y) (jsi_cell (x + 1) y)
      (fun i j => if x = i ∧ y ≤ j then 1 else 0) where
  bot i := by split <;> omega
  top i := by simp only [jsi_cell_0]; split_ifs <;> omega
  h i j hc := by
    have : ¬ (x = i ∧ y = j) := by rintro ⟨rfl, rfl⟩; simp [he] at hc
    split_ifs <;> omega
  v i j _ := by simp only [tip, jsi_cell_0, jsi_cell_1]; split_ifs <;> omega

private lemma flux_ver {x y : ℤ} (he : ω (ver x y) = true) :
    Flux ω c d (jsi_cell x y) (jsi_cell x (y + 1)) (fun _ _ => 0) where
  bot _ := rfl
  top i := by simp only [jsi_cell_0]; split_ifs <;> omega
  h _ _ _ := rfl
  v i j hc := by
    have : ¬ (x = i ∧ y = j) := by rintro ⟨rfl, rfl⟩; simp [he] at hc
    simp only [tip, jsi_cell_0, jsi_cell_1]; split_ifs <;> omega

private lemma step_flux {p q : Site 2} (hp : p ∈ rect a b c d) (hq : q ∈ rect a b c d)
    (h : (openSubgraph 2 ω).Adj p q) : ∃ u, Flux ω c d p q u := by
  have hv (z : Site 2) : z = jsi_cell (z 0) (z 1) := by ext i; fin_cases i <;> rfl
  obtain ⟨hadj, he⟩ := (openSubgraph_adj ..).mp h
  rw [mem_rect] at hp hq
  rcases jsi_adj_cases p q hadj with ⟨hy, h | h⟩ | ⟨hx, h | h⟩
  · have ep : p = jsi_cell (q 0 + 1) (q 1) := (hv p).trans (jsi_cell_eq .. |>.mpr ⟨by omega, hy⟩)
    rw [ep, hv q, Sym2.eq_swap] at he
    rw [ep, hv q]
    exact ⟨_, (flux_hor (x := q 0) (y := q 1) hq.2.2.1 hq.2.2.2 he).rev⟩
  · have eq : q = jsi_cell (p 0 + 1) (p 1) :=
      (hv q).trans (jsi_cell_eq .. |>.mpr ⟨by omega, hy.symm⟩)
    rw [eq, hv p] at he ⊢
    exact ⟨_, flux_hor (x := p 0) (y := p 1) hp.2.2.1 hp.2.2.2 he⟩
  · have ep : p = jsi_cell (q 0) (q 1 + 1) := (hv p).trans (jsi_cell_eq .. |>.mpr ⟨hx, by omega⟩)
    rw [ep, hv q, Sym2.eq_swap] at he
    rw [ep, hv q]
    exact ⟨_, (flux_ver (x := q 0) (y := q 1) he).rev⟩
  · have eq : q = jsi_cell (p 0) (p 1 + 1) :=
      (hv q).trans (jsi_cell_eq .. |>.mpr ⟨hx.symm, by omega⟩)
    rw [eq, hv p] at he ⊢
    exact ⟨_, flux_ver (x := p 0) (y := p 1) he⟩

private lemma path_flux {p q : rect a b c d} (h : ConnectedWithin 2 ω (rect a b c d) p q) :
    ∃ u, Flux ω c d p q u := by
  rw [ConnectedWithin, SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨fun _ _ => 0, fun _ => rfl, fun _ => by simp,
      fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  | @tail x y _ h ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := step_flux x.2 y.2 h
    refine ⟨fun i j => u i j + v i j, ?_, ?_, ?_, ?_⟩
    · intro i; simp [hu.bot, hv.bot]
    · intro i; rw [hu.top, hv.top]; ring
    · intro i j he; rw [hu.h i j he, hv.h i j he]
    · intro i j he; linarith [hu.v i j he, hv.v i j he]

private lemma Flux.faces {p q : Site 2} {u : ℤ → ℤ → ℤ}
    (h : Flux ω c d p q u) (hp : p 0 = a) (hq : q 0 = b) :
    Faces ω a b c d (fun i j => u i j ≠ 0) where
  bot i _ _ := not_not.mpr (h.bot i)
  top i hi hi' := by rw [h.top, hp, hq, ite_eq_left hi, ite_eq_right (not_le.mpr hi')]; decide
  h i j _ _ _ _ he := by rw [h.h i j he]
  v i j hi hi' _ _ he := by
    have hv := h.v i j he
    simp only [tip, hp, hq, ne_of_lt hi, ne_of_gt hi', false_and, ite_false] at hv
    rw [show u (i - 1) j = u i j by omega]

/-- Horizontal crossing probability of `[0,w] × [0,h]` at density one half. -/
private abbrev prob (w h : ℤ) := halfMeasure.real (horizontalCrossingEvent 0 w 0 h)

-- Vertical dual paths start and finish one half-step outside the primal box.
private lemma Faces.dual_step {r : Field} (hr : Faces ω 0 w 0 n r)
    {p q : Site 2} (hp : p ∈ rect 0 (w - 1) (-1) n) (hq : q ∈ rect 0 (w - 1) (-1) n)
    (he : (openSubgraph 2 (fci_faceDualConfig ω)).Adj p q) : r (p 0) (p 1) ↔ r (q 0) (q 1) := by
  have right (z t : Site 2) (hz : z ∈ rect 0 (w - 1) (-1) n)
      (ht : t ∈ rect 0 (w - 1) (-1) n) (hx : t 0 = z 0 + 1) (hy : t 1 = z 1)
      (h : (openSubgraph 2 (fci_faceDualConfig ω)).Adj z t) : r (z 0) (z 1) ↔ r (t 0) (t 1) := by
    rw [mem_rect] at hz ht
    rw [hx, hy]
    by_cases hb : z 1 = -1
    · rw [hb]; exact iff_of_false (hr.bot _ hz.1 (by omega)) (hr.bot _ (by omega) (by omega))
    by_cases hu : z 1 = n
    · rw [hu]; exact iff_of_true (hr.top _ hz.1 (by omega)) (hr.top _ (by omega) (by omega))
    have hd : (fci_faceOpenDual ω).Adj z t := by rw [fci_faceOpenDual_eq_openSubgraph]; exact h
    have hc : ω (sharedPrimalEdge z t) = false := hd.2
    have ez : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    have et : t = ![z 0 + 1, z 1] := by
      ext i
      fin_cases i
      · exact hx
      · exact hy
    rw [ez, et, sharedPrimalEdge_right] at hc
    have := hr.v (z 0 + 1) (z 1) (by omega) (by omega) (by omega) (by omega) hc
    rwa [add_sub_cancel_right] at this
  have up (z t : Site 2) (hz : z ∈ rect 0 (w - 1) (-1) n)
      (ht : t ∈ rect 0 (w - 1) (-1) n) (hx : t 0 = z 0) (hy : t 1 = z 1 + 1)
      (h : (openSubgraph 2 (fci_faceDualConfig ω)).Adj z t) : r (z 0) (z 1) ↔ r (t 0) (t 1) := by
    rw [mem_rect] at hz ht
    rw [hx, hy]
    have hd : (fci_faceOpenDual ω).Adj z t := by rw [fci_faceOpenDual_eq_openSubgraph]; exact h
    have hc : ω (sharedPrimalEdge z t) = false := hd.2
    have ez : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    have et : t = ![z 0, z 1 + 1] := by
      ext i
      fin_cases i
      · exact hx
      · exact hy
    rw [ez, et, sharedPrimalEdge_top] at hc
    have := hr.h (z 0) (z 1 + 1) hz.1 (by omega) (by omega) (by omega) hc
    rwa [add_sub_cancel_right] at this
  rcases jsi_adj_cases p q he.1 with ⟨hy, h | h⟩ | ⟨hx, h | h⟩
  · exact (right q p hq hp (by omega) hy he.symm).symm
  · exact right p q hp hq (by omega) hy.symm he
  · exact (up q p hq hp hx (by omega) he.symm).symm
  · exact up p q hp hq hx.symm (by omega) he

private lemma dual_bound (w n : ℤ) : prob (n + 1) (w - 1) ≤ 1 - prob w n := by
  have hd : MeasurePreserving fci_faceDualConfig halfMeasure halfMeasure :=
    fci_faceDualConfig_measurePreserving
  have hsub : fci_faceDualConfig ⁻¹' verticalCrossingEvent 0 (w - 1) (-1) n ⊆
      (horizontalCrossingEvent 0 w 0 n)ᶜ := by
    rintro ω ⟨p, q, hpq⟩ ⟨x, y, hxy⟩
    obtain ⟨f, hf⟩ := path_flux hxy
    have h := hf.faces x.2.2 y.2.2
    have he {z t : rect 0 (w - 1) (-1) n}
        (hzt : ConnectedWithin 2 (fci_faceDualConfig ω) (rect 0 (w - 1) (-1) n) z t) :
        f (z.val 0) (z.val 1) ≠ 0 ↔ f (t.val 0) (t.val 1) ≠ 0 := by
      rw [ConnectedWithin, SimpleGraph.reachable_iff_reflTransGen] at hzt
      induction hzt with
      | refl => rfl
      | @tail s u _ hsu ih => exact ih.trans (h.dual_step s.2 u.2 hsu)
    have ep := p.2.1
    have eq := q.2.1
    rw [mem_rect] at ep eq
    have hc : f (p.val 0) (p.val 1) ≠ 0 ↔ f (q.val 0) (q.val 1) ≠ 0 := he hpq
    rw [p.2.2, q.2.2] at hc
    exact h.bot _ ep.1 (by omega) (hc.mpr (h.top _ eq.1 (by omega)))
  have hrot : halfMeasure.real (verticalCrossingEvent 0 (w - 1) (-1) n) = prob (n + 1) (w - 1) := by
    rw [crf_verticalCrossing_eq_horizontal_swap _ _ _ _ (measurableSet_horizontalCrossingEvent ..)]
    simpa [prob] using (cti_horizontalCrossing_translation_invariant (-1) n 0 (w - 1)
      (jsi_cell 1 0) (measurableSet_horizontalCrossingEvent ..)).symm
  have h := measureReal_mono (μ := halfMeasure) hsub
  rw [hd.measureReal_preimage (measurableSet_verticalCrossingEvent ..).nullMeasurableSet,
    hrot, measureReal_compl (measurableSet_horizontalCrossingEvent ..), probReal_univ] at h
  exact h

private lemma critical_eq : criticalBondMeasure = halfMeasure := by
  unfold criticalBondMeasure halfMeasure
  simp only [one_div]

-- When the primal width is one, the rotated dual rectangle has height zero.
private lemma row_pos (k : ℕ) : 0 < prob k 0 := by
  let F := (Finset.range k).image fun i : ℕ => hor i 0
  have hp : 0 < halfMeasure.real ((F : Set Edge).pi fun _ => ({true} : Set Bool)) := by
    rw [Measure.real, halfMeasure_eq, cylinder_all_open, ENNReal.toReal_pow, ENNReal.coe_toReal]
    positivity
  apply hp.trans_le
  refine measureReal_mono ?_
  intro ω hω
  let p (i : ℕ) (hi : i ≤ k) : rect 0 k 0 0 := ⟨jsi_cell i 0, by simp [hi]⟩
  have conn (i : ℕ) (hi : i ≤ k) :
      ConnectedWithin 2 ω (rect 0 k 0 0) (p 0 (Nat.zero_le _)) (p i hi) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have he : ω (hor i 0) = true := hω _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      have hadj : (openSubgraphInduce 2 ω (rect 0 k 0 0)).Adj (p i (by omega)) (p (i + 1) hi) := by
        exact ⟨jsi_hstep_adj _ _ _ (by omega), by simpa [p, hor] using he⟩
      exact (ih (by omega)).trans hadj.reachable
  exact ⟨⟨_, (p 0 (Nat.zero_le _)).2, rfl⟩, ⟨_, (p k le_rfl).2, rfl⟩, conn k le_rfl⟩

-- At positive height b, the extra unit in the width bound costs at most a factor of two.
private lemma dual_lower (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ a b : ℤ, 0 < a → 0 ≤ b →
    a ≤ k * (b + 1) → c ≤ prob a b := by
  obtain ⟨c, hc, h⟩ := rsw_box_crossing_lower (2 * (k : ℝ) + 1) (by positivity)
  rw [critical_eq] at h
  refine ⟨min (prob k 0) c, lt_min (row_pos k) hc, ?_⟩
  intro a b ha hb hab
  rcases hb.eq_or_lt with rfl | hb
  · exact (min_le_left ..).trans (bxa_horizontalCrossing_real_mono_width ha (by simpa using hab))
  have hle : a ≤ (2 * (k : ℤ) + 1) * (b.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hb.le]
    nlinarith [mul_le_mul_of_nonneg_left (show b + 1 ≤ 2 * b by omega) (Int.natCast_nonneg k)]
  have hl := h b.toNat
  rw [boxCrossingEvent, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity)),
    Int.toNat_of_nonneg hb.le] at hl
  refine (min_le_right ..).trans (hl.trans (bxa_horizontalCrossing_real_mono_width ha ?_))
  apply Int.le_floor.mpr
  exact_mod_cast hle

end

/-- **Russo–Seymour–Welsh theorem** (two-sided form) for critical bond percolation on `ℤ²`: for
every `α > 0` there is `c > 0` with
`c ≤ ℙ_{1/2}(open left–right crossing of [0, ⌊αn⌋] × [0, n]) ≤ 1 - c` for every `n` with
`αn ≥ 1`. The upper bound follows from the lower bound for the dual crossing.

Source: L. Russo, *A note on percolation*, Z. Wahrsch. Verw. Gebiete 43 (1978); P. D. Seymour and
D. J. A. Welsh, *Percolation probabilities on the square lattice*, Ann. Discrete Math. 3 (1978);
G. Grimmett, *Percolation*, 2nd ed. (1999), §11.7. -/
public theorem rsw_box_crossing_two_sided :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ α * n →
      c ≤ criticalBondMeasure.real (boxCrossingEvent α n) ∧
        criticalBondMeasure.real (boxCrossingEvent α n) ≤ 1 - c := by
  intro α hα
  obtain ⟨c, hc, hl⟩ := rsw_box_crossing_lower α hα
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / α + 1)
  obtain ⟨d, hd, hr⟩ := dual_lower k
  refine ⟨min c d, lt_min hc hd, fun n hn => ⟨(min_le_left ..).trans (hl n), ?_⟩⟩
  rw [critical_eq]
  let w : ℤ := ⌊α * n⌋.toNat
  have hw : w = ⌊α * n⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hw1 : 1 ≤ w := hw ▸ Int.le_floor.mpr (by simpa using hn)
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hbound : (n : ℝ) + 1 ≤ (k : ℝ) * w := by
    have hlt : α * n < (w : ℝ) + 1 := by rw [hw]; exact Int.lt_floor_add_one _
    calc
      _ ≤ (2 / α) * w + w := add_le_add (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith) hw'
      _ = (2 / α + 1) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.le (by linarith)
  have hdual := hr (n + 1) (w - 1) (by omega) (by omega)
    (by rw [sub_add_cancel]; exact_mod_cast hbound)
  exact le_sub_comm.mp ((min_le_right c d).trans (hdual.trans (dual_bound w n)))

end MathlibExt.Probability.Percolation.RSWCriticalBondWanted
