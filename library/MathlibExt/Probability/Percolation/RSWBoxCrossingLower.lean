/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Configuration.ProductMeasure
public import MathlibExt.Probability.Percolation.RSW.Defs
import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris
import MathlibExt.Probability.Percolation.SurfaceReassembly
import MathlibExt.Probability.Percolation.Universality.BXPAllAspect
import MathlibExt.Probability.Percolation.Universality.FrameChangeIso

/-!
# A lower bound for critical bond crossings on the square lattice

For each `α > 0`, the horizontal crossing probabilities of `⌊αn⌋ × n` rectangles at `p = 1 / 2` have
a positive lower bound independent of `n`.

## References

* [B. Bollobás and O. Riordan, *A short proof of the Harris–Kesten theorem*
  (Lemma 6 and Corollary 7)][bollobasRiordan2006short]. Corollary 7 treats integer aspect ratios
  and even heights; the result here allows rounded widths and all heights.
* Background on site percolation: [L. Russo, *A note on percolation*
  (§3, Lemma 3)][russo1978percolation] assumes `θ(p) > 0`.
* [P. D. Seymour and D. J. A. Welsh, *Percolation probabilities on the square lattice*
  (§5, Lemmas 5.2–5.3)][seymourWelsh1978percolation].
* [G. Grimmett, *Percolation* (2nd ed., §11.7)][grimmett1999percolation] (not read; unverified).
-/

namespace MathlibExt.Probability.Percolation.RSWCriticalBondWanted

open MeasureTheory StatMech StatMech.RSW.Box
open scoped NNReal

@[expose] public section

/-- The critical bond percolation measure `ℙ_{1/2}` on `{0, 1}^{Sym2 ℤ²}`: every coordinate is
open independently with probability `1/2`. -/
noncomputable abbrev criticalBondMeasure : Measure (ConfigSpace (Sym2 (Lattice.Site 2))) :=
  bernoulliProductMeasure (1 / 2 : ℝ≥0) (by norm_num)

end

open Set SimpleGraph StatMech.Lattice StatMech.Universality StatMech.Percolation

/-! ## Rectangular duality and the reduction to a double-width crossing -/

open scoped BigOperators

-- The weighted horizontal differences telescope across each row. Opposite boundary values
-- force incompatible fluxes at the top and bottom.
private lemma grid_obstruction (w h : ℕ) (L D : ℕ → ℕ → ℤ)
    (hleft : ∀ y ≤ h, L 0 y = 1) (hright : ∀ y ≤ h, L w y = 0)
    (hbottom : ∀ x < w, D (x + 1) 0 = 1) (htop : ∀ x < w, D (x + 1) (h + 1) = 0)
    (hh : ∀ x < w, ∀ y ≤ h, L (x + 1) y = L x y ∨ D (x + 1) y = D (x + 1) (y + 1))
    (hv : ∀ x ≤ w, ∀ y < h, L x (y + 1) = L x y ∨ D x (y + 1) = D (x + 1) (y + 1)) : False := by
  let A x y := (L (x + 1) y - L x y) * D (x + 1) y
  let B x y := (L x (y + 1) - L x y) * D x (y + 1)
  have hA x (hx : x < w) y (hy : y ≤ h) :
      A x y = (L (x + 1) y - L x y) * D (x + 1) (y + 1) := by
    rcases hh x hx y hy with he | he <;> simp [A, he]
  have hB x (hx : x ≤ w) y (hy : y < h) :
      B x y = (L x (y + 1) - L x y) * D (x + 1) (y + 1) := by
    rcases hv x hx y hy with he | he <;> simp [B, he]
  have hrow y (hy : y < h) : ∑ x ∈ Finset.range w, A x (y + 1) = ∑ x ∈ Finset.range w, A x y := by
    have cell x (hx : x < w) : A x (y + 1) - A x y = B (x + 1) y - B x y := by
      rw [hA x hx y hy.le, hB x hx.le y hy]
      simp only [A, B]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun x hx =>
      cell x (Finset.mem_range.mp hx)), Finset.sum_range_sub (fun x => B x y)]
    simp [B, hleft y hy.le, hleft (y + 1) hy, hright y hy.le, hright (y + 1) hy]
  have hall y (hy : y ≤ h) : ∑ x ∈ Finset.range w, A x y = ∑ x ∈ Finset.range w, A x 0 := by
    induction y with
    | zero => rfl
    | succ y ih => exact (hrow y hy).trans (ih (by omega))
  have hb : ∑ x ∈ Finset.range w, A x 0 = -1 := by
    rw [Finset.sum_congr rfl (g := fun x => L (x + 1) 0 - L x 0) (fun x hx => by
      simp [A, hbottom x (Finset.mem_range.mp hx)]), Finset.sum_range_sub (fun x => L x 0)]
    simp [hleft, hright]
  have ht : ∑ x ∈ Finset.range w, A x h = 0 := Finset.sum_eq_zero fun x hx => by
    rw [hA x (Finset.mem_range.mp hx) h le_rfl, htop x (Finset.mem_range.mp hx), mul_zero]
  have := hall h le_rfl
  omega

private def reachableFrom (G : SimpleGraph (Site 2)) (R J : Set (Site 2)) (v : Site 2) : Prop :=
  ∃ (u : J) (hu : (u : Site 2) ∈ R) (hv : v ∈ R), (G.induce R).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private noncomputable def label (G : SimpleGraph (Site 2)) (R J : Set (Site 2)) (v : Site 2) : ℤ :=
  by classical exact if reachableFrom G R J v then 1 else 0

private lemma label_of_mem {G R J v} (hv : v ∈ R) (hj : v ∈ J) : label G R J v = 1 := by
  have hr : reachableFrom G R J v := ⟨⟨v, hj⟩, hv, hv, Reachable.refl _⟩
  simp [label, hr]

private lemma label_adj {G R J u v} (hu : u ∈ R) (hv : v ∈ R) (he : G.Adj u v) :
    label G R J u = label G R J v := by
  have step {x y : Site 2} (hx : x ∈ R) (hy : y ∈ R) (ha : G.Adj x y) :
      reachableFrom G R J x → reachableFrom G R J y := by
    rintro ⟨t, ht, _, hc⟩
    have ha' : (G.induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ := ha
    exact ⟨t, ht, hy, hc.trans ha'.reachable⟩
  rw [label, label, propext ⟨step hu hv he, step hv hu he.symm⟩]

-- At each primal edge exactly one of it and its transverse face edge is open.

private lemma primal_or_dual_up (ω : ConfigSpace (Sym2 (Site 2))) (x y : ℤ) :
    (openSubgraph 2 ω).Adj ![x, y] ![x + 1, y] ∨
    (openSubgraph 2 (fci_faceDualConfig ω)).Adj ![x, y - 1] ![x, y] := by
  cases he : ω s(![x, y], ![x + 1, y]) with
  | true => exact Or.inl ⟨latAdj_right x y, he⟩
  | false =>
    right
    rw [← fci_faceOpenDual_eq_openSubgraph]
    convert (show (fci_faceOpenDual ω).Adj ![x, y - 1] ![x, (y - 1) + 1] from
      ⟨latAdj_top _ _,
        by rw [sharedPrimalEdge_top]; simpa [faceCorner01, faceCorner11] using he⟩) using 1
    simp

private lemma primal_or_dual_right (ω : ConfigSpace (Sym2 (Site 2))) (x y : ℤ) :
    (openSubgraph 2 ω).Adj ![x, y] ![x, y + 1] ∨
    (openSubgraph 2 (fci_faceDualConfig ω)).Adj ![x - 1, y] ![x, y] := by
  cases he : ω s(![x, y], ![x, y + 1]) with
  | true => exact Or.inl ⟨latAdj_top x y, he⟩
  | false =>
    right
    rw [← fci_faceOpenDual_eq_openSubgraph]
    convert (show (fci_faceOpenDual ω).Adj ![x - 1, y] ![(x - 1) + 1, y] from
      ⟨latAdj_right _ _,
        by rw [sharedPrimalEdge_right]; simpa [faceCorner10, faceCorner11] using he⟩) using 1
    simp

private lemma alternative (ω : ConfigSpace (Sym2 (Site 2))) (w h : ℕ) :
    HorizontalCrossing ω 0 w 0 h ∨ VerticalCrossing (fci_faceDualConfig ω) 0 (w - 1) (-1) h := by
  classical
  by_contra! hn
  let R := rect 0 w 0 h
  let S := rect 0 (w - 1) (-1) h
  let L (x y : ℕ) := label (openSubgraph 2 ω) R (leftSide 0 w 0 h) ![(x : ℤ), (y : ℤ)]
  let D (x y : ℕ) := label (openSubgraph 2 (fci_faceDualConfig ω)) S (bottomSide 0 (w - 1) (-1) h)
    ![(x : ℤ) - 1, (y : ℤ) - 1]
  have hr {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ w) (hy : 0 ≤ y) (hy' : y ≤ h) : ![x, y] ∈ R := by
    exact ⟨hx, hx', hy, hy'⟩
  have hs {x y : ℤ} (hx : 0 ≤ x) (hx' : x < w) (hy : -1 ≤ y) (hy' : y ≤ h) : ![x, y] ∈ S := by
    exact ⟨hx, by change x ≤ (w : ℤ) - 1; omega, hy, hy'⟩
  have hl y (hy : y ≤ h) : L 0 y = 1 := by
    have hm := hr (x := 0) (y := (y : ℤ)) (by simp) (by simp) (by simp) (by omega)
    exact label_of_mem hm ⟨hm, rfl⟩
  have hh y (hy : y ≤ h) : L w y = 0 := by
    apply ite_eq_right
    rintro ⟨u, hu, hz, hc⟩
    exact hn.1 ⟨u, ⟨_, hz, rfl⟩, hc⟩
  apply grid_obstruction w h L D hl hh
  · intro x hx
    have hm := hs (x := (x : ℤ)) (y := -1) (by simp) (by omega) le_rfl (by omega)
    simpa [D] using (label_of_mem (G := openSubgraph 2 (fci_faceDualConfig ω))
      (J := bottomSide 0 (w - 1) (-1) h) hm ⟨hm, rfl⟩)
  · intro x hx
    simp only [D, Nat.cast_add_one, add_sub_cancel_right]
    apply ite_eq_right
    rintro ⟨u, hu, hz, hc⟩
    exact hn.2 ⟨u, ⟨_, hz, rfl⟩, hc⟩
  · intro x hx y hy
    simp only [L, D, Nat.cast_add_one, add_sub_cancel_right]
    rcases primal_or_dual_up ω x y with he | he
    · exact Or.inl (label_adj (hr (by omega) (by omega) (by omega) (by omega))
        (hr (by omega) (by omega) (by omega) (by omega)) he).symm
    · exact Or.inr (label_adj (hs (by omega) (by omega) (by omega) (by omega))
        (hs (by omega) (by omega) (by omega) (by omega)) he)
  · intro x hx y hy
    by_cases hx0 : x = 0
    · subst x; left; rw [hl _ hy, hl _ hy.le]
    by_cases hxw : x = w
    · subst x; left; rw [hh _ hy, hh _ hy.le]
    simp only [L, D, Nat.cast_add_one, add_sub_cancel_right]
    rcases primal_or_dual_right ω x y with he | he
    · exact Or.inl (label_adj (hr (by omega) (by omega) (by omega) (by omega))
        (hr (by omega) (by omega) (by omega) (by omega)) he).symm
    · exact Or.inr (label_adj (hs (by omega) (by omega) (by omega) (by omega))
        (hs (by omega) (by omega) (by omega) (by omega)) he)

private lemma almostSquare (n : ℕ) : (1 : ℝ) / 2 ≤
    halfMeasure.real (horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 n) := by
  let H := horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 n
  let V := verticalCrossingEvent 0 (n : ℤ) (-1) n
  have hs : Hᶜ ⊆ fci_faceDualConfig ⁻¹' V := by
    intro ω hω
    have h := alternative ω (n + 1) n
    simp only [Nat.cast_add_one, add_sub_cancel_right] at h
    exact h.resolve_left hω
  have hsame : halfMeasure.real V = halfMeasure.real H := by
    dsimp only [V]
    rw [crf_verticalCrossing_eq_horizontal_swap _ _ _ _ (measurableSet_horizontalCrossingEvent ..)]
    symm
    simpa [H] using cti_horizontalCrossing_translation_invariant (-1) n 0 n (![1, 0] : Site 2)
      (measurableSet_horizontalCrossingEvent ..)
  have mp : MeasurePreserving fci_faceDualConfig halfMeasure halfMeasure :=
    fci_faceDualConfig_measurePreserving
  have hmH : MeasurableSet H := measurableSet_horizontalCrossingEvent ..
  have hmV : MeasurableSet V := measurableSet_verticalCrossingEvent ..
  have h := measureReal_mono (μ := halfMeasure) hs
  rw [measureReal_compl hmH, probReal_univ,
    mp.measureReal_preimage hmV.nullMeasurableSet, hsame] at h
  change (1 : ℝ) / 2 ≤ halfMeasure.real H
  linarith

private lemma width_le_succ (w n : ℕ) (hw : w ≤ n + 1) :
    (1 : ℝ) / 2 ≤ halfMeasure.real (horizontalCrossingEvent 0 w 0 n) := by
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have he : horizontalCrossingEvent 0 0 0 n = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      have hr : (0 : Site 2) ∈ rect 0 0 0 (n : ℤ) := by simp [mem_rect]
      exact ⟨⟨0, hr, rfl⟩, ⟨0, hr, rfl⟩, SimpleGraph.Reachable.refl _⟩
    simp only [Nat.cast_zero, he, probReal_univ]
    norm_num
  · exact (almostSquare n).trans (bxa_horizontalCrossing_real_mono_width
      (by exact_mod_cast hwpos) (by exact_mod_cast hw))

private def separated (p p' q q' : ℤ) : Prop := max p p' ≤ min q q' ∨ max q q' < min p p'

private lemma steps_separated {ω : ConfigSpace (Sym2 (Site 2))} {p p' q q' : Site 2}
    (hp : (openSubgraph 2 ω).Adj p p') (hq : (openSubgraph 2 (fci_faceDualConfig ω)).Adj q q') :
    separated (p 0) (p' 0) (q 0) (q' 0) ∨ separated (p 1) (p' 1) (q 1) (q' 1) := by
  rw [← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj] at hq
  rcases hp with ⟨hp, hopen⟩
  rcases hq with ⟨hq, hclosed⟩
  by_contra! h
  unfold separated at h
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hp hq
  have heqv (a b : Site 2) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
    rw [funext_iff, Fin.forall_fin_two]
  have he : s(p, p') = sharedPrimalEdge q q' := by
    unfold sharedPrimalEdge
    split <;> rw [Sym2.eq_iff] <;>
      simp only [heqv, Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
  rw [he, hclosed] at hopen
  contradiction

-- Apply the same obstruction on the grid of pairs of walk indices. Disjoint primal and dual
-- steps share a separating coordinate, so the labels meet the local conservation condition.
private lemma excl {ω : ConfigSpace (Sym2 (Site 2))} {w h : ℕ}
    (hH : HorizontalCrossing ω 0 w 0 h)
      (hV : VerticalCrossing (fci_faceDualConfig ω) 0 (w - 1) (-1) h) : False := by
  classical
  obtain ⟨a, b, ⟨P⟩⟩ := hH
  obtain ⟨c, d, ⟨Q⟩⟩ := hV
  let p (i : ℕ) : Site 2 := (P.getVert i).1
  let q (j : ℕ) : Site 2 := (Q.getVert j).1
  let L i j : ℤ := if p i 0 ≤ q j 0 then 1 else 0
  let D i j : ℤ := if q j 1 < p i 1 then 1 else 0
  have hpb i : p i ∈ rect 0 w 0 h := (P.getVert i).2
  have hqb j : q j ∈ rect 0 (w - 1) (-1) h := (Q.getVert j).2
  have hx0 : p 0 0 = 0 := by simpa [p] using a.2.2
  have hx1 : p P.length 0 = w := by simpa [p] using b.2.2
  have hy0 : q 0 1 = -1 := by simpa [q] using c.2.2
  have hy1 : q (Q.length + 1) 1 = h := by simpa [q, Walk.getVert_of_length_le] using d.2.2
  have cell i (hi : i < P.length) j (hj : j < Q.length) := steps_separated (ω := ω)
    (p := p i) (p' := p (i + 1)) (q := q j) (q' := q (j + 1))
    (P.adj_getVert_succ hi) (Q.adj_getVert_succ hj)
  have hr j : L P.length j = 0 := by
    have := (hqb j).2.1
    simp only [L, hx1, ite_eq_right_iff]
    omega
  apply grid_obstruction P.length Q.length L D
  · intro j _; simp [L, hx0, (hqb j).1]
  · intro j _; exact hr j
  · intro i _; simp only [D, hy0]; rw [ite_eq_left (by have := (hpb (i + 1)).2.2.1; omega)]
  · intro i _; simp only [D, hy1]; rw [ite_eq_right (by have := (hpb (i + 1)).2.2.2; omega)]
  · intro i hi j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · obtain a | a := cell i hi j hj <;> rcases a with a | a
      · left; simp only [L]; split_ifs <;> omega
      · left; simp only [L]; split_ifs <;> omega
      · right; simp only [D]; split_ifs <;> omega
      · right; simp only [D]; split_ifs <;> omega
    · right; change (if q Q.length 1 < _ then (1 : ℤ) else 0) = _
      simp [D, q, Walk.getVert_of_length_le]
  · intro i hi j hj
    rcases lt_or_eq_of_le hi with hi | rfl
    · obtain a | a := cell i hi j hj <;> rcases a with a | a
      · left; simp only [L]; split_ifs <;> omega
      · left; simp only [L]; split_ifs <;> omega
      · right; simp only [D]; split_ifs <;> omega
      · right; simp only [D]; split_ifs <;> omega
    · left; rw [hr, hr]

private lemma inducedGraph_congr {a b c d : ℤ} {η θ : ConfigSpace (Sym2 (Site 2))}
    (h : StatMech.agreeOn (edgesWithinFinset (rect_finite a b c d).toFinset) η θ) :
    openSubgraphInduce 2 η (rect a b c d) = openSubgraphInduce 2 θ (rect a b c d) := by
  apply openSubgraphInduce_rect_congr
  intro u hu v hv; apply Eq.symm; apply h
  exact mem_edgesWithinFinset.mpr ⟨u, (rect_finite ..).mem_toFinset.mpr hu,
    v, (rect_finite ..).mem_toFinset.mpr hv, rfl⟩

private lemma crossing_dep (a b c d : ℤ) :
    let E := edgesWithinFinset (rect_finite a b c d).toFinset
    StatMech.DependsOn (horizontalCrossingEvent a b c d) E ∧
      StatMech.DependsOn (verticalCrossingEvent a b c d) E := by
  dsimp only
  constructor <;> intro ω ω' h <;>
    simp only [mem_horizontalCrossingEvent, HorizontalCrossing, mem_verticalCrossingEvent,
      VerticalCrossing, ConnectedWithin, inducedGraph_congr h]

private lemma product3 {A B C D : Set (ConfigSpace (Sym2 (Site 2)))}
    {F₁ F₂ F₃ : Finset (Sym2 (Site 2))}
    (hA : StatMech.DependsOn A F₁) (hB : StatMech.DependsOn B F₂) (hC : StatMech.DependsOn C F₃)
    (iA : IsIncreasing A) (iB : IsIncreasing B) (iC : IsIncreasing C) (hsub : A ∩ B ∩ C ⊆ D) :
    halfMeasure.real A * halfMeasure.real B * halfMeasure.real C ≤ halfMeasure.real D := by
  let F := F₁ ∪ F₂ ∪ F₃
  have dA := hA.mono (S' := (F : Set _))
    (fun _ he => Finset.mem_union_left _ (Finset.mem_union_left _ he))
  have dB := hB.mono (S' := (F : Set _))
    (fun _ he => Finset.mem_union_left _ (Finset.mem_union_right _ he))
  have dC := hC.mono (S' := (F : Set _)) (fun _ he => Finset.mem_union_right _ he)
  have hAB := ih_harris_of_finite_dependsOn half_le_one F dA dB iA iB
  have hABC := ih_harris_of_finite_dependsOn half_le_one F
    (ih_dependsOn_inter dA dB) dC (iA.inter iB) iC
  exact ((mul_le_mul_of_nonneg_right hAB measureReal_nonneg).trans hABC).trans
    (measureReal_mono hsub)

private lemma stripProduct {a m m' b c d : ℤ}
    (h₁ : a ≤ m) (h₂ : m ≤ m') (h₃ : m' ≤ b) (h₄ : a < m') (h₅ : m < b) (h₆ : c ≤ d) :
    halfMeasure.real (horizontalCrossingEvent a m' c d) *
      halfMeasure.real (verticalCrossingEvent m m' c d) *
      halfMeasure.real (horizontalCrossingEvent m b c d) ≤
      halfMeasure.real (horizontalCrossingEvent a b c d) := by
  apply product3 (crossing_dep a m' c d).1 (crossing_dep m m' c d).2 (crossing_dep m b c d).1
    (RSW.Strip.horizontalCrossingEvent_isIncreasing ..)
    (RSW.Strip.verticalCrossingEvent_isIncreasing ..)
    (RSW.Strip.horizontalCrossingEvent_isIncreasing ..)
  rintro ω ⟨⟨hL, hV⟩, hR⟩
  exact hvIntersection_of_crossingSeparatesH ω h₁ h₂ h₃
    (crossingSeparatesH_of_crossingArcSides ω _ _ _ _ _ _ (jec_crossingArcSides ω h₄ h₆))
    (crossingSeparatesH_of_crossingArcSides ω _ _ _ _ _ _ (jec_crossingArcSides ω h₅ h₆))
    hL hV hR

private lemma integerRectangles {γ : ℝ} (hγ : 0 < γ) {n : ℤ} (hn : 0 < n)
    (hseed : γ ≤ halfMeasure.real (horizontalCrossingEvent 0 (2 * n) 0 n)) (k : ℕ) :
    γ * (γ * γ) ^ k ≤ halfMeasure.real (horizontalCrossingEvent 0 (((k : ℤ) + 1) * n) 0 n) := by
  have hsq := hseed.trans (bxa_horizontalCrossing_real_mono_width hn (show n ≤ 2 * n by omega))
  have hV : γ ≤ halfMeasure.real (verticalCrossingEvent 0 n 0 n) := by
    rwa [crf_verticalCrossing_eq_horizontal_swap _ _ _ _ (measurableSet_horizontalCrossingEvent ..)]
  induction k with
  | zero => simpa using hsq
  | succ k ih =>
    have kn : 0 ≤ (k : ℤ) * n := mul_nonneg (Int.natCast_nonneg _) hn.le
    have hshift := cti_verticalCrossing_translation_invariant 0 n 0 n
      (![(k : ℤ) * n, 0] : Site 2) (measurableSet_verticalCrossingEvent ..)
    have hV' : γ ≤
      halfMeasure.real (verticalCrossingEvent ((k : ℤ) * n) (((k : ℤ) + 1) * n) 0 n) := by
      simpa [add_mul, add_comm] using hV.trans_eq hshift.symm
    have hR := cti_h2box_discharge (measurableSet_horizontalCrossingEvent ..) hseed (k + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hR ⊢
    have hg := stripProduct (a := 0) (m := (k : ℤ) * n) (m' := ((k : ℤ) + 1) * n)
      (b := ((k : ℤ) + 1 + 1) * n) (c := 0) (d := n) kn (by linear_combination hn.le)
      (by linear_combination hn.le) (by nlinarith) (by linear_combination 2 * hn) hn.le
    have hpr := mul_le_mul (mul_le_mul ih hV' hγ.le measureReal_nonneg) hR hγ.le
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
    simpa only [pow_succ, mul_assoc] using hpr.trans hg

private lemma p5_of_double {γ : ℝ} (hγ : 0 < γ)
    (h₂ : ∀ n : ℕ, 0 < n → γ ≤ halfMeasure.real (horizontalCrossingEvent 0 (2 * (n : ℤ)) 0 n)) :
    P5 (fun _ => halfMeasure.real) := by
  intro α hα
  let k := ⌈α⌉₊
  refine ⟨min 1 (γ * (γ * γ) ^ k), lt_min zero_lt_one (by positivity), fun n => ?_⟩
  let w := ⌊α * (n : ℝ)⌋.toNat
  change min _ _ ≤ halfMeasure.real (horizontalCrossingEvent 0 (w : ℤ) 0 n)
  by_cases hw : w = 0
  · have he : horizontalCrossingEvent 0 (w : ℤ) 0 n = Set.univ := by
      rw [hw, Nat.cast_zero, Set.eq_univ_iff_forall]
      intro ω
      have hr : (0 : Site 2) ∈ rect 0 0 0 (n : ℤ) := by simp [mem_rect]
      exact ⟨⟨0, hr, rfl⟩, ⟨0, hr, rfl⟩, SimpleGraph.Reachable.refl _⟩
    rw [he, probReal_univ]
    exact min_le_left ..
  · have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hw (by simp [w, h]))
    have hwz : 0 < (w : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hw
    have hkn : (w : ℤ) ≤ ((k : ℤ) + 1) * n := by
      rw [show (w : ℤ) = ⌊α * (n : ℝ)⌋ from Int.toNat_of_nonneg (Int.floor_nonneg.mpr
        (mul_nonneg hα.le (Nat.cast_nonneg n)))]
      apply (bxa_floor_le_natMul (Nat.le_ceil α) n).trans
      exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    exact (min_le_right ..).trans ((integerRectangles hγ (by exact_mod_cast hn) (h₂ n hn) k).trans
      (bxa_horizontalCrossing_real_mono_width hwz hkn))

/-! ## The explored region and its boundary -/

noncomputable section

private abbrev Ω := ConfigSpace (Sym2 (Site 2))

private noncomputable abbrev Pr := halfMeasure.real

-- Inverse of the reindexing and complementation which label geometric dual edges.

private def unface (η : Ω) : Ω := fun e => !(η (fci_faceEdgeEquiv.symm e))

@[local simp] private lemma face_unface (η : Ω) : fci_faceDualConfig (unface η) = η := by
  funext e; simp [fci_faceDualConfig, unface]

-- The union of open clusters meeting the selected side inside the board.
private def sideCluster (S J : Set (Site 2)) (ω : Ω) : Set (Site 2) :=
    ⋃ t : J, clusterWithin 2 ω S t

private lemma sources_sub (S J : Set (Site 2)) (ω : Ω) : sideCluster S J ω ⊆ S := by
  rintro x hx; obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx; exact ht.1

private lemma mem_sources {S J : Set (Site 2)} {ω : Ω} {x : Site 2} (hJ : x ∈ J)
    (hx : x ∈ S) : x ∈ sideCluster S J ω :=
  Set.mem_iUnion.mpr ⟨⟨x, hJ⟩, hx, hx, Reachable.refl _⟩

private lemma sources_step {S J : Set (Site 2)} {ω : Ω} {x y : Site 2} (hx : x ∈ sideCluster S J ω)
    (hy : y ∈ S) (he : (openSubgraph 2 ω).Adj x y) : y ∈ sideCluster S J ω := by
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨t, clusterWithin_closed ht hy he⟩

private lemma sources_congr {S J : Set (Site 2)} (hJ : J ⊆ S) (ω ω' : Ω)
    (h : ∀ e ∈ incidentWithin (sideCluster S J ω) S, ω e = ω' e) :
        sideCluster S J ω' = sideCluster S J ω := by
  apply Set.iUnion_congr
  intro t
  exact clusterWithin_congr (hJ t.2) (fun e ⟨x, hx, y, hy, he⟩ =>
    h e ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩, y, hy, he⟩)

-- The finite touched coordinates in the dual configuration.

private def touched (S A : Finset (Site 2)) : Finset (Sym2 (Site 2)) :=
  (incidentWithinFinset A S).image fci_faceEdgeEquiv.symm

private lemma part_dep (S A : Finset (Site 2)) (J : Set (Site 2)) (hJ : J ⊆ (S : Set _)) :
    StatMech.DependsOn {η | sideCluster S J (unface η) = (A : Set _)} (touched S A) := by
  have step (η θ : Ω) (h : ∀ e ∈ touched S A, η e = θ e) (hA : sideCluster S J (unface η) = A) :
      sideCluster S J (unface θ) = A := by
    refine (sources_congr hJ _ _ ?_).trans hA
    rw [hA]
    rintro e ⟨x, hx, y, hy, rfl⟩
    exact congrArg Bool.not (h _ (Finset.mem_image.mpr
        ⟨_, mem_incidentWithinFinset.mpr ⟨x, hx, y, hy, rfl⟩, rfl⟩))
  intro η θ h
  exact ⟨step η θ (fun e he => (h e he).symm), step θ η (fun e he => h e he)⟩

-- A cut consists of the lattice edges in the box that change colour.

private def isCutEdge (S C : Set (Site 2)) (e : Sym2 (Site 2)) : Prop :=
  ∃ u ∈ C, ∃ v ∈ S, v ∉ C ∧ e = s(u, v)

private def cutConfig (S C : Set (Site 2)) : Ω := by
  classical
  exact fun e => decide (¬isCutEdge S C e)

private lemma gate_iff {S C : Set (Site 2)} {u v : Site 2} (hu : u ∈ S) (hv : v ∈ S) :
    isCutEdge S C s(u, v) ↔ ¬(u ∈ C ↔ v ∈ C) := by
  constructor
  · rintro ⟨x, hx, y, _, hy, he⟩ h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy (h.mp hx)
    · exact hy (h.mpr hx)
  · intro h
    by_cases hc : u ∈ C
    · exact ⟨u, hc, v, hv, fun h' => h (iff_of_true hc h'), rfl⟩
    · exact ⟨v, by tauto, u, hu, hc, Sym2.eq_swap⟩

private lemma cutConfig_open_iff {S C : Set (Site 2)} {u v : Site 2} (hu : u ∈ S) (hv : v ∈ S) :
    cutConfig S C s(u, v) = true ↔ (u ∈ C ↔ v ∈ C) := by simp [cutConfig, gate_iff hu hv]

private lemma const_of_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (h : ∀ x y, G.Adj x y → (P x ↔ P y)) {x y : V} (r : G.Reachable x y) : P x ↔ P y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons he _ ih => exact (h _ _ he).trans ih

private lemma cut_blocks {w h : ℕ} {C : Set (Site 2)}
    (hl : Disjoint (leftSide 0 w 0 h) C) (hr : rightSide 0 w 0 h ⊆ C) :
    ¬HorizontalCrossing (cutConfig (rect 0 w 0 h) C) 0 w 0 h := by
  rintro ⟨x, y, hxy⟩
  have he := const_of_walk (P := fun z : rect 0 w 0 h => z.1 ∈ C)
    (fun u v (e : (openSubgraphInduce 2 (cutConfig (rect 0 w 0 h) C) _).Adj u v) =>
      (cutConfig_open_iff u.2 v.2).mp e.2) hxy
  exact Set.disjoint_left.mp hl x.2 (he.mpr (hr y.2))

private def allOpen : Ω := fun _ => true

private abbrev board (w h : ℕ) := rect 0 w 0 h

private abbrev start (w h : ℕ) := leftSide 0 w 0 h

private abbrev finish (w h : ℕ) := rightSide 0 w 0 h

-- After revealing the clusters from the left, ignore bond states on the remaining vertices.
-- The vertices still joined to the right form the far region; this fills holes in the cut.
private def farRegion (w h : ℕ) (A : Set (Site 2)) :=
    sideCluster (board w h \ A) (finish w h) allOpen

private lemma far_sub {w h A} : farRegion w h A ⊆ board w h \ A := sources_sub ..

private lemma hits_start {w h : ℕ} (η : Ω) : start w h ⊆ sideCluster (board w h) (start w h) η :=
  fun _ hx => mem_sources hx hx.1

private lemma far_sides {w h : ℕ} {η : Ω} {A : Set (Site 2)}
    (ha : sideCluster (board w h) (start w h) η = A)
    (hn : ¬ HorizontalCrossing η 0 w 0 h) :
    Disjoint (start w h) (farRegion w h A) ∧ finish w h ⊆ farRegion w h A := by
  constructor
  · apply Set.disjoint_left.mpr; intro x hx hf
    exact (far_sub hf).2 (ha ▸ hits_start η hx)
  · intro y hy
    refine mem_sources (S := board w h \ A) hy ⟨hy.1, ?_⟩
    rw [← ha]; intro hreach
    obtain ⟨t, _, _, hc⟩ := Set.mem_iUnion.mp hreach
    exact hn ⟨t, ⟨y, hy⟩, hc⟩

private lemma far_step {w h A} {u v : Site 2} (hu : u ∈ farRegion w h A) (hv : v ∈ board w h)
    (hadj : (hypercubicLattice 2).Adj u v) : v ∈ farRegion w h A ∨ v ∈ A := by
  by_cases hvA : v ∈ A
  · exact Or.inr hvA
  · exact Or.inl (sources_step hu ⟨hv, hvA⟩ ⟨hadj, rfl⟩)

private lemma open_agrees {w h η A} (ha : sideCluster (board w h) (start w h) η = A) {u v : Site 2}
    (hu : u ∈ board w h) (hv : v ∈ board w h) (he : (openSubgraph 2 η).Adj u v) :
    u ∈ farRegion w h A ↔ v ∈ farRegion w h A := by
  have step {x y : Site 2} (hx : x ∈ farRegion w h A) (hy : y ∈ board w h)
      (hxy : (openSubgraph 2 η).Adj x y) : y ∈ farRegion w h A := by
    rcases far_step hx hy hxy.1 with h | h
    · exact h
    · exact False.elim ((far_sub hx).2 (ha ▸ sources_step (ha ▸ h) (far_sub hx).1 hxy.symm))
  exact ⟨fun h => step h hv he, fun h => step h hu he.symm⟩

private lemma restore_open {η : Ω} (e : Sym2 (Site 2)) {d : Sym2 (Site 2)}
    (hd : η d = true) : setOpen e η d = true := by
  rcases eq_or_ne d e with rfl | h
  · exact setOpen_self ..
  · exact (setOpen_of_ne h η).trans hd

private lemma crossing_restore {w h η A} (ha : sideCluster (board w h) (start w h) η = A)
    {u v : Site 2} (hu : u ∈ farRegion w h A) (hv : v ∈ board w h) (hv' : v ∉ farRegion w h A)
    (he : (hypercubicLattice 2).Adj u v) :
    HorizontalCrossing (setOpen s(u, v) (cutConfig (board w h) (farRegion w h A))) 0 w 0 h := by
  let S := board w h
  let C := farRegion w h A
  let ω := setOpen s(u, v) (cutConfig S C)
  have ha' : v ∈ A := (far_step hu hv he).resolve_left hv'
  obtain ⟨l, _, hl, hc⟩ := Set.mem_iUnion.mp (ha.symm ▸ ha')
  obtain ⟨r, hur, hrr, hr⟩ := Set.mem_iUnion.mp hu
  have ule : openSubgraphInduce 2 η S ≤ openSubgraphInduce 2 ω S := by
    intro x y hxy
    have hcut := (cutConfig_open_iff x.2 y.2).mpr (open_agrees ha x.2 y.2 hxy)
    exact ⟨hxy.1, restore_open _ hcut⟩
  let hom : openSubgraphInduce 2 allOpen (S \ A) →g openSubgraphInduce 2 ω S := {
    toFun := fun z => ⟨z.val, z.2.1⟩
    map_rel' := by
      intro x y hxy
      have hh : x.val ∈ C ↔ y.val ∈ C :=
        ⟨fun h => sources_step h y.2 hxy, fun h => sources_step h x.2 hxy.symm⟩
      have hcut := (cutConfig_open_iff x.2.1 y.2.1).mpr hh
      exact ⟨hxy.1, restore_open _ hcut⟩ }
  have hadj : (openSubgraphInduce 2 ω S).Adj ⟨u, hur.1⟩ ⟨v, hv⟩ := ⟨he, setOpen_self ..⟩
  exact ⟨l, r, (hc.mono ule).trans (hadj.symm.reachable.trans (hr.map hom).symm)⟩

private abbrev faceBox (w h : ℕ) := rect 0 ((w : ℤ) - 1) (-1) h

private def onSpanning (η : Ω) (w h : ℕ) (f : Site 2) :=
  ∃ (b : bottomSide 0 ((w : ℤ) - 1) (-1) h) (t : topSide 0 ((w : ℤ) - 1) (-1) h)
    (hf : f ∈ faceBox w h), ConnectedWithin 2 η (faceBox w h) ⟨b, b.2.1⟩ ⟨f, hf⟩ ∧
      ConnectedWithin 2 η (faceBox w h) ⟨f, hf⟩ ⟨t, t.2.1⟩

-- With only the cut edges open on the face lattice, take a vertical crossing. Restoring any
-- cut edge on the primal lattice creates a horizontal crossing, so the chosen face crossing
-- must traverse that edge’s dual. In particular it visits each face incident to the frontier.
private lemma frontier_spans {w h : ℕ} {η : Ω} {A : Set (Site 2)}
    (ha : sideCluster (board w h) (start w h) (unface η) = A)
    (hn : ¬ HorizontalCrossing (unface η) 0 w 0 h)
    {u v f : Site 2} (hu : u ∈ farRegion w h A) (hv : v ∈ board w h) (hv' : v ∉ farRegion w h A)
    (he : (hypercubicLattice 2).Adj u v) (hf : f ∈ fci_faceEdgeEquiv.symm s(u, v)) :
    onSpanning η w h f := by
  let κ := cutConfig (board w h) (farRegion w h A)
  let e := s(u, v)
  have sides := far_sides ha hn
  obtain ⟨b, t, ⟨P⟩⟩ := (alternative κ w h).resolve_left (cut_blocks sides.1 sides.2)
  have hm : ∃ z ∈ P.support, (z : Site 2) = f := by
    by_contra! hm
    apply excl (crossing_restore ha hu hv hv' he)
    refine ⟨b, t, ⟨P.transfer _ ?_⟩⟩
    intro d hd
    induction d using Sym2.inductionOn with
    | _ x y =>
      have hstep := P.adj_of_mem_edges hd
      have hne : fci_faceEdgeEquiv s(x.val, y.val) ≠ e := by
        intro hEq
        have hid := congrArg fci_faceEdgeEquiv.symm hEq
        rw [Equiv.symm_apply_apply] at hid
        rcases Sym2.mem_iff.mp (hid.symm ▸ hf : f ∈ s(x.val, y.val)) with heq | heq
        · exact hm _ (P.fst_mem_support_of_mem_edges hd) heq.symm
        · exact hm _ (P.snd_mem_support_of_mem_edges hd) heq.symm
      refine ⟨hstep.1, ?_⟩
      change (!setOpen e κ (fci_faceEdgeEquiv s(x.val, y.val))) = true
      rw [setOpen_of_ne hne]; exact hstep.2
  obtain ⟨z, hz, rfl⟩ := hm
  have leG : openSubgraphInduce 2 (fci_faceDualConfig κ) (faceBox w h) ≤
      openSubgraphInduce 2 η (faceBox w h) := by
    intro x y hxy
    obtain ⟨hadj, hop⟩ := hxy
    change (hypercubicLattice 2).Adj x.val y.val at hadj
    have hopen : κ (fci_faceEdgeEquiv s(x.val, y.val)) = false := (Bool.not_eq_true' _).mp hop
    have g : isCutEdge (board w h) (farRegion w h A) (fci_faceEdgeEquiv s(x.val, y.val)) := by
      simpa [κ, cutConfig] using hopen
    obtain ⟨a, haC, b, hbS, hbC, heq⟩ := g
    have hopen' : unface η s(a, b) = false := by
      cases hval : unface η s(a, b) with
      | false => rfl
      | true =>
        have hlat : (hypercubicLattice 2).Adj a b := by
          have hs := fci_faceEdgeEquiv_mk_of_adj hadj
          obtain ⟨p, q, hpq, hpqa⟩ := sharedPrimalEdge_isLatticeEdge hadj
          rwa [← SimpleGraph.mem_edgeSet, ← hpq, ← hs, heq, SimpleGraph.mem_edgeSet] at hpqa
        exact False.elim (hbC ((open_agrees ha (far_sub haC).1 hbS ⟨hlat, hval⟩).mp haC))
    refine ⟨hadj, ?_⟩
    rw [← heq] at hopen'
    simpa [unface] using hopen'
  exact ⟨b, t, z.2, (P.reachable_of_mem_support P.start_mem_support hz).mono leG,
    (P.reachable_of_mem_support hz P.end_mem_support).mono leG⟩

/-! ## Reflection of the region across the middle row -/

-- The small square has side n + 1. Its bottom face row is indexed by -1. The square of
-- twice the size contains its reflection across this row.
private abbrev small (n : ℕ) := faceBox (n + 2) n

private abbrev big (n : ℕ) := rect 0 (2 * ((n : ℤ) + 1)) (-2 - n) n

private abbrev farSide (n : ℕ) := rightSide 0 (2 * ((n : ℤ) + 1)) (-2 - n) n

private def mirror (f : Site 2) : Site 2 := ![f 0,-2 - f 1]

private def mirCorner (u : Site 2) : Site 2 := ![u 0,-1 - u 1]

private def corner (f u : Site 2) := f 0 ≤ u 0 ∧ u 0 ≤ f 0 + 1 ∧ f 1 ≤ u 1 ∧ u 1 ≤ f 1 + 1

-- Fold the lower half of the doubled square across the middle row. Map exterior corners at the
-- top and bottom to the nearest board row, and those beyond the board to its right side.
private def snap (n : ℕ) (u : Site 2) : Site 2 :=
    ![min ((n : ℤ) + 2) (u 0), min n (max (u 1) (-1 - u 1))]

private def pureFar (n : ℕ) (C : Set (Site 2)) (f : Site 2) := ∀ u, corner f u → snap n u ∈ C

@[local simp] private lemma mirror_mirror (f : Site 2) : mirror (mirror f) = f := by
  ext i; fin_cases i <;> simp [mirror]

private lemma corner_mir (f u : Site 2) : corner (mirror f) (mirCorner u) ↔ corner f u := by
  simp only [corner, mirror, mirCorner, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

private lemma snap_mir (n : ℕ) (u : Site 2) : snap n (mirCorner u) = snap n u := by
  ext i; fin_cases i <;> simp [snap, mirCorner, max_comm]

private lemma pure_mir (n : ℕ) (C : Set (Site 2)) (f : Site 2) :
    pureFar n C (mirror f) ↔ pureFar n C f := by
  have st (v : Site 2) (hv : pureFar n C (mirror v)) : pureFar n C v := fun u hu => by
    simpa only [snap_mir] using hv _ ((corner_mir _ _).mpr hu)
  exact ⟨st f, fun h => st _ (by simpa using h)⟩

private lemma mirror_big {n : ℕ} {f : Site 2} : mirror f ∈ big n ↔ f ∈ big n := by
  simp only [mem_rect, mirror, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

private lemma mirror_adj {f g : Site 2} : (hypercubicLattice 2).Adj (mirror f) (mirror g) ↔
    (hypercubicLattice 2).Adj f g := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, mirror, Matrix.cons_val_zero,
    Matrix.cons_val_one]; omega

private lemma common_corner {f g : Site 2} (he : (hypercubicLattice 2).Adj f g) :
    ∃ u, corner f u ∧ corner g u := by
  refine ⟨![max (f 0) (g 0), max (f 1) (g 1)], ?_⟩
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at he
  simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

private lemma faceEdgeH (x y : ℤ) :
    fci_faceEdgeEquiv.symm s(![x, y], ![x + 1, y]) = s(![x, y - 1], ![x, y]) := by
  apply fci_faceEdgeEquiv.injective
  rw [Equiv.apply_symm_apply]
  have s := (fci_faceEdgeEquiv_mk_of_adj (latAdj_top x (y - 1))).trans (sharedPrimalEdge_top ..)
  simpa [faceCorner01, faceCorner11] using s.symm

private lemma faceEdgeV (x y : ℤ) :
    fci_faceEdgeEquiv.symm s(![x, y], ![x, y + 1]) = s(![x - 1, y], ![x, y]) := by
  apply fci_faceEdgeEquiv.injective
  rw [Equiv.apply_symm_apply]
  have s := (fci_faceEdgeEquiv_mk_of_adj (latAdj_right (x - 1) y)).trans (sharedPrimalEdge_right ..)
  simpa [faceCorner10, faceCorner11] using s.symm

private lemma mem_snap_board {n : ℕ} {f u : Site 2} (hf : f ∈ big n) (hc : corner f u) :
    snap n u ∈ board (n + 2) n := by
  rw [mem_rect] at hf ⊢
  simp only [corner] at hc
  simp only [snap, Nat.cast_add, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

private lemma pure_right {n : ℕ} {C : Set (Site 2)} (hr : finish (n + 2) n ⊆ C) {f : Site 2}
    (hf : f ∈ big n) (hx : (n : ℤ) + 2 ≤ f 0) : pureFar n C f := by
  intro u hu
  apply hr
  refine ⟨mem_snap_board hf hu, ?_⟩
  simp only [snap, Nat.cast_add, Nat.cast_ofNat, Matrix.cons_val_zero]; have := hu.1; omega

private lemma not_pure_left {n : ℕ} {C : Set (Site 2)} (hl : Disjoint (start (n + 2) n) C)
    {f : Site 2} (hf : f ∈ big n) (hx : f 0 = 0) : ¬pureFar n C f := by
  intro hp
  have hc : corner f f := ⟨le_rfl, by omega, le_rfl, by omega⟩
  exact Set.disjoint_left.mp hl (show snap n f ∈ start (n + 2) n from
    ⟨mem_snap_board hf hc, by simp [snap, hx]; omega⟩) (hp f hc)

-- A face with both colours at its corners meets a cut edge. This remains true at an outer row,
-- where two corners have the same image on the board.
private lemma mixed_spans {n : ℕ} {η : Ω} {A : Set (Site 2)}
    (ha : sideCluster (board (n + 2) n) (start (n + 2) n) (unface η) = A)
    (hn : ¬ HorizontalCrossing (unface η) 0 (n + 2 : ℕ) 0 n) {f : Site 2} (hb : f ∈ big n)
    (hy : -1 ≤ f 1) (hc : ∃ u, corner f u ∧ snap n u ∈ farRegion (n + 2) n A)
    (hnp : ¬pureFar n (farRegion (n + 2) n A) f) : onSpanning η (n + 2) n f := by
  classical
  by_contra hmiss
  let C := farRegion (n + 2) n A
  have hr := (far_sides ha hn).2
  have hx : f 0 < (n : ℤ) + 2 := lt_of_not_ge fun h => hnp (pure_right hr hb h)
  obtain ⟨u, hu, huC⟩ := hc
  have vEq (x : Site 2) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hcut {p q : Site 2} (hp : p ∈ board (n + 2) n) (hq : q ∈ board (n + 2) n)
      (hadj : (hypercubicLattice 2).Adj p q)
          (hf : f ∈ fci_faceEdgeEquiv.symm s(p, q)) : p ∈ C ↔ q ∈ C := by
    constructor
    · intro h; by_contra h'; exact hmiss (frontier_spans ha hn h hq h' hadj hf)
    · intro h; by_contra h'
      exact hmiss (frontier_spans ha hn h hp h' hadj.symm (Sym2.eq_swap ▸ hf))
  let Y (y : ℤ) := min (n : ℤ) (max y (-1 - y))
  have eqH (y : ℤ) (h₀ : f 1 ≤ y) (h₁ : y ≤ f 1 + 1) :
      (![f 0, Y y] : Site 2) ∈ C ↔ (![f 0 + 1, Y y] : Site 2) ∈ C := by
    have hyb := hb.2.2.2
    have hxb := hb.1
    apply hcut (by simp [mem_rect, Y]; omega) (by simp [mem_rect, Y]; omega) (latAdj_right ..)
    rw [faceEdgeH, Sym2.mem_iff]; rw [vEq f]; simp [Y]; omega
  have eqV (x : ℤ) (h₀ : f 0 ≤ x) (h₁ : x ≤ f 0 + 1) :
      (![x, Y (f 1)] : Site 2) ∈ C ↔ (![x, Y (f 1 + 1)] : Site 2) ∈ C := by
    have hyb := hb.2.2.2
    have hxb := hb.1
    by_cases heq : Y (f 1) = Y (f 1 + 1)
    · rw [heq]
    have hy₀ : Y (f 1) = f 1 := by dsimp [Y] at *; omega
    have hy₁ : Y (f 1 + 1) = f 1 + 1 := by dsimp [Y] at *; omega
    rw [hy₀, hy₁]
    apply hcut (by simp [mem_rect]; dsimp [Y] at heq; omega)
      (by simp [mem_rect]; dsimp [Y] at heq; omega) (latAdj_top ..)
    rw [faceEdgeV, Sym2.mem_iff]; rw [vEq f]; simp; omega
  have uniform (z : Site 2) (hz : corner f z) : snap n z ∈ C ↔ (![f 0, Y (f 1)] : Site 2) ∈ C := by
    have hz0 := hz.1; have hz1 := hz.2.1; have hz2 := hz.2.2.1; have hz3 := hz.2.2.2
    change (![min ((n : ℤ) + 2) (z 0), Y (z 1)] : Site 2) ∈ C ↔ _
    rw [min_eq_right (by omega)]
    rcases (show z 0 = f 0 ∨ z 0 = f 0 + 1 by omega) with h | h <;> rw [h]
    · rcases (show z 1 = f 1 ∨ z 1 = f 1 + 1 by omega) with h | h <;> rw [h]
      exact (eqV _ le_rfl (by omega)).symm
    · exact (eqH _ hz2 hz3).symm.trans (by
        rcases (show z 1 = f 1 ∨ z 1 = f 1 + 1 by omega) with h | h <;> rw [h]
        exact (eqV _ le_rfl (by omega)).symm)
  exact hnp (fun z hz => (uniform z hz).mpr ((uniform u hu).mp huC))

private lemma corner_shared {f g : Site 2} (h : (hypercubicLattice 2).Adj f g)
    {x : Site 2} (hx : x ∈ sharedPrimalEdge f g) : corner f x := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h
  unfold sharedPrimalEdge at hx
  split at hx <;> rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega

private lemma snap_fixed {n : ℕ} {u : Site 2} (hu : u ∈ board (n + 2) n) : snap n u = u := by
  rw [mem_rect] at hu
  ext i; fin_cases i <;> simp [snap] <;> omega

private lemma pure_not_touched {n : ℕ} {A : Finset (Site 2)} (hA : (A : Set _) ⊆ board (n + 2) n)
    {f g : Site 2} (h : (hypercubicLattice 2).Adj f g) (hf : pureFar n (farRegion (n + 2) n A) f) :
    s(f, g) ∉ touched (rect_finite 0 (n + 2 : ℕ) 0 n).toFinset A := by
  intro he
  obtain ⟨e, he, eq⟩ := Finset.mem_image.mp he
  obtain ⟨x, hx, y, _, rfl⟩ := mem_incidentWithinFinset.mp he
  have ee := congrArg fci_faceEdgeEquiv eq
  rw [Equiv.apply_symm_apply, fci_faceEdgeEquiv_mk_of_adj h] at ee
  have hcorner := corner_shared h (ee ▸ Sym2.mem_mk_left x y)
  have hC := hf x hcorner
  rw [snap_fixed (hA hx)] at hC
  exact (far_sub hC).2 hx

/-! ## Connections using unexamined edges -/

private def pull (τ : Site 2 ≃ Site 2) (η : Ω) : Ω := fun e => η (e.map τ)

private lemma pull_pres (τ : Site 2 ≃ Site 2) :
    MeasurePreserving (pull τ) halfMeasure halfMeasure := by
  let σ := (sym2Congr τ).symm
  have h : pull τ = Equiv.piCongrLeft (fun _ : Sym2 (Site 2) => Bool) σ := by
    funext η e
    simp only [pull, Equiv.piCongrLeft_apply, eq_rec_constant, σ, Equiv.symm_symm]
    rfl
  rw [h]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) σ).measurable, ?_⟩
  exact Measure.infinitePi_map_piCongrLeft (fun _ => bernoulliMeasure _ _) σ

private def mirrorEquiv : Site 2 ≃ Site 2 := ⟨mirror, mirror, mirror_mirror, mirror_mirror⟩

private lemma conn_map {η θ : Ω} {S T : Set (Site 2)} (F : Site 2 → Site 2)
    (hs : ∀ z ∈ S, F z ∈ T) (he : ∀ u ∈ S, ∀ v ∈ S, (openSubgraph 2 η).Adj u v →
      (openSubgraph 2 θ).Adj (F u) (F v)) {x y : S} (hc : ConnectedWithin 2 η S x y) :
    ConnectedWithin 2 θ T ⟨F x, hs _ x.2⟩ ⟨F y, hs _ y.2⟩ := by
  let hom : openSubgraphInduce 2 η S →g openSubgraphInduce 2 θ T :=
    ⟨fun z => ⟨F z, hs _ z.2⟩, fun {u v} h => he u u.2 v v.2 h⟩
  exact hc.map hom

-- A step from a face entirely on the far side crosses no edge tested by the exploration.
private def safe (n : ℕ) (C : Set (Site 2)) : Finset (Sym2 (Site 2)) := by
  classical
  let E := edgesWithinFinset (rect_finite 0 (2 * ((n : ℤ) + 1)) (-2 - n) n).toFinset
  exact E.filter fun e =>
    e ∈ (hypercubicLattice 2).edgeSet ∧ ∃ z ∈ e, pureFar n C z

private lemma safe_iff {n C} {x y : Site 2} (hx : x ∈ big n) (hy : y ∈ big n)
    (he : (hypercubicLattice 2).Adj x y) :
    s(x, y) ∈ safe n C ↔ pureFar n C x ∨ pureFar n C y := by
  have hm : s(x, y) ∈ edgesWithinFinset (rect_finite 0 (2 * ((n : ℤ) + 1)) (-2 - n) n).toFinset :=
    mem_edgesWithinFinset.mpr ⟨x, (rect_finite ..).mem_toFinset.mpr hx,
      y, (rect_finite ..).mem_toFinset.mpr hy, rfl⟩
  simp only [safe, Finset.mem_filter, hm, SimpleGraph.mem_edgeSet, he, true_and, Sym2.mem_iff]
  constructor
  · rintro ⟨z, rfl | rfl, hz⟩
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hx | hy)
    · exact ⟨x, Or.inl rfl, hx⟩
    · exact ⟨y, Or.inr rfl, hy⟩

private lemma safe_disjoint {n} {A : Finset (Site 2)} (ha : (A : Set _) ⊆ board (n + 2) n) :
    Disjoint (touched (rect_finite 0 (n + 2 : ℕ) 0 n).toFinset A)
      (safe n (farRegion (n + 2) n A)) := by
  classical
  rw [Finset.disjoint_left]
  intro e ht hs
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨_, hxy, z, hz, hpure⟩ := Finset.mem_filter.mp hs
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact pure_not_touched ha hxy hpure ht
    · exact pure_not_touched ha (SimpleGraph.Adj.symm hxy) hpure (Sym2.eq_swap ▸ ht)

private lemma fill_restrict_le (η : Ω) (U : Finset (Sym2 (Site 2))) :
    ih_fill U (U.restrict η) ≤ η := by
  intro e
  by_cases h : e ∈ U <;> simp [ih_fill, h, Finset.restrict]

private def mix (n : ℕ) (C : Set (Site 2)) (f : Site 2) :=
    (∃ u, corner f u ∧ snap n u ∈ C) ∧ ¬pureFar n C f

private lemma mix_mir {n C f} (h : mix n C f) : mix n C (mirror f) := by
  obtain ⟨⟨u, hu, hC⟩, hp⟩ := h
  exact ⟨⟨mirCorner u, (corner_mir ..).mpr hu, by simpa only [snap_mir] using hC⟩,
    fun h => hp ((pure_mir ..).mp h)⟩

private def attach (n : ℕ) (C : Set (Site 2)) (hi : Bool) : Set Ω :=
  {η | ∃ (r : farSide n) (z : big n),
    mix n C z ∧ (if hi then -1 ≤ z.val 1 else z.val 1 ≤ -1) ∧
    ConnectedWithin 2 (ih_fill (safe n C) ((safe n C).restrict η)) (big n) ⟨r, r.2.1⟩ z}

private lemma attach_dep (n C hi) : StatMech.DependsOn (attach n C hi) (safe n C) := by
  intro η θ h
  have hh : (safe n C).restrict η = (safe n C).restrict θ :=
    funext fun e => (h e.val e.property).symm
  simp only [attach, Set.mem_ofPred_eq, hh]

private lemma attach_meas (n C hi) : MeasurableSet (attach n C hi) :=
  measurableSet_of_dependsOn (ih_indicator_dependsOn_of_event (attach_dep n C hi))

private lemma attach_flip {n C hi η} (h : η ∈ attach n C hi) :
    pull mirrorEquiv η ∈ attach n C (!hi) := by
  obtain ⟨r, z, hm, hsg, hconn⟩ := h
  have hr' : mirror r ∈ farSide n := ⟨mirror_big.mpr r.2.1, r.2.2⟩
  refine ⟨⟨mirror r, hr'⟩, ⟨mirror z, mirror_big.mpr z.2⟩, mix_mir hm, ?_,
    conn_map mirror (fun _ => mirror_big.mpr) ?_ hconn⟩
  · cases hi <;> simp [mirror] at hsg ⊢ <;> omega
  · intro x hx y hy he
    have hxy := he.1
    have hopen : ih_fill (safe n C) ((safe n C).restrict η) s(x, y) = true := he.2
    have hs : s(x, y) ∈ safe n C := by
      by_contra hn
      simp [ih_fill, hn] at hopen
    have hs' : s(mirror x, mirror y) ∈ safe n C :=
      (safe_iff (mirror_big.mpr hx) (mirror_big.mpr hy) (mirror_adj.mpr hxy)).mpr
      (by simpa only [pure_mir] using (safe_iff hx hy hxy).mp hs)
    refine ⟨mirror_adj.mpr hxy, ?_⟩
    rw [ih_fill, dite_eq_left hs']
    change η ((s(mirror x, mirror y)).map mirrorEquiv) = true
    rw [Sym2.map_mk]
    change η s(mirror (mirror x), mirror (mirror y)) = true
    rw [mirror_mirror, mirror_mirror]; simpa [ih_fill, hs] using hopen

private lemma attach_equiprob (n C) : Pr (attach n C false) = Pr (attach n C true) := by
  have h (b : Bool) : Pr (attach n C b) ≤ Pr (attach n C (!b)) := by
    have hs : attach n C b ⊆ pull mirrorEquiv ⁻¹' attach n C (!b) := fun _ => attach_flip
    exact (measureReal_mono (μ := halfMeasure) hs).trans_eq
      ((pull_pres mirrorEquiv).measureReal_preimage (attach_meas ..).nullMeasurableSet)
  exact le_antisymm (h false) (h true)

private lemma path_to_mixed {n C η} {x y : big n} (P : (openSubgraphInduce 2 η (big n)).Walk x y)
    (hx : pureFar n C x) (hy : ¬pureFar n C y) :
    ∃ z : big n, mix n C z ∧
      ConnectedWithin 2 (ih_fill (safe n C) ((safe n C).restrict η)) (big n) x z := by
  induction P with
  | nil => contradiction
  | @cons a b c h P ih =>
    let U := safe n C
    have hab : (openSubgraphInduce 2 (ih_fill U (U.restrict η)) (big n)).Adj a b := by
      refine ⟨h.1, ?_⟩
      change ih_fill (safe n C) ((safe n C).restrict η) s(a.val, b.val) = true
      rw [ih_fill, dite_eq_left ((safe_iff a.2 b.2 h.1).mpr (Or.inl hx))]; exact h.2
    by_cases hb : pureFar n C b
    · obtain ⟨z, hm, hc⟩ := ih hb hy
      exact ⟨z, hm, hab.reachable.trans hc⟩
    · obtain ⟨u, hu, hv⟩ := common_corner h.1
      exact ⟨b, ⟨⟨u, hv, hx u hu⟩, hb⟩, hab.reachable⟩

private lemma attach_cover {n C} (hl : Disjoint (start (n + 2) n) C) (hr : finish (n + 2) n ⊆ C) :
    horizontalCrossingEvent 0 (2 * ((n : ℤ) + 1)) (-2 - n) n ⊆
      attach n C true ∪ attach n C false := by
  rintro η ⟨l, r, ⟨P⟩⟩
  have hx : (n : ℤ) + 2 ≤ r.val 0 := by rw [r.2.2]; omega
  obtain ⟨z, hm, hc⟩ := path_to_mixed P.reverse (pure_right hr r.2.1 hx)
    (not_pure_left hl l.2.1 l.2.2)
  rcases le_total (-1) (z.val 1) with h | h
  · exact Or.inl ⟨r, z, hm, h, hc⟩
  · exact Or.inr ⟨r, z, hm, h, hc⟩

private lemma htrans (a b c d : ℤ) :
    Pr (horizontalCrossingEvent a b c d) = Pr (horizontalCrossingEvent 0 (b - a) 0 (d - c)) := by
  simpa [sub_eq_add_neg] using (cti_horizontalCrossing_translation_invariant a b c d
    (![-a, -c] : Site 2)
    (measurableSet_horizontalCrossingEvent ..)).symm

private lemma hhalf {a b c d : ℤ} (hw : 0 ≤ b - a) (hh : 0 ≤ d - c) (hle : b - a ≤ d - c + 1) :
    (1 : ℝ) / 2 ≤ Pr (horizontalCrossingEvent a b c d) := by
  rw [htrans]
  simpa only [Int.toNat_of_nonneg hw, Int.toNat_of_nonneg hh] using
    width_le_succ (b - a).toNat (d - c).toNat (by omega)

private lemma vhalf {a b c d : ℤ} (hw : 0 ≤ b - a) (hh : 0 ≤ d - c) (hle : d - c ≤ b - a + 1) :
    (1 : ℝ) / 2 ≤ Pr (verticalCrossingEvent a b c d) := by
  exact (hhalf hh hw hle).trans_eq
    (crf_verticalCrossing_eq_horizontal_swap a b c d
      (measurableSet_horizontalCrossingEvent ..)).symm

private lemma attach_quarter {n C} (hl : Disjoint (start (n + 2) n) C) (hr : finish (n + 2) n ⊆ C) :
    (1 : ℝ) / 4 ≤ Pr (attach n C true) := by
  have h := (hhalf (b := 2 * ((n : ℤ) + 1)) (a := 0) (c := -2 - n) (d := n)
      (by omega) (by omega) (by omega)).trans
    (measureReal_mono (μ := halfMeasure) (attach_cover hl hr))
  have h' := h.trans (measureReal_union_le ..)
  change 1 / 2 ≤ Pr (attach n C true) + Pr (attach n C false) at h'
  rw [attach_equiprob] at h'
  linarith

/-! ## Summing over the explored region -/

open Function

private abbrev wide (n : ℕ) (a b : ℤ) := rect a b (-2 - n) n

private def hook (n : ℕ) (a b t : ℤ) : Set Ω := {η | ∃ (z r : wide n a b), r.val 0 = t ∧
  onSpanning η (n + 2) n z ∧ ConnectedWithin 2 η (wide n a b) r z}

private abbrev boardSites (n : ℕ) := (rect_finite 0 (n + 2 : ℕ) 0 n).toFinset

private abbrev NoncrossingRegion (n : ℕ) :=
    {A : (boardSites n).powerset // Disjoint (A.val : Set _) (finish (n + 2) n)}

private def part (n : ℕ) (A : NoncrossingRegion n) : Set Ω :=
    {η | sideCluster (board (n + 2) n) (start (n + 2) n)
    (unface η) = (A.val.val : Set _)}

private lemma noH_part {n A η} (hh : η ∈ part n A) :
    ¬ HorizontalCrossing (unface η) 0 (n + 2 : ℕ) 0 n := by
  rintro ⟨x, y, hxy⟩
  apply Set.disjoint_left.mp A.2 _ y.2
  rw [← (hh : sideCluster _ _ _ = _)]
  exact Set.mem_iUnion.mpr ⟨x, y.2.1, x.2.1, hxy⟩

private lemma support_A {n : ℕ} (A : NoncrossingRegion n) : (A.val.val : Set _) ⊆ board (n + 2) n :=
  fun _ h => (rect_finite ..).mem_toFinset.mp (Finset.mem_powerset.mp A.val.2 h)

private lemma cover_part (n : ℕ) :
    (⋃ A : NoncrossingRegion n, part n A) =
      verticalCrossingEvent 0 ((n + 2 : ℕ) - 1 : ℤ) (-1) n := by
  ext η
  constructor
  · intro hh
    obtain ⟨A, hh⟩ := Set.mem_iUnion.mp hh
    simpa only [mem_verticalCrossingEvent, face_unface] using
      (alternative (unface η) (n + 2) n).resolve_left (noH_part hh)
  · intro hv
    have hn : ¬ HorizontalCrossing (unface η) 0 (n + 2 : ℕ) 0 n :=
      fun h => excl h (by simpa only [mem_verticalCrossingEvent, face_unface] using hv)
    let K := sideCluster (board (n + 2) n) (start (n + 2) n) (unface η)
    have hK : K.Finite := (rect_finite ..).subset (sources_sub ..)
    have hsub : hK.toFinset ⊆ boardSites n :=
        fun _ h => (rect_finite ..).mem_toFinset.mpr (sources_sub _ _ _ (hK.mem_toFinset.mp h))
    have hd : Disjoint K (finish (n + 2) n) := by
      apply Set.disjoint_left.mpr
      rintro z hz hright
      obtain ⟨x, hz, _, hc⟩ := Set.mem_iUnion.mp hz
      exact hn ⟨x, ⟨z, hright⟩, hc⟩
    refine Set.mem_iUnion.mpr ⟨⟨⟨hK.toFinset, Finset.mem_powerset.mpr hsub⟩,
        by simpa only [hK.coe_toFinset] using hd⟩, ?_⟩
    exact hK.coe_toFinset.symm

private lemma part_dependsOn {n : ℕ} (A : NoncrossingRegion n) :
    StatMech.DependsOn (part n A) (touched (boardSites n) A.val.val) := by
  have hs : (boardSites n : Set _) = board (n + 2) n := (rect_finite ..).coe_toFinset
  simpa only [hs, part] using part_dep (boardSites n) A.val.val
    (start (n + 2) n) (by rw [hs]; exact leftSide_subset)

private lemma part_disj (n : ℕ) : Pairwise (Disjoint on part n) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro η hi hj
  exact h (Subtype.ext (Subtype.ext (Finset.coe_injective
      ((hi : sideCluster _ _ _ = _).symm.trans hj))))

-- Partition the vertical crossing event by the explored region. In each part the reflected
-- connection has probability at least one quarter and uses independent bonds.
private lemma hook_eighth (n : ℕ) :
    (1 : ℝ) / 8 ≤ Pr (hook n 0 (2 * ((n : ℤ) + 1)) (2 * ((n : ℤ) + 1))) := by
  classical
  let X (i : NoncrossingRegion n) := attach n (farRegion (n + 2) n i.val.val) true
  let F (i : NoncrossingRegion n) := part n i ∩ X i
  let Goal := hook n 0 (2 * ((n : ℤ) + 1)) (2 * ((n : ℤ) + 1))
  have measP (i : NoncrossingRegion n) := measurableSet_of_dependsOn
      (ih_indicator_dependsOn_of_event (part_dependsOn i))
  have hpair := part_disj n
  have hFpair : Pairwise (Disjoint on F) :=
    fun i j h => (hpair h).mono inter_subset_left inter_subset_left
  have hFmeas (i : NoncrossingRegion n) : MeasurableSet (F i) := (measP i).inter (attach_meas ..)
  have hFlb (i : NoncrossingRegion n) : (1 : ℝ) / 4 * Pr (part n i) ≤ Pr (F i) := by
    by_cases hp : (part n i).Nonempty
    · obtain ⟨η, hη⟩ := hp
      have hf := indep_cylinder_inf (2⁻¹) half_le_one _ _ _ _ (safe_disjoint (support_A i))
        (ih_indicator_dependsOn_of_event (part_dependsOn i))
            (ih_indicator_dependsOn_of_event (attach_dep n (farRegion (n + 2) n i.val.val) true))
      have hs := far_sides (hη : sideCluster _ _ _ = _) (noH_part hη)
      exact ((mul_le_mul_of_nonneg_right (attach_quarter hs.1 hs.2) measureReal_nonneg).trans_eq
        (mul_comm ..)).trans_eq hf.symm
    · have he := Set.not_nonempty_iff_eq_empty.mp hp
      simp [F, he, Pr]
  have hFG : (⋃ i, F i) ⊆ Goal := by
    intro η hη
    obtain ⟨i, hp, r, z, hm, hy, hc⟩ := Set.mem_iUnion.mp hη
    exact ⟨z, ⟨r, r.2.1⟩, r.2.2, mixed_spans hp (noH_part hp) z.2 hy hm.1 hm.2,
      StatMech.TwoDim.connectedWithin_mono (fill_restrict_le η _) hc⟩
  have hvlb : (1 : ℝ) / 2 ≤ Pr (⋃ i, part n i) := by
    rw [cover_part]; exact vhalf (by omega) (by omega) (by omega)
  have hott : (1 : ℝ) / 4 * Pr (⋃ i, part n i) ≤ Pr Goal := by
    calc
      _ = ∑ i, 1 / 4 * Pr (part n i) := by
          rw [← Finset.mul_sum]
          congr 1
          exact measureReal_iUnion_fintype hpair measP
      _ ≤ ∑ i, Pr (F i) := Finset.sum_le_sum fun i _ => hFlb i
      _ = Pr (⋃ i, F i) := (measureReal_iUnion_fintype hFpair hFmeas).symm
      _ ≤ Pr Goal := measureReal_mono hFG
  linarith

/-! ## Gluing two connections and extending to all aspect ratios -/

private def flipX (n : ℕ) (p : Site 2) : Site 2 := ![(n : ℤ) + 1 - p 0, p 1]

@[local simp] private lemma flip_twice n p : flipX n (flipX n p) = p := by
  ext i; fin_cases i <;> simp [flipX]

private def flipE (n : ℕ) : Site 2 ≃ Site 2 := ⟨flipX n, flipX n, flip_twice n, flip_twice n⟩

private lemma flip_step n {η : Ω} {u v : Site 2} (h : (openSubgraph 2 η).Adj u v) :
    (openSubgraph 2 (pull (flipE n) η)).Adj (flipX n u) (flipX n v) := by
  rcases h with ⟨hh, hv⟩
  constructor
  · rw [hypercubicLattice_adj, Fin.sum_univ_two] at hh ⊢
    simp only [flipX, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · change η ((s(flipX n u, flipX n v)).map (flipE n)) = true
    rw [Sym2.map_mk]; simpa [flipE] using hv

private abbrev rightHook (n : ℕ) := hook n 0 (2 * ((n : ℤ) + 1)) (2 * ((n : ℤ) + 1))

private abbrev leftHook (n : ℕ) := hook n (-((n : ℤ) + 1)) ((n : ℤ) + 1) (-((n : ℤ) + 1))

private lemma map_hook {n η} (h : η ∈ rightHook n) : pull (flipE n) η ∈ leftHook n := by
  obtain ⟨z, r, hr, ⟨b, t, hz, hb, ht⟩, hc⟩ := h
  have fs (u : Site 2) (hu : u ∈ small n) : flipX n u ∈ small n := by
    simp only [small, faceBox, mem_rect, Nat.cast_add, Nat.cast_ofNat,
      flipX, Matrix.cons_val_zero, Matrix.cons_val_one] at hu ⊢; omega
  have fw (u : Site 2) (hu : u ∈ big n) : flipX n u ∈ wide n (-((n : ℤ) + 1)) ((n : ℤ) + 1) := by
    simp only [big, wide, mem_rect, flipX, Matrix.cons_val_zero, Matrix.cons_val_one] at hu ⊢; omega
  refine ⟨⟨_, fw _ z.2⟩, ⟨_, fw _ r.2⟩, by change (n : ℤ) + 1 - r.val 0 = _; omega, ?_,
    conn_map _ fw (fun _ _ _ _ => flip_step n) hc⟩
  exact ⟨⟨flipX n b, fs _ b.2.1, b.2.2⟩, ⟨flipX n t, fs _ t.2.1, t.2.2⟩, fs _ hz,
    conn_map _ fs (fun _ _ _ _ => flip_step n) hb, conn_map _ fs (fun _ _ _ _ => flip_step n) ht⟩

private def hookF (n : ℕ) (a b : ℤ) :=
  edgesWithinFinset (rect_finite a b (-2 - n) n).toFinset ∪
    edgesWithinFinset (rect_finite 0 ((n + 2 : ℕ) - 1 : ℤ) (-1) n).toFinset

private lemma hook_dep (n a b t) : StatMech.DependsOn (hook n a b t) (hookF n a b) := by
  intro η θ h
  have hW := inducedGraph_congr (a := a) (b := b) (c := -2 - n) (d := n)
    (fun e he => h e (Finset.mem_union_left _ he))
  have hS := inducedGraph_congr (a := 0) (b := ((n + 2 : ℕ) - 1 : ℤ)) (c := -1) (d := n)
    (fun e he => h e (Finset.mem_union_right _ he))
  simp only [hook, Set.mem_ofPred_eq, onSpanning, wide, faceBox, ConnectedWithin, hW, hS]

private lemma hook_inc (n a b t) : IsIncreasing (hook n a b t) := by
  intro η θ h
  rintro ⟨z, r, hr, ⟨b, t, hz, hb, ht⟩, hc⟩
  exact ⟨z, r, hr, ⟨b, t, hz, TwoDim.connectedWithin_mono h hb, TwoDim.connectedWithin_mono h ht⟩,
    TwoDim.connectedWithin_mono h hc⟩

private lemma left_eighth n : (1 : ℝ) / 8 ≤ Pr (leftHook n) := by
  have hs : rightHook n ⊆ pull (flipE n) ⁻¹' leftHook n := fun _ => map_hook
  have hm := measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (hook_dep n (-((n : ℤ) + 1)) ((n : ℤ) + 1) (-((n : ℤ) + 1))))
  exact (hook_eighth n).trans ((measureReal_mono (μ := halfMeasure) hs).trans_eq
    ((pull_pres _).measureReal_preimage hm.nullMeasurableSet))

private lemma span_connects {n η}
    {x : leftSide 0 ((n + 2 : ℕ) - 1 : ℤ) (-1) n}
    {y : rightSide 0 ((n + 2 : ℕ) - 1 : ℤ) (-1) n}
    (hH : ConnectedWithin 2 η (small n) ⟨x, x.2.1⟩ ⟨y, y.2.1⟩) {z : Site 2}
      (h : onSpanning η (n + 2) n z) :
    ∃ hz : z ∈ small n, ConnectedWithin 2 η (small n) ⟨x, x.2.1⟩ ⟨z, hz⟩ := by
  obtain ⟨b, t, hz, hbz, hzt⟩ := h
  have hpos : (0 : ℤ) < (n + 2 : ℕ) - 1 := by omega
  have hsep := crossingSeparatesH_of_crossingArcSides η 0 ((n + 2 : ℕ) - 1 : ℤ)
      0 ((n + 2 : ℕ) - 1 : ℤ) (-1) n
      (jec_crossingArcSides η hpos (by omega))
  obtain ⟨_, _, _, hx, hb⟩ := hvMeet_of_crossingSeparatesH η _ _ _ _ _ _ hsep
    le_rfl hpos.le le_rfl x y hH b t (hbz.trans hzt)
  exact ⟨hz, hx.trans (hb.symm.trans hbz)⟩

-- A horizontal crossing of the common square joins the two vertical crossing clusters.
private lemma glue_hooks {n} :
    leftHook n ∩ rightHook n ∩ horizontalCrossingEvent 0 ((n + 2 : ℕ) - 1 : ℤ) (-1) n ⊆
    horizontalCrossingEvent (-((n : ℤ) + 1)) (2 * ((n : ℤ) + 1)) (-2 - n) n := by
  rintro η ⟨⟨⟨z, r, hr, hs, hc⟩, ⟨z', r', hr', hs', hc'⟩⟩, ⟨x, y, hH⟩⟩
  let T := wide n (-((n : ℤ) + 1)) (2 * ((n : ℤ) + 1))
  have hL : wide n (-((n : ℤ) + 1)) ((n : ℤ) + 1) ⊆ T := by intro u hu; rw [mem_rect] at hu ⊢; omega
  have hR : big n ⊆ T := by intro u hu; rw [mem_rect] at hu ⊢; omega
  have hS : small n ⊆ T := by intro u hu; rw [mem_rect] at hu ⊢; omega
  obtain ⟨hz, hxz⟩ := span_connects hH hs
  obtain ⟨hz', hxz'⟩ := span_connects hH hs'
  refine ⟨⟨r, hL r.2, hr⟩, ⟨r', hR r'.2, hr'⟩, ?_⟩
  exact (connectedWithin_mono_set η hL hc).trans
      ((connectedWithin_mono_set η hS (hxz.symm.trans hxz')).trans
      (connectedWithin_mono_set η hR hc').symm)

private lemma three_two (m : ℕ) (hm : 0 < m) :
    (1 : ℝ) / 128 ≤ Pr (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let w : ℤ := (n + 2 : ℕ) - 1
  let m : ℤ := (n : ℤ) + 1
  have hs : (1 : ℝ) / 2 ≤ Pr (horizontalCrossingEvent 0 w (-1) n) :=
    hhalf (by dsimp [w]; omega) (by omega) (by dsimp [w]; omega)
  have hprod := product3 (hook_dep n (-m) m (-m)) (hook_dep n 0 (2 * m) (2 * m))
    (crossing_dep 0 w (-1) n).1
    (hook_inc ..) (hook_inc ..)
      (RSW.Strip.horizontalCrossingEvent_isIncreasing ..) (glue_hooks (n := n))
  have hbound := (mul_le_mul
      (mul_le_mul (left_eighth n) (hook_eighth n) (by norm_num) measureReal_nonneg) hs (by norm_num)
      (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans hprod
  norm_num1 at hbound
  have eq := htrans (-m) (2 * m) (-2 - n) n
  rw [show 2 * m - -m = 3 * (n + 1 : ℕ) by dsimp [m]; ring,
    show (n : ℤ) - (-2 - n) = 2 * (n + 1 : ℕ) by push_cast; ring] at eq
  exact hbound.trans_eq eq

private lemma half_double_even (m : ℕ) (hm : 0 < m) :
    (1 : ℝ) / 32768 ≤ Pr (horizontalCrossingEvent 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
  have h₁ := three_two m hm
  have h₂ : (1 : ℝ) / 128 ≤ Pr (horizontalCrossingEvent m (4 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
    rw [htrans]; simpa only [sub_zero, show 4 * (m : ℤ) - m = 3 * m by ring] using h₁
  have hV : (1 : ℝ) / 2 ≤ Pr (verticalCrossingEvent m (3 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
    vhalf (by omega) (by omega) (by omega)
  have hglue := stripProduct (a := 0) (m := (m : ℤ)) (m' := 3 * m)
    (b := 4 * m) (c := 0) (d := 2 * m)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (by norm_num : (1 : ℝ) / 32768 = 1 / 128 * (1 / 2) * (1 / 128)) ▸
    ((mul_le_mul (mul_le_mul h₁ hV (by norm_num) measureReal_nonneg)
    h₂ (by norm_num) (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans hglue)

private lemma height_mono {a b c d e : ℤ} (h : d ≤ e) :
    Pr (horizontalCrossingEvent a b c d) ≤ Pr (horizontalCrossingEvent a b c e) := by
  apply measureReal_mono (μ := halfMeasure) _ (measure_ne_top _ _)
  rintro η ⟨x, y, hxy⟩
  have hs : rect a b c d ⊆ rect a b c e := fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.trans h⟩
  exact ⟨⟨x, hs x.2.1, x.2.2⟩, ⟨y, hs y.2.1, y.2.2⟩, connectedWithin_mono_set η hs hxy⟩

/-- **Russo–Seymour–Welsh theorem** (lower bound) for critical bond percolation on `ℤ²`: for
every `α > 0` there is `c > 0` with `ℙ_{1/2}(open left–right crossing of [0, ⌊αn⌋] × [0, n]) ≥ c`
for every `n`.

Source: L. Russo, *A note on percolation*, Z. Wahrsch. Verw. Gebiete 43 (1978); P. D. Seymour and
D. J. A. Welsh, *Percolation probabilities on the square lattice*, Ann. Discrete Math. 3 (1978);
G. Grimmett, *Percolation*, 2nd ed. (1999), §11.7. -/
public theorem rsw_box_crossing_lower :
    P5 (fun _ => criticalBondMeasure.real) := by
  suffices h : P5 (fun _ => halfMeasure.real) by
    simpa only [criticalBondMeasure, halfMeasure, one_div] using h
  -- A box of height n can contain one of even height 2⌊n/2⌋. At that smaller height,
  -- three times the height is wide enough to cover the desired double width.
  let g : ℝ := 1 / 32768
  apply p5_of_double (γ := g * (g * g) ^ 2) (by dsimp [g]; norm_num)
  intro n hn
  by_cases h1 : n = 1
  · subst n
    have h := almostSquare 1
    exact (show g * (g * g)^2 ≤ (1:ℝ) / 2 by norm_num [g]).trans (by norm_num at h ⊢; exact h)
  · let m := n/2
    have hm : 0 < m := by dsimp [m]; omega
    have hd : g ≤ Pr (horizontalCrossingEvent 0 (2*(2*(m:ℤ))) 0 (2*m)) := by
      simpa only [show 2*(2*(m:ℤ))=4*m by ring] using half_double_even m hm
    have h₃ := integerRectangles (show 0 < g by dsimp [g]; norm_num) (by omega) hd 2
    exact (h₃.trans (bxa_horizontalCrossing_real_mono_width (a := 2 * (n : ℤ)) (by omega)
      (by dsimp [m]; omega))).trans
      (height_mono (by dsimp [m]; omega))

end

end MathlibExt.Probability.Percolation.RSWCriticalBondWanted
