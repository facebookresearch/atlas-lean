/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.CutBoundaries
public import MathlibExt.Combinatorics.StanleyStembridge.HistorySum
public import MathlibExt.Combinatorics.StanleyStembridge.Cliques

/-!
# Parabolic graphs and their deterministic history

A parabolic cut is constant on each of its blocks, with value the first vertex of the block.
The graph is a disjoint union of cliques. Its positive-weight history records the position in
the current block; all other histories have zero weight.
-/

namespace StanleyStembridge.Hessenberg

variable {n : ℕ} {e : Hessenberg n}

/-- Block label of a vertex of a Hessenberg cut, viewed as a finite index. -/
@[expose] public def block (e : Hessenberg n) (i : Fin n) : Fin n :=
  ⟨e.cut i, (e.bound i).trans_lt i.isLt⟩

/-- Size of a cut fiber, zero if the indicated value is not attained. -/
@[expose] public def size (e : Hessenberg n) (k : Fin n) : ℕ := Fintype.card {i // e.block i = k}

/-- Inside a parabolic block every vertex has the same cut. -/
public theorem constant_window (h : e.Parabolic) {i j : Fin n} (hl : e.cut j ≤ i.val) (hr : i ≤ j) :
    e.cut i = e.cut j := by
  refine le_antisymm (e.mono hr) ?_
  simpa only [h j, value_val] using e.monotone_value hl

private theorem adj_blocks (h : e.Parabolic) {i j : Fin n} :
    e.graph.Adj i j ↔ e.block i = e.block j ∧ i ≠ j := by
  constructor
  · rintro (⟨hij, hl⟩ | ⟨hji, hl⟩)
    · exact ⟨Fin.ext (constant_window h hl hij.le), hij.ne⟩
    · exact ⟨Fin.ext (constant_window h hl hji.le).symm, hji.ne.symm⟩
  · rintro ⟨he, hn⟩
    have hh : e.cut i = e.cut j := congrArg Fin.val he
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact .inl ⟨hij, hh ▸ e.bound i⟩
    · exact .inr ⟨hji, hh ▸ e.bound j⟩

/-- The coloring polynomial of a parabolic graph is the product of the factorial-weighted
 elementary symmetric polynomials indexed by its nonempty blocks. -/
public theorem parabolic_poly (h : e.Parabolic) (K R : Type*) [Fintype K] [CommSemiring R] :
    poly K R e.graph = ∏ k : Fin n, (e.size k).factorial * MvPolynomial.esymm K R (e.size k) := by
  let B (k : Fin n) := {i : Fin n // e.block i = k}
  let iso : Sigma B ≃ Fin n := Equiv.sigmaFiberEquiv e.block
  let G := e.graph.comap iso
  have hb (x : Sigma B) : e.block (iso x) = x.1 := x.2.property
  have hadj (x y : Sigma B) : G.Adj x y ↔ x.1 = y.1 ∧ x ≠ y := by
    change e.graph.Adj (iso x) (iso y) ↔ _
    simp only [adj_blocks h, hb, ne_eq, iso.injective.eq_iff]
  exact (poly_eq_of_relabel K R (G := G) (H := e.graph) iso (fun _ _ => Iff.rfl)).symm.trans
    (disjoint_cliques_polynomial B K R G hadj)

/-- The zero-based column at each time in the canonical history of a parabolic cut. -/
@[expose] public def canonicalWord (e : Hessenberg n) (i : Fin n) : Fin n :=
  ⟨i.val - e.cut i, (Nat.sub_le ..).trans_lt i.isLt⟩

private theorem canonical_window (h : e.Parabolic) {w : Fin n → Fin n} (i : Fin n)
    (hw : ∀ j < i, w j = e.canonicalWord j) :
    History.segment (History.columns w) (e.cut i) i = Finset.range (i.val - e.cut i + 1) := by
  have hb := e.bound i
  ext c
  rw [History.mem_segment, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨j, hl, hr, rfl⟩)
    · omega
    · have he := constant_window h hl (show j ≤ i from hr.le)
      simp only [History.columns, hw j hr, canonicalWord, he]
      omega
  · intro hc
    by_cases h0 : c = 0
    · exact .inl h0
    let j : Fin n := ⟨e.cut i + c - 1, by omega⟩
    have hl : e.cut i ≤ j.val := by dsimp [j]; omega
    have hr : j < i := by change e.cut i + c - 1 < i.val; omega
    have he := constant_window h hl hr.le
    refine .inr ⟨j, hl, hr, ?_⟩
    simp only [History.columns, hw j hr, canonicalWord, he, j]; omega

/-- On a parabolic cut the canonical history has weight one and every other history has
weight zero. -/
public theorem parabolic_weight (h : e.Parabolic) (w : Fin n → Fin n) :
    History.weight e (History.columns w) = if w = e.canonicalWord then 1 else 0 := by
  classical
  by_cases he : w = e.canonicalWord
  · subst w
    simp only [↓reduceIte, History.weight, canonical_window h _ (fun _ _ => rfl), Maya.weight_range,
      History.columns, canonicalWord, Finset.prod_const_one]
  · have hex : ∃ i, w i ≠ e.canonicalWord i := not_forall.mp (mt funext he)
    obtain ⟨i, hi⟩ := hex
    let S := Finset.univ.filter fun j => w j ≠ e.canonicalWord j
    have hs (j) : j ∈ S ↔ w j ≠ e.canonicalWord j := by simp [S]
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S id ⟨i, (hs i).mpr hi⟩
    have hw (k) (hk : k < j) : w k = e.canonicalWord k :=
      Classical.byContradiction fun hn => hk.not_ge (hmin k ((hs k).mpr hn))
    simp only [he, ↓reduceIte, History.weight]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [canonical_window h j hw, Maya.weight_range]
    have hn : (w j).val ≠ j.val - e.cut j := Fin.val_ne_of_ne ((hs j).mp hj)
    simp [History.columns, hn]

/-- The terminal observation of the canonical word is the whole history sum at a parabolic cut. -/
public theorem parabolic_observe {A : Type*} [AddCommGroup A] [Module ℚ A] (h : e.Parabolic)
    (O : (Fin n → Fin n) → A) : History.observe e O = O e.canonicalWord := by
  classical
  simp [History.observe, parabolic_weight h, ite_smul]

end StanleyStembridge.Hessenberg
