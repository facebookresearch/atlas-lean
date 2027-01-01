/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MarkedAutomorphisms
public import Mathlib.Order.Interval.Finset.Nat

/-! # A finite alphabet for modular weights on oriented edges -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

variable {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A)

/-- **Alphabet of neighbouring modular ratios.** For a degree bound $d$, the alphabet consists
of $a/b$ for positive integers $a,b\le d$.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def ratioAlphabet (d : ℕ) : Finset ℝ := by
  classical
  exact ((Finset.Icc 1 d) ×ˢ (Finset.Icc 1 d)).image fun q => (q.1 : ℝ) / q.2

omit [G.LocallyFinite] in
private theorem neighbor_suborbit {x y : V} (hxy : G.Adj x y) :
    suborbit (markedAut G m) x y ⊆ G.neighborSet x := by
  rw [suborbit_markedAut]
  rintro z ⟨e, hx, hy, _⟩
  change G.Adj x z
  simpa only [hx, hy] using e.map_rel_iff.mpr hxy

/-- **Bounded-degree edge weights.** For any marked locally finite graph with degrees bounded
by $d$, every modular ratio of an oriented edge belongs to the finite alphabet for $d$.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem modularRatio_mem_alphabet {d : ℕ} (hd : ∀ x, G.degree x ≤ d) {x y : V} (hxy : G.Adj x y) :
    modularRatio (markedAut G m) x y ∈ ratioAlphabet d := by
  classical
  have hbounds {a b : V} (hab : G.Adj a b) :
      (suborbit (markedAut G m) a b).ncard ∈ Finset.Icc 1 d := by
    have hsub := neighbor_suborbit G m hab
    have hN : (G.neighborSet a).Finite := Set.toFinite _
    have hfin := hN.subset hsub
    refine Finset.mem_Icc.mpr ⟨(Set.ncard_pos hfin).mpr ⟨b, MulAction.mem_orbit_self _⟩, ?_⟩
    exact (Set.ncard_le_ncard hsub hN).trans ((G.ncard_neighborSet a).trans_le (hd a))
  exact Finset.mem_image.mpr
    ⟨((suborbit (markedAut G m) y x).ncard, (suborbit (markedAut G m) x y).ncard),
    Finset.mem_product.mpr ⟨hbounds hxy.symm, hbounds hxy⟩, rfl⟩

/-- **Finite-valued modular edge marking.** On an ordered adjacent pair $(x,y)$ store its modular
ratio for the mark-preserving automorphism group, in the alphabet determined by the degree bound.
On all other ordered pairs store no label.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def modularEdgeMark {d : ℕ} (hd : ∀ x, G.degree x ≤ d) (x y : V) :
    Option {t // t ∈ ratioAlphabet d} := by
  classical
  exact if hxy : G.Adj x y then some ⟨_, modularRatio_mem_alphabet G m hd hxy⟩ else none

/-- **Transitivity of modular edge markings.** For a mark-transitive locally finite graph with
degrees bounded by $d$ the derived finite-alphabet modular edge marking is again transitive.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem markTransitive_modularEdgeMark {d : ℕ} (hd : ∀ x, G.degree x ≤ d)
    (ht : MarkTransitive G m) :
    MarkTransitive G (modularEdgeMark G m hd) := by
  classical
  intro u v
  obtain ⟨g, hg⟩ := exists_markedAut_smul G m ht u v
  let e := markedAutIso G m g
  refine ⟨e, hg, fun x y => ?_⟩
  by_cases hxy : G.Adj x y
  · have hxy' : G.Adj (e x) (e y) := e.map_rel_iff.mpr hxy
    simp only [modularEdgeMark, dite_eq_left hxy, dite_eq_left hxy', Option.some.injEq,
      Subtype.mk.injEq]
    exact (modularRatio_smul (markedAut G m) g x y).symm
  · have hxy' : ¬G.Adj (e x) (e y) := mt e.map_rel_iff.mp hxy
    simp only [modularEdgeMark, dite_eq_right hxy, dite_eq_right hxy']

attribute [inherit_doc modularEdgeMark] modularEdgeMark.eq_1

end MathlibExt.Probability.PercolationLocality
