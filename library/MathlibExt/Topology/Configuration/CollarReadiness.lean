/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Configuration.CollaredSimplex

/-!
# Readiness on the boundary of the ordered three-simplex

Budney and Gabai clip a point `(x, y, z)` of the ordered simplex `0 ≤ x ≤ y ≤ z ≤ 1` to the
intervals `U₁ = [j₀, j₁]`, `U₂ = [k₀, k₁]` and the point `a₃` (Definition 12.12), here
`unitInterval.OrderedSimplex.clipThree`. A point is ready for a map `γ` of the unit interval if
at every positive time the straight-line path from the point to its clipping evaluates under `γ`
to pairwise distinct points.

For a non-injective `γ`, readiness of the points of the boundary is the interval calculation in
Case 1 of the proof of Proposition 12.15. `injective_comp_lineMap_clipThree_of_mem_boundary`
proves it for a boundary point `(x, y, z)` from three conditions on the pairs `u < v` with
`γ u = γ v`: such a pair is blue–red (`u ∈ (j₀, j₁)`, `v ∈ (k₀, k₁)`) or has `v` in the green
region `v ≥ g₀`; a blue–red pair forces `k₁ < z < 1`; and a pair with `v ≥ g₀` forces `z ≤ k₂`
and `a₃ < v`, or `a₃ ≤ z`, `y ≤ k₂` and `v < a₃`, where `k₁ ≤ k₂ < g₀ ≤ a₃`. These conditions are
derived here from the steps of that
proof; checking them for the family of maps of the source (its support and shift properties) is
not done here.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021),
  Definition 12.12 and Proposition 12.15, https://arxiv.org/abs/1912.09029v3
-/

@[expose] public noncomputable section

open Function Set
open scoped unitInterval

namespace unitInterval

variable {a b c t : I}

lemma lineMap_le_of_le (ha : a ≤ c) (hb : b ≤ c) : lineMap a b t ≤ c :=
  (lineMap_mono ha hb).trans_eq (lineMap_self c t)

lemma le_lineMap_of_le (ha : c ≤ a) (hb : c ≤ b) : c ≤ lineMap a b t :=
  (lineMap_self c t).symm.trans_le (lineMap_mono ha hb)

namespace OrderedSimplex

variable {j₀ j₁ k₀ k₁ a₃ : I}

lemma clipThree_left_le_right (hj : j₀ ≤ j₁) (hk : k₀ ≤ k₁) :
    ∀ i, ![j₀, k₀, a₃] i ≤ ![j₁, k₁, a₃] i := by
  intro i
  fin_cases i <;> simp [hj, hk]

lemma clipThree_separated (hjk : j₁ < k₀) (hk : k₀ ≤ k₁) (hka : k₁ < a₃) :
    ∀ i j, i < j → ![j₁, k₁, a₃] i < ![j₀, k₀, a₃] j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | simpa using hjk
    | simpa using (hjk.trans_le hk).trans hka
    | simpa using hka

/-- The clipping of Budney and Gabai's Definition 12.12: the first coordinate is retracted onto
`[j₀, j₁]`, the second onto `[k₀, k₁]`, and the third is sent to `a₃`. -/
def clipThree (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁) (hka : k₁ < a₃) :
    C(OrderedSimplex 3, OrderedSimplex 3) :=
  clip ![j₀, k₀, a₃] ![j₁, k₁, a₃] (clipThree_left_le_right hj hk)
    (clipThree_separated hjk hk hka)

variable (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁) (hka : k₁ < a₃)

lemma clipThree_apply_zero (p : OrderedSimplex 3) :
    (clipThree hj hjk hk hka p).1 0 = projIcc j₀ j₁ hj (p.1 0) :=
  rfl

lemma clipThree_apply_one (p : OrderedSimplex 3) :
    (clipThree hj hjk hk hka p).1 1 = projIcc k₀ k₁ hk (p.1 1) :=
  rfl

lemma clipThree_apply_two (p : OrderedSimplex 3) : (clipThree hj hjk hk hka p).1 2 = a₃ := by
  have h := (projIcc a₃ a₃ le_rfl (p.1 2)).2
  exact le_antisymm h.2 h.1

/-- Budney and Gabai, Proposition 12.15, Case 1, interval calculation: under the three
conditions on the self-intersections of `γ` described in the module docstring, every point of
the boundary of the ordered three-simplex is ready for `γ`: at every positive time the
straight-line path from the point to its clipping evaluates under `γ` to pairwise distinct
points. The conditions are derived here from the steps of the source's proof. -/
theorem injective_comp_lineMap_clipThree_of_mem_boundary {M : Type*} {k₂ g₀ : I}
    (hk₂ : k₁ ≤ k₂) (hkg : k₂ < g₀) (hga : g₀ ≤ a₃) (γ : I → M) {p : OrderedSimplex 3}
    (hp : p ∈ boundary 3) {s : I} (hs : 0 < s)
    (hColored : ∀ x y, x < y → γ x = γ y → (x ∈ Ioo j₀ j₁ ∧ y ∈ Ioo k₀ k₁) ∨ g₀ ≤ y)
    (hBlueRed : ∀ x ∈ Ioo j₀ j₁, ∀ y ∈ Ioo k₀ k₁, γ x = γ y → k₁ < p.1 2 ∧ p.1 2 ≠ 1)
    (hGreen : ∀ x y, x < y → g₀ ≤ y → γ x = γ y →
      (p.1 2 ≤ k₂ ∧ a₃ < y) ∨ (a₃ ≤ p.1 2 ∧ p.1 1 ≤ k₂ ∧ y < a₃)) :
    Injective (γ ∘ (lineMap p (clipThree hj hjk hk hka p) s).1) := by
  set q := clipThree hj hjk hk hka p with hq
  set r := (lineMap p q s).1 with hr
  have hmono : StrictMono r :=
    strictMono_lineMap p q (strictMono_clip _ _ (clipThree_left_le_right hj hk)
      (clipThree_separated hjk hk hka) p.1) hs
  have hr0 : r 0 = unitInterval.lineMap (p.1 0) (projIcc j₀ j₁ hj (p.1 0)) s := rfl
  have hr1 : r 1 = unitInterval.lineMap (p.1 1) (projIcc k₀ k₁ hk (p.1 1)) s := rfl
  have hr2 : r 2 = unitInterval.lineMap (p.1 2) a₃ s := by
    rw [hr, coe_lineMap_apply, hq, clipThree_apply_two]
  have hq1 : (projIcc k₀ k₁ hk (p.1 1) : I) ≤ k₁ := (projIcc k₀ k₁ hk (p.1 1)).2.2
  have h01 : p.1 0 ≤ p.1 1 := p.2 (by decide)
  have h12 : p.1 1 ≤ p.1 2 := p.2 (by decide)
  have hka₂ : k₂ ≤ a₃ := hkg.le.trans hga
  -- the pairs `(i, j)` with `i < j` are `(0, 1)`, `(0, 2)` and `(1, 2)`
  have key : ∀ i j : Fin 3, i < j → γ (r i) ≠ γ (r j) := by
    intro i j hij he
    rcases hColored (r i) (r j) (hmono hij) he with ⟨hx, hy⟩ | hy
    · obtain ⟨hz, hz₁⟩ := hBlueRed _ hx _ hy he
      have hj1 : j = 1 := by
        fin_cases j
        · exact absurd hij (Fin.not_lt_zero _)
        · rfl
        · exact absurd hy.2 (not_lt.mpr (hr2 ▸ le_lineMap_of_le hz.le (hk₂.trans hka₂)))
      subst hj1
      have hi0 : i = 0 := by fin_cases i <;> first | rfl | exact absurd hij (by decide)
      subst hi0
      have hp0 : p.1 0 ∈ Ioo j₀ j₁ := by
        by_contra h
        exact lineMap_projIcc_notMem_Ioo hj h s (hr0 ▸ hx)
      have hp1 : p.1 1 ∈ Ioo k₀ k₁ := by
        by_contra h
        exact lineMap_projIcc_notMem_Ioo hk h s (hr1 ▸ hy)
      rcases (mem_boundary_three_iff p).mp hp with h | h | h | h
      · exact (j₀.2.1.trans_lt hp0.1).ne' (congrArg Subtype.val h)
      · exact (hp0.2.trans (hjk.trans hp1.1)).ne h
      · exact (hp1.2.trans hz).ne h
      · exact hz₁ h
    · rcases hGreen _ _ (hmono hij) hy he with ⟨hz, hy'⟩ | ⟨hz, hy₁, hy'⟩
      · refine hy'.not_ge ?_
        fin_cases j
        · exact absurd hij (Fin.not_lt_zero _)
        · exact hr1 ▸ lineMap_le_of_le (h12.trans (hz.trans hka₂)) (hq1.trans (hk₂.trans hka₂))
        · exact hr2 ▸ lineMap_le_of_le (hz.trans hka₂) le_rfl
      · fin_cases j
        · exact absurd hij (Fin.not_lt_zero _)
        · exact hkg.not_ge (hy.trans (hr1 ▸ lineMap_le_of_le hy₁ (hq1.trans hk₂)))
        · exact hy'.not_ge (hr2 ▸ le_lineMap_of_le hz le_rfl)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd he (key i j hij)
  · exact hij
  · exact absurd he.symm (key j i hij)

end OrderedSimplex

end unitInterval
