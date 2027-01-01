/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Path
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Induced length metric and length spaces

This module defines the induced length metric on a pseudoemetric space and the
property of being a length space.

Given `x y : X`, `Metric.inducedLengthEdist x y` is the infimum of the lengths
of all paths from `x` to `y`, where the length of a path is Mathlib's
`eVariationOn`. It takes the value `⊤` when no path joins `x` to `y`. For a
subset `A` with the inherited metric, the length metric of `A` is
`inducedLengthEdist` on the subtype `A`.

## Main definitions

* `Metric.inducedLengthEdist`: the induced length metric.
* `Metric.IsLengthSpace`: the property that the induced length metric agrees
  with `edist`.

## Main results

* `Metric.edist_le_inducedLengthEdist`: the distance is at most the induced
  length distance.
* `Metric.inducedLengthEdist_le_eVariationOn`: the induced length distance is
  at most the length of any joining path.
* `Metric.inducedLengthEdist_self`: the induced length distance from a point
  to itself is `0`.
* `Metric.inducedLengthEdist_comm`: symmetry of the induced length metric.
* `Metric.inducedLengthEdist_eq_top_of_isEmpty`: the induced length distance
  is `⊤` when there is no path.
* `Metric.isLengthSpace_iff_le`: `X` is a length space iff the induced length
  metric is everywhere at most `edist`.
* `Path.eVariationOn_trans_le`: the length of a concatenation is at most the
  sum of the lengths of the two pieces.
* `Metric.inducedLengthEdist_triangle`: the triangle inequality for the
  induced length metric.

## References

* AKP, *Alexandrov geometry: foundations*, AMS GSM 236, 2024
  (arXiv:1903.08539v6), Section "Length spaces".
-/

@[expose] public section

open scoped ENNReal unitInterval

noncomputable section

/-- A concatenation is no longer than its two pieces together. -/
theorem Path.eVariationOn_trans_le {X : Type*} [PseudoEMetricSpace X] {x y z : X}
    (γ : Path x y) (δ : Path y z) :
    eVariationOn (⇑(γ.trans δ)) Set.univ ≤
      eVariationOn (⇑γ) Set.univ + eVariationOn (⇑δ) Set.univ := by
  let b : ↥I := ⟨1 / 2, by norm_num⟩
  have hsplit := eVariationOn.union (⇑(γ.trans δ)) (x := b) isGreatest_Iic isLeast_Ici
  rw [Set.Iic_union_Ici] at hsplit
  rw [hsplit]
  have bound {u v : X} (p : Path u v) {s : Set ↥I} {f : ↥I → ℝ} (hf : Monotone f)
      (h : ∀ t ∈ s, (γ.trans δ).extend t = p.extend (f t)) :
      eVariationOn (⇑(γ.trans δ)) s ≤ eVariationOn (⇑p) Set.univ := by
    have heq : Set.EqOn (⇑(γ.trans δ)) (⇑p.extend ∘ f) s :=
      fun t ht ↦ ((γ.trans δ).extend_extends' t).symm.trans (h t ht)
    rw [eVariationOn.eq_of_eqOn heq]
    exact eVariationOn.comp_le_of_monotoneOn p (Set.projIcc 0 1 zero_le_one ∘ f)
      (((Set.monotone_projIcc zero_le_one).comp hf).monotoneOn _) (Set.mapsTo_univ _ _)
  have hdouble : Monotone (fun t : ↥I ↦ 2 * (t : ℝ)) :=
    (Subtype.mono_coe _).const_mul zero_le_two
  have hshift : Monotone (fun t : ↥I ↦ 2 * (t : ℝ) - 1) :=
    fun _ _ h ↦ sub_le_sub (hdouble h) le_rfl
  exact add_le_add
    (bound γ hdouble fun t ht ↦ Path.extend_trans_of_le_half γ δ ht)
    (bound δ hshift fun t ht ↦ Path.extend_trans_of_half_le γ δ ht)

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X]

/-- **Induced length distance.** For points `x` and `y` of a pseudo-extended-metric space `X`,
`inducedLengthEdist x y ∈ [0, ∞]` is the infimum, over all continuous paths `γ : [0, 1] → X` from
`x` to `y`, of the length of `γ`, defined as its total variation: the supremum over finite monotone
sequences of parameters of the sums of extended distances between consecutive points. This is the
induced length metric of Alexander, Kapovitch and Petrunin, *Alexandrov geometry: foundations* (AMS
GSM 236, 2024; arXiv:1903.08539v6, Section "Length spaces"). For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
def inducedLengthEdist (x y : X) : ℝ≥0∞ :=
  ⨅ γ : Path x y, eVariationOn (⇑γ) Set.univ

/-- `X` is a length space if the induced length metric agrees with `edist` for all
pairs; see AKP, *Alexandrov geometry: foundations*, AMS GSM 236, 2024
(arXiv:1903.08539v6), Section "Length spaces", Definition `def:length-space`. -/
def IsLengthSpace (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ x y : X, inducedLengthEdist x y = edist x y

/-- **The length distance dominates the distance.** For all points `x` and `y` of a
pseudo-extended-metric space, `edist x y ≤ inducedLengthEdist x y`: every path from `x` to `y` has
length at least the distance between its endpoints.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
theorem edist_le_inducedLengthEdist (x y : X) :
    edist x y ≤ inducedLengthEdist x y := by
  unfold inducedLengthEdist
  apply le_iInf
  intro γ
  have hle : edist (γ 0) (γ 1) ≤ eVariationOn (⇑γ) Set.univ :=
    eVariationOn.edist_le (⇑γ) (Set.mem_univ (0 : ↥I)) (Set.mem_univ (1 : ↥I))
  rw [Path.source γ, Path.target γ] at hle
  exact hle

/-- **The length distance is at most the length of any path.** For every path `γ` from `x` to `y` in
a pseudo-extended-metric space, `inducedLengthEdist x y` is at most the length (total variation) of
`γ`.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
theorem inducedLengthEdist_le_eVariationOn {x y : X} (γ : Path x y) :
    inducedLengthEdist x y ≤ eVariationOn γ Set.univ := by
  unfold inducedLengthEdist
  exact iInf_le _ γ

/-- **Length distance from a point to itself.** For every point `x` of a pseudo-extended-metric
space, `inducedLengthEdist x x = 0`.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
theorem inducedLengthEdist_self (x : X) : inducedLengthEdist x x = 0 := by
  have hsub : Set.Subsingleton (⇑(Path.refl x) '' Set.univ) := by
    intro a ha b hb
    obtain ⟨t₁, _, rfl⟩ := ha
    obtain ⟨t₂, _, rfl⟩ := hb
    simp [Path.refl_apply]
  have h0 : eVariationOn (⇑(Path.refl x)) Set.univ = 0 :=
    eVariationOn.constant_on hsub
  have hle : inducedLengthEdist x x ≤ 0 := by
    unfold inducedLengthEdist
    calc (⨅ γ : Path x x, eVariationOn (⇑γ) Set.univ)
        ≤ eVariationOn (⇑(Path.refl x)) Set.univ := iInf_le _ (Path.refl x)
      _ = 0 := h0
  exact le_antisymm hle bot_le

/-- **Symmetry of the induced length distance.** For all points `x` and `y` of a
pseudo-extended-metric space, `inducedLengthEdist x y = inducedLengthEdist y x`.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
theorem inducedLengthEdist_comm (x y : X) :
    inducedLengthEdist x y = inducedLengthEdist y x := by
  have hanti : AntitoneOn σ (Set.univ : Set ↥I) := by
    intro a _ b _ hab
    have hle : (a : ℝ) ≤ (b : ℝ) := Subtype.coe_le_coe.mpr hab
    have hle' : 1 - (b : ℝ) ≤ 1 - (a : ℝ) := sub_le_sub_left hle 1
    apply Subtype.coe_le_coe.mp
    simp only [unitInterval.coe_symm_eq]
    exact hle'
  have himg : σ '' (Set.univ : Set ↥I) = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ z, unitInterval.symm_symm z⟩⟩
  have hsymm : ∀ {a b : X} (γ : Path a b),
      eVariationOn (⇑(γ.symm)) Set.univ = eVariationOn (⇑γ) Set.univ := by
    intro a b γ
    have hfun : (⇑(γ.symm) : ↥I → X) = ⇑γ ∘ σ :=
      funext fun t ↦ Path.symm_apply γ t
    rw [hfun, eVariationOn.comp_eq_of_antitoneOn (⇑γ) σ hanti, himg]
  apply le_antisymm
  · unfold inducedLengthEdist
    apply le_iInf
    intro δ
    calc (⨅ γ : Path x y, eVariationOn (⇑γ) Set.univ)
        ≤ eVariationOn (⇑(δ.symm)) Set.univ := iInf_le _ (δ.symm)
      _ = eVariationOn (⇑δ) Set.univ := hsymm δ
  · unfold inducedLengthEdist
    apply le_iInf
    intro γ
    calc (⨅ δ : Path y x, eVariationOn (⇑δ) Set.univ)
        ≤ eVariationOn (⇑(γ.symm)) Set.univ := iInf_le _ (γ.symm)
      _ = eVariationOn (⇑γ) Set.univ := hsymm γ

/-- The infimum over an empty family of paths is `⊤`. -/
theorem inducedLengthEdist_eq_top_of_isEmpty {x y : X} (h : IsEmpty (Path x y)) :
    inducedLengthEdist x y = ⊤ := by
  unfold inducedLengthEdist
  apply le_antisymm le_top
  apply le_iInf
  intro γ
  exact (h.false γ).elim

/-- **Criterion for a length space.** A pseudo-extended-metric space `X` is a length space if and
only if `inducedLengthEdist x y ≤ edist x y` for all `x, y ∈ X`.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
theorem isLengthSpace_iff_le :
    IsLengthSpace X ↔ ∀ x y : X, inducedLengthEdist x y ≤ edist x y := by
  constructor
  · intro h x y
    exact (h x y).le
  · intro h x y
    exact le_antisymm (h x y) (edist_le_inducedLengthEdist x y)

/-- **Triangle inequality for the induced length distance.** For all points `x`, `y`, `z` of a
pseudo-extended-metric space,
`inducedLengthEdist x z ≤ inducedLengthEdist x y + inducedLengthEdist y z`.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`. -/
theorem inducedLengthEdist_triangle (x y z : X) :
    inducedLengthEdist x z ≤ inducedLengthEdist x y + inducedLengthEdist y z := by
  unfold inducedLengthEdist
  apply ENNReal.le_iInf_add_iInf
  intro γ δ
  calc (⨅ γ_ : Path x z, eVariationOn (⇑γ_) Set.univ)
      ≤ eVariationOn (⇑(γ.trans δ)) Set.univ := iInf_le _ _
    _ ≤ eVariationOn (⇑γ) Set.univ + eVariationOn (⇑δ) Set.univ :=
        Path.eVariationOn_trans_le γ δ

end Metric
