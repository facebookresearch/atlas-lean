/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EuclideanLineCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# EUCLIDEAN LINE COVER belongs to NP

A certificate lists pairs of line equations `(ℓ₁, ℓ₂)`. When `a₁ b₂ ≠ a₂ b₁`, a pair specifies
the unique intersection point by Cramer's rule. Otherwise it specifies a rational point on `ℓ₁`
(`(c₁ / a₁, 0)` when `a₁ ≠ 0`, else `(0, c₁ / b₁)` when `b₁ ≠ 0`), or covers no line when
`(a₁, b₁) = (0, 0)`.

Given a well-formed instance with a cover by `K` points, assign each input line to one covering
point. At most `min(K, |L|)` points are used. A point assigned two distinct lines is their unique
intersection. A point assigned just one line `ℓ₁` can be replaced by the point given by `(ℓ₁, ℓ₁)`.
Thus a yes-instance has a short certificate using only pairs of input lines.

The verifier checks that the decoded input lines are non-degenerate and pairwise distinct as
point sets, that `K` is positive, that the certificate has at most `K` entries, and that they
cover every input line. It compares integer cross-products and determinants, so the tests do not
depend on the choice of natural numbers representing each signed coefficient.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover

open GeometricTravelingSalesman (toInt)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Cert := List (Line × Line)
private abbrev Coeff := ℤ × ℤ × ℤ

private abbrev coeffs (ℓ : Line) : Coeff :=
  (toInt ℓ.1, toInt ℓ.2.1, toInt ℓ.2.2)

private def validLine (ℓ : Coeff) : Bool :=
  !decide (ℓ.1 = 0) || !decide (ℓ.2.1 = 0)

private def sameLine (ℓ₁ ℓ₂ : Coeff) : Bool :=
  decide (ℓ₁.1 * ℓ₂.2.1 = ℓ₂.1 * ℓ₁.2.1) &&
    decide (ℓ₁.1 * ℓ₂.2.2 = ℓ₂.1 * ℓ₁.2.2) &&
    decide (ℓ₁.2.1 * ℓ₂.2.2 = ℓ₂.2.1 * ℓ₁.2.2)

private def det (ℓ₁ ℓ₂ : Coeff) : ℤ :=
  ℓ₁.1 * ℓ₂.2.1 - ℓ₂.1 * ℓ₁.2.1

private def incident (ℓ ℓ₁ ℓ₂ : Coeff) : Bool :=
  let d := det ℓ₁ ℓ₂
  if !decide (d = 0) then
    decide (ℓ.1 * (ℓ₁.2.2 * ℓ₂.2.1 - ℓ₂.2.2 * ℓ₁.2.1) +
      ℓ.2.1 * (ℓ₁.1 * ℓ₂.2.2 - ℓ₂.1 * ℓ₁.2.2) = ℓ.2.2 * d)
  else if !decide (ℓ₁.1 = 0) then
    decide (ℓ.1 * ℓ₁.2.2 = ℓ.2.2 * ℓ₁.1)
  else
    !decide (ℓ₁.2.1 = 0) && decide (ℓ.2.1 * ℓ₁.2.2 = ℓ.2.2 * ℓ₁.2.1)

private def Covers (i : EuclideanLineCoverInstance) (c : Cert) : Prop :=
  c.length ≤ i.2 ∧ ∀ ℓ ∈ i.1, ∃ p ∈ c, incident (coeffs ℓ) (coeffs p.1) (coeffs p.2)

private theorem validLine_iff (ℓ : Line) :
    validLine (coeffs ℓ) = true ↔ toInt ℓ.1 ≠ 0 ∨ toInt ℓ.2.1 ≠ 0 := by
  dsimp only [validLine, coeffs]
  simp

private theorem sameLine_iff {ℓ₁ ℓ₂ : Line}
    (h₁ : toInt ℓ₁.1 ≠ 0 ∨ toInt ℓ₁.2.1 ≠ 0)
    (h₂ : toInt ℓ₂.1 ≠ 0 ∨ toInt ℓ₂.2.1 ≠ 0) :
    sameLine (coeffs ℓ₁) (coeffs ℓ₂) = true ↔ lineSet ℓ₁ = lineSet ℓ₂ := by
  set a₁ := toInt ℓ₁.1
  set b₁ := toInt ℓ₁.2.1
  set c₁ := toInt ℓ₁.2.2
  set a₂ := toInt ℓ₂.1
  set b₂ := toInt ℓ₂.2.1
  set c₂ := toInt ℓ₂.2.2
  have imp {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (huv : u₁ ≠ 0 ∨ v₁ ≠ 0)
      (hab : u₁ * v₂ = u₂ * v₁) (hac : u₁ * w₂ = u₂ * w₁) (hbc : v₁ * w₂ = v₂ * w₁)
      {x y : ℝ} (h : u₁ * x + v₁ * y = w₁) : u₂ * x + v₂ * y = w₂ := by
    rcases huv with hu | hv
    · exact mul_left_cancel₀ hu (by linear_combination u₂ * h + y * hab - hac)
    · exact mul_left_cancel₀ hv (by linear_combination v₂ * h - x * hab - hbc)
  constructor
  · intro hs
    dsimp only [sameLine, coeffs] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hs
    have habR : (a₁ : ℝ) * b₂ = a₂ * b₁ := by exact_mod_cast hab
    have hacR : (a₁ : ℝ) * c₂ = a₂ * c₁ := by exact_mod_cast hac
    have hbcR : (b₁ : ℝ) * c₂ = b₂ * c₁ := by exact_mod_cast hbc
    have h₁R : (a₁ : ℝ) ≠ 0 ∨ (b₁ : ℝ) ≠ 0 := by exact_mod_cast h₁
    have h₂R : (a₂ : ℝ) ≠ 0 ∨ (b₂ : ℝ) ≠ 0 := by exact_mod_cast h₂
    ext ⟨x, y⟩
    exact ⟨imp h₁R habR hacR hbcR, imp h₂R habR.symm hacR.symm hbcR.symm⟩
  · intro heq
    have hmem (x y : ℝ) : (a₁ : ℝ) * x + b₁ * y = c₁ ↔ (a₂ : ℝ) * x + b₂ * y = c₂ :=
      Set.ext_iff.mp heq (x, y)
    have hR : (a₁ : ℝ) * b₂ = a₂ * b₁ ∧ (a₁ : ℝ) * c₂ = a₂ * c₁ ∧ (b₁ : ℝ) * c₂ = b₂ * c₁ := by
      rcases h₁ with ha | hb
      · have haR : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha
        have h0 : (a₂ : ℝ) * ((c₁ : ℝ) / a₁) + b₂ * 0 = c₂ :=
          (hmem ((c₁ : ℝ) / a₁) 0).mp (by field_simp; ring)
        have h1 : (a₂ : ℝ) * (((c₁ : ℝ) - b₁) / a₁) + b₂ * 1 = c₂ :=
          (hmem (((c₁ : ℝ) - b₁) / a₁) 1).mp (by field_simp; ring)
        have hacR : (a₁ : ℝ) * c₂ = a₂ * c₁ := by
          field_simp at h0
          linarith
        have habR : (a₁ : ℝ) * b₂ = a₂ * b₁ := by
          field_simp at h1
          linarith
        have hbcR : (b₁ : ℝ) * c₂ = b₂ * c₁ := by
          apply mul_left_cancel₀ haR
          linear_combination (b₁ : ℝ) * hacR - (c₁ : ℝ) * habR
        exact ⟨habR, hacR, hbcR⟩
      · have hbR : (b₁ : ℝ) ≠ 0 := by exact_mod_cast hb
        have h0 : (a₂ : ℝ) * 0 + b₂ * ((c₁ : ℝ) / b₁) = c₂ :=
          (hmem 0 ((c₁ : ℝ) / b₁)).mp (by field_simp; ring)
        have h1 : (a₂ : ℝ) * 1 + b₂ * (((c₁ : ℝ) - a₁) / b₁) = c₂ :=
          (hmem 1 (((c₁ : ℝ) - a₁) / b₁)).mp (by field_simp; ring)
        have hbcR : (b₁ : ℝ) * c₂ = b₂ * c₁ := by
          field_simp at h0
          linarith
        have habR : (a₁ : ℝ) * b₂ = a₂ * b₁ := by
          field_simp at h1
          linarith
        have hacR : (a₁ : ℝ) * c₂ = a₂ * c₁ := by
          apply mul_left_cancel₀ hbR
          linear_combination (a₁ : ℝ) * hbcR + (c₁ : ℝ) * habR
        exact ⟨habR, hacR, hbcR⟩
    dsimp only [sameLine, coeffs]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2.1⟩, by exact_mod_cast hR.2.2⟩

private noncomputable def certPoint (ℓ₁ ℓ₂ : Line) : ℝ × ℝ :=
  let d := det (coeffs ℓ₁) (coeffs ℓ₂)
  if d ≠ 0 then
    (((toInt ℓ₁.2.2 * toInt ℓ₂.2.1 - toInt ℓ₂.2.2 * toInt ℓ₁.2.1 : ℤ) : ℝ) / (d : ℝ),
      ((toInt ℓ₁.1 * toInt ℓ₂.2.2 - toInt ℓ₂.1 * toInt ℓ₁.2.2 : ℤ) : ℝ) / (d : ℝ))
  else if toInt ℓ₁.1 ≠ 0 then
    ((toInt ℓ₁.2.2 : ℝ) / (toInt ℓ₁.1 : ℝ), 0)
  else if toInt ℓ₁.2.1 ≠ 0 then
    (0, (toInt ℓ₁.2.2 : ℝ) / (toInt ℓ₁.2.1 : ℝ))
  else
    (0, 0)

private theorem mem_lineSet_of_incident {ℓ ℓ₁ ℓ₂ : Line}
    (h : incident (coeffs ℓ) (coeffs ℓ₁) (coeffs ℓ₂) = true) :
    certPoint ℓ₁ ℓ₂ ∈ lineSet ℓ := by
  by_cases hd : det (coeffs ℓ₁) (coeffs ℓ₂) ≠ 0
  · have hZ : toInt ℓ.1 * (toInt ℓ₁.2.2 * toInt ℓ₂.2.1 - toInt ℓ₂.2.2 * toInt ℓ₁.2.1) +
        toInt ℓ.2.1 * (toInt ℓ₁.1 * toInt ℓ₂.2.2 - toInt ℓ₂.1 * toInt ℓ₁.2.2) =
        toInt ℓ.2.2 * det (coeffs ℓ₁) (coeffs ℓ₂) := by
      simpa [incident, hd] using h
    have hdR : (det (coeffs ℓ₁) (coeffs ℓ₂) : ℝ) ≠ 0 := by exact_mod_cast hd
    have hR : (toInt ℓ.1 : ℝ) * (toInt ℓ₁.2.2 * toInt ℓ₂.2.1 - toInt ℓ₂.2.2 * toInt ℓ₁.2.1) +
        toInt ℓ.2.1 * (toInt ℓ₁.1 * toInt ℓ₂.2.2 - toInt ℓ₂.1 * toInt ℓ₁.2.2) =
        toInt ℓ.2.2 * det (coeffs ℓ₁) (coeffs ℓ₂) := by exact_mod_cast hZ
    unfold certPoint
    rw [ite_eq_left hd]
    change (toInt ℓ.1 : ℝ) *
        (((toInt ℓ₁.2.2 * toInt ℓ₂.2.1 - toInt ℓ₂.2.2 * toInt ℓ₁.2.1 : ℤ) : ℝ) /
          (det (coeffs ℓ₁) (coeffs ℓ₂) : ℝ)) +
      (toInt ℓ.2.1 : ℝ) *
        (((toInt ℓ₁.1 * toInt ℓ₂.2.2 - toInt ℓ₂.1 * toInt ℓ₁.2.2 : ℤ) : ℝ) /
          (det (coeffs ℓ₁) (coeffs ℓ₂) : ℝ)) = (toInt ℓ.2.2 : ℝ)
    field_simp
    push_cast
    linarith
  · have hd0 : det (coeffs ℓ₁) (coeffs ℓ₂) = 0 := not_not.mp hd
    by_cases ha₁ : toInt ℓ₁.1 ≠ 0
    · have hZ : toInt ℓ.1 * toInt ℓ₁.2.2 = toInt ℓ.2.2 * toInt ℓ₁.1 := by
        simpa [incident, hd0, ha₁] using h
      have haR : (toInt ℓ₁.1 : ℝ) ≠ 0 := by exact_mod_cast ha₁
      have hR : (toInt ℓ.1 : ℝ) * toInt ℓ₁.2.2 = toInt ℓ.2.2 * toInt ℓ₁.1 := by
        exact_mod_cast hZ
      unfold certPoint
      rw [ite_eq_right hd, ite_eq_left ha₁]
      change (toInt ℓ.1 : ℝ) * ((toInt ℓ₁.2.2 : ℝ) / (toInt ℓ₁.1 : ℝ)) +
        (toInt ℓ.2.1 : ℝ) * 0 = (toInt ℓ.2.2 : ℝ)
      field_simp
      linarith
    · have ha0 : toInt ℓ₁.1 = 0 := not_not.mp ha₁
      by_cases hb₁ : toInt ℓ₁.2.1 ≠ 0
      · have hZ : toInt ℓ.2.1 * toInt ℓ₁.2.2 = toInt ℓ.2.2 * toInt ℓ₁.2.1 := by
          simpa [incident, hd0, ha0, hb₁] using h
        have hbR : (toInt ℓ₁.2.1 : ℝ) ≠ 0 := by exact_mod_cast hb₁
        have hR : (toInt ℓ.2.1 : ℝ) * toInt ℓ₁.2.2 = toInt ℓ.2.2 * toInt ℓ₁.2.1 := by
          exact_mod_cast hZ
        unfold certPoint
        rw [ite_eq_right hd, ite_eq_right ha₁, ite_eq_left hb₁]
        change (toInt ℓ.1 : ℝ) * 0 +
          (toInt ℓ.2.1 : ℝ) * ((toInt ℓ₁.2.2 : ℝ) / (toInt ℓ₁.2.1 : ℝ)) = (toInt ℓ.2.2 : ℝ)
        field_simp
        linarith
      · have hb0 : toInt ℓ₁.2.1 = 0 := not_not.mp hb₁
        simp [incident, hd0, ha0, hb0] at h

private theorem feasible_of_covers {i : EuclideanLineCoverInstance} {c : Cert}
    (hc : Covers i c) : EuclideanLineCoverFeasible i := by
  let pick (j : Fin i.2) := c[j.val]?.getD default
  refine ⟨fun j => certPoint (pick j).1 (pick j).2, fun ℓ hℓ => ?_⟩
  obtain ⟨p, hm, hi⟩ := hc.2 ℓ hℓ
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
  let j : Fin i.2 := ⟨k, hk.trans_le hc.1⟩
  refine ⟨j, ?_⟩
  have hp : pick j = c[k] := by simp [pick, j, List.getElem?_eq_getElem hk]
  dsimp only
  rw [hp]
  exact mem_lineSet_of_incident hi

private theorem short_cover {i : EuclideanLineCoverInstance}
    (hvalid : ∀ ℓ ∈ i.1, toInt ℓ.1 ≠ 0 ∨ toInt ℓ.2.1 ≠ 0) (hk : 0 < i.2)
    (hf : EuclideanLineCoverFeasible i) :
    ∃ c : Cert, Covers i c ∧ c.length ≤ i.1.length ∧ ∀ p ∈ c, p.1 ∈ i.1 ∧ p.2 ∈ i.1 := by
  classical
  obtain ⟨q, hq⟩ := hf
  let : Nonempty (Fin i.2) := ⟨⟨0, hk⟩⟩
  choose! j hj using hq
  let used := i.1.toFinset.image j
  have rep : ∀ k ∈ used, ∃ p : Line × Line, (p.1 ∈ i.1 ∧ p.2 ∈ i.1) ∧
      ∀ ℓ ∈ i.1, j ℓ = k → incident (coeffs ℓ) (coeffs p.1) (coeffs p.2) := by
    intro k hku
    obtain ⟨ℓ₁, h₁, rfl⟩ := Finset.mem_image.mp hku
    replace h₁ := List.mem_toFinset.mp h₁
    by_cases h₂ : ∃ ℓ₂ ∈ i.1, j ℓ₂ = j ℓ₁ ∧ lineSet ℓ₁ ≠ lineSet ℓ₂
    · obtain ⟨ℓ₂, h₂, he, hne⟩ := h₂
      have hd : det (coeffs ℓ₁) (coeffs ℓ₂) ≠ 0 := by
        intro hd0
        have habZ : toInt ℓ₁.1 * toInt ℓ₂.2.1 = toInt ℓ₂.1 * toInt ℓ₁.2.1 :=
          sub_eq_zero.mp hd0
        have habR : (toInt ℓ₁.1 : ℝ) * toInt ℓ₂.2.1 = toInt ℓ₂.1 * toInt ℓ₁.2.1 := by
          exact_mod_cast habZ
        have eq₁ : (toInt ℓ₁.1 : ℝ) * (q (j ℓ₁)).1 + toInt ℓ₁.2.1 * (q (j ℓ₁)).2 =
            toInt ℓ₁.2.2 := hj ℓ₁ h₁
        have eq₂ : (toInt ℓ₂.1 : ℝ) * (q (j ℓ₁)).1 + toInt ℓ₂.2.1 * (q (j ℓ₁)).2 =
            toInt ℓ₂.2.2 := by rw [← he]; exact hj ℓ₂ h₂
        have hacR : (toInt ℓ₁.1 : ℝ) * toInt ℓ₂.2.2 = toInt ℓ₂.1 * toInt ℓ₁.2.2 := by
          linear_combination -(toInt ℓ₁.1 : ℝ) * eq₂ + (toInt ℓ₂.1 : ℝ) * eq₁ +
            (q (j ℓ₁)).2 * habR
        have hbcR : (toInt ℓ₁.2.1 : ℝ) * toInt ℓ₂.2.2 = toInt ℓ₂.2.1 * toInt ℓ₁.2.2 := by
          linear_combination -(toInt ℓ₁.2.1 : ℝ) * eq₂ + (toInt ℓ₂.2.1 : ℝ) * eq₁ -
            (q (j ℓ₁)).1 * habR
        have hsame : sameLine (coeffs ℓ₁) (coeffs ℓ₂) = true := by
          dsimp only [sameLine, coeffs]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨habZ, by exact_mod_cast hacR⟩, by exact_mod_cast hbcR⟩
        exact hne ((sameLine_iff (hvalid ℓ₁ h₁) (hvalid ℓ₂ h₂)).mp hsame)
      refine ⟨(ℓ₁, ℓ₂), ⟨h₁, h₂⟩, fun ℓ hℓ hjl => ?_⟩
      have eq : (toInt ℓ.1 : ℝ) * (q (j ℓ₁)).1 + toInt ℓ.2.1 * (q (j ℓ₁)).2 =
          toInt ℓ.2.2 := by rw [← hjl]; exact hj ℓ hℓ
      have eq₁ : (toInt ℓ₁.1 : ℝ) * (q (j ℓ₁)).1 + toInt ℓ₁.2.1 * (q (j ℓ₁)).2 =
          toInt ℓ₁.2.2 := hj ℓ₁ h₁
      have eq₂ : (toInt ℓ₂.1 : ℝ) * (q (j ℓ₁)).1 + toInt ℓ₂.2.1 * (q (j ℓ₁)).2 =
          toInt ℓ₂.2.2 := by rw [← he]; exact hj ℓ₂ h₂
      have hR : (toInt ℓ.1 : ℝ) * (toInt ℓ₁.2.2 * toInt ℓ₂.2.1 - toInt ℓ₂.2.2 * toInt ℓ₁.2.1) +
          toInt ℓ.2.1 * (toInt ℓ₁.1 * toInt ℓ₂.2.2 - toInt ℓ₂.1 * toInt ℓ₁.2.2) =
          toInt ℓ.2.2 * (toInt ℓ₁.1 * toInt ℓ₂.2.1 - toInt ℓ₂.1 * toInt ℓ₁.2.1) := by
        rw [← eq, ← eq₁, ← eq₂]
        ring
      have hZ : toInt ℓ.1 * (toInt ℓ₁.2.2 * toInt ℓ₂.2.1 - toInt ℓ₂.2.2 * toInt ℓ₁.2.1) +
          toInt ℓ.2.1 * (toInt ℓ₁.1 * toInt ℓ₂.2.2 - toInt ℓ₂.1 * toInt ℓ₁.2.2) =
          toInt ℓ.2.2 * det (coeffs ℓ₁) (coeffs ℓ₂) := by
        unfold det coeffs
        exact_mod_cast hR
      simpa [incident, hd] using hZ
    · refine ⟨(ℓ₁, ℓ₁), ⟨h₁, h₁⟩, fun ℓ hℓ hjl => ?_⟩
      have heq : lineSet ℓ₁ = lineSet ℓ := by
        by_contra hne
        exact h₂ ⟨ℓ, hℓ, hjl, hne⟩
      have hsame := (sameLine_iff (hvalid ℓ₁ h₁) (hvalid ℓ hℓ)).mpr heq
      dsimp only [sameLine, coeffs] at hsame
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
      have hd0 : det (coeffs ℓ₁) (coeffs ℓ₁) = 0 := sub_self _
      by_cases ha₁ : toInt ℓ₁.1 = 0
      · have hb₁ : toInt ℓ₁.2.1 ≠ 0 := (hvalid ℓ₁ h₁).resolve_left (not_not.mpr ha₁)
        simp only [incident, hd0, ha₁, hb₁, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, decide_false, Bool.not_false, Bool.true_and, decide_eq_true_eq]
        linarith [hsame.2]
      · simp only [incident, hd0, ha₁, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, decide_false, Bool.not_false, decide_eq_true_eq]
        linarith [hsame.1.2]
  choose! f hmem hit using rep
  have hcard : used.card ≤ i.1.length :=
    (Finset.card_image_le).trans (List.toFinset_card_le _)
  refine ⟨used.toList.map f, ⟨by simpa using Finset.card_le_univ used, fun ℓ hℓ => ?_⟩,
    by simpa using hcard, fun p hp => ?_⟩
  · have hu : j ℓ ∈ used := Finset.mem_image_of_mem j (List.mem_toFinset.mpr hℓ)
    exact ⟨f (j ℓ), List.mem_map_of_mem (Finset.mem_toList.mpr hu), hit _ hu ℓ hℓ rfl⟩
  · obtain ⟨k, hku, rfl⟩ := List.mem_map.mp hp
    exact hmem k (Finset.mem_toList.mp hku)

/-! ### Verifier on decoded instances and certificates -/

private def check (z : EuclideanLineCoverInstance × Cert) : Bool :=
  (z.1.1.all fun ℓ => validLine (coeffs ℓ)) &&
    decide (z.1.1.Pairwise fun ℓ m => (!sameLine (coeffs ℓ) (coeffs m)) = true) &&
    decide (0 < z.1.2) && decide (z.2.length ≤ z.1.2) &&
    z.1.1.all fun ℓ => z.2.any fun p => incident (coeffs ℓ) (coeffs p.1) (coeffs p.2)

private theorem check_iff (i : EuclideanLineCoverInstance) (c : Cert) :
    check (i, c) = true ↔ WellFormed i ∧ Covers i c := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, validLine_iff, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true, WellFormed, Covers,
    List.nodup_iff_pairwise_ne, List.pairwise_map, and_assoc]
  refine and_congr_right fun hv => and_congr ?_ Iff.rfl
  exact ⟨fun h => h.imp_of_mem fun ha hb => mt (sameLine_iff (hv _ ha) (hv _ hb)).mpr,
    fun h => h.imp_of_mem fun ha hb => mt (sameLine_iff (hv _ ha) (hv _ hb)).mp⟩

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise

private theorem polyCheck : PolyRaw check := by
  -- Keep each signed intermediate as a difference of naturals until the equality test.
  have mul (x y : ℕ × ℕ) : toInt x * toInt y =
      toInt (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1) := by simp [toInt]; ring
  have sub (x y : ℕ × ℕ) : toInt x - toInt y = toInt (x.1 + y.2, x.2 + y.1) := by
    unfold toInt; omega
  have add (x y : ℕ × ℕ) : toInt x + toInt y = toInt (x.1 + y.1, x.2 + y.2) := by
    unfold toInt; omega
  have eq (x y : ℕ × ℕ) : toInt x = toInt y ↔ x.1 + y.2 = x.2 + y.1 := by
    unfold toInt; omega
  have zero (x : ℕ × ℕ) : toInt x = 0 ↔ x.1 = x.2 := by simp [toInt, sub_eq_zero]
  unfold check
  simp only [validLine, sameLine, incident, det, mul, sub, add, eq, zero]
  fun_prop

/-- **EUCLIDEAN LINE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem euclideanLineCover_mem_NP :
    euclideanLineCoverDec ∈ Cslib.Complexity.NP := by
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hl := polyCanonical_prod hp (polyCanonical_prod hp hp)
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dl := polyDecodable_prod dp (polyDecodable_prod dp dp)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EuclideanLineCoverFeasible i)
    (polyCanonical_prod (polyCanonical_list hl) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list dl) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod hl hl)) (polyDecodable_list (polyDecodable_prod dl dl))
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) ?_
  · intro x
    cases h : bitDecode (α := EuclideanLineCoverInstance) x <;> simp [euclideanLineCoverDec, h]
  · intro i c h
    obtain ⟨hw, hc⟩ := (check_iff i c).mp h
    exact ⟨hw, feasible_of_covers hc⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hlen, hmem⟩ := short_cover hw.1 hw.2.2 hf
    refine ⟨c, (check_iff i c).mpr ⟨hw, hc⟩, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hsize := PolyRaw.length_encode_fst_le i
    have hcount := hlen.trans ((PolyRaw.length_le_encode_list i.1).trans hsize)
    refine (PolyRaw.length_encode_list_le c (3 * (bitEncode i).length + 1) ?_).trans
      (Nat.mul_le_mul hcount (by omega))
    intro p hp
    obtain ⟨h₁, h₂⟩ := hmem p hp
    rw [PolyRaw.length_encode_prod]
    have := PolyRaw.length_encode_mem_le h₁
    have := PolyRaw.length_encode_mem_le h₂
    omega

end MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover
