/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EuclideanLineCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# EUCLIDEAN LINE COVER belongs to NP

A certificate lists pairs of input lines `(ℓ₁, ℓ₂)`. Non-parallel lines (`a₁ b₂ ≠ a₂ b₁`)
specify their unique intersection point by Cramer's rule; parallel or equal lines specify a
rational point on `ℓ₁` (`(c₁ / a₁, 0)` when `a₁ ≠ 0`, else `(0, c₁ / b₁)` when `b₁ ≠ 0`), and
cover no line when `(a₁, b₁) = (0, 0)`. Assigning each input line to one covering point leaves at
most as many used points as input lines, even when the binary budget `K` is very large. A used
point lying on two distinct input lines is their unique intersection, whereas a used point lying on
only a single input line `ℓ₁` can be replaced by the canonical rational point on `ℓ₁` given by
`(ℓ₁, ℓ₁)`, so every feasible instance admits a cover encoded by at most `min(K, |L|)` pairs of
input lines.

The verifier works with integer cross-products and 3 × 3 determinants, checking non-degeneracy,
pairwise distinctness of lines as point sets, positivity of `K`, the certificate length bound,
and coverage. All comparisons use decoded signed integer values via `PolySigned` and `rawInt` from
`CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic`, so noncanonical
natural-number payloads, nonunique difference representations, and proportional line equations are
handled faithfully.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover

open GeometricTravelingSalesman (toInt)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Cert := List (Line × Line)
private abbrev Bits := List Bool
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

/-! ### Polynomial-time checks on raw line encodings -/

private def rawLine (w : Bits) : Coeff :=
  (rawInt (firstFrame w), rawInt (firstFrame (afterFrame w)), rawInt (afterFrame (afterFrame w)))

private theorem rawLine_decode {w : Bits} {ℓ : Line} (h : bitDecode w = some ℓ) :
    rawLine w = coeffs ℓ := by
  obtain ⟨h₁, h₂₃⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂₃
  exact Prod.ext (rawInt_decode h₁) (Prod.ext (rawInt_decode h₂) (rawInt_decode h₃))

private theorem polyRawValid : IsPolyTime fun s => validLine (rawLine s) :=
  combine Bool.or
    (polyNotB ((PolySigned.ofRawInt polyFirstFrame).eq PolySigned.zero))
    (polyNotB ((PolySigned.ofRawInt (polyAfterFrame.comp polyFirstFrame)).eq PolySigned.zero))

private theorem polySameLine {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => sameLine (rawLine (f s)) (rawLine (g s)) := by
  have a₁ := PolySigned.ofRawInt (hf.comp polyFirstFrame)
  have b₁ := PolySigned.ofRawInt ((hf.comp polyAfterFrame).comp polyFirstFrame)
  have c₁ := PolySigned.ofRawInt ((hf.comp polyAfterFrame).comp polyAfterFrame)
  have a₂ := PolySigned.ofRawInt (hg.comp polyFirstFrame)
  have b₂ := PolySigned.ofRawInt ((hg.comp polyAfterFrame).comp polyFirstFrame)
  have c₂ := PolySigned.ofRawInt ((hg.comp polyAfterFrame).comp polyAfterFrame)
  exact combine Bool.and
    (combine Bool.and ((a₁.mul b₂).eq (a₂.mul b₁)) ((a₁.mul c₂).eq (a₂.mul c₁)))
    ((b₁.mul c₂).eq (b₂.mul c₁))

private def hit (ℓ p : Bits) : Bool :=
  incident (rawLine ℓ) (rawLine (firstFrame p)) (rawLine (afterFrame p))

private theorem polyHit : IsPolyTime fun s => hit (firstFrame s) (afterFrame s) := by
  have l₁ := polyAfterFrame.comp polyFirstFrame
  have l₂ := polyAfterFrame.comp polyAfterFrame
  have a := PolySigned.ofRawInt (polyFirstFrame.comp polyFirstFrame)
  have b := PolySigned.ofRawInt ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
  have c := PolySigned.ofRawInt ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
  have a₁ := PolySigned.ofRawInt (l₁.comp polyFirstFrame)
  have b₁ := PolySigned.ofRawInt ((l₁.comp polyAfterFrame).comp polyFirstFrame)
  have c₁ := PolySigned.ofRawInt ((l₁.comp polyAfterFrame).comp polyAfterFrame)
  have a₂ := PolySigned.ofRawInt (l₂.comp polyFirstFrame)
  have b₂ := PolySigned.ofRawInt ((l₂.comp polyAfterFrame).comp polyFirstFrame)
  have c₂ := PolySigned.ofRawInt ((l₂.comp polyAfterFrame).comp polyAfterFrame)
  have d := (a₁.mul b₂).sub (a₂.mul b₁)
  have hdet := ((a.mul ((c₁.mul b₂).sub (c₂.mul b₁))).add
    (b.mul ((a₁.mul c₂).sub (a₂.mul c₁)))).eq (c.mul d)
  exact polyIteB (polyNotB (d.eq PolySigned.zero)) hdet
    (polyIteB (polyNotB (a₁.eq PolySigned.zero)) ((a.mul c₁).eq (c.mul a₁))
      (combine Bool.and (polyNotB (b₁.eq PolySigned.zero)) ((b.mul c₁).eq (c.mul b₁))))

/-! ### Checking pairwise distinct point sets -/

-- Peel off the head line when no trailing line defines the same point set; stall on a duplicate.
private def peelLine (x : Bits) : Bits :=
  if anyF (fun a b => sameLine (rawLine a) (rawLine b)) (firstFrame x) (afterFrame x) then x
  else afterFrame x

private def distinctLines (x : Bits) : Bool :=
  (peelLine^[(bitEncode x).length + 1] x).isEmpty

private theorem polyDistinctLines : IsPolyTime distinctLines := by
  have hstep : IsPolyTime peelLine :=
    polyIte (polyAnyF (P := fun a b => sameLine (rawLine a) (rawLine b))
      (polySameLine polyFirstFrame polyAfterFrame) polyFirstFrame polyAfterFrame)
      ⟨Turing.idComputableInPolyTime bitEncode⟩ polyAfterFrame
  refine (hstep.iterate 0 fun s => ?_).comp polyIsEmpty
  have hlen : (peelLine s).length ≤ s.length := by
    unfold peelLine
    split_ifs
    · exact le_rfl
    · exact length_afterFrame_le s
  simpa only [length_bitEncode_bits, Nat.add_zero] using Nat.mul_le_mul_left 3 hlen

private theorem any_sameLine_iff {b : Bits} {ℓ : Line} (hb : bitDecode b = some ℓ)
    (hℓv : toInt ℓ.1 ≠ 0 ∨ toInt ℓ.2.1 ≠ 0) {bs : List Bits} {ls : List Line}
    (hf : List.Forall₂ (fun c ℓ' => bitDecode c = some ℓ') bs ls)
    (hlv : ∀ ℓ' ∈ ls, toInt ℓ'.1 ≠ 0 ∨ toInt ℓ'.2.1 ≠ 0) :
    bs.any (fun c => sameLine (rawLine b) (rawLine c)) = true ↔ lineSet ℓ ∈ ls.map lineSet := by
  induction hf with
  | nil => simp
  | @cons c ℓ' bs' ls' hc _ ih =>
    have hℓ'v := hlv ℓ' List.mem_cons_self
    have ih' := ih fun m hm => hlv m (List.mem_cons_of_mem _ hm)
    rw [List.any_cons, Bool.or_eq_true, ih', rawLine_decode hb, rawLine_decode hc,
      sameLine_iff hℓv hℓ'v]
    simp

private theorem distinctLines_run {bs : List Bits} {ls : List Line}
    (hf : List.Forall₂ (fun b ℓ => bitDecode b = some ℓ) bs ls)
    (hlv : ∀ ℓ ∈ ls, toInt ℓ.1 ≠ 0 ∨ toInt ℓ.2.1 ≠ 0) (k : ℕ) (hk : bs.length ≤ k) :
    (peelLine^[k] (bs.map delimit).flatten).isEmpty = true ↔ (ls.map lineSet).Nodup := by
  induction hf generalizing k with
  | nil =>
    simp [Function.iterate_fixed (show peelLine [] = [] from rfl)]
  | @cons b ℓ bs' ls' hba hrest ih =>
    rcases k with _ | k
    · exact absurd hk (by simp)
    · have hℓv := hlv ℓ List.mem_cons_self
      have hrestv : ∀ m ∈ ls', toInt m.1 ≠ 0 ∨ toInt m.2.1 ≠ 0 :=
        fun m hm => hlv m (List.mem_cons_of_mem _ hm)
      have ht : anyF (fun a c => sameLine (rawLine a) (rawLine c)) b (bs'.map delimit).flatten =
          true ↔ lineSet ℓ ∈ ls'.map lineSet := by
        simpa [anyF, undelimitBlocks_flatten_delimit] using
          any_sameLine_iff hba hℓv hrest hrestv
      simp only [List.map_cons, List.flatten_cons, List.nodup_cons]
      by_cases hm : lineSet ℓ ∈ ls'.map lineSet
      · have hfix : peelLine (delimit b ++ (bs'.map delimit).flatten) =
            delimit b ++ (bs'.map delimit).flatten := by simp [peelLine, ht.mpr hm]
        rw [Function.iterate_fixed hfix, List.isEmpty_iff, ← List.length_eq_zero_iff]
        simp [hm, length_delimit]
      · have hdrop : peelLine (delimit b ++ (bs'.map delimit).flatten) =
            (bs'.map delimit).flatten := by
          have htf : anyF (fun a c => sameLine (rawLine a) (rawLine c)) b
              (bs'.map delimit).flatten = false :=
            Bool.eq_false_iff.mpr fun h => hm (ht.mp h)
          simp [peelLine, htf]
        rw [Function.iterate_succ_apply, hdrop, ih hrestv k (by simpa using hk)]
        simp [hm]

private theorem distinctLines_decode {x : Bits} {ls : List Line} (hx : bitDecode x = some ls)
    (hlv : ∀ ℓ ∈ ls, toInt ℓ.1 ≠ 0 ∨ toInt ℓ.2.1 ≠ 0) :
    distinctLines x = true ↔ (ls.map lineSet).Nodup := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ls at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [distinctLines, blocks_decode_sound hb]
  apply distinctLines_run (List.mapM_eq_some_iff_forall₂.mp hm) hlv
  have hbl := length_le_length_flatten_delimit bs
  rw [length_bitEncode_bits]
  omega

/-! ### Verifier and certificate length bound -/

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := EuclideanLineCoverInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome &&
    allF (fun _ ℓ => validLine (rawLine ℓ)) [] (firstFrame p.1) &&
    distinctLines (firstFrame p.1) &&
    !(afterFrame p.1).isEmpty && !frameLt (afterFrame p.1) p.2 &&
    allF (fun c ℓ => anyF hit ℓ c) p.2 (firstFrame p.1)

private theorem polyVerify : IsPolyTime verify := by
  have hnatPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hline := polyDecodable_prod hnatPair (polyDecodable_prod hnatPair hnatPair)
  have hinst := polyDecodable_prod (polyDecodable_list hline) polyDecodable_nat
  have hcert := polyDecodable_list (polyDecodable_prod hline hline)
  have hunframe : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have h1 := polyFirstFrame.comp hunframe
  have h2 := polyAfterFrame.comp hunframe
  have hlines := h1.comp polyFirstFrame
  have hK := h1.comp polyAfterFrame
  have hval := polyAllF (P := fun _ ℓ => validLine (rawLine ℓ))
    (polyAfterFrame.comp polyRawValid) (polyConst []) hlines
  have hcov := polyAllF (P := fun c ℓ => anyF hit ℓ c)
    (polyAnyF polyHit polyAfterFrame polyFirstFrame) h2 hlines
  have hraw := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hinst _ h1) (hcert _ h2)) hval)
    (hlines.comp polyDistinctLines))
    (polyNotB (hK.comp polyIsEmpty))) (polyNotB (polyFrameLt hK h2))) hcov
  refine polyFromRaw hraw fun ⟨x, w⟩ => ?_
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  rw [hpair]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_decode {x w : Bits} {i : EuclideanLineCoverInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ WellFormed i ∧ Covers i c := by
  obtain ⟨hL, hk⟩ := decode_pair_fields hx
  have hkval : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  have hval : allF (fun _ ℓ => validLine (rawLine ℓ)) [] (firstFrame x) =
      i.1.all fun ℓ => validLine (coeffs ℓ) :=
    allF_decode hL fun _ _ hr => by rw [rawLine_decode hr]
  have hcov : allF (fun c ℓ => anyF hit ℓ c) w (firstFrame x) =
      i.1.all fun ℓ => c.any fun p => incident (coeffs ℓ) (coeffs p.1) (coeffs p.2) := by
    refine allF_decode hL fun _ ℓ hr => anyF_decode hw fun _ p hp => ?_
    rw [hit, rawLine_decode hr, rawLine_decode (decode_pair_fields hp).1,
      rawLine_decode (decode_pair_fields hp).2]
  have hKpos : afterFrame x ≠ [] ↔ 0 < i.2 := by
    rw [Nat.pos_iff_ne_zero, ← hkval]
    exact not_congr (decodeNat_eq_zero_iff _).symm
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, hval, hcov,
    List.all_eq_true, List.any_eq_true, validLine_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, hKpos, frameLt_decode hw, hkval,
    decide_eq_false_iff_not, not_lt, WellFormed, Covers, and_assoc]
  exact and_congr_right fun hvalid => by
    rw [distinctLines_decode hL hvalid]

private theorem intPair_length {w : Bits} {z : ℕ × ℕ} (h : bitDecode w = some z) :
    (bitEncode z).length ≤ 2 * w.length + 3 := by
  have hl := NatPair.decoded_payload_length_le h
  change (delimit (encodeNat z.1) ++ encodeNat z.2).length ≤ _
  rw [List.length_append, length_delimit]
  omega

private theorem line_length {w : Bits} {ℓ : Line} (h : bitDecode w = some ℓ) :
    (bitEncode ℓ).length ≤ 2 * w.length + 13 := by
  rcases ℓ with ⟨z₁, z₂, z₃⟩
  obtain ⟨p₁, r₁, rfl, h₁, h₂₃⟩ := decoded_pair_parts h
  obtain ⟨p₂, p₃, rfl, h₂, h₃⟩ := decoded_pair_parts h₂₃
  have s₁ := intPair_length h₁
  have s₂ := intPair_length h₂
  have s₃ := intPair_length h₃
  change (delimit (bitEncode z₁) ++ (delimit (bitEncode z₂) ++ bitEncode z₃)).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_length {x : Bits} {i : EuclideanLineCoverInstance} {c : Cert}
    (hx : bitDecode x = some i) (hc : c.length ≤ i.1.length)
    (hm : ∀ p ∈ c, p.1 ∈ i.1 ∧ p.2 ∈ i.1) :
    (bitEncode c).length ≤ x.length * (6 * x.length + 87) := by
  have hl (ℓ : Line) (hℓ : ℓ ∈ i.1) : (bitEncode ℓ).length ≤ x.length + 14 := by
    let half (m : Line) := ((bitEncode m).length - 13) / 2
    have hsum := sum_le_of_decode half (fun _ _ h => by have := line_length h; dsimp [half]; omega)
      (decode_pair_fields hx).1
    have hmem := (List.le_sum_of_mem (List.mem_map_of_mem (f := half) hℓ)).trans hsum
    have hfr := length_frames x
    dsimp only [half] at hmem
    omega
  have hentry : ∀ p ∈ c, (delimit (bitEncode p)).length ≤ 6 * x.length + 87 := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := hm p hp
    have b₁ := hl p.1 h₁
    have b₂ := hl p.2 h₂
    change (delimit (delimit (bitEncode p.1) ++ bitEncode p.2)).length ≤ _
    simp only [List.length_append, length_delimit]
    omega
  have hflat : (bitEncode c).length = (c.map fun p => (delimit (bitEncode p)).length).sum := by
    change ((c.map bitEncode).map delimit).flatten.length = _
    rw [List.length_flatten, List.map_map, List.map_map]
    rfl
  have hbound : (bitEncode c).length ≤ c.length * (6 * x.length + 87) := by
    rw [hflat]
    simpa [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul (c.map fun p => (delimit (bitEncode p)).length) (6 * x.length + 87)
        (fun n hn => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn; exact hentry p hp)
  exact hbound.trans (Nat.mul_le_mul_right _ (hc.trans (decoded_fst_list_length_le hx)))

/-- **EUCLIDEAN LINE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem euclideanLineCover_mem_NP :
    euclideanLineCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 87),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EuclideanLineCoverInstance) x with
  | none => simp [euclideanLineCoverDec, hx, verify]
  | some i =>
    simp only [euclideanLineCoverDec, hx, decide_eq_true_eq]
    refine ⟨fun ⟨hw, hf⟩ => ?_, fun ⟨w, _, hv⟩ => ?_⟩
    · obtain ⟨c, hc, hlen, hmem⟩ := short_cover hw.1 hw.2.2 hf
      exact ⟨bitEncode c, by simpa using certificate_length hx hlen hmem,
        (verify_decode hx (bitDecode_bitEncode c)).mpr ⟨hw, hc⟩⟩
    · cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have ⟨hi, hc⟩ := (verify_decode hx hw).mp hv
        exact ⟨hi, feasible_of_covers hc⟩

end MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover
