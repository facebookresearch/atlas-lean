/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EuclideanPCenterDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EUCLIDEAN p-CENTER belongs to NP

This module proves `euclideanPCenter_mem_NP`: the decision problem EUCLIDEAN p-CENTER belongs to
`Cslib.Complexity.NP`.

## Proof overview

Every finite nonempty set `S ⊆ ℤ × ℤ` covered by some closed disk of radius `r` in `ℝ × ℝ` admits
a smallest enclosing disk, whose center `c*` lies in the convex hull of the points of `S` attaining
the maximum distance to `c*`. By Carathéodory's theorem in `ℝ × ℝ`, `c*` lies in the convex hull
of an affinely independent subset of at most three boundary points. Hence `c*` is either a single
point of `S`, the midpoint of two points of `S`, or the circumcenter of three non-collinear points
of `S` (`exists_triple_disk`).

In every case the center is determined by a triple `(a, b, d)` of points of `S`: when the cross
product `(b₁ - a₁)(d₂ - a₂) - (b₂ - a₂)(d₁ - a₁)` vanishes, `diskCenter a b d` takes the midpoint
of `a` and `b` (covering both singletons `a = b` and two-point diameters); otherwise it takes the
circumcenter of `(a, b, d)`. Clearing the rational denominators turns the squared-distance test
`‖q - c‖² ≤ (num / den)²` into an exact polynomial inequality over `ℤ` (`inDisk`, `inDisk_iff`).

A certificate `((init, last), disks)` consists of:
* a strictly lexicographically sorted copy `init ++ [last]` of the input points (ignored when the
  point list is empty), which certifies that the decoded integer points are distinct without
  iterating over the input list;
* a list `disks` of at most `min(p, |P|)` triples of input points whose disks cover every point of
  `P`, keeping the certificate polynomially bounded even when the binary budget `p` is huge.

The verifier operates directly on raw bit strings using the frame combinators of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and the signed binary arithmetic of
`Cslib.Complexity.PolynomialEncoding.BinaryArithmetic`.

## Sources

* Problem formulation: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*
  (web edition, 2000), problem MINIMUM GEOMETRIC DISK COVER; N. Megiddo and K. J. Supowit,
  "On the complexity of some common geometric location problems", SIAM Journal on Computing 13
  (1984), 182-196, doi:10.1137/0213014 (not read; unverified).
* Membership proof: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter

open GeometricTravelingSalesman (point toInt)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Triple := Pt × Pt × Pt
private abbrev Cert := (List Pt × Pt) × List Triple

/-! ### Plane geometry: smallest enclosing disk from at most three points -/

private def toR (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private def sqDist (p c : ℝ × ℝ) : ℝ :=
  (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2

private theorem sqDist_pos_of_ne {p q : ℝ × ℝ} (h : p ≠ q) : 0 < sqDist p q := by
  unfold sqDist
  by_contra hle
  push Not at hle
  have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))

private noncomputable def diskCenter (a b d : ℤ × ℤ) : ℝ × ℝ :=
  let u₂ : ℝ := (b.1 : ℝ) - a.1
  let v₂ : ℝ := (b.2 : ℝ) - a.2
  let u₃ : ℝ := (d.1 : ℝ) - a.1
  let v₃ : ℝ := (d.2 : ℝ) - a.2
  let Δ : ℝ := u₂ * v₃ - v₂ * u₃
  if Δ = 0 then
    (((a.1 : ℝ) + b.1) / 2, ((a.2 : ℝ) + b.2) / 2)
  else
    let s₂ := u₂ ^ 2 + v₂ ^ 2
    let s₃ := u₃ ^ 2 + v₃ ^ 2
    ((a.1 : ℝ) + (s₂ * v₃ - s₃ * v₂) / (2 * Δ),
     (a.2 : ℝ) + (u₂ * s₃ - u₃ * s₂) / (2 * Δ))

private def inDisk (num den : ℕ) (q a b d : ℤ × ℤ) : Bool :=
  let u₂ := b.1 - a.1
  let v₂ := b.2 - a.2
  let u₃ := d.1 - a.1
  let v₃ := d.2 - a.2
  let Δ := u₂ * v₃ - v₂ * u₃
  if Δ = 0 then
    decide (((den : ℤ) * (2 * q.1 - (a.1 + b.1))) ^ 2 +
      ((den : ℤ) * (2 * q.2 - (a.2 + b.2))) ^ 2 ≤ (2 * (num : ℤ)) ^ 2)
  else
    let s₂ := u₂ ^ 2 + v₂ ^ 2
    let s₃ := u₃ ^ 2 + v₃ ^ 2
    let D := 2 * Δ
    let cx := D * (q.1 - a.1) - (s₂ * v₃ - s₃ * v₂)
    let cy := D * (q.2 - a.2) - (u₂ * s₃ - u₃ * s₂)
    decide (((den : ℤ) * cx) ^ 2 + ((den : ℤ) * cy) ^ 2 ≤ ((num : ℤ) * D) ^ 2)

private theorem inDisk_iff {num den : ℕ} (hden : 0 < den) (q a b d : ℤ × ℤ) :
    inDisk num den q a b d = true ↔
      sqDist (toR q) (diskCenter a b d) ≤ ((num : ℝ) / den) ^ 2 := by
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  unfold inDisk diskCenter sqDist toR
  dsimp only
  set ΔZ : ℤ := (b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)
  have hcast : ((b.1 : ℝ) - a.1) * ((d.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((d.1 : ℝ) - a.1) =
      (ΔZ : ℝ) := by push_cast [ΔZ]; ring
  rw [hcast]
  by_cases hΔ : ΔZ = 0
  · simp only [hΔ, Int.cast_zero, ↓reduceIte, decide_eq_true_eq]
    have hpos : (0 : ℝ) < (2 * (den : ℝ)) ^ 2 := by positivity
    have h1 : (((q.1 : ℝ) - ((a.1 : ℝ) + b.1) / 2) ^ 2 +
        ((q.2 : ℝ) - ((a.2 : ℝ) + b.2) / 2) ^ 2) * (2 * (den : ℝ)) ^ 2 =
        (((den : ℤ) * (2 * q.1 - (a.1 + b.1))) ^ 2 +
          ((den : ℤ) * (2 * q.2 - (a.2 + b.2))) ^ 2 : ℤ) := by
      push_cast; ring
    have h2 : ((num : ℝ) / den) ^ 2 * (2 * (den : ℝ)) ^ 2 = ((2 * (num : ℤ)) ^ 2 : ℤ) := by
      field_simp; push_cast; ring
    rw [← Int.cast_le (R := ℝ), ← h1, ← h2, mul_le_mul_iff_left₀ hpos]
  · have hΔR : (ΔZ : ℝ) ≠ 0 := by exact_mod_cast hΔ
    simp only [hΔ, hΔR, ↓reduceIte, decide_eq_true_eq]
    have hpos : (0 : ℝ) < (2 * (ΔZ : ℝ) * (den : ℝ)) ^ 2 := by positivity
    have h1 : (((q.1 : ℝ) - ((a.1 : ℝ) +
          ((((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) * ((d.2 : ℝ) - a.2) -
            (((d.1 : ℝ) - a.1) ^ 2 + ((d.2 : ℝ) - a.2) ^ 2) * ((b.2 : ℝ) - a.2)) /
            (2 * (ΔZ : ℝ)))) ^ 2 +
        ((q.2 : ℝ) - ((a.2 : ℝ) +
          (((b.1 : ℝ) - a.1) * (((d.1 : ℝ) - a.1) ^ 2 + ((d.2 : ℝ) - a.2) ^ 2) -
            ((d.1 : ℝ) - a.1) * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2)) /
            (2 * (ΔZ : ℝ)))) ^ 2) * (2 * (ΔZ : ℝ) * (den : ℝ)) ^ 2 =
        (((den : ℤ) * (2 * ΔZ * (q.1 - a.1) -
            (((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (d.2 - a.2) -
              ((d.1 - a.1) ^ 2 + (d.2 - a.2) ^ 2) * (b.2 - a.2)))) ^ 2 +
          ((den : ℤ) * (2 * ΔZ * (q.2 - a.2) -
            ((b.1 - a.1) * ((d.1 - a.1) ^ 2 + (d.2 - a.2) ^ 2) -
              (d.1 - a.1) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)))) ^ 2 : ℤ) := by
      field_simp
      push_cast
      ring
    have h2 : ((num : ℝ) / den) ^ 2 * (2 * (ΔZ : ℝ) * (den : ℝ)) ^ 2 =
        (((num : ℤ) * (2 * ΔZ)) ^ 2 : ℤ) := by
      field_simp
      push_cast
      ring
    rw [← Int.cast_le (R := ℝ), ← h1, ← h2, mul_le_mul_iff_left₀ hpos]

private theorem det_ne_zero_of_affineIndependent {p₁ p₂ p₃ : ℝ × ℝ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hInd : AffineIndependent ℝ ((↑) : ({p₁, p₂, p₃} : Finset (ℝ × ℝ)) → ℝ × ℝ)) :
    (p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1) ≠ 0 := by
  intro hΔ
  let T : Finset (ℝ × ℝ) := {p₁, p₂, p₃}
  let i₁ : T := ⟨p₁, by simp [T]⟩
  let i₂ : T := ⟨p₂, by simp [T]⟩
  let i₃ : T := ⟨p₃, by simp [T]⟩
  have hne12 : i₁ ≠ i₂ := fun h => h12 (congrArg Subtype.val h)
  have hne13 : i₁ ≠ i₃ := fun h => h13 (congrArg Subtype.val h)
  have hne23 : i₂ ≠ i₃ := fun h => h23 (congrArg Subtype.val h)
  have hLI := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : T → ℝ × ℝ) i₁).mp hInd
  let j₂ : {x : T // x ≠ i₁} := ⟨i₂, hne12.symm⟩
  let j₃ : {x : T // x ≠ i₁} := ⟨i₃, hne13.symm⟩
  have hjne : j₂ ≠ j₃ := fun h => hne23 (congrArg Subtype.val h)
  have hspan : ∀ (α β : ℝ), α • (p₂ - p₁) + β • (p₃ - p₁) = 0 → α = 0 ∧ β = 0 := by
    intro α β hlin
    let w : {x : T // x ≠ i₁} → ℝ := fun x => if x = j₂ then α else if x = j₃ then β else 0
    have hsum : ∑ x : {x : T // x ≠ i₁}, w x • ((x.1 : ℝ × ℝ) -ᵥ (i₁ : ℝ × ℝ)) = 0 := by
      have huniv : (Finset.univ : Finset {x : T // x ≠ i₁}) = {j₂, j₃} := by
        ext ⟨⟨q, hq⟩, hne⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, T,
          Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl
        · exact absurd rfl hne
        · left; exact Subtype.ext (Subtype.ext rfl)
        · right; exact Subtype.ext (Subtype.ext rfl)
      rw [huniv, Finset.sum_pair hjne]
      simpa [w, hjne, hjne.symm, j₂, j₃, i₁, i₂, i₃, vsub_eq_sub] using hlin
    have hzero := Fintype.linearIndependent_iff.mp hLI w hsum
    exact ⟨by simpa [w] using hzero j₂, by simpa [w, hjne.symm] using hzero j₃⟩
  have hu2 : p₂.1 - p₁.1 ≠ 0 ∨ p₂.2 - p₁.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact h12 (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  rcases hu2 with hx | hy
  · have hlin : (-(p₃.1 - p₁.1)) • (p₂ - p₁) + (p₂.1 - p₁.1) • (p₃ - p₁) = 0 := by
      ext
      · simp; ring
      · simp; linear_combination hΔ
    exact hx (hspan _ _ hlin).2
  · have hlin : (p₃.2 - p₁.2) • (p₂ - p₁) + (-(p₂.2 - p₁.2)) • (p₃ - p₁) = 0 := by
      ext
      · simp; linear_combination hΔ
      · simp; ring
    exact hy (neg_eq_zero.mp (hspan _ _ hlin).2)

private theorem exists_triple_disk {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ}
    (hcov : ∃ c : ℝ × ℝ, ∀ q ∈ S, sqDist (toR q) c ≤ r ^ 2) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S,
      ∀ q ∈ S, sqDist (toR q) (diskCenter a b d) ≤ r ^ 2 := by
  classical
  obtain ⟨c₀, hc₀⟩ := hcov
  have ⟨q₀, hq₀⟩ := hS
  let F : ℝ × ℝ → ℝ := fun c => S.sup' hS fun q => sqDist (toR q) c
  have hF_le : ∀ q ∈ S, ∀ c, sqDist (toR q) c ≤ F c := fun q hq c =>
    Finset.le_sup' (f := fun q => sqDist (toR q) c) hq
  have hFc₀_nonneg : 0 ≤ F c₀ :=
    (show 0 ≤ sqDist (toR q₀) c₀ by unfold sqDist; positivity).trans (hF_le q₀ hq₀ c₀)
  have hFc₀_le : F c₀ ≤ r ^ 2 := Finset.sup'_le hS _ fun q hq => hc₀ q hq
  -- Step 1: F attains a global minimum on the plane, realized inside a compact box.
  let R := Real.sqrt (F c₀)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = F c₀ := Real.sq_sqrt hFc₀_nonneg
  let K : Set (ℝ × ℝ) :=
    Set.Icc ((toR q₀).1 - R) ((toR q₀).1 + R) ×ˢ Set.Icc ((toR q₀).2 - R) ((toR q₀).2 + R)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc₀_mem : c₀ ∈ K := by
    have hq₀c₀ : sqDist (toR q₀) c₀ ≤ R ^ 2 := by rw [hR_sq]; exact hF_le q₀ hq₀ c₀
    have h1 : ((toR q₀).1 - c₀.1) ^ 2 ≤ R ^ 2 := by
      unfold sqDist at hq₀c₀; nlinarith [sq_nonneg ((toR q₀).2 - c₀.2)]
    have h2 : ((toR q₀).2 - c₀.2) ^ 2 ≤ R ^ 2 := by
      unfold sqDist at hq₀c₀; nlinarith [sq_nonneg ((toR q₀).1 - c₀.1)]
    have h1' : |(toR q₀).1 - c₀.1| ≤ R := by
      have := (sq_le_sq.mp h1); rwa [abs_of_nonneg hR_nonneg] at this
    have h2' : |(toR q₀).2 - c₀.2| ≤ R := by
      have := (sq_le_sq.mp h2); rwa [abs_of_nonneg hR_nonneg] at this
    rw [abs_le] at h1' h2'
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF_cont : Continuous F := by
    refine Continuous.finset_sup'_apply hS fun q _ => ?_
    unfold sqDist
    fun_prop
  obtain ⟨cstar, -, hcstar_K⟩ := hK_compact.exists_isMinOn ⟨c₀, hc₀_mem⟩ hF_cont.continuousOn
  have hcstar_min : ∀ c : ℝ × ℝ, F cstar ≤ F c := by
    intro c
    by_cases hc : c ∈ K
    · exact hcstar_K hc
    · have hlt : F c₀ < sqDist (toR q₀) c := by
        rw [← hR_sq]
        unfold sqDist
        have hout : ¬ ((toR q₀).1 - R ≤ c.1 ∧ c.1 ≤ (toR q₀).1 + R ∧
            (toR q₀).2 - R ≤ c.2 ∧ c.2 ≤ (toR q₀).2 + R) := by
          intro h; exact hc ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
        by_cases h1 : (toR q₀).1 - R ≤ c.1 ∧ c.1 ≤ (toR q₀).1 + R
        · have h2 : c.2 < (toR q₀).2 - R ∨ (toR q₀).2 + R < c.2 := by
            by_contra h; push Not at h; exact hout ⟨h1.1, h1.2, h.1, h.2⟩
          rcases h2 with h2 | h2 <;> nlinarith [sq_nonneg ((toR q₀).1 - c.1)]
        · have h1' : c.1 < (toR q₀).1 - R ∨ (toR q₀).1 + R < c.1 := by
            by_contra h; push Not at h; exact h1 ⟨h.1, h.2⟩
          rcases h1' with h1' | h1' <;> nlinarith [sq_nonneg ((toR q₀).2 - c.2)]
      exact (hcstar_K hc₀_mem).trans (hlt.le.trans (hF_le q₀ hq₀ c))
  have hcstar_le_r : F cstar ≤ r ^ 2 := (hcstar_min c₀).trans hFc₀_le
  -- Step 2: cstar lies in the convex hull of the boundary points attaining F cstar.
  let B : Finset (ℤ × ℤ) := S.filter fun q => sqDist (toR q) cstar = F cstar
  have hB_sub : B ⊆ S := Finset.filter_subset _ _
  have hB_ne : B.Nonempty := by
    obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup' hS fun q => sqDist (toR q) cstar
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, heq.symm⟩⟩
  have hcstar_hull : cstar ∈ convexHull ℝ ((B.image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    by_contra hnot
    have hclosed : IsClosed (convexHull ℝ ((B.image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :=
      (Finset.finite_toSet _).isClosed_convexHull (𝕜 := ℝ)
    obtain ⟨f, u, hfu, hfB⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    let v : ℝ × ℝ := (f (1, 0), f (0, 1))
    have hf_eq : ∀ p : ℝ × ℝ, f p = p.1 * v.1 + p.2 * v.2 := by
      intro p
      have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hdot : ∀ p : ℝ × ℝ, (p.1 - cstar.1) * v.1 + (p.2 - cstar.2) * v.2 = f p - f cstar := by
      intro p; rw [hf_eq p, hf_eq cstar]; ring
    let δ := u - f cstar
    have hδ : 0 < δ := sub_pos.mpr hfu
    have hB_dot : ∀ q ∈ B, δ < ((toR q).1 - cstar.1) * v.1 + ((toR q).2 - cstar.2) * v.2 := by
      intro q hq
      rw [hdot]
      have hqmem : toR q ∈ convexHull ℝ ((B.image toR : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))
      linarith [hfB _ hqmem]
    have hv_sq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      obtain ⟨qb, hqb⟩ := hB_ne
      have hd := hB_dot qb hqb
      by_contra hle
      push Not at hle
      have hv1 : v.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
      have hv2 : v.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
      rw [hv1, hv2] at hd
      linarith
    let step : ℤ × ℤ → ℝ := fun q =>
      if q ∈ B then δ / (v.1 ^ 2 + v.2 ^ 2)
      else min 1 ((F cstar - sqDist (toR q) cstar) /
        (2 * (2 * |((toR q).1 - cstar.1) * v.1 + ((toR q).2 - cstar.2) * v.2| +
          (v.1 ^ 2 + v.2 ^ 2) + 1)))
    have hstep_pos : ∀ q ∈ S, 0 < step q := by
      intro q hq
      unfold step
      split_ifs with hqB
      · positivity
      · have hlt : sqDist (toR q) cstar < F cstar :=
          lt_of_le_of_ne (hF_le q hq cstar) (fun heq => hqB (Finset.mem_filter.mpr ⟨hq, heq⟩))
        have hgap : 0 < F cstar - sqDist (toR q) cstar := sub_pos.mpr hlt
        have hden : 0 < 2 * (2 * |((toR q).1 - cstar.1) * v.1 + ((toR q).2 - cstar.2) * v.2| +
            (v.1 ^ 2 + v.2 ^ 2) + 1) := by positivity
        exact lt_min zero_lt_one (div_pos hgap hden)
    let t := S.inf' hS step
    have ht_pos : 0 < t := (Finset.lt_inf'_iff hS).mpr hstep_pos
    have hlt_all : ∀ q ∈ S, sqDist (toR q) (cstar + t • v) < F cstar := by
      intro q hq
      have ht_le : t ≤ step q := Finset.inf'_le _ hq
      have hexp : sqDist (toR q) (cstar + t • v) =
          sqDist (toR q) cstar -
            2 * t * (((toR q).1 - cstar.1) * v.1 + ((toR q).2 - cstar.2) * v.2) +
            t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
        unfold sqDist
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hexp]
      unfold step at ht_le
      split_ifs at ht_le with hqB
      · have heq : sqDist (toR q) cstar = F cstar := (Finset.mem_filter.mp hqB).2
        have htv : t * (v.1 ^ 2 + v.2 ^ 2) ≤ δ := (le_div_iff₀ hv_sq).mp ht_le
        have hd := hB_dot q hqB
        nlinarith
      · have hlt : sqDist (toR q) cstar < F cstar :=
          lt_of_le_of_ne (hF_le q hq cstar) (fun heq => hqB (Finset.mem_filter.mpr ⟨hq, heq⟩))
        have ht1 : t ≤ 1 := ht_le.trans (min_le_left _ _)
        set D := ((toR q).1 - cstar.1) * v.1 + ((toR q).2 - cstar.2) * v.2
        set M := 2 * |D| + (v.1 ^ 2 + v.2 ^ 2) + 1
        have hM_pos : 0 < M := by positivity
        have ht2 : t * (2 * M) ≤ F cstar - sqDist (toR q) cstar :=
          (le_div_iff₀ (by positivity)).mp (ht_le.trans (min_le_right _ _))
        have hsq : t ^ 2 ≤ t := by nlinarith
        have habs : -D ≤ |D| := neg_le_abs D
        have hterm : -2 * t * D + t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) ≤ t * M := by
          have h1 : -2 * t * D ≤ t * (2 * |D|) := by nlinarith
          have h2 : t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) ≤ t * (v.1 ^ 2 + v.2 ^ 2) :=
            mul_le_mul_of_nonneg_right hsq hv_sq.le
          nlinarith
        nlinarith
    have hF_lt : F (cstar + t • v) < F cstar := (Finset.sup'_lt_iff hS).mpr hlt_all
    exact hF_lt.not_ge (hcstar_min (cstar + t • v))
  -- Step 3: Carathéodory extracts an affinely independent subset T ⊆ B.image toR of size 1, 2 or 3.
  rw [convexHull_eq_union] at hcstar_hull
  simp only [Set.mem_iUnion, exists_prop] at hcstar_hull
  obtain ⟨T, hT_sub, hT_ind, hcstar_T⟩ := hcstar_hull
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hcstar_T
  have hT_card_le : T.card ≤ 3 := by
    obtain ⟨p₀, hp₀⟩ := hT_ne
    have hLI := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : T → ℝ × ℝ)
      ⟨p₀, hp₀⟩).mp hT_ind
    have hle := hLI.fintype_card_le_finrank
    have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    rw [hfr, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique] at hle
    omega
  have hT_memB : ∀ p ∈ T, ∃ q ∈ B, toR q = p := by
    intro p hp
    exact Finset.mem_image.mp (Finset.mem_coe.mp (hT_sub (Finset.mem_coe.mpr hp)))
  have hT_card_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
  have hcases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · -- 1-point case: cstar = toR a = diskCenter a a a.
    obtain ⟨p₁, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨a, haB, rfl⟩ := hT_memB p₁ (Finset.mem_singleton_self _)
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hcstar_T
    refine ⟨a, hB_sub haB, a, hB_sub haB, a, hB_sub haB, fun q hq => ?_⟩
    have hcenter : diskCenter a a a = cstar := by
      rw [hcstar_T]
      unfold diskCenter toR
      simp only [sub_self, mul_zero, ↓reduceIte]
      ext <;> ring
    rw [hcenter]
    exact (hF_le q hq cstar).trans hcstar_le_r
  · -- 2-point case: cstar = midpoint of a and b = diskCenter a b a.
    obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, haB, rfl⟩ := hT_memB p₁ (by simp)
    obtain ⟨b, hbB, rfl⟩ := hT_memB p₂ (by simp)
    simp only [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hcstar_T
    obtain ⟨w, -, hw⟩ := hcstar_T
    have hc1 : cstar.1 = (1 - w) * (toR a).1 + w * (toR b).1 := by
      have := congrArg Prod.fst hw; simp at this; linarith
    have hc2 : cstar.2 = (1 - w) * (toR a).2 + w * (toR b).2 := by
      have := congrArg Prod.snd hw; simp at this; linarith
    have hda : sqDist (toR a) cstar = F cstar := (Finset.mem_filter.mp haB).2
    have hdb : sqDist (toR b) cstar = F cstar := (Finset.mem_filter.mp hbB).2
    have hdiff : (2 * w - 1) * sqDist (toR a) (toR b) = 0 := by
      have h1 : sqDist (toR a) cstar = w ^ 2 * sqDist (toR a) (toR b) := by
        unfold sqDist; rw [hc1, hc2]; ring
      have h2 : sqDist (toR b) cstar = (1 - w) ^ 2 * sqDist (toR a) (toR b) := by
        unfold sqDist; rw [hc1, hc2]; ring
      linarith
    have hpos := sqDist_pos_of_ne hne
    have hw_half : w = 1 / 2 := by
      rcases mul_eq_zero.mp hdiff with h | h
      · linarith
      · linarith
    refine ⟨a, hB_sub haB, b, hB_sub hbB, a, hB_sub haB, fun q hq => ?_⟩
    have hcenter : diskCenter a b a = cstar := by
      unfold diskCenter
      simp only [sub_self, mul_zero, ↓reduceIte]
      ext <;> simp only [hc1, hc2, hw_half, toR] <;> ring
    rw [hcenter]
    exact (hF_le q hq cstar).trans hcstar_le_r
  · -- 3-point case: a, b, d are non-collinear and cstar is their circumcenter.
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    obtain ⟨a, haB, rfl⟩ := hT_memB p₁ (by simp)
    obtain ⟨b, hbB, rfl⟩ := hT_memB p₂ (by simp)
    obtain ⟨d, hdB, rfl⟩ := hT_memB p₃ (by simp)
    have hΔ : ((b.1 : ℝ) - a.1) * ((d.2 : ℝ) - a.2) -
        ((b.2 : ℝ) - a.2) * ((d.1 : ℝ) - a.1) ≠ 0 :=
      det_ne_zero_of_affineIndependent h12 h13 h23 hT_ind
    have hda : sqDist (toR a) cstar = F cstar := (Finset.mem_filter.mp haB).2
    have hdb : sqDist (toR b) cstar = F cstar := (Finset.mem_filter.mp hbB).2
    have hdd : sqDist (toR d) cstar = F cstar := (Finset.mem_filter.mp hdB).2
    set u₂ : ℝ := (b.1 : ℝ) - a.1
    set v₂ : ℝ := (b.2 : ℝ) - a.2
    set u₃ : ℝ := (d.1 : ℝ) - a.1
    set v₃ : ℝ := (d.2 : ℝ) - a.2
    set Δ : ℝ := u₂ * v₃ - v₂ * u₃
    have heq1 : 2 * u₂ * (cstar.1 - a.1) + 2 * v₂ * (cstar.2 - a.2) = u₂ ^ 2 + v₂ ^ 2 := by
      have : sqDist (toR b) cstar - sqDist (toR a) cstar = 0 := by linarith
      unfold sqDist toR at this
      linear_combination -this
    have heq2 : 2 * u₃ * (cstar.1 - a.1) + 2 * v₃ * (cstar.2 - a.2) = u₃ ^ 2 + v₃ ^ 2 := by
      have : sqDist (toR d) cstar - sqDist (toR a) cstar = 0 := by linarith
      unfold sqDist toR at this
      linear_combination -this
    have hcenter : diskCenter a b d = cstar := by
      unfold diskCenter
      dsimp only
      rw [ite_eq_right hΔ]
      have hΔ' : Δ ≠ 0 := hΔ
      change ((a.1 : ℝ) + ((u₂ ^ 2 + v₂ ^ 2) * v₃ - (u₃ ^ 2 + v₃ ^ 2) * v₂) / (2 * Δ),
        (a.2 : ℝ) + (u₂ * (u₃ ^ 2 + v₃ ^ 2) - u₃ * (u₂ ^ 2 + v₂ ^ 2)) / (2 * Δ)) = cstar
      ext
      · field_simp [hΔ']
        dsimp only [Δ]
        linear_combination v₂ * heq2 - v₃ * heq1
      · field_simp [hΔ']
        dsimp only [Δ]
        linear_combination u₃ * heq1 - u₂ * heq2
    refine ⟨a, hB_sub haB, b, hB_sub hbB, d, hB_sub hdB, fun q hq => ?_⟩
    rw [hcenter]
    exact (hF_le q hq cstar).trans hcstar_le_r

/-! ### Lexicographic order and decoded certificate check -/

private def lexLt (p q : ℤ × ℤ) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 < q.2))

private def lexLe (a b : Pt) : Bool :=
  decide ((point a).1 < (point b).1) ||
    (decide ((point a).1 = (point b).1) && decide ((point a).2 ≤ (point b).2))

private theorem lexLt_irrefl (p : ℤ × ℤ) : lexLt p p = false := by
  simp [lexLt]

private theorem lexLt_trans {p q r : ℤ × ℤ} (h1 : lexLt p q = true) (h2 : lexLt q r = true) :
    lexLt p r = true := by
  simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨e1.trans e2, by omega⟩

private theorem lexLt_of_lexLe_ne {a b : Pt} (hle : lexLe a b = true) (hne : point a ≠ point b) :
    lexLt (point a) (point b) = true := by
  simp only [lexLe, lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hle ⊢
  rcases hle with h | ⟨e, h⟩
  · exact Or.inl h
  · right
    refine ⟨e, lt_of_le_of_ne h fun h2 => hne (Prod.ext e h2)⟩

private theorem pairwise_of_zip_tail {α : Type*} {r : α → α → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∀ (init : List α) (last : α),
      (∀ p ∈ init.zip (init ++ [last]).tail, r p.1 p.2) →
      (init ++ [last]).Pairwise r
  | [], last, _ => List.pairwise_singleton r last
  | a :: rest, last, h => by
    have htail : (rest ++ [last]).Pairwise r :=
      pairwise_of_zip_tail htrans rest last fun p hp =>
        h p (by
          cases rest with
          | nil => simp at hp
          | cons b rest' => exact List.mem_cons_of_mem _ hp)
    cases rest with
    | nil =>
      have hab : r a last := h (a, last) (by simp)
      refine List.Pairwise.cons (fun x hx => ?_) htail
      change x ∈ [last] at hx
      rw [List.mem_singleton.mp hx]
      exact hab
    | cons b rest' =>
      have hab : r a b := h (a, b) (by simp)
      refine List.Pairwise.cons (fun x hx => ?_) htail
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · exact htrans a b x hab ((List.pairwise_cons.mp htail).1 x hx')

private theorem zip_tail_of_pairwise {α : Type*} {r : α → α → Prop} :
    ∀ (init : List α) (last : α),
      (init ++ [last]).Pairwise r →
      ∀ p ∈ init.zip (init ++ [last]).tail, r p.1 p.2
  | [], _, _, _, hp => by simp at hp
  | a :: rest, last, hpw, p, hp => by
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_left, List.mem_singleton] at hp
      subst hp
      exact (List.pairwise_cons.mp hpw).1 last (by simp)
    | cons b rest' =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact (List.pairwise_cons.mp hpw).1 b (by simp)
      · exact zip_tail_of_pairwise (b :: rest') last (List.pairwise_cons.mp hpw).2 p hp'

private def orderOk (P : List Pt) (init : List Pt) (last : Pt) : Bool :=
  P.isEmpty ||
    let S := init ++ [last]
    decide (S.length = P.length) &&
      S.all (fun s => P.any fun q => decide (point s = point q)) &&
      (init.zip S.tail).all fun p => lexLt (point p.1) (point p.2)

private theorem nodup_of_orderOk {P init : List Pt} {last : Pt} (h : orderOk P init last = true) :
    (P.map point).Nodup := by
  classical
  cases P with
  | nil => exact List.nodup_nil
  | cons q₀ Ps =>
    simp only [orderOk, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hlen, hsub⟩, hchain⟩ := h
    let S := init ++ [last]
    have hpw : S.Pairwise fun u v => lexLt (point u) (point v) = true :=
      pairwise_of_zip_tail (r := fun u v => lexLt (point u) (point v) = true)
        (fun _ _ _ h1 h2 => lexLt_trans h1 h2) init last hchain
    have hSnodup : (S.map point).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hpw.imp fun hne heq => by
        rw [heq, lexLt_irrefl] at hne
        exact Bool.false_ne_true hne
    have hfin_sub : (S.map point).toFinset ⊆ ((q₀ :: Ps).map point).toFinset := by
      intro p hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      obtain ⟨q, hq, heq⟩ := hsub s hs
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, heq.symm⟩)
    have hcard : ((q₀ :: Ps).map point).toFinset.card = ((q₀ :: Ps).map point).length := by
      have hSlen : S.length = (q₀ :: Ps).length := hlen
      have h1 : (S.map point).toFinset.card = S.length := by
        rw [List.toFinset_card_of_nodup hSnodup, List.length_map]
      have h2 : (S.map point).toFinset.card ≤ ((q₀ :: Ps).map point).toFinset.card :=
        Finset.card_le_card hfin_sub
      have h3 : ((q₀ :: Ps).map point).toFinset.card ≤ ((q₀ :: Ps).map point).length :=
        List.toFinset_card_le _
      rw [List.length_map] at h3 ⊢
      omega
    rw [List.card_toFinset] at hcard
    have heq := ((q₀ :: Ps).map point).dedup_sublist.eq_of_length hcard
    rw [← heq]
    exact List.nodup_dedup _

private theorem exists_orderOk {P : List Pt} (hnd : (P.map point).Nodup) :
    ∃ init last, orderOk P init last = true ∧
      init.length ≤ P.length ∧ (∀ a ∈ init, a ∈ P) ∧ (P ≠ [] → last ∈ P) := by
  cases P with
  | nil =>
    exact ⟨[], ((0, 0), (0, 0)), by simp [orderOk], by simp, by simp, by simp⟩
  | cons q₀ Ps =>
    let S := (q₀ :: Ps).mergeSort lexLe
    have hperm : S.Perm (q₀ :: Ps) := List.mergeSort_perm (q₀ :: Ps) lexLe
    have hSlen : S.length = (q₀ :: Ps).length := hperm.length_eq
    have hSne : S ≠ [] := by intro h; simp [h] at hSlen
    let init := S.dropLast
    let last := S.getLast hSne
    have hS_eq : init ++ [last] = S := List.dropLast_append_getLast hSne
    have hpw_le : S.Pairwise (fun a b => lexLe a b = true) := by
      refine List.pairwise_mergeSort (le := lexLe)
        (fun a b c h1 h2 => ?_) (fun a b => ?_) (q₀ :: Ps)
      · simp only [lexLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
        rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
        · left; omega
        · left; omega
        · left; omega
        · right; exact ⟨e1.trans e2, by omega⟩
      · simp only [lexLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases lt_trichotomy (point a).1 (point b).1 with h | h | h
        · exact Or.inl (Or.inl h)
        · rcases le_total (point a).2 (point b).2 with h2 | h2
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
        · exact Or.inr (Or.inl h)
    have hSnodup : (S.map point).Nodup := (hperm.map point).nodup_iff.mpr hnd
    have hpw_lt : S.Pairwise (fun a b => lexLt (point a) (point b) = true) := by
      rw [List.Nodup, List.pairwise_map] at hSnodup
      exact (hpw_le.and hSnodup).imp fun ⟨hle, hne⟩ => lexLt_of_lexLe_ne hle hne
    refine ⟨init, last, ?_, ?_, ?_, ?_⟩
    · simp only [orderOk, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.any_eq_true, hS_eq]
      refine ⟨⟨hSlen, fun s hs => ⟨s, hperm.subset hs, rfl⟩⟩, ?_⟩
      intro p hp
      exact zip_tail_of_pairwise init last (hS_eq ▸ hpw_lt) p (hS_eq ▸ hp)
    · rw [← hSlen]; exact List.length_dropLast.trans_le (Nat.sub_le _ _)
    · intro a ha
      exact hperm.subset (hS_eq ▸ List.mem_append_left _ ha)
    · intro _
      exact hperm.subset (List.getLast_mem hSne)

private def check (i : EuclideanPCenterInstance) (c : Cert) : Bool :=
  decide (0 < i.2.1) && decide (0 < i.2.2.1) && decide (0 < i.2.2.2) &&
    orderOk i.1 c.1.1 c.1.2 && decide (c.2.length ≤ i.2.1) &&
    i.1.all fun q => c.2.any fun t =>
      inDisk i.2.2.1 i.2.2.2 (point q) (point t.1) (point t.2.1) (point t.2.2)

private theorem check_sound {i : EuclideanPCenterInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ EuclideanPCenterFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp, hnum⟩, hden⟩, hord⟩, hlen⟩, hcov⟩ := h
  refine ⟨⟨nodup_of_orderOk hord, hp, hden, hnum⟩, ?_⟩
  let pick (j : Fin i.2.1) : ℝ × ℝ :=
    match c.2[j.val]? with
    | some t => diskCenter (point t.1) (point t.2.1) (point t.2.2)
    | none => (0, 0)
  refine ⟨pick, fun q hq => ?_⟩
  obtain ⟨t, ht, hin⟩ := hcov q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  refine ⟨⟨k, hk.trans_le hlen⟩, ?_⟩
  have hpick : pick ⟨k, hk.trans_le hlen⟩ =
      diskCenter (point c.2[k].1) (point c.2[k].2.1) (point c.2[k].2.2) := by
    simp [pick, List.getElem?_eq_getElem hk]
  rw [hpick]
  exact (inDisk_iff hden (point q) (point c.2[k].1) (point c.2[k].2.1) (point c.2[k].2.2)).mp hin

private theorem check_complete {i : EuclideanPCenterInstance}
    (hw : WellFormed i) (hf : EuclideanPCenterFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.1.1.length ≤ i.1.length ∧ c.2.length ≤ i.1.length ∧
      (∀ a ∈ c.1.1, a ∈ i.1) ∧ (i.1 ≠ [] → c.1.2 ∈ i.1) ∧
      (i.1 = [] → c.1.2 = ((0, 0), (0, 0))) ∧
      (∀ t ∈ c.2, t.1 ∈ i.1 ∧ t.2.1 ∈ i.1 ∧ t.2.2 ∈ i.1) := by
  classical
  obtain ⟨hnd, hp, hden, hnum⟩ := hw
  obtain ⟨init, last, hord, hinit_len, hinit_mem, hlast_mem⟩ := exists_orderOk hnd
  by_cases hemp : i.1 = []
  · refine ⟨(([], ((0, 0), (0, 0))), []), ?_, by simp, by simp, by simp, by simp [hemp],
      fun _ => rfl, by simp⟩
    simp [check, hemp, orderOk, hp, hnum, hden]
  · obtain ⟨centers, hcenters⟩ := hf
    let : Nonempty (Fin i.2.1) := ⟨⟨0, hp⟩⟩
    choose! assign hassign using hcenters
    let used : Finset (Fin i.2.1) := i.1.toFinset.image assign
    have hrep : ∀ k ∈ used, ∃ t : Triple,
        (t.1 ∈ i.1 ∧ t.2.1 ∈ i.1 ∧ t.2.2 ∈ i.1) ∧
        ∀ q ∈ i.1, assign q = k →
          inDisk i.2.2.1 i.2.2.2 (point q) (point t.1) (point t.2.1) (point t.2.2) = true := by
      intro k hk
      let G := i.1.toFinset.filter fun q => assign q = k
      have hG_ne : G.Nonempty := by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
      let S : Finset (ℤ × ℤ) := G.image point
      have hS_ne : S.Nonempty := hG_ne.image point
      have hScov : ∃ c : ℝ × ℝ, ∀ p ∈ S, sqDist (toR p) c ≤ radius i ^ 2 := by
        refine ⟨centers k, fun p hp => ?_⟩
        obtain ⟨q, hqG, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hq, hqk⟩ := Finset.mem_filter.mp hqG
        rw [← hqk]
        exact hassign q (List.mem_toFinset.mp hq)
      obtain ⟨pa, hpa, pb, hpb, pd, hpd, htriple⟩ := exists_triple_disk hS_ne hScov
      obtain ⟨a, haG, rfl⟩ := Finset.mem_image.mp hpa
      obtain ⟨b, hbG, rfl⟩ := Finset.mem_image.mp hpb
      obtain ⟨d, hdG, rfl⟩ := Finset.mem_image.mp hpd
      refine ⟨(a, b, d),
        ⟨List.mem_toFinset.mp (Finset.mem_filter.mp haG).1,
         List.mem_toFinset.mp (Finset.mem_filter.mp hbG).1,
         List.mem_toFinset.mp (Finset.mem_filter.mp hdG).1⟩,
        fun q hq hqk => ?_⟩
      rw [inDisk_iff hden]
      exact htriple (point q) (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hqk⟩))
    choose! pick hpick_mem hpick_cov using hrep
    let disks : List Triple := used.toList.map pick
    refine ⟨((init, last), disks), ?_, hinit_len, ?_, hinit_mem, hlast_mem,
      fun h => absurd h hemp, ?_⟩
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
      refine ⟨⟨⟨⟨⟨hp, hnum⟩, hden⟩, hord⟩, ?_⟩, fun q hq => ?_⟩
      · simpa [disks] using Finset.card_le_univ used
      · have hqu : assign q ∈ used :=
          Finset.mem_image_of_mem assign (List.mem_toFinset.mpr hq)
        exact ⟨pick (assign q), List.mem_map_of_mem (Finset.mem_toList.mpr hqu),
          hpick_cov _ hqu q hq rfl⟩
    · simpa [disks] using (Finset.card_image_le (s := i.1.toFinset) (f := assign)).trans
        (List.toFinset_card_le _)
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hpick_mem k (Finset.mem_toList.mp hk)

/-! ### The raw bit-string verifier -/

private def rawPoint (w : Bits) : ℤ × ℤ :=
  (rawInt (firstFrame w), rawInt (afterFrame w))

private theorem rawPoint_decode {w : Bits} {a : Pt} (h : bitDecode w = some a) :
    rawPoint w = point a :=
  Prod.ext (rawInt_decode (decode_pair_fields h).1) (rawInt_decode (decode_pair_fields h).2)

private def rawPtEq (a b : Bits) : Bool :=
  decide (rawPoint a = rawPoint b)

private theorem polyRawPtEq : IsPolyTime fun s => rawPtEq (firstFrame s) (afterFrame s) := by
  have h := combine Bool.and
    ((PolySigned.ofRawInt (polyFirstFrame.comp polyFirstFrame)).eq
      (PolySigned.ofRawInt (polyAfterFrame.comp polyFirstFrame)))
    ((PolySigned.ofRawInt (polyFirstFrame.comp polyAfterFrame)).eq
      (PolySigned.ofRawInt (polyAfterFrame.comp polyAfterFrame)))
  convert h using 2 with s
  simp [rawPtEq, rawPoint, Prod.ext_iff]

private def rawLexLt (a b : Bits) : Bool :=
  lexLt (rawPoint a) (rawPoint b)

private theorem polyRawLexLt : IsPolyTime fun s => rawLexLt (firstFrame s) (afterFrame s) := by
  have ax := PolySigned.ofRawInt (polyFirstFrame.comp polyFirstFrame)
  have ay := PolySigned.ofRawInt (polyFirstFrame.comp polyAfterFrame)
  have bx := PolySigned.ofRawInt (polyAfterFrame.comp polyFirstFrame)
  have by' := PolySigned.ofRawInt (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.or (ax.lt bx) (combine Bool.and (ax.eq bx) (ay.lt by'))

private def hitRaw (rq t : Bits) : Bool :=
  let rad := firstFrame rq
  let q := afterFrame rq
  let a := firstFrame t
  let b := firstFrame (afterFrame t)
  let d := afterFrame (afterFrame t)
  inDisk (decodeNat (firstFrame rad)) (decodeNat (afterFrame rad))
    (rawPoint q) (rawPoint a) (rawPoint b) (rawPoint d)

private theorem polyHitRaw : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) := by
  have rq := polyFirstFrame
  have rad := rq.comp polyFirstFrame
  have numZ := PolySigned.ofNat (rad.comp polyFirstFrame)
  have denZ := PolySigned.ofNat (rad.comp polyAfterFrame)
  have q := rq.comp polyAfterFrame
  have t := polyAfterFrame
  have a := t.comp polyFirstFrame
  have b := (t.comp polyAfterFrame).comp polyFirstFrame
  have d := (t.comp polyAfterFrame).comp polyAfterFrame
  have qx := PolySigned.ofRawInt (q.comp polyFirstFrame)
  have qy := PolySigned.ofRawInt (q.comp polyAfterFrame)
  have ax := PolySigned.ofRawInt (a.comp polyFirstFrame)
  have ay := PolySigned.ofRawInt (a.comp polyAfterFrame)
  have bx := PolySigned.ofRawInt (b.comp polyFirstFrame)
  have by' := PolySigned.ofRawInt (b.comp polyAfterFrame)
  have dx := PolySigned.ofRawInt (d.comp polyFirstFrame)
  have dy := PolySigned.ofRawInt (d.comp polyAfterFrame)
  have u₂ := bx.sub ax
  have v₂ := by'.sub ay
  have u₃ := dx.sub ax
  have v₃ := dy.sub ay
  have Δ := (u₂.mul v₃).sub (v₂.mul u₃)
  have ex0 := denZ.mul ((qx.add qx).sub (ax.add bx))
  have ey0 := denZ.mul ((qy.add qy).sub (ay.add by'))
  have rhs0 := numZ.add numZ
  have ok0 := ((ex0.mul ex0).add (ey0.mul ey0)).le (rhs0.mul rhs0)
  have s₂ := (u₂.mul u₂).add (v₂.mul v₂)
  have s₃ := (u₃.mul u₃).add (v₃.mul v₃)
  have D := Δ.add Δ
  have cx := (D.mul (qx.sub ax)).sub ((s₂.mul v₃).sub (s₃.mul v₂))
  have cy := (D.mul (qy.sub ay)).sub ((u₂.mul s₃).sub (u₃.mul s₂))
  have ex1 := denZ.mul cx
  have ey1 := denZ.mul cy
  have rhs1 := numZ.mul D
  have ok1 := ((ex1.mul ex1).add (ey1.mul ey1)).le (rhs1.mul rhs1)
  have h := polyIteB (Δ.eq PolySigned.zero) ok0 ok1
  convert h using 2 with s
  simp only [Function.comp_apply, hitRaw, inDisk, rawPoint, two_mul, sq, decide_eq_true_eq]

private def verify (pr : Bits × Bits) : Bool :=
  let x := pr.1
  let w := pr.2
  let P := firstFrame x
  let p := firstFrame (afterFrame x)
  let rad := afterFrame (afterFrame x)
  let num := firstFrame rad
  let den := afterFrame rad
  let ord := firstFrame w
  let init := firstFrame ord
  let last := afterFrame ord
  let S := init ++ delimit last
  let disks := afterFrame w
  (bitDecode (α := EuclideanPCenterInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    !p.isEmpty && !num.isEmpty && !den.isEmpty &&
    (P.isEmpty ||
      (all2 (fun _ _ _ => true) [] S P &&
        allF (fun ps s => anyF rawPtEq s ps) P S &&
        all2 (fun _ u v => rawLexLt u v) [] init (afterFrame S))) &&
    !frameLt p disks &&
    allF (fun ctx q => anyF hitRaw (delimit (firstFrame ctx) ++ q) (afterFrame ctx))
      (delimit rad ++ disks) P

private theorem polyVerify : IsPolyTime verify := by
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hp := polyDecodable_prod hc hc
  have ht := polyDecodable_prod hp (polyDecodable_prod hp hp)
  have hi : PolyDecodable EuclideanPCenterInstance :=
    polyDecodable_prod (polyDecodable_list hp)
      (polyDecodable_prod polyDecodable_nat hc)
  have hw : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_list hp) hp) (polyDecodable_list ht)
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have P := x.comp polyFirstFrame
  have p := (x.comp polyAfterFrame).comp polyFirstFrame
  have rad := (x.comp polyAfterFrame).comp polyAfterFrame
  have num := rad.comp polyFirstFrame
  have den := rad.comp polyAfterFrame
  have ord := w.comp polyFirstFrame
  have init := ord.comp polyFirstFrame
  have last := ord.comp polyAfterFrame
  have S := polyAppend init (last.comp polyDelimit)
  have disks := w.comp polyAfterFrame
  have hlen := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) S P
  have hsub := polyAllF (P := fun ps u => anyF rawPtEq u ps)
    (polyAnyF polyRawPtEq polyAfterFrame polyFirstFrame) P S
  have hchain := polyAll2 (P := fun _ u v => rawLexLt u v)
      (by
        have h := (polyPack (polyAfterFrame.comp polyFirstFrame)
          (polyAfterFrame.comp polyAfterFrame)).comp polyRawLexLt
        simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h)
      (polyConst []) init (S.comp polyAfterFrame)
  have hord := combine Bool.or (P.comp polyIsEmpty)
    (combine Bool.and (combine Bool.and hlen hsub) hchain)
  have hcov := polyAllF
    (P := fun ctx q => anyF hitRaw (delimit (firstFrame ctx) ++ q) (afterFrame ctx))
    (polyAnyF polyHitRaw (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame))
    (polyPack rad disks) P
  have h := combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (hi _ x) (hw _ w))
              (polyNotB (p.comp polyIsEmpty)))
            (polyNotB (num.comp polyIsEmpty)))
          (polyNotB (den.comp polyIsEmpty)))
        hord)
      (polyNotB (polyFrameLt p disks)))
    hcov
  apply polyFromRaw h
  intro pr
  rw [show bitEncode pr = delimit (bitEncode pr.1) ++ bitEncode pr.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem decode_append_singleton {α : Type} [BitstringEncoding α]
    {xs a : Bits} {as : List α} {x : α}
    (hxs : bitDecode (α := List α) xs = some as) (ha : bitDecode (α := α) a = some x) :
    bitDecode (α := List α) (xs ++ delimit a) = some (as ++ [x]) ∧
      bitDecode (α := List α) (afterFrame (xs ++ delimit a)) = some (as ++ [x]).tail := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hxs
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hxs
  have heq : xs = (bs.map delimit).flatten := blocks_decode_sound hbs
  have hcat : xs ++ delimit a = ((bs ++ [a]).map delimit).flatten := by
    simp [heq]
  have h1 : bitDecode (α := List α) (xs ++ delimit a) = some (as ++ [x]) := by
    change (undelimitBlocks (xs ++ delimit a)).bind (List.mapM bitDecode) = some (as ++ [x])
    rw [hcat, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hmap]
    simp [ha]
  refine ⟨h1, ?_⟩
  cases bs with
  | nil =>
    have has : as = [] := by simpa using hmap.symm
    subst has
    have he : xs = [] := by simpa using heq
    subst he
    rw [List.nil_append, ← List.append_nil (delimit a), afterFrame_delimit]
    rfl
  | cons b bs' =>
    rw [List.mapM_cons] at hmap
    cases hb : bitDecode (α := α) b with
    | none => simp [hb] at hmap
    | some y =>
      cases hbs' : bs'.mapM (bitDecode (α := α)) with
      | none => simp [hb, hbs'] at hmap
      | some ys =>
        have has : y :: ys = as := by simpa [hb, hbs'] using hmap
        subst has
        have haf : afterFrame (xs ++ delimit a) = ((bs' ++ [a]).map delimit).flatten := by
          rw [hcat]
          simp [List.cons_append]
        change (undelimitBlocks (afterFrame (xs ++ delimit a))).bind (List.mapM bitDecode) =
          some (ys ++ [x])
        rw [haf, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hbs']
        simp [ha]

private theorem isEmpty_of_decode_list {α : Type} [BitstringEncoding α]
    {xs : Bits} {as : List α} (h : bitDecode (α := List α) xs = some as) :
    xs.isEmpty = as.isEmpty := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp h
  have heq : xs = (bs.map delimit).flatten := blocks_decode_sound hbs
  have hlen : as.length = bs.length := length_eq_of_mapM_eq_some bitDecode hmap
  cases bs with
  | nil =>
    have : as = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    simp [heq]
  | cons b bs' =>
    have hne : as ≠ [] := by intro h0; simp [h0] at hlen
    have hxne : xs ≠ [] := by
      rw [heq]
      simp only [List.map_cons, List.flatten_cons]
      intro h0
      have := congrArg List.length h0
      simp [length_delimit] at this
    simp [List.isEmpty_eq_false_iff.mpr hne, List.isEmpty_eq_false_iff.mpr hxne]

private theorem verify_decode {x w : Bits} {i : EuclideanPCenterInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  obtain ⟨hP, hrest⟩ := decode_pair_fields hx
  obtain ⟨hp, hrad⟩ := decode_pair_fields hrest
  obtain ⟨hnum, hden⟩ := decode_pair_fields hrad
  obtain ⟨hord, hdisks⟩ := decode_pair_fields hw
  obtain ⟨hinit, hlast⟩ := decode_pair_fields hord
  have hp_eq : decodeNat (firstFrame (afterFrame x)) = i.2.1 := Option.some.inj hp
  have hnum_eq : decodeNat (firstFrame (afterFrame (afterFrame x))) = i.2.2.1 :=
    Option.some.inj hnum
  have hden_eq : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 :=
    Option.some.inj hden
  have hpos_iff {s : Bits} {n : ℕ} (hs : decodeNat s = n) :
      (!s.isEmpty) = decide (0 < n) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← hs]
    exact not_congr (decodeNat_eq_zero_iff s).symm
  obtain ⟨hS, hStail⟩ := decode_append_singleton hinit hlast
  let Sbits := firstFrame (firstFrame w) ++ delimit (afterFrame (firstFrame w))
  have hord_eq :
      ((firstFrame x).isEmpty ||
        (all2 (fun _ _ _ => true) [] Sbits (firstFrame x) &&
          allF (fun ps s => anyF rawPtEq s ps) (firstFrame x) Sbits &&
          all2 (fun _ u v => rawLexLt u v) [] (firstFrame (firstFrame w)) (afterFrame Sbits))) =
      orderOk i.1 c.1.1 c.1.2 := by
    rw [isEmpty_of_decode_list hP,
      all2_decode (Q := fun (_ _ : Pt) => true) hS hP (fun _ _ _ _ _ _ => rfl),
      allF_decode (Q := fun s => i.1.any fun q => decide (point s = point q)) hS (fun b s hb => by
        refine anyF_decode hP fun b' q hb' => ?_
        rw [rawPtEq, rawPoint_decode hb, rawPoint_decode hb']),
      all2_decode (Q := fun u v => lexLt (point u) (point v)) hinit hStail
        (fun _ _ _ _ hu hv => by rw [rawLexLt, rawPoint_decode hu, rawPoint_decode hv])]
    have hall : ((c.1.1 ++ [c.1.2]).zip i.1).all (fun _ => true) = true := by simp
    have hlen_tail : c.1.1.length = (c.1.1 ++ [c.1.2]).tail.length := by
      cases c.1.1 <;> simp
    simp only [orderOk, hall, hlen_tail, Bool.and_true, decide_true, Bool.true_and]
  have hcov_eq :
      allF (fun ctx q => anyF hitRaw (delimit (firstFrame ctx) ++ q) (afterFrame ctx))
        (delimit (afterFrame (afterFrame x)) ++ afterFrame w) (firstFrame x) =
      i.1.all fun q => c.2.any fun t =>
        inDisk i.2.2.1 i.2.2.2 (point q) (point t.1) (point t.2.1) (point t.2.2) := by
    refine allF_decode hP fun b q hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hdisks fun bt t hbt => ?_
    obtain ⟨ha, hbd⟩ := decode_pair_fields hbt
    obtain ⟨hbb, hd⟩ := decode_pair_fields hbd
    simp only [hitRaw, firstFrame_delimit, afterFrame_delimit, hnum_eq, hden_eq,
      rawPoint_decode hb, rawPoint_decode ha, rawPoint_decode hbb, rawPoint_decode hd]
  have hflt : (!frameLt (firstFrame (afterFrame x)) (afterFrame w)) =
      decide (c.2.length ≤ i.2.1) := by
    rw [frameLt_decode hdisks, hp_eq, Bool.eq_iff_iff]
    simp
  dsimp only [Sbits] at hord_eq
  simp only [verify, check, hx, hw, Option.isSome_some, Bool.true_and,
    hpos_iff hp_eq, hpos_iff hnum_eq, hpos_iff hden_eq, hord_eq, hflt, hcov_eq]

/-! ### Bounding the certificate length -/

private theorem pt_encode_length_le {w : Bits} {a : Pt} (h : bitDecode w = some a) :
    (bitEncode a).length ≤ 2 * w.length + 8 := by
  rcases a with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  have h1 := NatPair.decoded_payload_length_le hp
  have h2 := NatPair.decoded_payload_length_le hr
  change (delimit (delimit (encodeNat a1) ++ encodeNat a2) ++
    (delimit (encodeNat b1) ++ encodeNat b2)).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

private theorem pt_list_encode_length_le (L : List Pt) (B : ℕ)
    (hB : ∀ a ∈ L, (bitEncode a).length ≤ B) :
    (bitEncode L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    have ha := hB a List.mem_cons_self
    have ht := ih fun b hb => hB b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit]
    omega

private theorem triple_list_encode_length_le (L : List Triple) (B : ℕ)
    (hB : ∀ t ∈ L, (bitEncode t.1).length ≤ B ∧ (bitEncode t.2.1).length ≤ B ∧
      (bitEncode t.2.2).length ≤ B) :
    (bitEncode L).length ≤ L.length * (10 * B + 5) := by
  induction L with
  | nil => simp; rfl
  | cons t L ih =>
    obtain ⟨h1, h2, h3⟩ := hB t List.mem_cons_self
    have ht := ih fun u hu => hB u (List.mem_cons_of_mem _ hu)
    change (delimit (delimit (bitEncode t.1) ++
      (delimit (bitEncode t.2.1) ++ bitEncode t.2.2)) ++ bitEncode L).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit]
    omega

private theorem cert_length_le {x : Bits} {i : EuclideanPCenterInstance} {c : Cert}
    (hx : bitDecode x = some i)
    (hinit_len : c.1.1.length ≤ i.1.length) (hdisks_len : c.2.length ≤ i.1.length)
    (hinit_mem : ∀ a ∈ c.1.1, a ∈ i.1)
    (hlast_mem : i.1 ≠ [] → c.1.2 ∈ i.1)
    (hlast_nil : i.1 = [] → c.1.2 = ((0, 0), (0, 0)))
    (hdisks_mem : ∀ t ∈ c.2, t.1 ∈ i.1 ∧ t.2.1 ∈ i.1 ∧ t.2.2 ∈ i.1) :
    (bitEncode c).length ≤ 36 * x.length ^ 2 + 175 * x.length + 21 := by
  have hpt : ∀ a ∈ i.1, (bitEncode a).length ≤ 2 * x.length + 9 := by
    intro a ha
    let f (b : Pt) := ((bitEncode b).length - 8) / 2
    have hsum := sum_le_of_decode f
      (fun _ _ h => by have := pt_encode_length_le h; unfold f; omega)
      (decode_pair_fields hx).1
    have hmem := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) ha)).trans hsum
    have hfr := length_frames x
    unfold f at hmem
    omega
  have hlast_le : (bitEncode c.1.2).length ≤ 2 * x.length + 9 := by
    by_cases hemp : i.1 = []
    · rw [hlast_nil hemp]
      have : (bitEncode (((0, 0), (0, 0)) : Pt)).length = 4 := by decide
      omega
    · exact hpt c.1.2 (hlast_mem hemp)
  have hP_len : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hinit_enc := (pt_list_encode_length_le c.1.1 (2 * x.length + 9)
    (fun a ha => hpt a (hinit_mem a ha))).trans
    (Nat.mul_le_mul_right _ (hinit_len.trans hP_len))
  have hdisks_enc := (triple_list_encode_length_le c.2 (2 * x.length + 9)
    (fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hdisks_mem t ht
      exact ⟨hpt _ h1, hpt _ h2, hpt _ h3⟩)).trans
    (Nat.mul_le_mul_right _ (hdisks_len.trans hP_len))
  change (delimit (delimit (bitEncode c.1.1) ++ bitEncode c.1.2) ++ bitEncode c.2).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **EUCLIDEAN p-CENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem euclideanPCenter_mem_NP :
    euclideanPCenterDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 36 * Polynomial.X ^ 2 + Polynomial.C 175 * Polynomial.X + Polynomial.C 21,
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EuclideanPCenterInstance) x with
  | none => simp [euclideanPCenterDec, hx, verify]
  | some i =>
    simp only [euclideanPCenterDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using cert_length_le hx h1 h2 h3 h4 h5 h6
      · rw [verify_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter
