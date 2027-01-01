/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EuclideanPCenterDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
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

A certificate is a list of triples of encoded points. The verifier `check` tests that the points of
the instance are distinct, that `p`, `num` and `den` are positive, that the certificate has at most
`p` triples, and that every point of the instance lies in the disk of radius `num / den` around the
center given by some triple. A yes-instance has an accepted certificate of at most `|P|` triples of
points of the instance (`check_complete`), however large the binary budget `p` is.

The verifier is a Boolean program on the decoded instance and certificate, and
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into membership in NP. Its integer
arithmetic runs on pairs `(a, b)` of natural numbers standing for `a - b` (`PolyInt`).

## Sources

* Problem formulation: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*
  (web edition, 2000), problem MINIMUM GEOMETRIC DISK COVER; N. Megiddo and K. J. Supowit,
  "On the complexity of some common geometric location problems", SIAM Journal on Computing 13
  (1984), 182-196, doi:10.1137/0213014 (not read; unverified).
* Membership proof: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter

open GeometricTravelingSalesman (point toInt)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Triple := Pt × Pt × Pt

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

/-! ### The certificate check -/

private def check (z : EuclideanPCenterInstance × List Triple) : Bool :=
  decide (z.1.1.map point).Nodup && decide (0 < z.1.2.1) && decide (0 < z.1.2.2.1) &&
    decide (0 < z.1.2.2.2) && decide (z.2.length ≤ z.1.2.1) &&
    z.1.1.all fun q => z.2.any fun t =>
      inDisk z.1.2.2.1 z.1.2.2.2 (point q) (point t.1) (point t.2.1) (point t.2.2)

private theorem check_sound {i : EuclideanPCenterInstance} {c : List Triple}
    (h : check (i, c) = true) : WellFormed i ∧ EuclideanPCenterFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hnd, hp⟩, hnum⟩, hden⟩, hlen⟩, hcov⟩ := h
  refine ⟨⟨hnd, hp, hden, hnum⟩, ?_⟩
  let pick (j : Fin i.2.1) : ℝ × ℝ :=
    match c[j.val]? with
    | some t => diskCenter (point t.1) (point t.2.1) (point t.2.2)
    | none => (0, 0)
  refine ⟨pick, fun q hq => ?_⟩
  obtain ⟨t, ht, hin⟩ := hcov q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  refine ⟨⟨k, hk.trans_le hlen⟩, ?_⟩
  have hpick : pick ⟨k, hk.trans_le hlen⟩ =
      diskCenter (point c[k].1) (point c[k].2.1) (point c[k].2.2) := by
    simp [pick, List.getElem?_eq_getElem hk]
  rw [hpick]
  exact (inDisk_iff hden (point q) (point c[k].1) (point c[k].2.1) (point c[k].2.2)).mp hin

private theorem check_complete {i : EuclideanPCenterInstance}
    (hw : WellFormed i) (hf : EuclideanPCenterFeasible i) :
    ∃ c : List Triple, check (i, c) = true ∧ c.length ≤ i.1.length ∧
      ∀ t ∈ c, t.1 ∈ i.1 ∧ t.2.1 ∈ i.1 ∧ t.2.2 ∈ i.1 := by
  classical
  obtain ⟨hnd, hp, hden, hnum⟩ := hw
  obtain ⟨centers, hcenters⟩ := hf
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
  refine ⟨disks, ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨hnd, hp⟩, hnum⟩, hden⟩, ?_⟩, fun q hq => ?_⟩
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

/-! ### The check runs in polynomial time -/

attribute [local fun_prop] PolyRaw.le

section PolyInt

variable {α : Type} [BitstringEncoding α] {f g : α → ℤ}

/-- There is a raw polynomial-time map `F : α → ℕ × ℕ` with `f a = (F a).1 - (F a).2` in `ℤ` for
every `a`. -/
@[fun_prop]
private def PolyInt (f : α → ℤ) : Prop := ∃ F : α → ℕ × ℕ, PolyRaw F ∧ ∀ a, f a = toInt (F a)

@[fun_prop]
private theorem PolyInt.ofPair {F : α → ℕ × ℕ} (hF : PolyRaw F) :
    PolyInt fun a => toInt (F a) := ⟨F, hF, fun _ => rfl⟩

@[fun_prop]
private theorem PolyInt.natCast {n : α → ℕ} (hn : PolyRaw n) : PolyInt fun a => (n a : ℤ) :=
  ⟨fun a => (n a, 0), by fun_prop, fun a => by simp [toInt]⟩

@[fun_prop]
private theorem PolyInt.const (z : ℤ) : PolyInt fun _ : α => z :=
  ⟨fun _ => (z.toNat, (-z).toNat), .const _, fun _ => (Int.toNat_sub_toNat_neg z).symm⟩

@[fun_prop]
private theorem PolyInt.add (hf : PolyInt f) (hg : PolyInt g) : PolyInt fun a => f a + g a := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun a => ((F a).1 + (G a).1, (F a).2 + (G a).2), by fun_prop, fun a => ?_⟩
  simp only [hf, hg, toInt]
  push_cast
  ring

@[fun_prop]
private theorem PolyInt.sub (hf : PolyInt f) (hg : PolyInt g) : PolyInt fun a => f a - g a := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun a => ((F a).1 + (G a).2, (F a).2 + (G a).1), by fun_prop, fun a => ?_⟩
  simp only [hf, hg, toInt]
  push_cast
  ring

@[fun_prop]
private theorem PolyInt.mul (hf : PolyInt f) (hg : PolyInt g) : PolyInt fun a => f a * g a := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun a => ((F a).1 * (G a).1 + (F a).2 * (G a).2, (F a).1 * (G a).2 + (F a).2 * (G a).1),
    by fun_prop, fun a => ?_⟩
  simp only [hf, hg, toInt]
  push_cast
  ring

@[fun_prop]
private theorem PolyInt.le (hf : PolyInt f) (hg : PolyInt g) :
    PolyRaw fun a => decide (f a ≤ g a) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine (show PolyRaw fun a => decide ((F a).1 + (G a).2 ≤ (G a).1 + (F a).2) by
    fun_prop).congr fun a => decide_eq_decide.mpr ?_
  simp only [hf, hg, toInt]
  omega

@[fun_prop]
private theorem PolyInt.eq (hf : PolyInt f) (hg : PolyInt g) :
    PolyRaw fun a => decide (f a = g a) :=
  (show PolyRaw fun a => decide (f a ≤ g a) && decide (g a ≤ f a) by fun_prop).congr fun a => by
    rw [← Bool.decide_and, decide_eq_decide]
    exact le_antisymm_iff.symm

end PolyInt

private theorem polyRaw_check : PolyRaw check := by
  have hnd : PolyRaw fun z : EuclideanPCenterInstance × List Triple =>
      decide (z.1.1.map point).Nodup := by
    refine (PolyRaw.listPairwise (h := fun z : EuclideanPCenterInstance × List Triple => z.1.1)
      (R := fun _ a b => !decide (toInt a.1 = toInt b.1 ∧ toInt a.2 = toInt b.2))
      (by fun_prop) (by fun_prop)).congr fun z => decide_eq_decide.mpr ?_
    simp [List.Nodup, List.pairwise_map, point, imp_iff_not_or]
  have hdisk : PolyRaw fun w : ((EuclideanPCenterInstance × List Triple) × Pt) × Triple =>
      inDisk w.1.1.1.2.2.1 w.1.1.1.2.2.2 (point w.1.2) (point w.2.1) (point w.2.2.1)
        (point w.2.2.2) := by
    simp only [inDisk, point, sq]
    fun_prop
  unfold check
  fun_prop

/-- **EUCLIDEAN p-CENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem euclideanPCenter_mem_NP :
    euclideanPCenterDec ∈ Cslib.Complexity.NP := by
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hp := polyDecodable_prod hc hc
  have kc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have kp := polyCanonical_prod kc kc
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EuclideanPCenterFeasible i)
    (polyCanonical_prod (polyCanonical_list kp) (polyCanonical_prod polyCanonical_nat kc))
    (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod polyDecodable_nat hc))
    (polyCanonical_list (polyCanonical_prod kp (polyCanonical_prod kp kp)))
    (polyDecodable_list (polyDecodable_prod hp (polyDecodable_prod hp hp)))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := EuclideanPCenterInstance) x <;> simp [euclideanPCenterDec, hx]
  · obtain ⟨c, hc, hlen, hmem⟩ := check_complete hw hf
    refine ⟨c, hc, ?_⟩
    have hi := PolyRaw.length_encode_fst_le i
    have hpt (a : Pt) (ha : a ∈ i.1) := (PolyRaw.length_encode_mem_le ha).trans hi
    refine (PolyRaw.length_encode_list_le c (5 * (bitEncode i).length + 2) fun t ht => ?_).trans ?_
    · obtain ⟨ha, hb, hd⟩ := hmem t ht
      have h₁ := hpt _ ha
      have h₂ := hpt _ hb
      have h₃ := hpt _ hd
      rw [PolyRaw.length_encode_prod t, PolyRaw.length_encode_prod t.2]
      omega
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.mul_le_mul (hlen.trans ((PolyRaw.length_le_encode_list _).trans hi)) (by omega)

end MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter
