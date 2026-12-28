/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The maximal invariant set of an affine Smale horseshoe

The integer iterates carry the square to compact sets. Their intersection is closed and
contained in the original square. Applying the map to the intersection shifts its integer
index by one. Only continuity in both directions and bijectivity are needed here.
-/

@[expose] public section

namespace WantedExt.Dynamics.SmaleHorseshoeMapWanted

open Set

/-- The plane `ℝ²`, modelled as `EuclideanSpace ℝ (Fin 2)` with coordinates `x 0` and `x 1`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit square `S = [0, 1]²`. -/
def unitSquare : Set Plane :=
  {x | (x : Fin 2 → ℝ) 0 ∈ Icc (0 : ℝ) 1 ∧ (x : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1}

/-- The horizontal strip `[0, 1] × I` over a set `I ⊆ ℝ` of second coordinates. -/
def horizontalStrip (I : Set ℝ) : Set Plane :=
  {x | (x : Fin 2 → ℝ) 0 ∈ Icc (0 : ℝ) 1 ∧ (x : Fin 2 → ℝ) 1 ∈ I}

/-- The vertical strip `J × [0, 1]` over a set `J ⊆ ℝ` of first coordinates. -/
def verticalStrip (J : Set ℝ) : Set Plane :=
  {x | (x : Fin 2 → ℝ) 0 ∈ J ∧ (x : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1}

/-- The diagonal map `(x₀, x₁) ↦ (sx * x₀, sy * x₁)` of the plane. -/
def diagMap (sx sy : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![sx * (x : Fin 2 → ℝ) 0, sy * (x : Fin 2 → ℝ) 1]

/-- For some real numbers `a` and `b`, `I = [a, b]`, `I ⊆ [0, 1]` and `b - a = len`.
If `len ≥ 0`, the interval has length `len`. If `len < 0`, `I` is empty. -/
def IsSubinterval (I : Set ℝ) (len : ℝ) : Prop :=
  ∃ a b : ℝ, I = Icc a b ∧ b - a = len ∧ Icc a b ⊆ Icc (0 : ℝ) 1

/-- **Affine Smale horseshoe map.** Let `lam > 2` and `0 < mu < 1/2` be real constants, let
`I 0` and `I 1` be disjoint closed intervals of length `1 / lam` inside `[0, 1]`, and let `J 0`
and `J 1` be disjoint closed intervals of length `mu` inside `[0, 1]`. A `C¹` diffeomorphism `F`
of the plane (modelled as an `Equiv.Perm` with `C¹` forward map and `C¹` inverse) is an affine
Smale horseshoe map with horizontal strips `Hᵢ = [0, 1] × I i` and vertical strips
`Vᵢ = J i × [0, 1]` when:

1. `F(H₀) = V₀` and `F` is affine on `H₀` with constant diagonal Jacobian `diag(μ, λ)`: for some
  fixed stretches `sx`, `sy` with `sx = μ` and `sy = λ` (hence `|sx| = μ`, `|sy| = λ` and
  `sx * sy > 0`) and some fixed translation `c`, `F x = c + (sx * x₀, sy * x₁)` for all
  `x ∈ H₀`.
2. `F(H₁) = V₁` and `F` is affine on `H₁` with constant diagonal Jacobian either `diag(μ, λ)`
  or `diag(-μ, -λ)`: for some fixed stretches `sx`, `sy` with
  `(sx = μ ∧ sy = λ) ∨ (sx = -μ ∧ sy = -λ)` (hence `|sx| = μ`, `|sy| = λ` and `sx * sy > 0`)
  and some fixed translation `c`, `F x = c + (sx * x₀, sy * x₁)` for all `x ∈ H₁`. The two
  global sign conventions are orientation preserving on both strips, or both axes reversed on
  `H₁`; both preserve planar orientation since the Jacobian determinant `sx * sy = μ * λ > 0`.
3. every point of `S ∖ (H₀ ∪ H₁)` is mapped strictly outside `S`, `F(S) ∩ S = V₀ ∪ V₁`, and
  `F⁻¹(S) ∩ S = H₀ ∪ H₁`.

Here `F` is a diffeomorphism of the whole plane.

Sources: S. Smale, "Differentiable dynamical systems", Bulletin of the American Mathematical
Society 73 (1967), no. 6, 747–817, Section I.5 (the horseshoe diffeomorphism),
https://doi.org/10.1090/S0002-9904-1967-11798-1; A. Katok and B. Hasselblatt, Introduction to
the Modern Theory of Dynamical Systems, Cambridge University Press, 1995, Section 2.5 (hyperbolic
sets and the linear horseshoe), https://doi.org/10.1017/CBO9780511809187; J. Guckenheimer and
P. Holmes, Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields,
Springer, 1983, Section 5.1, https://doi.org/10.1007/978-1-4612-1140-2. -/
def IsAffineSmaleHorseshoe (lam mu : ℝ) (I J : Fin 2 → Set ℝ)
    (F : Equiv.Perm Plane) : Prop :=
  2 < lam ∧
  0 < mu ∧ mu < 1 / 2 ∧
  (∀ i, IsSubinterval (I i) (1 / lam)) ∧
  (∀ i, IsSubinterval (J i) mu) ∧
  Disjoint (I 0) (I 1) ∧ Disjoint (J 0) (J 1) ∧
  ContDiff ℝ 1 ⇑F ∧ ContDiff ℝ 1 ⇑F.symm ∧
  (⇑F '' horizontalStrip (I 0) = verticalStrip (J 0) ∧
    ∃ sx sy : ℝ, ∃ c : Plane, sx = mu ∧ sy = lam ∧ sx * sy > 0 ∧
      ∀ x ∈ horizontalStrip (I 0), ⇑F x = c + diagMap sx sy x) ∧
  (⇑F '' horizontalStrip (I 1) = verticalStrip (J 1) ∧
    ∃ sx sy : ℝ, ∃ c : Plane, ((sx = mu ∧ sy = lam) ∨ (sx = -mu ∧ sy = -lam)) ∧
      sx * sy > 0 ∧
      ∀ x ∈ horizontalStrip (I 1), ⇑F x = c + diagMap sx sy x) ∧
  (∀ x ∈ unitSquare \ (horizontalStrip (I 0) ∪ horizontalStrip (I 1)),
    ⇑F x ∉ unitSquare) ∧
  ((⇑F '' unitSquare) ∩ unitSquare = verticalStrip (J 0) ∪ verticalStrip (J 1)) ∧
  ((⇑F ⁻¹' unitSquare) ∩ unitSquare = horizontalStrip (I 0) ∪ horizontalStrip (I 1))

/-- **Maximal invariant set.** The maximal invariant set of `F` in the unit square `S` is
`Λ = ⋂_{n ∈ ℤ} Fⁿ(S)`. -/
def maximalInvariantSet (F : Equiv.Perm Plane) : Set Plane :=
  ⋂ n : ℤ, ⇑(F ^ n) '' unitSquare

/-- **The maximal invariant set of an affine Smale horseshoe is compact and invariant.** Let `F`
be an affine Smale horseshoe map on `S = [0, 1]²` with expansion `lam`, contraction `mu`,
horizontal intervals `I` and vertical intervals `J`. Then its maximal invariant set
`Λ = ⋂_{n ∈ ℤ} Fⁿ(S)` is compact and `F`-invariant (`F(Λ) = Λ`).

Sources: S. Smale, "Differentiable dynamical systems", Bulletin of the American Mathematical
Society 73 (1967), no. 6, 747–817, Section I.5,
https://doi.org/10.1090/S0002-9904-1967-11798-1; A. Katok and B. Hasselblatt, Introduction to
the Modern Theory of Dynamical Systems, Cambridge University Press, 1995, Section 2.5,
https://doi.org/10.1017/CBO9780511809187; J. Guckenheimer and P. Holmes, Nonlinear
Oscillations, Dynamical Systems, and Bifurcations of Vector Fields, Springer, 1983, Section 5.1,
https://doi.org/10.1007/978-1-4612-1140-2. -/
theorem maximal_invariant_compact_invariant
    (lam mu : ℝ) (I J : Fin 2 → Set ℝ) (F : Equiv.Perm Plane)
    (_h : IsAffineSmaleHorseshoe lam mu I J F) :
    IsCompact (maximalInvariantSet F) ∧ ⇑F '' maximalInvariantSet F = maximalInvariantSet F := by
  obtain ⟨-, -, -, -, -, -, -, hF, hG, -⟩ := _h
  have hS : IsCompact unitSquare := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
    have he : unitSquare = e ⁻¹' Icc 0 1 := by
      ext x
      change (x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1) ↔
        (0 : Fin 2 → ℝ) ≤ (fun i => x i) ∧ (fun i => x i) ≤ (1 : Fin 2 → ℝ)
      simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Pi.one_apply]
      exact and_and_and_comm
    rw [he, e.isCompact_preimage]
    exact isCompact_Icc
  have hiter (n : ℤ) : Continuous ⇑(F ^ n) := by
    cases n with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      exact hF.continuous.iterate n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]
      exact hG.continuous.iterate (n + 1)
  unfold maximalInvariantSet
  constructor
  · apply hS.of_isClosed_subset (isClosed_iInter fun n => (hS.image (hiter n)).isClosed)
    simpa using iInter_subset (fun n : ℤ => ⇑(F ^ n) '' unitSquare) 0
  · rw [image_iInter F.bijective]
    simp_rw [← image_comp, ← Equiv.Perm.coe_mul, ← zpow_one_add]
    exact (Equiv.addLeft (1 : ℤ)).surjective.iInter_comp fun n => ⇑(F ^ n) '' unitSquare

end WantedExt.Dynamics.SmaleHorseshoeMapWanted
