/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibExt.Relativity.TwoSpinorDiracKleinGordon

/-!
# Four-dimensional N = 1 super-Poincaré Lie superalgebra

We use matrix coordinates for the complexification of the real Lorentz algebra.
The real copy of `sl₂(ℂ)` consists of pairs `(A, conj A)` in the two complex factors.
A translation `x` has matrix `X = x⁰σ⁰ - ∑ᵢ xⁱσⁱ` (spatial indices `i`), so that
`det X` has signature `(+---)` and the covering action is `X ↦ g X gᴴ`.
The complexified infinitesimal action is therefore `X ↦ A X + X Bᵀ`.

The spinor indices start at zero. In these coordinates the mixed bracket of columns
`u, v` has matrix `4 (εu)(εv)ᵀ` with `ε = !![0, 1; -1, 0]`. This explains the dual
actions below: for a traceless matrix `A`, `A ε = -ε Aᵀ`. The definition uses the
Pauli sum itself, without taking these coordinate identities as hypotheses.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace WantedExt.Physics.SuperPoincare

/-- Complex translations in the Pauli basis with the spatial signs lowered. -/
abbrev Translation := Matrix (Fin 2) (Fin 2) ℂ

/-- The two independent traceless factors of the complexified Lorentz algebra. -/
abbrev Lorentz := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

/-- The even part, in the order Lorentz generators, translations. -/
abbrev EvenPart := Lorentz × Translation

/-- Coefficients in either of the two Weyl bases. -/
abbrev Spinor := Fin 2 → ℂ

/-- The odd part, undotted spinors first and dotted spinors second. -/
abbrev OddPart := Spinor × Spinor

/-- The underlying complex vector space, even part first. -/
abbrev Space := EvenPart × OddPart

/-- Matrix of the translation generator `P_μ` for the metric `diag(1,-1,-1,-1)`. -/
def momentum (μ : Fin 4) : Translation :=
  if μ = 0 then pauliMatrix4 μ else -pauliMatrix4 μ

/-- A real translation with contravariant coordinates `a` has matrix `a^μ P_μ`. -/
def translation (a : Fin 4 → ℝ) : Translation :=
  ∑ μ, (a μ : ℂ) • momentum μ

/-- The infinitesimal Lorentz action on complex translations. -/
def onTranslation (z : Lorentz) (x : Translation) : Translation :=
  z.1.val * x + x * z.2.valᵀ

/-- The bracket on the complexified Poincaré algebra, with abelian translations. -/
def evenBracket (x y : EvenPart) : EvenPart :=
  (⁅x.1, y.1⁆, onTranslation x.1 y.2 - onTranslation y.1 x.2)

/-- Left Weyl action on coefficients of the undotted generators. -/
def leftAction (z : Lorentz) : Matrix (Fin 2) (Fin 2) ℂ := -z.1.valᵀ

/-- Right Weyl action on coefficients of the dotted generators. -/
def rightAction (z : Lorentz) : Matrix (Fin 2) (Fin 2) ℂ := -z.2.valᵀ

/-- The even action on odd generators factors through the Lorentz quotient. -/
def onOdd (x : EvenPart) (u : OddPart) : OddPart :=
  (leftAction x.1 *ᵥ u.1, rightAction x.1 *ᵥ u.2)

/-- The mixed anticommutator, extended complex bilinearly, not sesquilinearly, from
`{Q_α, Q̄_β} = 2 ∑ μ, σ^μ_{αβ} P_μ`. -/
def mixed (u v : Spinor) : Translation :=
  ∑ μ : Fin 4, (2 * ∑ α : Fin 2, ∑ β : Fin 2, u α * v β * pauliMatrix4 μ α β) • momentum μ

/-- Four-dimensional `N = 1` super-Poincaré bracket. The even part is the complexified
Poincaré algebra. Translations act trivially on both Weyl summands. The odd bracket has
only its two symmetric mixed terms, valued in translations, so each same-chirality
bracket vanishes. The even-odd and odd-even terms have opposite signs.

Source: ATLAS, *Four-dimensional N = 1 super-Poincaré Lie superalgebra*, Conventions
and Definition, items 1–4. The page cites [A. Bilal, *Introduction to Supersymmetry*
(§3.1, (3.1)–(3.3))][bilal2001supersymmetry] (not read; unverified). -/
def superBracket (x y : Space) : Space :=
  (evenBracket x.1 y.1 + (0, mixed x.2.1 y.2.2 + mixed y.2.1 x.2.2),
    onOdd x.1 y.2 - onOdd y.1 x.2)

/-- `false` denotes degree zero and `true` degree one. -/
def Homogeneous (p : Bool) (x : Space) : Prop := if p then x.1 = 0 else x.2 = 0

/-- The sign `(-1)^(pq)` in the graded commutator. -/
def sign (p q : Bool) : ℂ := if p && q then -1 else 1

/-- A matrix representation of the complexified Lorentz Lie algebra on one Weyl space. -/
def IsAction (f : Lorentz → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsLinearMap ℂ f ∧ ∀ z w, f ⁅z, w⁆ = f z * f w - f w * f z

/-- The mixed bracket intertwines the tensor product action with the vector action. -/
def Equivariant (f g : Lorentz → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ z u v, onTranslation z (mixed u v) = mixed (f z *ᵥ u) v + mixed u (g z *ᵥ v)

/-- Only zero and the entire spinor space are invariant under the action. -/
def IrreducibleAction (f : Lorentz → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ W : Submodule ℂ Spinor, (∀ z u, u ∈ W → f z *ᵥ u ∈ W) → W = ⊥ ∨ W = ⊤

/-- The adjoint exchanges `Q` and `Q̄`, fixes real translations, and negates the
infinitesimal generators of the real Lorentz group (skew-adjoint convention). -/
def AdjointPair (x y : Space) : Prop :=
  (∀ i j, y.1.1.1.val i j = -star (x.1.1.2.val i j)) ∧
  (∀ i j, y.1.1.2.val i j = -star (x.1.1.1.val i j)) ∧
  y.1.2 = x.1.2ᴴ ∧ y.2 = (star x.2.2, star x.2.1)

/-- The left and right actions are the unique pair of representations making the mixed
bracket equivariant. They are irreducible and inequivalent. The super-bracket is complex
bilinear, respects the grading, is graded skew, and satisfies the super-Jacobi identity
in derivation form. The adjoint is an antilinear bracket-reversing involution.

Source: ATLAS, *Four-dimensional N = 1 super-Poincaré Lie superalgebra*, Definition,
item 4 and the paragraph following it. -/
theorem_wanted superPoincare_lie_superalgebra :
    IsAction leftAction ∧ IsAction rightAction ∧ Equivariant leftAction rightAction ∧
    (∀ f g, IsAction f → IsAction g → Equivariant f g → f = leftAction ∧ g = rightAction) ∧
    IrreducibleAction leftAction ∧ IrreducibleAction rightAction ∧
    (¬ ∃ e : Spinor ≃ₗ[ℂ] Spinor, ∀ z u, e (leftAction z *ᵥ u) = rightAction z *ᵥ e u) ∧
    (∀ x, IsLinearMap ℂ (superBracket x) ∧ IsLinearMap ℂ (fun y => superBracket y x)) ∧
    (∀ p q x y, Homogeneous p x → Homogeneous q y →
      Homogeneous (p ^^ q) (superBracket x y) ∧
      superBracket x y = -(sign p q • superBracket y x) ∧
      ∀ z, superBracket x (superBracket y z) =
        superBracket (superBracket x y) z + sign p q • superBracket y (superBracket x z)) ∧
    ∃ s : Space → Space, (∀ x, AdjointPair x (s x)) ∧ Function.Involutive s ∧
      (∀ x y, s (x + y) = s x + s y) ∧ (∀ (c : ℂ) x, s (c • x) = star c • s x) ∧
      ∀ x y, s (superBracket x y) = superBracket (s y) (s x)

/-- The spin cover of the proper orthochronous Lorentz group. -/
abbrev SpinGroup := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- A unitary representation on a complex Hilbert space. `U` represents the universal
cover in coordinates `(g, a)` with product `(gh, a + Λ(g)b)`. Strong continuity is tested
on each vector. On the invariant dense domain `D`, `act` gives the complex-linear
infinitesimal operators. The derivative of each translation orbit at zero is `i` times
the restriction of the self-adjoint generator, and the Lorentz derivatives use real
pairs `(A, conj A)`. The inner-product identity means the Hilbert adjoints restrict to
`act` of the adjoint generators on `D`; it does not assert equality of maximal domains.

Source: ATLAS, *Four-dimensional N = 1 super-Poincaré Lie superalgebra*, Unitary
representations. -/
structure UnitaryRepresentation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Unitary operators of the covering group. -/
  U : SpinGroup × (Fin 4 → ℝ) → H ≃ₗᵢ[ℂ] H
  strong : ∀ ψ, Continuous (fun g => U g ψ)
  identity : ∀ ψ, U (1, 0) ψ = ψ
  product : ∀ (g h : SpinGroup) (a b : Fin 4 → ℝ), ∃ c : Fin 4 → ℝ,
    translation c = translation a + (g : Translation) * translation b * (g : Translation)ᴴ ∧
    ∀ ψ, U (g * h, c) ψ = U (g, a) (U (h, b) ψ)
  /-- Common domain for the generators and their products. -/
  D : Submodule ℂ H
  dense : Dense (D : Set H)
  invariant : ∀ g (ψ : D), U g ψ ∈ D
  /-- Action of both parity components by endomorphisms of the common domain. -/
  act : Space →ₗ[ℂ] Module.End ℂ D
  translations : ∀ (a : Fin 4 → ℝ) (ψ : D),
    HasDerivAt (fun t : ℝ => U (1, t • a) ψ)
      (Complex.I • (act ((0, translation a), 0) ψ : H)) 0
  lorentz : ∀ (z : Lorentz) (γ : ℝ → SpinGroup), (∀ i j, z.2.val i j = star (z.1.val i j)) →
    γ 0 = 1 → (∀ s t, γ (s + t) = γ s * γ t) →
    (∀ i j, HasDerivAt (fun t => γ t i j) (z.1.val i j) 0) →
    ∀ ψ : D, HasDerivAt (fun t => U (γ t, 0) ψ) (act ((z, 0), 0) ψ : H) 0
  adjoint : ∀ x y, AdjointPair x y → ∀ ψ φ : D,
    ⟪(act x ψ : H), (φ : H)⟫_ℂ = ⟪(ψ : H), (act y φ : H)⟫_ℂ
  bracket : ∀ p q x y, Homogeneous p x → Homogeneous q y →
    act (superBracket x y) = act x * act y - sign p q • (act y * act x)

/-- Energy on the common domain: `P⁰ = P₀` in signature `(+---)`. -/
def UnitaryRepresentation.energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : UnitaryRepresentation H) : Module.End ℂ ρ.D :=
  ρ.act ((0, momentum 0), 0)

end WantedExt.Physics.SuperPoincare
