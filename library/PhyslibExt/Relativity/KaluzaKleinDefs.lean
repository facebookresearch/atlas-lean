/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import MathlibExt.Geometry.Manifold.Lorentzian.Basic

/-!
# Kaluza–Klein reduction on a circle: definitions

The definitions that `WantedExt.Physics.KaluzaKleinReductionWanted` states its target with.

Use the covering coordinate `y` on `ℝ / Lℤ`: a smooth metric downstairs is represented by
its `L`-periodic lift. Translation invariance implies this periodicity. No time orientation
is assumed. In every smooth chart Ricci is computed directly from the metric, through its
Christoffel symbols, without needing a separately supplied connection. Index `4` is the fibre.
-/

@[expose] public section

open Bundle Lorentzian MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace KaluzaKlein

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Metric (n : ℕ) := Coord n → Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def pd (i : Fin n) (f : Coord n → ℝ) (x : Coord n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

-- The Ricci contraction `Rᵢⱼ = Rᵏᵢₖⱼ` of the Riemann tensor
-- `Rⁱⱼₖₗ = ∂ₖ Γⁱₗⱼ - ∂ₗ Γⁱₖⱼ + Γⁱₖₘ Γᵐₗⱼ - Γⁱₗₘ Γᵐₖⱼ`, with the Christoffel symbols
-- `Γⁱⱼₖ = ½ gⁱˡ (∂ⱼ gₗₖ + ∂ₖ gₗⱼ - ∂ₗ gⱼₖ)`; both are computed locally.
def ricci (g : Metric n) (x : Coord n) (i j : Fin n) : ℝ :=
  let Γ (y : Coord n) (a b c : Fin n) : ℝ :=
    (1 / 2) * ∑ l, (g y)⁻¹ a l *
      (fderiv ℝ (fun z => g z l c) y (Pi.single b 1) + fderiv ℝ (fun z => g z l b) y (Pi.single c 1)
        - fderiv ℝ (fun z => g z b c) y (Pi.single l 1))
  let R (a b c e : Fin n) : ℝ :=
    fderiv ℝ (fun y => Γ y a e b) x (Pi.single c 1) -
      fderiv ℝ (fun y => Γ y a c b) x (Pi.single e 1) +
      ∑ m, (Γ x a c m * Γ x m e b - Γ x a e m * Γ x m c b)
  ∑ k, R k i k j

def scalar (g : Metric n) (x : Coord n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j

def volumeFactor (g : Metric n) (x : Coord n) : ℝ := Real.sqrt (-(g x).det)

-- Local fields, also used for variations, which need not themselves be metrics.
structure Fields where
  g : Metric 4
  A : Coord 4 → Coord 4
  φ : Coord 4 → ℝ

namespace Fields

variable (d : Fields) (x : Coord 4) (i j : Fin 4)

-- The last row and column are obtained by adjoining zeros to g, then adding φ²(A,1)ᵀ(A,1).
def lifted : Metric 5 := fun z =>
  let u : Coord 4 := fun k => z k.castSucc
  let a : Coord 5 := Fin.snoc (d.A u) 1
  let b : Fin 5 → Coord 5 := Fin.snoc (fun k => Fin.snoc (d.g u k) 0) 0
  Matrix.of fun k l => b k l + d.φ u ^ 2 * a k * a l

def curvature : ℝ := pd i (fun u => d.A u j) x - pd j (fun u => d.A u i) x

def raised : ℝ := ∑ k, ∑ l, (d.g x)⁻¹ i k * (d.g x)⁻¹ j l * d.curvature x k l

def contraction : ℝ := ∑ k, ∑ l, d.curvature x k l * d.raised x k l

-- The covariant Hessian `∇ᵢ∇ⱼφ = ∂ᵢ∂ⱼφ - Γᵏᵢⱼ ∂ₖφ`, with the Christoffel symbols computed locally.
def hessian : ℝ :=
  let Γ (a b c : Fin 4) : ℝ :=
    (1 / 2) * ∑ l, (d.g x)⁻¹ a l *
      (fderiv ℝ (fun z => d.g z l c) x (Pi.single b 1) +
        fderiv ℝ (fun z => d.g z l b) x (Pi.single c 1) -
        fderiv ℝ (fun z => d.g z b c) x (Pi.single l 1))
  pd i (pd j d.φ) x - ∑ k, Γ k i j * pd k d.φ x

def wave : ℝ := ∑ k, ∑ l, (d.g x)⁻¹ k l * d.hessian x k l

def boundaryTerm : ℝ :=
  ∑ k, pd k (fun u => volumeFactor d.g u * ∑ l, (d.g u)⁻¹ k l * pd l d.φ u) x

def einstein : ℝ := ricci d.g x i j - scalar d.g x / 2 * d.g x i j

def stress : ℝ :=
  (∑ k, ∑ l, d.curvature x i k * (d.g x)⁻¹ k l * d.curvature x j l) -
    d.g x i j * d.contraction x / 4

-- Divergence of an antisymmetric contravariant tensor, in density form.
def Maxwell (weight : Coord 4 → ℝ) : Prop :=
  ∀ l, (∑ k, pd k (fun u => volumeFactor d.g u * weight u * d.raised u k l) x) = 0

def Reduced : Prop :=
  (∀ k l, d.einstein x k l = d.φ x ^ 2 / 2 * d.stress x k l +
    (d.hessian x k l - d.g x k l * d.wave x) / d.φ x) ∧
  d.Maxwell x (fun u => d.φ u ^ 3) ∧ d.wave x = d.φ x ^ 3 * d.contraction x / 4

def Vacuum : Prop := ∀ y : ℝ, ∀ k l, ricci d.lifted (Fin.snoc x y) k l = 0

def density (L : ℝ) : ℝ :=
  L * volumeFactor d.g x * (d.φ x * scalar d.g x - d.φ x ^ 3 * d.contraction x / 4)

def integrated (L : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..L, scalar d.lifted (Fin.snoc x y) * volumeFactor d.lifted (Fin.snoc x y)

-- Compactly supported variations of all independent fields in a coordinate patch.
def Test (U : Set (Coord 4)) : Prop :=
  let f := fun u => ((fun k l => d.g u k l), d.A u, d.φ u)
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ ∀ u k l, d.g u k l = d.g u l k

def vary (h : Fields) (t : ℝ) : Fields :=
  ⟨d.g + t • h.g, d.A + t • h.A, d.φ + t • h.φ⟩

-- Subtract before integration: neither unperturbed action need be finite.
def actionChange (U : Set (Coord 4)) (D : Fields → Coord 4 → ℝ) (h : Fields) (t : ℝ) : ℝ :=
  ∫ u in U, D (d.vary h t) u - D d u

-- Dropping the divergence leaves the change in action unchanged for small tests.
def SameActionChange (U : Set (Coord 4)) (L : ℝ) : Prop :=
  ∀ h : Fields, h.Test U → ∀ᶠ t in 𝓝 (0 : ℝ),
    d.actionChange U (fun b u => b.integrated u L) h t =
      d.actionChange U (fun b u => b.density u L) h t

def Reduction (U : Set (Coord 4)) (L : ℝ) : Prop :=
  d.SameActionChange U L ∧ ∀ u ∈ U,
    d.wave u = d.boundaryTerm u / volumeFactor d.g u ∧
    (∀ y : ℝ,
      let z : Coord 5 := Fin.snoc u y
      (d.lifted z).det = d.φ u ^ 2 * (d.g u).det ∧
      scalar d.lifted z = scalar d.g u - d.φ u ^ 2 * d.contraction u / 4 - 2 / d.φ u * d.wave u ∧
      ricci d.lifted z 4 4 = -d.φ u * d.wave u + d.φ u ^ 4 * d.contraction u / 4) ∧
    d.integrated u L = d.density u L - 2 * L * d.boundaryTerm u ∧
    (d.Vacuum u ↔ d.Reduced u) ∧
    ((∀ w ∈ U, d.φ w = 1) → (d.Reduced u ↔
      (∀ k l, d.einstein u k l = d.stress u k l / 2) ∧ d.Maxwell u 1 ∧ d.contraction u = 0))

end Fields

local notation "I₄" => 𝓘(ℝ, Coord 4)
local notation "I₅" => (ModelWithCorners.prod I₄ 𝓘(ℝ, ℝ))

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord 4) M] [IsManifold I₄ ∞ M]

-- The base metric is not required to admit a global timelike vector field.
structure Data where
  g : LorentzianMetric I₄ M
  A : ∀ p : M, TangentSpace I₄ p →L[ℝ] ℝ
  smoothA : ContMDiff I₄ ((I₄).prod 𝓘(ℝ, Coord 4 →L[ℝ] ℝ)) ∞
    (fun p => TotalSpace.mk' (Coord 4 →L[ℝ] ℝ) p (A p))
  φ : M → ℝ
  smoothφ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ φ
  positive : ∀ p, 0 < φ p

abbrev CoverMetric := LorentzianMetric I₅ (M × ℝ)

variable {M}

-- Evaluate on the coordinate vectors pushed forward by the inverse chart.
def Data.components (d : Data M) (e : OpenPartialHomeomorph M (Coord 4)) : Fields :=
  let v := fun (x : Coord 4) (k : Fin 4) => mfderiv I₄ I₄ e.symm x (Pi.single k 1)
  { g := fun x => Matrix.of fun i j => d.g.g (e.symm x) (v x i) (v x j)
    A := fun x i => d.A (e.symm x) (v x i)
    φ := d.φ ∘ e.symm }

def Data.Matches (d : Data M) (G : CoverMetric M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas I₄ ∞ M,
    let ψ := fun z : Coord 5 => (e.symm (fun i => z i.castSucc), z 4)
    ∀ z : Coord 5, (fun i : Fin 4 => z i.castSucc) ∈ e.target → ∀ i j : Fin 5,
      let v := mfderiv 𝓘(ℝ, Coord 5) I₅ ψ z
      G.g (ψ z) (v (Pi.single i 1)) (v (Pi.single j 1)) = (d.components e).lifted z i j

def Pullback (f : M × ℝ → M × ℝ) (G H : CoverMetric M) : Prop :=
  ∀ p : M × ℝ, ∀ v w : TangentSpace I₅ p,
    G.g (f p) (mfderiv I₅ I₅ f p v) (mfderiv I₅ I₅ f p w) = H.g p v w

def Invariant (G : CoverMetric M) : Prop :=
  ∀ s : ℝ, Pullback (fun p => (p.1, p.2 + s)) G G

def SpacelikeFibre (G : CoverMetric M) : Prop :=
  ∀ (p : M) (y : ℝ),
    let v := mfderiv 𝓘(ℝ, ℝ) I₅ (fun t => (p, t)) y (1 : ℝ)
    0 < G.g (p, y) v v

-- The covering diffeomorphism and its inverse descend, since it induces a bijection modulo L.
def Data.Gauge (d : Data M) (G : CoverMetric M) (L : ℝ) : Prop :=
  ∀ f : M → ℝ, ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ f →
    ∃ (D : Diffeomorph I₅ I₅ (M × ℝ) (M × ℝ) ∞) (E : (M × AddCircle L) ≃ (M × AddCircle L))
      (d' : Data M) (H : CoverMetric M),
      (∀ p : M × ℝ, D p = (p.1, p.2 + f p.1)) ∧
      (∀ p : M × ℝ, E (p.1, (p.2 : AddCircle L)) = ((D p).1, ((D p).2 : AddCircle L))) ∧
      d'.g = d.g ∧ d'.φ = d.φ ∧
      (∀ p v, d'.A p v = d.A p v + (show ℝ from mfderiv I₄ 𝓘(ℝ, ℝ) f p v)) ∧
      d'.Matches H ∧ Pullback D G H ∧
      ∀ e ∈ IsManifold.maximalAtlas I₄ ∞ M, ∀ x ∈ e.target,
        (d'.components e).curvature x = (d.components e).curvature x

end KaluzaKlein
