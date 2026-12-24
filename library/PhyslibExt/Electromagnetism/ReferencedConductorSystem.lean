/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Referenced conductors in a charge-free linear dielectric

## 1. Geometry and field quantities

Boundary regularity, disjointness and the permittivity conditions specify the physical
system. The formulas themselves need only the given sets, normal fields and tensor.
The capacitance formula takes a family of potentials as input, not an existence theorem.

## 2. Capacity and choice of reference

An interior ball bounds the sixth-power norm of a test function from below. The
three-dimensional Sobolev inequality then bounds its Dirichlet energy from below.
Grounding or decay rules out nonzero constant shifts of an admissible potential.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise ENNReal NNReal

namespace WantedExt.Physics

@[expose] public section

namespace ReferencedConductor

/-- Three-dimensional Euclidean space containing the conductors. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Real three-by-three matrices acting on the electric field. -/
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- `U` has `C¹` boundary with outward unit normal field `ν`: every frontier point `x` has an
open neighbourhood `W` and a `C¹` function `ρ` on `W` with `ρ(x) = 0`, `∇ρ(x) ≠ 0` and
`U ∩ W = {y ∈ W : ρ(y) < 0}`, and `ν(x)` is the normalized gradient `∇ρ(x) / |∇ρ(x)|`. -/
def HasC1BoundaryWithNormal (U : Set Space) (ν : Space → Space) : Prop :=
  ∀ x ∈ frontier U, ∃ (W : Set Space) (ρ : Space → ℝ),
    IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ 1 ρ W ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
      (∀ y ∈ W, y ∈ U ↔ ρ y < 0) ∧ ν x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- A valid reference for the conductors `K`: `none` (the reference at infinity) always
qualifies, and `some G` (a grounded enclosure) qualifies exactly when `G` is bounded and open,
has `C¹` boundary with an outward normal field, and contains every `Kᵢ`. -/
def IsReference {n : ℕ} (K : Fin n → Set Space) (reference : Option (Set Space)) : Prop :=
  match reference with
  | none => True
  | some G => IsOpen G ∧ Bornology.IsBounded G ∧
      (∃ ν : Space → Space, HasC1BoundaryWithNormal G ν) ∧ ∀ i, K i ⊆ G

/-- The dielectric region excludes all conductors from space or from the grounded enclosure. -/
def region {n : ℕ} (K : Fin n → Set Space) (reference : Option (Set Space)) : Set Space :=
  (match reference with | none => univ | some G => G) \ ⋃ i, K i

/-- Positive Newtonian capacity in its variational form: the Dirichlet energies of smooth,
compactly supported functions at least one on `K` have a positive lower bound. -/
def HasPositiveNewtonianCapacity (K : Set Space) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : Space → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    (∀ x ∈ K, 1 ≤ u x) → c ≤ ∫ x, ‖gradient u x‖ ^ 2

/-- On the closure of the dielectric region the tensor is `C¹`, symmetric, bounded and
uniformly positive definite. With reference at infinity it is a fixed positive multiple
of the identity outside a ball. -/
def IsPermittivity (Ω : Set Space) (reference : Option (Set Space))
    (ε : Space → Tensor) : Prop :=
  ContDiffOn ℝ 1 ε (closure Ω) ∧
    (∀ x ∈ closure Ω, (ε x).IsSymm) ∧
    (∃ M : ℝ, ∀ x ∈ closure Ω, ‖ε x‖ ≤ M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure Ω, ∀ η : Space,
      c * ‖η‖ ^ 2 ≤ inner ℝ η (Matrix.toEuclideanLin (ε x) η)) ∧
    match reference with
    | none => ∃ ε₀ R : ℝ, 0 < ε₀ ∧ 0 < R ∧
        ∀ x ∈ closure Ω, R ≤ ‖x‖ → ε x = ε₀ • (1 : Tensor)
    | some _ => True

/-- An admissible potential for conductor potentials `V`: `φ` is `C²` in the dielectric region
`Ω` and `C¹` on its closure, `div (ε ∇φ) = 0` in `Ω`, and `φ = Vᵢ` on each conductor boundary.
For the reference at infinity, `φ = O(1/|x|)` and `∇φ = O(1/|x|²)`; for a grounded enclosure,
`φ = 0` on its boundary. Derivatives on the closure are taken within `Ω`. -/
def IsAdmissible {n : ℕ} (K : Fin n → Set Space) (reference : Option (Set Space))
    (ε : Space → Tensor) (φ : Space → ℝ) (V : Fin n → ℝ) : Prop :=
  let Ω := region K reference
  let g := gradientWithin φ (closure Ω)
  ContDiffOn ℝ 2 φ Ω ∧ ContDiffOn ℝ 1 φ (closure Ω) ∧
    (∀ x ∈ Ω, (∑ k : Fin 3,
      (fderiv ℝ (fun y => Matrix.toEuclideanLin (ε y) (g y)) x)
        (EuclideanSpace.single k 1) k) = 0) ∧
    (∀ i, ∀ x ∈ frontier (K i), φ x = V i) ∧
    match reference with
    | none => ∃ A B R : ℝ, 0 < A ∧ 0 < B ∧ 0 < R ∧
        ∀ x ∈ Ω, R ≤ ‖x‖ → |φ x| ≤ A / ‖x‖ ∧ ‖g x‖ ≤ B / ‖x‖ ^ 2
    | some G => ∀ x ∈ frontier G, φ x = 0

/-- Charge and field energy as functions of a potential, and the capacitance matrix as a
function of a family of potentials indexed by the conductors. -/
structure Quantities (n : ℕ) where
  charge : (Space → ℝ) → Fin n → ℝ
  energy : (Space → ℝ) → ℝ
  capacitance : (Fin n → Space → ℝ) → Matrix (Fin n) (Fin n) ℝ

end ReferencedConductor

end

open ReferencedConductor

private lemma ball_le_sobolev (a : Space) (r : ℝ) {u : Space → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hl : ∀ x ∈ Metric.ball a r, 1 ≤ u x) :
    volume (Metric.ball a r) ^ (1 / (6 : ℝ)) ≤
      ↑(SNormLESNormFDerivOfEqConst ℝ (volume : Measure Space) 2) *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq volume hu hc (p := 2) (p' := 6)
    (by norm_num) (by simp) (by norm_num)
  have hle : eLpNorm ((Metric.ball a r).indicator fun _ => (1 : ℝ)) 6 volume ≤
      eLpNorm u 6 volume := by
    apply eLpNorm_mono_ae (aestronglyMeasurable_const.indicator measurableSet_ball)
    filter_upwards with x
    by_cases hx : x ∈ Metric.ball a r
    · simpa [hx] using (hl x hx).trans (le_abs_self _)
    · simp [hx]
  rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
    (by norm_num) (by norm_num)] at hle
  norm_num at hle h
  exact hle.trans h

private lemma capacity_of_ball_subset (a : Space) (r : ℝ) (hr : 0 < r) (K : Set Space)
    (hs : Metric.ball a r ⊆ K) : HasPositiveNewtonianCapacity K := by
  let m := volume (Metric.ball a r) ^ (1 / (6 : ℝ))
  let C := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Space) 2
  have hm : 0 < m := ENNReal.rpow_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)) measure_ball_lt_top.ne
  have hm' : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hmr := ENNReal.toReal_pos hm.ne' hm'
  refine ⟨(m.toReal / ((C : ℝ) + 1)) ^ 2, by positivity, ?_⟩
  intro u hu hc hl
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hdf : MemLp (fderiv ℝ u) 2 volume := hd.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h₁ : m ≤ C * eLpNorm (fderiv ℝ u) 2 volume :=
    ball_le_sobolev a r (hu.of_le (by simp)) hc (fun x hx => hl x (hs hx))
  have h₂ := (ENNReal.toReal_le_toReal hm'
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hdf.eLpNorm_ne_top)).mpr h₁
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h₂
  have h₃ : m.toReal / ((C : ℝ) + 1) ≤ (eLpNorm (fderiv ℝ u) 2 volume).toReal := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fderiv ℝ u) 2 volume)]
  refine le_trans (pow_le_pow_left₀ (by positivity) h₃ 2) ?_
  have hgrad (x : Space) : ‖gradient u x‖ = ‖fderiv ℝ u x‖ :=
    (InnerProductSpace.toDual ℝ Space).symm.norm_map _
  simp_rw [hgrad]
  rw [hdf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have hn : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), ← Real.sqrt_eq_rpow, Real.sq_sqrt hn]

-- Keep the model hypotheses under their original names for callers using named arguments.
set_option linter.unusedVariables false in
/-- A referenced system of `n ≥ 1` pairwise disjoint conductors `Kᵢ = closure (U i)`, where each
`U i` is nonempty, bounded, open, and has `C¹` boundary. Thus every conductor contains a ball
and has positive Newtonian capacity. The reference is either infinity or the boundary of a
bounded open `C¹` enclosure containing all conductors.

The permittivity is `C¹` on the closure of the dielectric region, symmetric, bounded, and
uniformly positive definite; at infinity it equals `ε₀ I`, `ε₀ > 0`, outside a ball.
Admissible real potentials are `C²` in the region and `C¹` on its closure, solve
`div (ε ∇φ) = 0`, and equal the conductor constants `Vᵢ` on their boundaries. At infinity they
and their gradients decay as `O(|x|⁻¹)` and `O(|x|⁻²)`; for a grounded enclosure, the potential
vanishes on its boundary. Green, Art. 4, states the homogeneous case, in which the potentials
satisfy Laplace's equation; the tensor equation generalises it.

The charges are `Qᵢ = -∫∂Kᵢ ν · ε ∇φ dS`, with `ν` pointing out of the conductor and
`dS = μHE[2]`, the normalized Euclidean surface measure. These are free surface charges: the
displacement is `D = -ε ∇φ`, and the dielectric has no free charge. The field energy is
`½∫Ω ∇φ · ε ∇φ dV`. For any family of admissible unit-potential solutions, the capacitance
entry `Cᵢⱼ` is the charge on conductor `i` from solution `j`, whose conductor potentials are
`Pi.single j 1`. No existence of such a family is assumed. The reference fixes the additive
constant, so conductor potentials and capacitance are measured against that reference.

Sources: G. Green, *An Essay on the Application of Mathematical Analysis to the Theories of
Electricity and Magnetism* (1828), Articles 4–5, https://arxiv.org/abs/0807.0088v1;
J. C. Maxwell, *A Treatise on Electricity and Magnetism*, Volume 1 (1873), Part I, Chapter III,
Articles 86–87, https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_1/Chapter_3. -/
public noncomputable def referenced_conductor_system (n : ℕ) (hn : 1 ≤ n)
    (U : Fin n → Set Space)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i))
    (ν : Fin n → Space → Space) (hboundary : ∀ i, HasC1BoundaryWithNormal (U i) (ν i))
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))))
    (reference : Option (Set Space))
    (hreference : IsReference (fun i => closure (U i)) reference)
    (ε : Space → Tensor)
    (hε : IsPermittivity (region (fun i => closure (U i)) reference) reference ε) :
    let K := fun i => closure (U i)
    let Ω := region K reference
    {q : Quantities n //
      (∀ i, (∃ a : Space, ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ K i) ∧
        HasPositiveNewtonianCapacity (K i)) ∧
      (∀ (φ : Space → ℝ) (V : Fin n → ℝ), IsAdmissible K reference ε φ V →
        (∀ i, q.charge φ i = -(∫ x in frontier (K i),
          inner ℝ (ν i x) (Matrix.toEuclideanLin (ε x)
            (gradientWithin φ (closure Ω) x)) ∂(Measure.euclideanHausdorffMeasure 2))) ∧
        q.energy φ = (1 / 2 : ℝ) * ∫ x in Ω,
          inner ℝ (gradientWithin φ (closure Ω) x)
            (Matrix.toEuclideanLin (ε x) (gradientWithin φ (closure Ω) x))) ∧
      (∀ φunit : Fin n → Space → ℝ,
        (∀ j, IsAdmissible K reference ε (φunit j) (Pi.single j 1)) →
        ∀ i j, q.capacitance φunit i j = q.charge (φunit j) i) ∧
      (∀ (φ : Space → ℝ) (V : Fin n → ℝ) (a : ℝ),
        IsAdmissible K reference ε φ V →
        IsAdmissible K reference ε (fun x => φ x + a) (fun i => V i + a) → a = 0)} := by
  let K := fun i => closure (U i)
  let Ω := region K reference
  let charge := fun (φ : Space → ℝ) (i : Fin n) => -(∫ x in frontier (K i),
    inner ℝ (ν i x) (Matrix.toEuclideanLin (ε x)
      (gradientWithin φ (closure Ω) x)) ∂(Measure.euclideanHausdorffMeasure 2))
  let energy := fun (φ : Space → ℝ) => (1 / 2 : ℝ) * ∫ x in Ω,
    inner ℝ (gradientWithin φ (closure Ω) x)
      (Matrix.toEuclideanLin (ε x) (gradientWithin φ (closure Ω) x))
  refine ⟨⟨charge, energy, fun v => Matrix.of fun i j => charge (v j) i⟩, ?_,
    (fun _ _ _ => ⟨fun _ => rfl, rfl⟩), (fun _ _ _ _ => rfl), ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := (hU i).2.1
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp ((hU i).1.mem_nhds ha)
    exact ⟨⟨a, r, hr, hs.trans subset_closure⟩,
      capacity_of_ball_subset a r hr (K i) (hs.trans subset_closure)⟩
  · intro φ V a h h'
    have b := h.2.2.2.2
    have b' := h'.2.2.2.2
    cases reference with
    | some T =>
      have hne : T.Nonempty := ((hU ⟨0, hn⟩).2.1.mono subset_closure).mono (hreference.2.2.2 _)
      have hproper : T ≠ Set.univ := by
        obtain ⟨r, hr⟩ := hreference.2.1.subset_closedBall 0
        obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ Space r
        intro hT
        have hz' := hr (show z ∈ T by simp [hT])
        exact hz.not_ge (by simpa [Metric.mem_closedBall] using hz')
      obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hne, hproper⟩
      exact (zero_add a).symm.trans ((congrArg (· + a) (b x hx).symm).trans (b' x hx))
    | none =>
      obtain ⟨A, _, R, hA, _, _, h₁⟩ := b
      obtain ⟨C, _, S, hC, _, _, h₂⟩ := b'
      by_contra h₀
      have hu : Bornology.IsBounded (⋃ i, K i) :=
        Bornology.isBounded_iUnion.mpr (fun i => (hU i).2.2.closure)
      obtain ⟨r, hr⟩ := hu.subset_closedBall 0
      obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ Space (max (max r R) (max S ((A + C) / |a|)))
      obtain ⟨hx₁, hx₂⟩ := max_lt_iff.mp hx
      obtain ⟨hrx, hRx⟩ := max_lt_iff.mp hx₁
      obtain ⟨hSx, hax⟩ := max_lt_iff.mp hx₂
      have hmem : x ∈ region K none := ⟨Set.mem_univ _, fun hh => hrx.not_ge
        (by simpa [Metric.mem_closedBall] using hr hh)⟩
      have hp := abs_pos.mpr h₀
      have hnrm : 0 < ‖x‖ := lt_trans (by positivity) hax
      have he : |a| ≤ (A + C) / ‖x‖ := by
        rw [add_div, add_comm]
        exact le_trans (by simpa using abs_sub (φ x + a) (φ x))
          (add_le_add (h₂ x hmem hSx.le).1 (h₁ x hmem hRx.le).1)
      exact (not_lt_of_ge ((le_div_iff₀ hnrm).mp he))
        (by simpa [mul_comm] using (div_lt_iff₀ hp).mp hax)

end WantedExt.Physics
