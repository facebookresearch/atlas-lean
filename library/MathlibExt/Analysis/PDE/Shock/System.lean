/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.PDE.Shock.TraceBalance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space-time rows and vector tests for systems of conservation laws
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.Shock

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-!
## Space-time coordinate derivatives

An optional spatial index includes the time direction as its empty case.
The auxiliary rows below use the original Euclidean coordinates and flux
matrix, so the chain rules only involve evaluation and affine lines.
-/

section Axes

/-- Euclidean space of finite-dimensional state vectors. -/
abbrev State (m : ℕ) := EuclideanSpace ℝ (Fin m)
/-- Space-time with time in the last factor. -/
abbrev Space (d : ℕ) := State d × ℝ
/-- A matrix of fluxes indexed by state components and spatial coordinates. -/
abbrev Flux (d m : ℕ) := State m → Matrix (Fin m) (Fin d) ℝ

variable {d m : ℕ}

/-- The time axis at none and the coordinate spatial axes at some j. -/
def axes (d : ℕ) : Option (Fin d) → Space d
  | none => (0, 1)
  | some j => (EuclideanSpace.single j 1, 0)

/-- The time coefficient and spatial fluxes for one conservation law. -/
def row (F : Flux d m) (U : Space d → State m) (i : Fin m) :
    Option (Fin d) → Space d → ℝ
  | none => fun x => U x i
  | some j => fun x => F (U x) i j

/-- A scalar component of a vector test. -/
def component (φ : Space d → State m) (i : Fin m) (x : Space d) : ℝ := φ x i

/-- The line through a space-time point in one spatial coordinate direction. -/
def spatial (x : Space d) (j : Fin d) (t : ℝ) : Space d :=
  (x.1 + t • EuclideanSpace.single j 1, x.2)

lemma spatial_zero (x : Space d) (j : Fin d) : spatial x j 0 = x := by
  simp [spatial]

lemma spatial_line (x : Space d) (j : Fin d) :
    HasDerivAt (spatial x j) (axes d (some j)) 0 := by
  have h : HasDerivAt (fun t => x.1 + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) (0 : ℝ) := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x.1
  exact h.prodMk (hasDerivAt_const _ x.2)

lemma time_line (x : Space d) :
    HasDerivAt (fun t => (x.1, t)) (axes d none) x.2 :=
  (hasDerivAt_const _ x.1).prodMk (hasDerivAt_id' x.2)

lemma time_dir {f : Space d → ℝ} {x : Space d} (hf : DifferentiableAt ℝ f x) :
    dir (axes d none) f x = deriv (fun t => f (x.1, t)) x.2 :=
  (hf.hasFDerivAt.comp_hasDerivAt x.2 (time_line x)).deriv.symm

lemma space_dir {f : Space d → ℝ} {x : Space d} (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    dir (axes d (some j)) f x = deriv (fun t => f (spatial x j t)) 0 := by
  have hd : DifferentiableAt ℝ f (spatial x j 0) := by rwa [spatial_zero]
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 (spatial_line x j)).deriv
  rw [spatial_zero] at h
  exact h.symm

lemma spatial_gradient {ψ : Space d → ℝ} {x : Space d} (hf : DifferentiableAt ℝ ψ x) (j : Fin d) :
    dir (axes d (some j)) ψ x =
      gradient (fun y => ψ (y, x.2)) x.1 j := by
  let e := EuclideanSpace.single j (1 : ℝ)
  let g := fun y : State d => (y, x.2)
  have hg := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1 (𝕜 := ℝ))
  have hd := hf.hasFDerivAt.comp x.1 hg
  change HasFDerivAt (ψ ∘ g) _ _ at hd
  have he : fderiv ℝ (ψ ∘ g) x.1 e = dir (axes d (some j)) ψ x := by
    rw [hd.fderiv]
    rfl
  rw [← he, ← inner_gradient_left]
  unfold e
  rw [EuclideanSpace.inner_single_right]
  simp [g, Function.comp_def]

lemma component_derivative {φ : Space d → State m} {x : Space d}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin m) {a : ℝ} {l : ℝ → Space d} {w : Space d}
    (hl : HasDerivAt l w a) (hx : l a = x) :
    dir w (component φ i) x = fderiv ℝ (φ ∘ l) a 1 i := by
  subst x
  let P := PiLp.proj 2 (fun _ : Fin m => ℝ) i (𝕜 := ℝ)
  have hp := P.hasFDerivAt.comp (l a) hφ.hasFDerivAt
  have hd := (hφ.hasFDerivAt.comp_hasDerivAt a hl).deriv
  change fderiv ℝ (P ∘ φ) (l a) w = deriv (φ ∘ l) a i
  rw [hp.fderiv, hd]
  rfl

lemma component_test {D : Set (Space d)} {φ : Space d → State m}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    (i : Fin m) : Test D (component φ i) := by
  have h : tsupport (component φ i) ⊆ tsupport φ := by
    apply closure_mono
    intro x hx hz
    exact hx (by simp [component, hz])
  exact ⟨(PiLp.proj 2 (fun _ : Fin m => ℝ) i (𝕜 := ℝ)).contDiff.comp hφ,
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) h, h.trans hs⟩

end Axes

/-!
## Conservation law rows and the normalized jump condition

The time entry is the state variable and each spatial entry is one flux
component. Dividing the normal balance by the positive spatial gradient norm
recovers the signed speed and spatial unit normal.
-/

section Rows

variable {d m : ℕ} {D : Set (Space d)} {O : Set (State m)}
variable {ψ : Space d → ℝ} {F : Flux d m} {U A B : Space d → State m}

lemma row_smooth (hF : ∀ i j, ContDiffOn ℝ 1 (fun u => F u i j) O)
    (hu : ContDiffOn ℝ 1 U D) (hr : MapsTo U D O) (i : Fin m) :
    ∀ k, ContDiffOn ℝ 1 (row F U i k) D := by
  rintro (_ | j)
  · exact (PiLp.proj 2 (fun _ : Fin m => ℝ) i (𝕜 := ℝ)).contDiff.comp_contDiffOn hu
  · exact (hF i j).comp hu hr

lemma row_trace (hF : ∀ i j, ContDiffOn ℝ 1 (fun u => F u i j) O)
    (hr : MapsTo U D O) (hu : ContDiffOn ℝ 1 U (side D ψ))
    (ha : ContinuousOn A (closedSide D ψ)) (he : ∀ x ∈ side D ψ, A x = U x)
    (har : MapsTo A (surface D ψ) O) (i : Fin m) :
    Trace D ψ (row F U i) (row F A i) := by
  have hA : MapsTo A (closedSide D ψ) O := by
    intro x hx
    rw [closedSide_eq] at hx
    rcases hx with hx | hx
    · rw [he x hx]
      exact hr hx.1
    · exact har hx
  refine ⟨row_smooth hF hu (fun _ h => hr h.1) i, ?_, ?_⟩
  · rintro (_ | j)
    · exact (PiLp.proj 2 (fun _ : Fin m => ℝ) i (𝕜 := ℝ)).continuous.comp_continuousOn ha
    · exact (hF i j).continuousOn.comp ha hA
  · rintro x hx (_ | j) <;> simp only [row, he x hx]

/-- The spatial gradient of a space-time function at fixed time. -/
def spatialGrad (ψ : Space d → ℝ) (x : Space d) : State d :=
  gradient (fun y => ψ (y, x.2)) x.1

/-- The time derivative of a space-time function at fixed position. -/
def timePart (ψ : Space d → ℝ) (x : Space d) : ℝ := deriv (fun t => ψ (x.1, t)) x.2

lemma row_data (ho : IsOpen D) (hl : ContDiffOn ℝ ∞ ψ D)
    (hn : ∀ x ∈ surface D ψ, spatialGrad ψ x ≠ 0)
    {i : Fin m} (hp : Trace D ψ (row F U i) (row F A i))
    (hm : Trace D (-ψ) (row F U i) (row F B i)) :
    Data D ψ (axes d) (row F U i) (row F A i) (row F B i) := by
  refine ⟨ho, hl, ?_, hp, hm⟩
  intro x hx
  have hd := (hl.contDiffAt (ho.mem_nhds hx.1)).differentiableAt (by simp)
  by_contra! h
  apply hn x hx
  apply PiLp.ext
  intro j
  exact (spatial_gradient hd j).symm.trans (h (some j))

lemma row_transport {x : Space d} (hψ : DifferentiableAt ℝ ψ x)
    (F : Flux d m) (U : Space d → State m) (i : Fin m) :
    transport (axes d) (row F U i) ψ x =
      U x i * timePart ψ x + ∑ j, F (U x) i j * spatialGrad ψ x j := by
  rw [transport, Fintype.sum_option]
  simp only [row, time_dir hψ, spatial_gradient hψ, timePart, spatialGrad]

lemma row_jump {x : Space d} (hψ : DifferentiableAt ℝ ψ x) (hn : spatialGrad ψ x ≠ 0)
    (F : Flux d m) (A B : Space d → State m) (i : Fin m) :
    transport (axes d) (row F A i) ψ x = transport (axes d) (row F B i) ψ x ↔
      -(timePart ψ x) / ‖spatialGrad ψ x‖ * (A x i - B x i) =
        ∑ j, (F (A x) i j - F (B x) i j) * (‖spatialGrad ψ x‖⁻¹ • spatialGrad ψ x) j := by
  rw [row_transport hψ, row_transport hψ]
  let r := ‖spatialGrad ψ x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hn
  have he (j : Fin d) : (r⁻¹ • spatialGrad ψ x) j * r = spatialGrad ψ x j := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hr, one_mul]
  have ht : -(timePart ψ x) / r * (A x i - B x i) * r =
      -(timePart ψ x) * (A x i - B x i) := by
    rw [mul_right_comm, div_mul_cancel₀ _ hr]
  have hs : (∑ j, (F (A x) i j - F (B x) i j) * (r⁻¹ • spatialGrad ψ x) j) * r =
      (∑ j, F (A x) i j * spatialGrad ψ x j) -
        ∑ j, F (B x) i j * spatialGrad ψ x j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, he, sub_mul]
  conv_rhs => rw [← mul_left_inj' hr, ht, hs]
  constructor <;> intro h <;> linarith only [h]

lemma row_residual (i : Fin m) {x : Space d}
    (hr : ∀ k, DifferentiableAt ℝ (row F U i k) x) :
    divergence (axes d) (row F U i) x = deriv (fun t => U (x.1, t) i) x.2 +
      ∑ j, deriv (fun t => F (U (spatial x j t)) i j) 0 := by
  rw [divergence, Fintype.sum_option, time_dir (hr none)]
  simp_rw [fun j => space_dir (hr (some j)) j]
  rfl

end Rows

/-!
## Scalarization of smooth compactly supported vector tests

A single component can be tested independently. Conversely the full pairing
is a finite sum of integrable row pairings, including for an arbitrary value of
the field on the interface.
-/

section Vector

variable {d m : ℕ} {D : Set (Space d)}
variable {ψ : Space d → ℝ} {F : Flux d m} {U A B φ : Space d → State m}

lemma volume_haar (d : ℕ) : (volume : Measure (Space d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (State d)) (volume : Measure ℝ)

/-- Sum of scalar weak integrands over the state components. -/
def paired (F : Flux d m) (U φ : Space d → State m) (x : Space d) : ℝ :=
  ∑ i, transport (axes d) (row F U i) (component φ i) x

lemma paired_eq (hφ : ContDiff ℝ ∞ φ) (F : Flux d m) (U : Space d → State m) (x : Space d) :
    paired F U φ x =
      (∑ i, U x i * fderiv ℝ (fun t => φ (x.1, t)) x.2 1 i) +
      ∑ j, ∑ i, F (U x) i j * fderiv ℝ (fun t => φ (spatial x j t)) 0 1 i := by
  have hd := (hφ.differentiable (by simp)) x
  have ht (i : Fin m) := component_derivative hd i (time_line x) rfl
  have hs (i : Fin m) (j : Fin d) :=
    component_derivative hd i (spatial_line x j) (spatial_zero x j)
  simp only [paired, transport, Fintype.sum_option, ht, hs, row, Function.comp_def,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => F (U x) i j * fderiv ℝ
    (fun t => φ (spatial x j t)) 0 1 i)]

/-- A vector test with the given scalar test in one component and zero elsewhere. -/
def insertTest (i : Fin m) (f : Space d → ℝ) (x : Space d) : State m :=
  f x • EuclideanSpace.single i (1 : ℝ)

lemma insert_support (i : Fin m) (f : Space d → ℝ) :
    tsupport (insertTest i f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [insertTest, hz])

lemma paired_insert (F : Flux d m) (U : Space d → State m) (i : Fin m)
    (f : Space d → ℝ) (x : Space d) :
    paired F U (insertTest i f) x = transport (axes d) (row F U i) f x := by
  unfold paired
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have hi : component (insertTest i f) i = f := by
      funext p
      simp [component, insertTest]
    rw [hi]
  · intro j _ hj
    have hj' : component (insertTest i f) j = 0 := by
      funext p
      simp [component, insertTest, hj]
    simp [hj', transport, dir]

theorem vector_iff (h : ∀ i, Data D ψ (axes d) (row F U i) (row F A i) (row F B i)) :
    (∀ φ : Space d → State m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x in D, paired F U φ x) = 0) ↔ ∀ i, Weak D (axes d) (row F U i) := by
  let : (volume : Measure (Space d)).IsAddHaarMeasure := volume_haar d
  constructor
  · intro hw i f hf
    have hs := insert_support i f
    have hc : HasCompactSupport (insertTest i f) :=
      hf.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hs
    have hd : ContDiff ℝ ∞ (insertTest i f) := hf.smooth.smul contDiff_const
    simpa only [paired_insert] using hw (insertTest i f) hd hc (hs.trans hf.inside)
  · intro hw φ hφ hc hs
    have ht := component_test hφ hc hs
    unfold paired
    rw [integral_finsetSum _ (fun i _ => (h i).integrable (ht i))]
    exact Finset.sum_eq_zero fun i _ => hw i _ (ht i)

end Vector

end

end MathlibExt.Analysis.PDE.Shock
