/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Order.Compact

/-!
# The nonlinear decomposition principle for dynamic compartmental systems

A compartmental system with `n` compartments exchanges material through nonnegative flows
`f_{ij}(t, x) = q_{ij}(t, x) x_j` from `j` to `i`, with an external input `z_i(t, x)` into
compartment `i` and an output `y_j(t, x) = q_{0j}(t, x) x_j` out of compartment `j`, so that
`ẋ_i = z_i + ∑_j f_{ij} - y_i - ∑_j f_{ji}`. The **decomposition** splits every storage
`x_i = ∑_k (x_{i_k} + x̲_{i_k})` into the part `x_{i_k}` that entered through compartment `k` from
outside and the part `x̲_{i_k}` derived from the initial stock of compartment `k`; the flows are
split in proportion to the storages, `f_{i_k j_k} = x_{j_k} q_{ij}(t, x)`, and the subsystem `k`
receives the external input `z_k` only at compartment `k`. This yields a closed nonlinear system
for the `2 n²` decomposed storages, coupled through the total storage `x`.

## Main definitions and results

* `CompartmentalSystem`: the data and the regularity hypotheses of the source (Section 2.1).
* `IsSolution`, `IsDecomposedSolution`: the original and the decomposed system, with the external
  input `z_k` scaled by `α_k` and the initial stock of compartment `k` by `β_k` (the reduced data of
  the decomposition principle; the source takes `α_k, β_k ∈ {0, 1}`, the arguments here hold for any
  real `α_k`, `β_k`).
* `total_isSolution` (**nonlinear decomposition principle**, Theorem 5 of arXiv:1811.11885v5): the
  sum of the substorages of a solution of the decomposed system with data `α`, `β` solves the
  original system with the inputs `∑_k α_k z_k e_k` and the initial condition `∑_k β_k x_{k,0} e_k`.
* `substorage_eq_zero_of_no_input`, `initialSubstorage_eq_zero_of_no_stock`: the subsystems without
  input, respectively without initial stock, vanish identically; `decomposition_principle` is
  Theorem 5 for `α_k, β_k ∈ {0, 1}`: `x = ∑_k (α_k x_k + β_k x̲_k)` solves the original system with
  the inputs `∑_k α_k z_k e_k` and the initial condition `∑_k β_k x_{k,0} e_k`.
* `det_initialSubstorage_ne_zero` (Theorem 4, item 3, for the initial substorage matrix): if every
  initial stock `x_{k,0} ≠ 0`, the matrix `X̲(t)` of the columns `x̲_k(t)` is invertible at every
  time of the interval.

* `eventually_eq_of_agree`, `isSolution_unique`, `solution_eq_total`, `decomposedSolution_unique`:
  uniqueness for the original system (Picard–Lindelöf uniqueness from the local Lipschitz continuity
  of the vector field, `vfield_locallyLipschitz`), `x = X̲ 1 + X 1` (Theorem 4, item 2), and the
  uniqueness for the decomposed system (Theorem 3 and Theorem 4, item 1).

Local existence for the decomposed system (Theorem 3) is in `WantedExt`.

## Modelling choices

* The preprint writes the flows with `q_{ij}` continuous in `(t, x)` and continuously differentiable
  in `x` (equation (4)); `IsRegular` takes the hypothesis of Picard's theorem that this is used
  for: `q` continuous in `(t, x)` and locally Lipschitz in `x`, locally uniformly in `t` (implied
  by a derivative in `x` that is continuous in `(t, x)`, by the mean value theorem).
  Nonnegativity of the flows is part of the definition of a compartmental system (Definition 1 of
  the preprint); conservation (7) is not needed for the results stated here and is not part of the
  structure.
* The exterior is not a compartment: the output intensity `q_{0j}` and the input `z_i` are separate
  functions (`f_{0j} = q_{0j} x_j`, `f_{i0} = z_i`), and the flow `f_{ii}` of a compartment into
  itself, which cancels in the balance, is allowed as in the source.
* The decomposed system is written in the equivalent linear form
  `Ẏ_k = α_k z_k(t, x) e_k + A(t, x) Y_k`, `Ẇ_k = A(t, x) W_k` with the flow-intensity matrix
  `A(t, x)` (`flowMatrix`: `A_{ij} = q_{ij}` for `i ≠ j`, `A_{ii} = q_{ii} - q_{0i} - ∑_l q_{li}`)
  evaluated at the total storage `x = ∑_k (Y_k + W_k)`. This is the system of subflows of the
  source (equations (27) and (44)), `f_{i_k j_k} = x_{j_k} f_{ij} / x_j`, in the quotient-free form
  `f_{i_k j_k} = x_{j_k} q_{ij}(t, x)` that equation (4) gives and that the page uses to repair the
  proof of Proposition 2 (the quotient `x_{j_k} / x_j` need not be differentiable at `x_j = 0`).
* A domain `I` for the time and `Ω` for the storages are open, `I` an interval and `Ω` connected,
  as in the source; the initial time lies in `I`.

## References

* H. Coskun, *Nonlinear decomposition principle and fundamental matrix solutions for dynamic
  compartmental systems*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 6553-6605,
  <https://doi.org/10.3934/dcdsb.2019155>; read as arXiv:1811.11885v5 (the latest version,
  September 2019), Section 2 (Definition 1, equations (4)-(10), (14)-(15), (24)-(27),
  (44), (66)-(70), Proposition 2, Theorems 3-5), whose numbering the docstrings use; the published
  numbering (Section 2.1, condition (2.4), Definition 2.1, ...) differs.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

open Matrix Set Finset

/-- The storage vector `x = (x_1, …, x_n)` of `n` compartments. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- A function `g(t, x)` is **regular** on `I × Ω` if it is continuous in `(t, x)` and locally
Lipschitz in `x`, locally uniformly in `t`: every `(t₀, y₀) ∈ I × Ω` has a neighbourhood
`|t - t₀| < δ`, `‖x - y₀‖ < ρ` on which `g(t, ·)` is `L`-Lipschitz. This is what the source uses of
"continuous in `(t, x)` and continuously differentiable in `x`" (Picard's theorem), and it follows
from a derivative in `x` that is continuous in `(t, x)` by the mean value theorem. -/
def IsRegular {n : ℕ} (I : Set ℝ) (Ω : Set (State n)) (g : ℝ → State n → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × State n => g p.1 p.2) (I ×ˢ Ω) ∧
    ∀ t₀ ∈ I, ∀ y₀ ∈ Ω, ∃ δ > 0, ∃ ρ > 0, ∃ L : NNReal, ∀ t ∈ I, |t - t₀| < δ →
      LipschitzOnWith L (g t) (Metric.ball y₀ ρ)

/-- A **compartmental system** (Definition 1 of arXiv:1811.11885v5, without conservation) on the
time interval `I` and the domain `Ω` of storages: the flow from compartment `j` to `i` is
`f_{ij}(t, x) = q i j t x * x j`, the output of compartment `j` is `q0 j t x * x j` and the external
input into compartment `i` is `z i t x`; all are nonnegative and `q`, `q0`, `z` are regular. -/
structure CompartmentalSystem (n : ℕ) where
  /-- The time interval. -/
  I : Set ℝ
  /-- The domain of the storages. -/
  Ω : Set (State n)
  /-- The flow intensity per unit storage from compartment `j` to compartment `i`. -/
  q : Fin n → Fin n → ℝ → State n → ℝ
  /-- The output intensity per unit storage of compartment `j`. -/
  q0 : Fin n → ℝ → State n → ℝ
  /-- The external input into compartment `i`. -/
  z : Fin n → ℝ → State n → ℝ
  isOpen_I : IsOpen I
  ordConnected_I : I.OrdConnected
  isOpen_Ω : IsOpen Ω
  isPreconnected_Ω : IsPreconnected Ω
  q_regular : ∀ i j, IsRegular I Ω (q i j)
  q0_regular : ∀ i, IsRegular I Ω (q0 i)
  z_regular : ∀ i, IsRegular I Ω (z i)
  q_nonneg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i j, 0 ≤ q i j t x * x j
  q0_nonneg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ j, 0 ≤ q0 j t x * x j
  z_nonneg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i, 0 ≤ z i t x

variable {n : ℕ} (S : CompartmentalSystem n)

/-- The **flow-intensity matrix** `A(t, x)`: `A x` is the net flow `∑_j f_{ij} - y_i - ∑_j f_{ji}`
of the system at the storage `x`, with `A_{ij} = q_{ij}` for `i ≠ j` and
`A_{ii} = q_{ii} - q_{0i} - ∑_l q_{li}`. -/
noncomputable def flowMatrix (t : ℝ) (x : State n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => S.q i j t x - if i = j then S.q0 i t x + ∑ l, S.q l i t x else 0

/-- The vector field of the system with the external inputs `α_i z_i` scaled by `α`:
`ẋ_i = α_i z_i(t, x) + ∑_j f_{ij} - y_i - ∑_j f_{ji}`. -/
noncomputable def vfield (α : Fin n → ℝ) (t : ℝ) (x : State n) : State n :=
  (fun i => α i * S.z i t x) + flowMatrix S t x *ᵥ x

/-- `x` is a **solution** on `J` of the system with inputs scaled by `α` and initial condition
`x t₀ = x₀`: `J ⊆ I` contains `t₀`, `x t ∈ Ω` and `ẋ = vfield α t x` on `J`. -/
def IsSolution (α : Fin n → ℝ) (t₀ : ℝ) (x₀ : State n) (J : Set ℝ) (x : ℝ → State n) : Prop :=
  J ⊆ S.I ∧ t₀ ∈ J ∧ x t₀ = x₀ ∧
    ∀ t ∈ J, x t ∈ S.Ω ∧ HasDerivAt x (vfield S α t (x t)) t

/-- The total storage `x = ∑_k (x_k + x̲_k)` of the substorages `Y k = x_k` (derived from the
external input into compartment `k`) and the initial substorages `W k = x̲_k` (derived from the
initial stock of compartment `k`). -/
def total (Y W : Fin n → ℝ → State n) (t : ℝ) : State n := ∑ k, (Y k t + W k t)

/-- `(Y, W)` is a **solution of the decomposed system** on `J` with the input `α_k z_k` into
compartment `k` and the initial stock `β_k x₀_k` of compartment `k` (equations (44) and (66) of the
preprint): `Y k t₀ = 0`, `W k t₀ = β_k x₀_k e_k`, and
`Ẏ_k = α_k z_k(t, x) e_k + A(t, x) Y_k`, `Ẇ_k = A(t, x) W_k` for the total storage
`x = ∑_k (Y_k + W_k)` in `Ω`. -/
def IsDecomposedSolution (α β : Fin n → ℝ) (t₀ : ℝ) (x₀ : State n) (J : Set ℝ)
    (Y W : Fin n → ℝ → State n) : Prop :=
  J ⊆ S.I ∧ t₀ ∈ J ∧ (∀ k, Y k t₀ = 0) ∧ (∀ k, W k t₀ = Pi.single k (β k * x₀ k)) ∧
    ∀ t ∈ J, total Y W t ∈ S.Ω ∧ ∀ k,
      HasDerivAt (Y k)
        (Pi.single k (α k * S.z k t (total Y W t)) + flowMatrix S t (total Y W t) *ᵥ Y k t) t ∧
      HasDerivAt (W k) (flowMatrix S t (total Y W t) *ᵥ W k t) t

variable {S}

/-- A matrix applied to the total storage is the sum of its values on the substorages. -/
theorem mulVec_total (A : Matrix (Fin n) (Fin n) ℝ) (Y W : Fin n → ℝ → State n) (t : ℝ) :
    A *ᵥ total Y W t = ∑ k, A *ᵥ Y k t + ∑ k, A *ᵥ W k t := by
  unfold total
  rw [Matrix.mulVec_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_add _ _ _

/-- **The nonlinear decomposition principle** (Theorem 5 of arXiv:1811.11885v5, derived here from
the decomposed system): the total storage of a solution of the decomposed system with the input `α_k
z_k` and the initial stock `β_k x₀_k` is a solution of the original system with the input
`∑_k α_k z_k e_k` and the initial condition `∑_k β_k x₀_k e_k`. For `α_k, β_k ∈ {0, 1}`, as in the
source, this is the superposition of the subsystems that are switched on.

Source: Coskun (2019), Theorem 5 and Theorem 4 (2) (numbering of arXiv:1811.11885v5). -/
theorem total_isSolution {α β : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J : Set ℝ}
    {Y W : Fin n → ℝ → State n} (h : IsDecomposedSolution S α β t₀ x₀ J Y W) :
    IsSolution S α t₀ (fun i => β i * x₀ i) J (total Y W) := by
  obtain ⟨hJ, ht0, hY0, hW0, hder⟩ := h
  refine ⟨hJ, ht0, ?_, fun t ht => ⟨(hder t ht).1, ?_⟩⟩
  · ext i
    simp [total, hY0, hW0, Finset.sum_apply, Pi.single_apply]
  · have h1 : HasDerivAt (total Y W)
        (∑ k, ((Pi.single k (α k * S.z k t (total Y W t)) +
            flowMatrix S t (total Y W t) *ᵥ Y k t) +
          flowMatrix S t (total Y W t) *ᵥ W k t)) t := by
      exact HasDerivAt.fun_sum fun k _ => ((hder t ht).2 k).1.add ((hder t ht).2 k).2
    refine h1.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    simp only [vfield]
    rw [Finset.sum_add_distrib, Finset.univ_sum_single (fun i => α i * S.z i t (total Y W t)),
      mulVec_total]
    abel

/-! ### Uniqueness for the linear systems of the subsystems -/

/-- The sum of the absolute values of the entries of a matrix, which bounds its operator norm. -/
def entrySum (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |A i j|

theorem entrySum_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem entrySum_neg (A : Matrix (Fin n) (Fin n) ℝ) : entrySum (-A) = entrySum A := by
  simp [entrySum]

/-- The sum of the absolute values of the entries bounds the operator norm of a matrix. -/
theorem norm_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (v : State n) :
    ‖A *ᵥ v‖ ≤ entrySum A * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrySum_nonneg A) (norm_nonneg _))).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = |∑ j, A i j * v j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ entrySum A * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg _)

/-- **Forward uniqueness for a linear system**: if `ḟ = A(t) f` on an interval `J` with continuous
coefficients and `f t₁ = 0` at some `t₁ ≥` the time `t` considered, then `f` vanishes on `[t₁, t]`.
-/
theorem eq_zero_of_linear_ode_forward {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → State n}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn (fun t => entrySum (A t)) J)
    (hf : ∀ t ∈ J, HasDerivAt f (A t *ᵥ f t) t) {t₁ t : ℝ} (ht₁ : t₁ ∈ J) (ht : t ∈ J)
    (hle : t₁ ≤ t) (h₁ : f t₁ = 0) : f t = 0 := by
  have hsub : Icc t₁ t ⊆ J := hJ.out ht₁ ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun s => A s *ᵥ f s) (K := C)
    (a := t₁) (b := t) (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) h₁
    (fun s hs => ?_) t ⟨hle, le_rfl⟩
  have hs' : s ∈ Icc t₁ t := Ico_subset_Icc_self hs
  calc ‖A s *ᵥ f s‖ ≤ entrySum (A s) * ‖f s‖ := norm_mulVec_le _ _
    _ ≤ C * ‖f s‖ := mul_le_mul_of_nonneg_right
        (le_trans (le_abs_self _) (by simpa [abs_of_nonneg (entrySum_nonneg _)] using hC s hs'))
        (norm_nonneg _)

/-- **Uniqueness for a linear system with continuous coefficients** (Grönwall): if `ḟ = A(t) f` on
an interval `J` with `t ↦ ‖A t‖` continuous and `f t₁ = 0` at some `t₁ ∈ J`, then `f = 0` on `J`. -/
theorem eq_zero_of_linear_ode {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → State n}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn (fun t => entrySum (A t)) J)
    (hf : ∀ t ∈ J, HasDerivAt f (A t *ᵥ f t) t) {t₁ : ℝ} (ht₁ : t₁ ∈ J) (h₁ : f t₁ = 0) :
    ∀ t ∈ J, f t = 0 := by
  intro t ht
  rcases le_total t₁ t with hle | hle
  · exact eq_zero_of_linear_ode_forward hJ hA hf ht₁ ht hle h₁
  · -- reverse time
    have hJ' : (Neg.neg ⁻¹' J : Set ℝ).OrdConnected := by
      refine ⟨fun x hx y hy z hz => ?_⟩
      exact hJ.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hA' : ContinuousOn (fun s => entrySum (-A (-s))) (Neg.neg ⁻¹' J) := by
      simp only [entrySum_neg]
      exact hA.comp continuous_neg.continuousOn (fun s hs => hs)
    have hf' : ∀ s ∈ (Neg.neg ⁻¹' J : Set ℝ), HasDerivAt (fun r => f (-r))
        ((-A (-s)) *ᵥ f (-s)) s := by
      intro s hs
      have h := (hf (-s) hs).scomp s (hasDerivAt_neg s)
      refine (h : HasDerivAt (fun r => f (-r)) ((-1 : ℝ) • (A (-s) *ᵥ f (-s))) s).congr_deriv ?_
      simp [Matrix.neg_mulVec]
    have := eq_zero_of_linear_ode_forward hJ' hA' hf' (t₁ := -t₁) (t := -t)
      (by simpa using ht₁) (by simpa using ht) (by linarith) (by simpa using h₁)
    simpa using this

/-! ### The subsystems without input or initial stock, and the initial substorage matrix -/

section Subsystems

variable {α β : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J : Set ℝ} {Y W : Fin n → ℝ → State n}

/-- The total storage of a solution of the decomposed system is continuous. -/
theorem continuousOn_total (h : IsDecomposedSolution S α β t₀ x₀ J Y W) :
    ContinuousOn (total Y W) J := fun t ht =>
  ((total_isSolution h).2.2.2 t ht).2.continuousAt.continuousWithinAt

/-- The flow-intensity matrix along a solution of the decomposed system has continuous entries. -/
theorem continuousOn_entrySum_flowMatrix (h : IsDecomposedSolution S α β t₀ x₀ J Y W) :
    ContinuousOn (fun t => entrySum (flowMatrix S t (total Y W t))) J := by
  have hmaps : MapsTo (fun t => (t, total Y W t)) J (S.I ×ˢ S.Ω) := fun t ht =>
    ⟨h.1 ht, (h.2.2.2.2 t ht).1⟩
  have hcomp : ContinuousOn (fun t => (t, total Y W t)) J :=
    continuousOn_id.prodMk (continuousOn_total h)
  have hq : ∀ i j, ContinuousOn (fun t => S.q i j t (total Y W t)) J := fun i j =>
    (S.q_regular i j).1.comp hcomp hmaps
  have hq0 : ∀ i, ContinuousOn (fun t => S.q0 i t (total Y W t)) J := fun i =>
    (S.q0_regular i).1.comp hcomp hmaps
  unfold entrySum flowMatrix
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  simp only [Matrix.of_apply]
  refine ContinuousOn.abs ?_
  by_cases hij : i = j
  · subst hij
    have := (hq i i).fun_sub
      ((hq0 i).fun_add (continuousOn_finsetSum Finset.univ fun l _ => hq l i))
    simpa using this
  · simpa [hij] using hq i j

/-- **A subsystem without external input vanishes**: if `α_k = 0`, then `x_k ≡ 0` on the interval
(the proof of Theorem 5 of arXiv:1811.11885v5; the subsystem is a linear system with zero initial
value).
-/
theorem substorage_eq_zero_of_no_input (h : IsDecomposedSolution S α β t₀ x₀ J Y W)
    (hJ : J.OrdConnected) {k : Fin n} (hk : α k = 0) : ∀ t ∈ J, Y k t = 0 :=
  eq_zero_of_linear_ode hJ (continuousOn_entrySum_flowMatrix h)
    (fun t ht => by simpa [hk] using ((h.2.2.2.2 t ht).2 k).1) h.2.1 (h.2.2.1 k)

/-- **An initial subsystem without initial stock vanishes**: if `β_k = 0`, then `x̲_k ≡ 0` on the
interval (the proof of Theorem 5 of arXiv:1811.11885v5). -/
theorem initialSubstorage_eq_zero_of_no_stock (h : IsDecomposedSolution S α β t₀ x₀ J Y W)
    (hJ : J.OrdConnected) {k : Fin n} (hk : β k = 0) : ∀ t ∈ J, W k t = 0 :=
  eq_zero_of_linear_ode hJ (continuousOn_entrySum_flowMatrix h)
    (fun t ht => ((h.2.2.2.2 t ht).2 k).2) h.2.1 (by simp [h.2.2.2.1 k, hk])

/-- **The nonlinear decomposition principle with the sources switched on or off** (Theorem 5 of the
preprint): for `α_k, β_k ∈ {0, 1}` and a solution of the decomposed system with the input `α_k z_k`
and the initial stock `β_k x₀_k`, the storage `x = ∑_k (α_k x_k + β_k x̲_k)` solves the original
system with the inputs `∑_k α_k z_k e_k` and the initial condition `∑_k β_k x₀_k e_k`. -/
theorem decomposition_principle (h : IsDecomposedSolution S α β t₀ x₀ J Y W) (hJ : IsOpen J)
    (hJ' : J.OrdConnected) (hα : ∀ k, α k = 0 ∨ α k = 1) (hβ : ∀ k, β k = 0 ∨ β k = 1) :
    IsSolution S α t₀ (fun i => β i * x₀ i) J (fun t => ∑ k, (α k • Y k t + β k • W k t)) := by
  have heq : ∀ t ∈ J, ∑ k, (α k • Y k t + β k • W k t) = total Y W t := by
    intro t ht
    refine Finset.sum_congr rfl fun k _ => ?_
    have hY : α k • Y k t = Y k t := by
      rcases hα k with h0 | h1
      · rw [h0, zero_smul, substorage_eq_zero_of_no_input h hJ' h0 t ht]
      · rw [h1, one_smul]
    have hW : β k • W k t = W k t := by
      rcases hβ k with h0 | h1
      · rw [h0, zero_smul, initialSubstorage_eq_zero_of_no_stock h hJ' h0 t ht]
      · rw [h1, one_smul]
    rw [hY, hW]
  obtain ⟨hJI, ht0, hx0, hder⟩ := total_isSolution h
  refine ⟨hJI, ht0, ?_, fun t ht => ?_⟩
  · change ∑ k, (α k • Y k t₀ + β k • W k t₀) = _
    rw [heq t₀ ht0]
    exact hx0
  · have hev : (fun t => ∑ k, (α k • Y k t + β k • W k t)) =ᶠ[nhds t] total Y W :=
      Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) heq
    change ∑ k, (α k • Y k t + β k • W k t) ∈ S.Ω ∧ HasDerivAt _
      (vfield S α t (∑ k, (α k • Y k t + β k • W k t))) t
    rw [heq t ht]
    exact ⟨(hder t ht).1, ((hder t ht).2).congr_of_eventuallyEq hev⟩

/-- **The initial substorage matrix is invertible** (Theorem 4, item 3 of arXiv:1811.11885v5, for
`X̲`): if every initial stock `x₀_k` is nonzero, the columns `x̲_k(t)` of the initial substorage
matrix `X̲(t) = (x̲_{i_k}(t))` are linearly independent at every time `t` of the interval of a
solution of the decomposed system with the full data (`β = 1`). -/
theorem det_initialSubstorage_ne_zero (h : IsDecomposedSolution S α 1 t₀ x₀ J Y W)
    (hJ : J.OrdConnected) (hx : ∀ k, x₀ k ≠ 0) {t : ℝ} (ht : t ∈ J) :
    (Matrix.of fun i k => W k t i).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hmc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set f : ℝ → State n := fun s => ∑ k, c k • W k s with hf
  have hder : ∀ s ∈ J, HasDerivAt f (flowMatrix S s (total Y W s) *ᵥ f s) s := by
    intro s hs
    have h1 : HasDerivAt f (∑ k, c k • (flowMatrix S s (total Y W s) *ᵥ W k s)) s :=
      HasDerivAt.fun_sum fun k _ => (((h.2.2.2.2 s hs).2 k).2).const_smul (c k)
    refine h1.congr_deriv ?_
    simp [hf, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have h0 : f t = 0 := by
    ext i
    have := congrFun hmc i
    simpa [hf, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using this
  have hz := eq_zero_of_linear_ode hJ (continuousOn_entrySum_flowMatrix h) hder ht h0 t₀ h.2.1
  apply hc
  ext k
  have := congrFun hz k
  simp only [hf, h.2.2.2.1, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    Pi.one_apply, one_mul] at this
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact (mul_eq_zero.1 this).resolve_right (hx k)

end Subsystems

/-! ### Local Lipschitz continuity of the vector field -/

section Lipschitz

open Filter Topology

/-- `g` is bounded and Lipschitz in `x`, with constants `M`, `L`, near `(t₀, y₀)`: on a
neighbourhood of `(t₀, y₀, y₀)` in `ℝ × State n × State n`, `|g(t, y)|, |g(t, y')| ≤ M` and
`|g(t, y) - g(t, y')| ≤ L ‖y - y'‖`. -/
def LocallyBddLip {n : ℕ} (g : ℝ → State n → ℝ) (t₀ : ℝ) (y₀ : State n) : Prop :=
  ∃ M L : ℝ, ∀ᶠ q in 𝓝 ((t₀, y₀, y₀) : ℝ × State n × State n),
    |g q.1 q.2.1| ≤ M ∧ |g q.1 q.2.2| ≤ M ∧ |g q.1 q.2.1 - g q.1 q.2.2| ≤ L * ‖q.2.1 - q.2.2‖

namespace LocallyBddLip

variable {g h : ℝ → State n → ℝ} {t₀ : ℝ} {y₀ : State n}

/-- A constant function is bounded and Lipschitz. -/
theorem const (c : ℝ) : LocallyBddLip (fun _ _ => c) t₀ y₀ :=
  ⟨|c|, 0, Eventually.of_forall fun _ => ⟨le_rfl, le_rfl, by simp⟩⟩

/-- The coordinate function `y ↦ y j` is bounded near `y₀` and `1`-Lipschitz. -/
theorem coord (j : Fin n) : LocallyBddLip (fun _ y => y j) t₀ y₀ := by
  refine ⟨‖y₀‖ + 1, 1, ?_⟩
  have c1 : Continuous fun q : ℝ × State n × State n => ‖q.2.1 - y₀‖ := by fun_prop
  have c2 : Continuous fun q : ℝ × State n × State n => ‖q.2.2 - y₀‖ := by fun_prop
  have h1 : ∀ᶠ q in 𝓝 ((t₀, y₀, y₀) : ℝ × State n × State n), ‖q.2.1 - y₀‖ < 1 :=
    c1.continuousAt.eventually_lt continuousAt_const (by simp)
  have h2 : ∀ᶠ q in 𝓝 ((t₀, y₀, y₀) : ℝ × State n × State n), ‖q.2.2 - y₀‖ < 1 :=
    c2.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [h1, h2] with q hq1 hq2
  refine ⟨?_, ?_, ?_⟩
  · have := norm_le_pi_norm q.2.1 j
    have h3 : ‖q.2.1‖ ≤ ‖q.2.1 - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (q.2.1 - y₀) y₀
    rw [Real.norm_eq_abs] at this
    linarith
  · have := norm_le_pi_norm q.2.2 j
    have h3 : ‖q.2.2‖ ≤ ‖q.2.2 - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (q.2.2 - y₀) y₀
    rw [Real.norm_eq_abs] at this
    linarith
  · have := norm_le_pi_norm (q.2.1 - q.2.2) j
    simpa [Real.norm_eq_abs] using this

/-- Sums of locally bounded Lipschitz functions are locally bounded Lipschitz. -/
theorem add (hg : LocallyBddLip g t₀ y₀) (hh : LocallyBddLip h t₀ y₀) :
    LocallyBddLip (fun t y => g t y + h t y) t₀ y₀ := by
  obtain ⟨M₁, L₁, h₁⟩ := hg
  obtain ⟨M₂, L₂, h₂⟩ := hh
  refine ⟨M₁ + M₂, L₁ + L₂, ?_⟩
  filter_upwards [h₁, h₂] with q hq hq'
  refine ⟨?_, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add hq.1 hq'.1)
  · exact (abs_add_le _ _).trans (add_le_add hq.2.1 hq'.2.1)
  · calc |g q.1 q.2.1 + h q.1 q.2.1 - (g q.1 q.2.2 + h q.1 q.2.2)|
        = |(g q.1 q.2.1 - g q.1 q.2.2) + (h q.1 q.2.1 - h q.1 q.2.2)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by nlinarith [hq.2.2, hq'.2.2])

/-- Negatives of locally bounded Lipschitz functions are locally bounded Lipschitz. -/
theorem neg (hg : LocallyBddLip g t₀ y₀) : LocallyBddLip (fun t y => -g t y) t₀ y₀ := by
  obtain ⟨M, L, hM⟩ := hg
  refine ⟨M, L, ?_⟩
  filter_upwards [hM] with q hq
  refine ⟨by simpa using hq.1, by simpa using hq.2.1, ?_⟩
  have : |-g q.1 q.2.1 - -g q.1 q.2.2| = |g q.1 q.2.1 - g q.1 q.2.2| := by
    rw [← abs_neg]; ring_nf
  rw [this]
  exact hq.2.2

/-- Products of locally bounded Lipschitz functions are locally bounded Lipschitz. -/
theorem mul (hg : LocallyBddLip g t₀ y₀) (hh : LocallyBddLip h t₀ y₀) :
    LocallyBddLip (fun t y => g t y * h t y) t₀ y₀ := by
  obtain ⟨M₁, L₁, h₁⟩ := hg
  obtain ⟨M₂, L₂, h₂⟩ := hh
  refine ⟨|M₁| * |M₂|, |M₁| * |L₂| + |M₂| * |L₁|, ?_⟩
  filter_upwards [h₁, h₂] with q hq hq'
  have a1 : |g q.1 q.2.1| ≤ |M₁| := hq.1.trans (le_abs_self _)
  have a2 : |g q.1 q.2.2| ≤ |M₁| := hq.2.1.trans (le_abs_self _)
  have b1 : |h q.1 q.2.1| ≤ |M₂| := hq'.1.trans (le_abs_self _)
  have b2 : |h q.1 q.2.2| ≤ |M₂| := hq'.2.1.trans (le_abs_self _)
  have c1 : |g q.1 q.2.1 - g q.1 q.2.2| ≤ |L₁| * ‖q.2.1 - q.2.2‖ :=
    hq.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have c2 : |h q.1 q.2.1 - h q.1 q.2.2| ≤ |L₂| * ‖q.2.1 - q.2.2‖ :=
    hq'.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul a1 b1 (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul a2 b2 (abs_nonneg _) (abs_nonneg _)
  · have e : g q.1 q.2.1 * h q.1 q.2.1 - g q.1 q.2.2 * h q.1 q.2.2 =
        g q.1 q.2.1 * (h q.1 q.2.1 - h q.1 q.2.2) + h q.1 q.2.2 * (g q.1 q.2.1 - g q.1 q.2.2) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have n0 := norm_nonneg (q.2.1 - q.2.2)
    nlinarith [mul_le_mul a1 c2 (abs_nonneg _) (abs_nonneg _),
      mul_le_mul b2 c1 (abs_nonneg _) (abs_nonneg _)]

/-- Differences of locally bounded Lipschitz functions are locally bounded Lipschitz. -/
theorem sub (hg : LocallyBddLip g t₀ y₀) (hh : LocallyBddLip h t₀ y₀) :
    LocallyBddLip (fun t y => g t y - h t y) t₀ y₀ := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

/-- Finite sums of locally bounded Lipschitz functions are locally bounded Lipschitz. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → State n → ℝ}
    (hf : ∀ i ∈ s, LocallyBddLip (f i) t₀ y₀) :
    LocallyBddLip (fun t y => ∑ i ∈ s, f i t y) t₀ y₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (t₀ := t₀) (y₀ := y₀) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))


/-- A regular function is bounded and Lipschitz in `x` near every point of `I × Ω`. -/
theorem of_isRegular {I : Set ℝ} {Ω : Set (State n)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hg : IsRegular I Ω g) (ht₀ : t₀ ∈ I) (hy₀ : y₀ ∈ Ω) : LocallyBddLip g t₀ y₀ := by
  obtain ⟨hcont, hlip⟩ := hg
  obtain ⟨δ, hδ, ρ, hρ, L, hL⟩ := hlip t₀ ht₀ y₀ hy₀
  have hc : ContinuousAt (fun p : ℝ × State n => g p.1 p.2) (t₀, y₀) :=
    hcont.continuousAt ((hI.prod hΩ).mem_nhds ⟨ht₀, hy₀⟩)
  have e1 : Tendsto (fun q : ℝ × State n × State n => (q.1, q.2.1)) (𝓝 (t₀, y₀, y₀))
      (𝓝 (t₀, y₀)) := by
    have : Continuous fun q : ℝ × State n × State n => (q.1, q.2.1) := by fun_prop
    exact this.tendsto _
  have e2 : Tendsto (fun q : ℝ × State n × State n => (q.1, q.2.2)) (𝓝 (t₀, y₀, y₀))
      (𝓝 (t₀, y₀)) := by
    have : Continuous fun q : ℝ × State n × State n => (q.1, q.2.2) := by fun_prop
    exact this.tendsto _
  have hb := hc.tendsto.eventually (Metric.ball_mem_nhds (g t₀ y₀) one_pos)
  have hb1 := e1.eventually hb
  have hb2 := e2.eventually hb
  have ht : ∀ᶠ q in 𝓝 ((t₀, y₀, y₀) : ℝ × State n × State n), q.1 ∈ I ∧ q.1 ∈ Metric.ball t₀ δ :=
    (continuous_fst.tendsto _).eventually
      (Filter.inter_mem (hI.mem_nhds ht₀) (Metric.ball_mem_nhds t₀ hδ))
  have hy1 : ∀ᶠ q in 𝓝 ((t₀, y₀, y₀) : ℝ × State n × State n), q.2.1 ∈ Metric.ball y₀ ρ :=
    ((continuous_fst.comp continuous_snd).tendsto _).eventually (Metric.ball_mem_nhds y₀ hρ)
  have hy2 : ∀ᶠ q in 𝓝 ((t₀, y₀, y₀) : ℝ × State n × State n), q.2.2 ∈ Metric.ball y₀ ρ :=
    ((continuous_snd.comp continuous_snd).tendsto _).eventually (Metric.ball_mem_nhds y₀ hρ)
  refine ⟨|g t₀ y₀| + 1, L, ?_⟩
  filter_upwards [hb1, hb2, ht, hy1, hy2] with q h1 h2 ht' hy1' hy2'
  refine ⟨?_, ?_, ?_⟩
  · have h3 := abs_sub_abs_le_abs_sub (g q.1 q.2.1) (g t₀ y₀)
    simp only [Real.dist_eq] at h1
    linarith
  · simp only [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (g q.1 q.2.2) (g t₀ y₀)
    linarith
  · have := (hL q.1 ht'.1 (by simpa [Real.dist_eq] using ht'.2)).dist_le_mul q.2.1 hy1' q.2.2 hy2'
    simpa [Real.dist_eq, dist_eq_norm] using this

end LocallyBddLip

section VField

open Filter Topology

/-- **The vector field is locally Lipschitz in the state** (the hypothesis of Picard's theorem for
the original system): for every `(t₀, y₀) ∈ I × Ω` there are `ε > 0` and `L` such that
`vfield α t` is `L`-Lipschitz on the ball of radius `ε` around `y₀` for all `|t - t₀| < ε`. It
follows from the regularity of `q`, `q0`, `z` by the calculus of `LocallyBddLip` functions, since
the components of `vfield` are sums of products of regular functions and coordinates. -/
theorem vfield_locallyLipschitz (α : Fin n → ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ S.I) {y₀ : State n}
    (hy₀ : y₀ ∈ S.Ω) :
    ∃ ε > 0, ∃ L : NNReal, ∀ t, |t - t₀| < ε →
      LipschitzOnWith L (vfield S α t) (Metric.ball y₀ ε) := by
  have hq : ∀ i j, LocallyBddLip (S.q i j) t₀ y₀ := fun i j =>
    .of_isRegular S.isOpen_I S.isOpen_Ω (S.q_regular i j) ht₀ hy₀
  have hq0 : ∀ i, LocallyBddLip (S.q0 i) t₀ y₀ := fun i =>
    .of_isRegular S.isOpen_I S.isOpen_Ω (S.q0_regular i) ht₀ hy₀
  have hz : ∀ i, LocallyBddLip (S.z i) t₀ y₀ := fun i =>
    .of_isRegular S.isOpen_I S.isOpen_Ω (S.z_regular i) ht₀ hy₀
  have hA : ∀ i j, LocallyBddLip (fun t y => flowMatrix S t y i j) t₀ y₀ := by
    intro i j
    by_cases hij : i = j
    · simp only [flowMatrix, Matrix.of_apply, hij, ite_true]
      exact (hq j j).sub ((hq0 j).add (LocallyBddLip.sum _ fun l _ => hq l j))
    · simpa [flowMatrix, hij] using hq i j
  have hc : ∀ i, LocallyBddLip (fun t y => vfield S α t y i) t₀ y₀ := by
    intro i
    have := ((LocallyBddLip.const (α i)).mul (hz i)).add
      (LocallyBddLip.sum Finset.univ fun j _ => (hA i j).mul (LocallyBddLip.coord j))
    simpa [vfield, Matrix.mulVec, dotProduct] using this
  choose M L hML using hc
  have hall := Filter.eventually_all.2 hML
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨ε, hε, (∑ i, |L i|).toNNReal, fun t ht => ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
  have hd : dist (t, y, y') (t₀, y₀, y₀) < ε := by
    simp only [Prod.dist_eq, Real.dist_eq]
    refine max_lt ht (max_lt ?_ ?_)
    · simpa [Metric.mem_ball] using hy
    · simpa [Metric.mem_ball] using hy'
  have key := hε' hd
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (norm_nonneg _))).2 fun i => ?_
  have := (key i).2.2
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  refine this.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |L i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))

end VField

end Lipschitz
/-! ### Uniqueness of the solutions -/

section Uniqueness

open Filter Topology

/-- **Local uniqueness**: two solutions of the system that agree at a time `t₁` of the open
intervals on which they are defined agree near `t₁` (Grönwall, from the local Lipschitz continuity
of the vector field). -/
theorem eventually_eq_of_agree (α : Fin n → ℝ) {J J' : Set ℝ} (hJ : IsOpen J) (hJ' : IsOpen J')
    (hJI : J ⊆ S.I) {x x' : ℝ → State n}
    (hx : ∀ t ∈ J, x t ∈ S.Ω ∧ HasDerivAt x (vfield S α t (x t)) t)
    (hx' : ∀ t ∈ J', x' t ∈ S.Ω ∧ HasDerivAt x' (vfield S α t (x' t)) t) {t₁ : ℝ}
    (ht₁ : t₁ ∈ J) (ht₁' : t₁ ∈ J') (h : x t₁ = x' t₁) : x =ᶠ[𝓝 t₁] x' := by
  obtain ⟨ε, hε, L, hL⟩ := vfield_locallyLipschitz (S := S) α (hJI ht₁) (hx t₁ ht₁).1
  refine ODE_solution_unique_of_eventually (v := vfield S α)
    (s := fun _ => Metric.ball (x t₁) ε) (K := L) ?_ ?_ ?_ h
  · filter_upwards [Metric.ball_mem_nhds t₁ hε] with t ht
    exact hL t (by simpa [Real.dist_eq] using ht)
  · filter_upwards [hJ.mem_nhds ht₁,
      (hx t₁ ht₁).2.continuousAt.eventually (Metric.ball_mem_nhds _ hε)] with t ht ht'
    exact ⟨(hx t ht).2, ht'⟩
  · filter_upwards [hJ'.mem_nhds ht₁',
      (hx' t₁ ht₁').2.continuousAt.eventually (Metric.ball_mem_nhds (x' t₁) hε)] with t ht ht'
    exact ⟨(hx' t ht).2, by rw [Metric.mem_ball, h]; exact ht'⟩

/-- **Uniqueness for the original system**: two solutions with the same initial storage on open
intervals through `t₀` agree on the common part (Picard–Lindelöf uniqueness: the vector field is
continuous in `(t, x)` and locally Lipschitz in `x`, locally uniformly in `t`).

Source: Coskun (2019), Section 2.1 (existence and uniqueness of the solutions of the governing
equations) and Theorem 4 (2) (numbering of arXiv:1811.11885v5). -/
theorem isSolution_unique {α : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J J' : Set ℝ}
    (hJ : IsOpen J) (hJ' : IsOpen J') (hJc : J.OrdConnected) (hJc' : J'.OrdConnected)
    {x x' : ℝ → State n} (hx : IsSolution S α t₀ x₀ J x) (hx' : IsSolution S α t₀ x₀ J' x') :
    ∀ t ∈ J ∩ J', x' t = x t := by
  obtain ⟨hJI, ht0, hx0, hxd⟩ := hx
  obtain ⟨hJI', ht0', hx0', hxd'⟩ := hx'
  set u : Set ℝ := {t | x =ᶠ[𝓝 t] x'} with hu
  have hK : (J ∩ J').OrdConnected := hJc.inter hJc'
  have hu_open : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hloc : ∀ t ∈ J ∩ J', x t = x' t → t ∈ u := fun t ht h =>
    eventually_eq_of_agree α hJ hJ' hJI hxd hxd' ht.1 ht.2 h
  have hsub : J ∩ J' ⊆ u := by
    refine hK.isPreconnected.subset_of_closure_inter_subset hu_open
      ⟨t₀, ⟨ht0, ht0'⟩, hloc t₀ ⟨ht0, ht0'⟩ (hx0.trans hx0'.symm)⟩ ?_
    rintro t ⟨htc, htK⟩
    refine hloc t htK ?_
    have hfreq : ∃ᶠ r in 𝓝 t, x r - x' r ∈ ({0} : Set (State n)) := by
      rw [mem_closure_iff_frequently] at htc
      refine htc.mono fun r hr => ?_
      simpa [sub_eq_zero] using hr.eq_of_nhds
    have hcont : Tendsto (fun r => x r - x' r) (𝓝 t) (𝓝 (x t - x' t)) :=
      ((hxd t htK.1).2.continuousAt.sub (hxd' t htK.2).2.continuousAt).tendsto
    have := isClosed_singleton.mem_of_frequently_of_tendsto hfreq hcont
    simpa [sub_eq_zero] using this
  intro t ht
  exact (hsub ht).eq_of_nhds.symm

/-- **The solution of the original system is the total storage of the decomposed solution**
(Theorem 4, item 2 of arXiv:1811.11885v5): `x(t) = X̲(t) 1 + X(t) 1`, derived here from the
uniqueness for the original system and `total_isSolution`. -/
theorem solution_eq_total {t₀ : ℝ} {x₀ : State n} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) {x : ℝ → State n} {Y W : Fin n → ℝ → State n}
    (hx : IsSolution S 1 t₀ x₀ J x) (hYW : IsDecomposedSolution S 1 1 t₀ x₀ J Y W) :
    ∀ t ∈ J, x t = total Y W t := by
  have h1 := total_isSolution hYW
  have hx₀ : (fun i => (1 : Fin n → ℝ) i * x₀ i) = x₀ := by ext i; simp
  rw [hx₀] at h1
  intro t ht
  exact (isSolution_unique hJ hJ hJc hJc hx h1 t ⟨ht, ht⟩).symm

/-- A solution of the decomposed system on `J` restricts to a solution on a subset `K` containing
`t₀`. -/
theorem IsDecomposedSolution.mono {α β : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J K : Set ℝ}
    {Y W : Fin n → ℝ → State n} (h : IsDecomposedSolution S α β t₀ x₀ J Y W) (hK : K ⊆ J)
    (ht₀ : t₀ ∈ K) : IsDecomposedSolution S α β t₀ x₀ K Y W :=
  ⟨hK.trans h.1, ht₀, h.2.2.1, h.2.2.2.1, fun t ht => h.2.2.2.2 t (hK ht)⟩

/-- **Uniqueness for the decomposed system** (Theorem 3 of arXiv:1811.11885v5, uniqueness part;
Theorem 4 (1)): two solutions of the decomposed system with the same data on open intervals through
`t₀` agree on the common part. It follows from the uniqueness for the original system, which fixes
the total storage, and the Grönwall uniqueness for the linear system satisfied by each subsystem. -/
theorem decomposedSolution_unique {α β : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J J' : Set ℝ}
    (hJ : IsOpen J) (hJ' : IsOpen J') (hJc : J.OrdConnected) (hJc' : J'.OrdConnected)
    {Y W Y' W' : Fin n → ℝ → State n} (h : IsDecomposedSolution S α β t₀ x₀ J Y W)
    (h' : IsDecomposedSolution S α β t₀ x₀ J' Y' W') :
    ∀ t ∈ J ∩ J', ∀ k, Y' k t = Y k t ∧ W' k t = W k t := by
  have htot : ∀ t ∈ J ∩ J', total Y' W' t = total Y W t :=
    isSolution_unique hJ hJ' hJc hJc' (total_isSolution h) (total_isSolution h')
  have ht0 : t₀ ∈ J ∩ J' := ⟨h.2.1, h'.2.1⟩
  have hK : (J ∩ J').OrdConnected := hJc.inter hJc'
  have hA : ContinuousOn (fun t => entrySum (flowMatrix S t (total Y W t))) (J ∩ J') :=
    continuousOn_entrySum_flowMatrix (h.mono inter_subset_left ht0)
  intro t ht k
  constructor
  · have hD : ∀ s ∈ J ∩ J', HasDerivAt (fun r => Y' k r - Y k r)
        (flowMatrix S s (total Y W s) *ᵥ (Y' k s - Y k s)) s := by
      intro s hs
      have d1 := ((h'.2.2.2.2 s hs.2).2 k).1
      have d2 := ((h.2.2.2.2 s hs.1).2 k).1
      rw [htot s hs] at d1
      refine (d1.sub d2).congr_deriv ?_
      rw [Matrix.mulVec_sub]
      abel
    have := eq_zero_of_linear_ode hK hA hD ht0 (by simp [h.2.2.1 k, h'.2.2.1 k]) t ht
    exact sub_eq_zero.1 this
  · have hD : ∀ s ∈ J ∩ J', HasDerivAt (fun r => W' k r - W k r)
        (flowMatrix S s (total Y W s) *ᵥ (W' k s - W k s)) s := by
      intro s hs
      have d1 := ((h'.2.2.2.2 s hs.2).2 k).2
      have d2 := ((h.2.2.2.2 s hs.1).2 k).2
      rw [htot s hs] at d1
      refine (d1.sub d2).congr_deriv ?_
      rw [Matrix.mulVec_sub]
    have := eq_zero_of_linear_ode hK hA hD ht0 (by simp [h.2.2.2.1 k, h'.2.2.2.1 k]) t ht
    exact sub_eq_zero.1 this

end Uniqueness


end Domains.Biology.Dynamics.NonlinearDecompositionPrinciple
