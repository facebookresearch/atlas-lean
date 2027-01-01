/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.MinimalFrames
public import MathlibExt.Dynamics.IndefiniteValues.InvariantPencil
public import MathlibExt.Dynamics.IndefiniteValues.OmittedValues
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# The local form of an orbit closure near a minimal shear family

Take the closure of the integral orbit in the space of symmetric matrices.
A perturbation transverse to the pencil gives a ray of limits by rescaling.
For each parameter the limiting frame can be different. Minimality transfers
membership to every frame in the family for that parameter.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- Closure of the pullbacks of `A` by determinant-one integral matrices. -/
def hull (A : M3) : Set M3 :=
  closure {B | ∃ γ, Change γ ∧ pull A γ = B}

/-- Pullback by the identity leaves a matrix unchanged. -/
theorem pull_one (A : M3) : pull A 1 = A := by simp [pull]

/-- Pulling back by an invertible frame and then by its inverse recovers
the original matrix, by `Matrix.mul_nonsing_inv`. -/
theorem pull_cancel (A : M3) {g : M3} (hg : g.det ≠ 0) :
    pull (pull A g) g⁻¹ = A := by
  rw [← pull_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), pull_one]

/-- An integral change of frame sends every matrix in an orbit closure
back into that closure. -/
theorem hull_change {A B γ : M3} (hb : B ∈ hull A) (hγ : Change γ) :
    pull B γ ∈ hull A := by
  have hc : Continuous fun X => pull X γ := by unfold pull; fun_prop
  refine closure_minimal (t := (fun X => pull X γ) ⁻¹' hull A) ?_
    (isClosed_closure.preimage hc) hb
  rintro _ ⟨g, hg, rfl⟩
  exact subset_closure ⟨g * γ, hg.mul hγ, pull_mul _ _ _⟩

/-- The orbit closure of a symmetric matrix consists of symmetric matrices
with the same determinant. -/
theorem hull_invariants {A B : M3} (h : A.IsSymm) (hb : B ∈ hull A) :
    B.IsSymm ∧ B.det = A.det := by
  have hc : IsClosed {X : M3 | X.IsSymm ∧ X.det = A.det} :=
    (isClosed_eq (continuous_id.matrix_transpose) continuous_id).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  refine closure_minimal ?_ hc hb
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨IsSymm_congr _ g h, by rw [det_pull, hg.det]; simp⟩

/-- The integer-value omission property passes to the entire orbit closure. -/
theorem Omits.hull_mem {A B : M3} {τ : ℝ} (h : Omits τ A) (hb : B ∈ hull A) :
    Omits τ B := by
  refine closure_minimal ?_ (isClosed_omits τ) hb
  rintro _ ⟨g, hg, rfl⟩
  exact h.change hg

private theorem relative_invariants {A B y : M3} (h : A.IsSymm) (hy : y.det ≠ 0)
    (hy' : gram y ∈ hull A) (hb : pull B y ∈ hull A) :
    B.IsSymm ∧ B.det = 1 := by
  obtain ⟨hs, hd⟩ := hull_invariants h hb
  have he := (hull_invariants h hy').2
  rw [gram_det] at he
  rw [det_pull, ← he] at hd
  exact ⟨by simpa only [pull_cancel _ hy] using IsSymm_congr _ y⁻¹ hs,
    mul_right_cancel₀ (pow_ne_zero 2 hy) (by rwa [one_mul])⟩

private theorem stable_pencil (A : M3) (b : ℝ) :
    Stable Flow {x | pull (pencil b) x ∈ hull A} := by
  have hc : Continuous (pull (pencil b)) := by unfold pull; fun_prop
  refine ⟨isClosed_closure.preimage hc, ?_, ?_⟩
  · rintro _ x ⟨t, rfl⟩ hx
    change pull (pencil b) (shear t * x) ∈ hull A
    rwa [pull_mul, pencil_shear]
  · intro x γ hx hγ
    change pull (pencil b) (x * γ) ∈ hull A
    rw [pull_mul]
    exact hull_change hx hγ

private theorem pull_tendsto {A g : ℕ → M3} {B f : M3}
    (ha : Filter.Tendsto A Filter.atTop (nhds B))
    (hg : Filter.Tendsto g Filter.atTop (nhds f)) :
    Filter.Tendsto (fun n => pull (A n) (g n)) Filter.atTop (nhds (pull B f)) := by
  have hc : Continuous (fun x : M3 => x.transpose) := continuous_id.matrix_transpose
  have ht : Filter.Tendsto (fun n => (g n).transpose) Filter.atTop (nhds f.transpose) :=
    (hc.tendsto f).comp hg
  exact (ht.mul ha).mul hg

local instance : FirstCountableTopology M3 :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

private theorem transfer_limit {A y : M3} {Y : Set M3} (hm : MinimalFamily Flow Y)
    (hr : Represented Y) (hy : y ∈ Y) {B : ℕ → M3} (hb : ∀ n, pull (B n) y ∈ hull A)
    (x : ℕ → ℝ) {b : ℝ}
    (hl : Filter.Tendsto (fun n => pull (B n) (shear (x n))) Filter.atTop (nhds (pencil b))) :
    pull (pencil b) y ∈ hull A := by
  obtain ⟨C, hc, hrep⟩ := hr
  have hmem (n : ℕ) : shear (-x n) * y ∈ Y := hm.left ⟨_, rfl⟩ hy
  choose γ hγ hC using fun n => hrep _ (hmem n)
  let f (n : ℕ) := shear (-x n) * y * γ n
  obtain ⟨z, _, ψ, hψ, hz⟩ := hc.tendsto_subseq (x := f) hC
  have hzy := hm.closed.mem_of_tendsto hz
    (Filter.Eventually.of_forall fun n => hm.right (hmem (ψ n)) (hγ _))
  have hza : pull (pencil b) z ∈ hull A := by
    apply isClosed_closure.mem_of_tendsto (pull_tendsto (hl.comp hψ.tendsto_atTop) hz)
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp [Function.comp, f]
    rw [← pull_mul, ← mul_assoc, ← mul_assoc, ← shear_add, add_neg_cancel, shear_zero,
      one_mul, pull_mul]
    exact hull_change (hb _) (hγ _)
  exact hm.subset_of_mem (stable_pencil A b) hzy hza hy

/-- Suppose `A` is symmetric and its integer values multiplied by `τ ≠ 0`
avoid `(0,1)`. At an invertible member `y` of a minimal shear family with
compact representatives and `gram y ∈ hull A`, all matrices sufficiently
near `J` whose pullbacks by `y` belong to `hull A` lie in the pencil. -/
theorem local_pencil {A y : M3} {τ : ℝ} {Y : Set M3} (hs : A.IsSymm)
    (hτ : τ ≠ 0) (ho : Omits τ A) (hm : MinimalFamily Flow Y) (hr : Represented Y)
    (hy : y ∈ Y) (hd : y.det ≠ 0) (ha : gram y ∈ hull A) :
    ∀ᶠ B in nhds J, pull B y ∈ hull A → B = pencil (B 2 2) := by
  by_contra h
  have hc : J ∈ closure {B : M3 | pull B y ∈ hull A ∧ B ≠ pencil (B 2 2)} := by
    rw [mem_closure_iff_frequently]
    intro hn
    apply h
    exact hn.mono fun X hx hX => Classical.byContradiction fun hn' => hx ⟨hX, hn'⟩
  obtain ⟨B, hb, hl⟩ := mem_closure_iff_seq_limit.mp hc
  have hi (n : ℕ) := relative_invariants hs hd ha (hb n).1
  obtain ⟨φ, t, σ, _, ht, _, hσ, hlim⟩ := shear_limits hl
    (fun n => (hi n).1) (fun n => (hi n).2) (fun n => (hb n).2)
  apply not_omits_ray hσ hτ hd
  intro b hsign
  obtain ⟨s, h'⟩ := hlim b hsign
  have ht' : Filter.Tendsto (fun n => s * t n / t n) Filter.atTop (nhds s) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel_right₀ _ (ht n).ne').symm
  exact ho.hull_mem (transfer_limit hm hr hy (fun n => (hb (φ n)).1)
    (fun n => s * t n) (h' _ ht'))

end MathlibExt.Dynamics.IndefiniteValues
