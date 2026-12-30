/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanConnectome
public import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Forward box invariance and global well-posedness of coupled Wilson–Cowan networks

In the coupled `N`-region Wilson–Cowan connectome model
(`WantedExt.Biology.WilsonCowanConnectomeWanted.coupled_wilson_cowan_connectome`), take time
constants `τE, τI > 0`, refractory constants `rE, rI ≥ 0` and globally Lipschitz gains `SE, SI`
with values in `[0, 1]`. The compact box (`box`)

  `𝓑 = [0, 1 / (1 + rE)]^N × [0, 1 / (1 + rI)]^N`

has the field pointing inward or tangentially on its faces (`IsConnectomeField.face`): `Ė_k ≥ 0`
where `E_k = 0` and `Ė_k ≤ 0` where `E_k = 1 / (1 + rE)`, and the same for `I_k`. Hence `𝓑` is
forward invariant (`IsConnectomeField.mem_box`), and every initial state in `𝓑` has a solution
on `[0, ∞)` that stays in `𝓑`, has continuous derivative, and is the only solution on `[0, ∞)`
from that state (`IsConnectomeField.existsUnique_solution`).
`coupled_wilson_cowan_box_invariance_and_global_existence` states these three results for
main's model field. The results cover the face conditions, invariance, existence and
uniqueness; continuous dependence on the initial state is not stated.

The results hold for any field `F` that satisfies the model's two defining equations
(`IsConnectomeField`), under the hypotheses above only. The weights, couplings, structural
matrix and inputs are arbitrary reals.

## Main definitions

* `box`: the box `𝓑`.
* `IsConnectomeField`: the defining equations of the model's field.

## Main results

* `IsConnectomeField.face`, `IsConnectomeField.mem_box`,
  `IsConnectomeField.existsUnique_solution`.
* `coupled_wilson_cowan_box_invariance_and_global_existence`: the page's theorem for main's
  model.

## Proof

At `E_k = 0` the `E_k`-equation reads `τE Ė_k = SE(·) ≥ 0`. At `E_k = 1 / (1 + rE)` it reads
`τE Ė_k = (1 + rE)⁻¹ (SE(·) - 1) ≤ 0`, since `1 - rE / (1 + rE) = 1 / (1 + rE)`; the same holds for
`I_k`. The field is locally Lipschitz, a product of bounded Lipschitz and affine functions.
Writing `𝓑` as a bounded polyhedron, main's `MathlibExt.Analysis.ODE.mem_polyhedron_of_hasDerivAt`
(Nagumo's theorem), `MathlibExt.Analysis.ODE.exists_forward_solution_polyhedron` and
`MathlibExt.Analysis.ODE.eqOn_Ici_of_polyhedron` give invariance, existence and uniqueness. The
existence theorem is stated on `ι → ℝ`, so it is transported along the linear equivalence
`(Fin N ⊕ Fin N → ℝ) ≃ (Fin N → ℝ) × (Fin N → ℝ)`.

## References

* [H. R. Wilson and J. D. Cowan, *Excitatory and inhibitory interactions in localized populations
  of model neurons*][wilson1972excitatory] (not read; unverified).
* G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer
  (2010), Chapter 11 (not read; unverified).
-/

namespace Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanBoxInvariance

open Set Filter Topology
open scoped NNReal ContDiff
open WantedExt.Biology.WilsonCowanConnectomeWanted
  (RegionalState coupled_wilson_cowan_connectome)
open MathlibExt.Analysis.ODE
  (polyhedron mem_polyhedron_of_hasDerivAt eqOn_Ici_of_polyhedron
    exists_forward_solution_polyhedron)

@[expose] public section

/-- **The excitatory–inhibitory box.** The states `(E, I)` with `0 ≤ E_k ≤ 1 / (1 + rE)` and
`0 ≤ I_k ≤ 1 / (1 + rI)` for every region `k`.

Source: G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer
(2010), Chapter 11 (not read; unverified). -/
def box (N : ℕ) (rE rI : ℝ) : Set (RegionalState N) :=
  {x | ∀ k, x.1 k ∈ Icc 0 (1 + rE)⁻¹ ∧ x.2 k ∈ Icc 0 (1 + rI)⁻¹}

/-- **The defining equations of the coupled Wilson–Cowan field.** `F` satisfies, for every state
`(E, I)` and region `k`, the two equations of main's
`WantedExt.Biology.WilsonCowanConnectomeWanted.coupled_wilson_cowan_connectome`:
`τE (F (E, I))₁ k = -E k + (1 - rE E k) SE (cEE E k - cEI I k + κ ∑ j, C k j E j + P k)` and
`τI (F (E, I))₂ k = -I k + (1 - rI I k) SI (cIE E k - cII I k + Q k)`.

Source: [H. R. Wilson and J. D. Cowan, *Excitatory and inhibitory interactions in localized
populations of model neurons*][wilson1972excitatory] (not read; unverified). -/
def IsConnectomeField (N : ℕ) (cEE cEI cIE cII τE τI rE rI κ : ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (P Q : Fin N → ℝ) (SE SI : ℝ → ℝ)
    (F : RegionalState N → RegionalState N) : Prop :=
  ∀ (E I : Fin N → ℝ) (k : Fin N),
    τE * (F (E, I)).1 k =
        -E k + (1 - rE * E k) * SE (cEE * E k - cEI * I k + κ * ∑ j, C k j * E j + P k) ∧
      τI * (F (E, I)).2 k = -I k + (1 - rI * I k) * SI (cIE * E k - cII * I k + Q k)

end

variable {N : ℕ} {cEE cEI cIE cII τE τI rE rI κ : ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
  {P Q : Fin N → ℝ} {SE SI : ℝ → ℝ} {F : RegionalState N → RegionalState N}

/-! ### Local Lipschitz continuity of the field -/

/-- One activity rate `(-p x + (1 - r p x) S (q x + c)) / τ` is locally Lipschitz. -/
private theorem locallyLipschitz_rate {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E →L[ℝ] ℝ) (c r τ : ℝ) (hτ : 0 < τ) {S : ℝ → ℝ} {K : ℝ≥0} (hS : LipschitzWith K S)
    (hS1 : ∀ u, 0 ≤ S u ∧ S u ≤ 1) :
    LocallyLipschitz (fun x ↦ (-p x + (1 - r * p x) * S (q x + c)) / τ) := by
  intro x₀
  set B : ℝ := |p x₀| + ‖p‖ with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set M : ℝ := ‖p‖ + |r| * ‖p‖ + (1 + |r| * B) * (K * ‖q‖) with hM
  have hM0 : 0 ≤ M :=
    add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      (mul_nonneg (by linarith [mul_nonneg (abs_nonneg r) hB0])
        (mul_nonneg K.2 (norm_nonneg _)))
  refine ⟨(M / τ).toNNReal, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ one_pos,
    LipschitzOnWith.of_dist_le_mul fun x _ y hy ↦ ?_⟩
  have hpxy : |p x - p y| ≤ ‖p‖ * dist x y := by
    have := p.lipschitzWith.dist_le_mul x y
    rwa [Real.dist_eq, coe_nnNorm] at this
  have hqxy : |q x - q y| ≤ ‖q‖ * dist x y := by
    have := q.lipschitzWith.dist_le_mul x y
    rwa [Real.dist_eq, coe_nnNorm] at this
  have hSxy : |S (q x + c) - S (q y + c)| ≤ K * |q x - q y| := by
    have := hS.dist_le_mul (q x + c) (q y + c)
    rwa [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub] at this
  have hpy : |p y| ≤ B := by
    have h1 := p.lipschitzWith.dist_le_mul y x₀
    rw [Real.dist_eq, coe_nnNorm] at h1
    have hy' : dist y x₀ < 1 := hy
    have h2 : ‖p‖ * dist y x₀ ≤ ‖p‖ := by
      simpa using mul_le_mul_of_nonneg_left hy'.le (norm_nonneg p)
    have h3 := abs_sub_abs_le_abs_sub (p y) (p x₀)
    rw [hB]
    linarith
  have hSq : |S (q x + c)| ≤ 1 := abs_le.2 ⟨by linarith [(hS1 (q x + c)).1], (hS1 _).2⟩
  have hnum : |(-p x + (1 - r * p x) * S (q x + c)) - (-p y + (1 - r * p y) * S (q y + c))| ≤
      M * dist x y := by
    have e : (-p x + (1 - r * p x) * S (q x + c)) - (-p y + (1 - r * p y) * S (q y + c)) =
        -(p x - p y) + (-(r * (p x - p y))) * S (q x + c) +
          (1 - r * p y) * (S (q x + c) - S (q y + c)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have t1 : |-(p x - p y)| ≤ ‖p‖ * dist x y := by rw [abs_neg]; exact hpxy
    have t2 : |(-(r * (p x - p y))) * S (q x + c)| ≤ |r| * (‖p‖ * dist x y) := by
      rw [abs_mul, abs_neg, abs_mul]
      calc |r| * |p x - p y| * |S (q x + c)| ≤ |r| * |p x - p y| * 1 :=
            mul_le_mul_of_nonneg_left hSq (by positivity)
        _ = |r| * |p x - p y| := mul_one _
        _ ≤ |r| * (‖p‖ * dist x y) := mul_le_mul_of_nonneg_left hpxy (abs_nonneg r)
    have hr1 : |1 - r * p y| ≤ 1 + |r| * B := by
      have hrp : |r * p y| ≤ |r| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hpy (abs_nonneg r)
      rw [abs_le] at hrp ⊢
      constructor <;> linarith [hrp.1, hrp.2]
    have t3 : |(1 - r * p y) * (S (q x + c) - S (q y + c))| ≤
        (1 + |r| * B) * (K * (‖q‖ * dist x y)) := by
      rw [abs_mul]
      exact mul_le_mul hr1 (hSxy.trans (mul_le_mul_of_nonneg_left hqxy K.2)) (abs_nonneg _)
        (by linarith [mul_nonneg (abs_nonneg r) hB0])
    calc |-(p x - p y)| + |(-(r * (p x - p y))) * S (q x + c)| +
          |(1 - r * p y) * (S (q x + c) - S (q y + c))|
        ≤ ‖p‖ * dist x y + |r| * (‖p‖ * dist x y) + (1 + |r| * B) * (K * (‖q‖ * dist x y)) := by
          linarith
      _ = M * dist x y := by rw [hM]; ring
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hτ, Real.coe_toNNReal _ (div_nonneg hM0 hτ.le),
    div_le_iff₀ hτ]
  calc _ ≤ M * dist x y := hnum
    _ = M / τ * dist x y * τ := by field_simp

/-- A map into `ι → ℝ` whose coordinates are locally Lipschitz is locally Lipschitz. -/
private theorem locallyLipschitz_pi {E : Type*} [PseudoMetricSpace E] {ι : Type*} [Fintype ι]
    {g : ι → E → ℝ} (hg : ∀ i, LocallyLipschitz (g i)) :
    LocallyLipschitz (fun x i ↦ g i x) := by
  intro x
  choose K t ht hL using fun i ↦ hg i x
  refine ⟨∑ i, K i, ⋂ i, t i, Filter.iInter_mem.2 ht,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [mem_iInter] at ha hb
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  calc dist (g i a) (g i b) ≤ K i * dist a b := (hL i).dist_le_mul a (ha i) b (hb i)
    _ ≤ ((∑ j, K j : ℝ≥0) : ℝ) * dist a b := by
        gcongr
        exact_mod_cast Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- The excitatory coordinate `x ↦ x.1 k` as a continuous linear map. -/
private noncomputable def projE (N : ℕ) (k : Fin N) : RegionalState N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))

/-- The inhibitory coordinate `x ↦ x.2 k` as a continuous linear map. -/
private noncomputable def projI (N : ℕ) (k : Fin N) : RegionalState N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))

private theorem projE_apply (x : RegionalState N) (k : Fin N) : projE N k x = x.1 k := rfl

private theorem projI_apply (x : RegionalState N) (k : Fin N) : projI N k x = x.2 k := rfl

/-- The explicit field of the model is locally Lipschitz for Lipschitz `[0, 1]`-valued gains. -/
private theorem locallyLipschitz_field (hτE : 0 < τE) (hτI : 0 < τI) {KE KI : ℝ≥0}
    (hSE : LipschitzWith KE SE) (hSI : LipschitzWith KI SI)
    (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1) (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1) :
    LocallyLipschitz (fun x : RegionalState N ↦
      ((fun k ↦ (-x.1 k + (1 - rE * x.1 k) *
          SE (cEE * x.1 k - cEI * x.2 k + κ * ∑ j, C k j * x.1 j + P k)) / τE),
        (fun k ↦ (-x.2 k + (1 - rI * x.2 k) * SI (cIE * x.1 k - cII * x.2 k + Q k)) / τI))) := by
  refine LocallyLipschitz.prodMk (locallyLipschitz_pi fun k ↦ ?_)
    (locallyLipschitz_pi fun k ↦ ?_)
  · convert locallyLipschitz_rate (projE N k)
      (cEE • projE N k - cEI • projI N k + κ • ∑ j, C k j • projE N j) (P k) rE τE hτE hSE
      hSE_range using 1
    funext x
    simp [projE_apply, projI_apply, smul_eq_mul]
  · convert locallyLipschitz_rate (projI N k) (cIE • projE N k - cII • projI N k) (Q k) rI τI hτI
      hSI hSI_range using 1
    funext x
    simp [projE_apply, projI_apply, smul_eq_mul]

/-- A field with the model's equations is the explicit field. -/
private theorem IsConnectomeField.eq (hτE : 0 < τE) (hτI : 0 < τI)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F) :
    F = fun x : RegionalState N ↦
      ((fun k ↦ (-x.1 k + (1 - rE * x.1 k) *
          SE (cEE * x.1 k - cEI * x.2 k + κ * ∑ j, C k j * x.1 j + P k)) / τE),
        (fun k ↦ (-x.2 k + (1 - rI * x.2 k) * SI (cIE * x.1 k - cII * x.2 k + Q k)) / τI)) := by
  funext x
  obtain ⟨E, I⟩ := x
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · dsimp only
    rw [eq_div_iff hτE.ne', mul_comm]
    exact (hF E I k).1
  · dsimp only
    rw [eq_div_iff hτI.ne', mul_comm]
    exact (hF E I k).2

private theorem IsConnectomeField.locallyLipschitz (hτE : 0 < τE) (hτI : 0 < τI)
    {KE KI : ℝ≥0} (hSE : LipschitzWith KE SE) (hSI : LipschitzWith KI SI)
    (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1) (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F) :
    LocallyLipschitz F := by
  rw [hF.eq hτE hτI]
  exact locallyLipschitz_field hτE hτI hSE hSI hSE_range hSI_range

/-! ### The box as a polyhedron -/

/-- The functionals cutting out the box: minus and plus each coordinate. -/
private noncomputable def boxForm (N : ℕ) :
    (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) → RegionalState N →L[ℝ] ℝ
  | .inl (.inl k) => -projE N k
  | .inl (.inr k) => projE N k
  | .inr (.inl k) => -projI N k
  | .inr (.inr k) => projI N k

/-- The bounds of the box. -/
private noncomputable def boxBound (N : ℕ) (rE rI : ℝ) :
    (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr _) => (1 + rE)⁻¹
  | .inr (.inl _) => 0
  | .inr (.inr _) => (1 + rI)⁻¹

private theorem mem_box_iff {x : RegionalState N} :
    x ∈ box N rE rI ↔ x ∈ polyhedron (boxForm N) (boxBound N rE rI) := by
  constructor
  · intro h i
    rcases i with (k | k) | (k | k)
    · simpa [boxForm, boxBound, projE_apply] using (h k).1.1
    · simpa [boxForm, boxBound, projE_apply] using (h k).1.2
    · simpa [boxForm, boxBound, projI_apply] using (h k).2.1
    · simpa [boxForm, boxBound, projI_apply] using (h k).2.2
  · intro h k
    have h1 := h (.inl (.inl k))
    have h2 := h (.inl (.inr k))
    have h3 := h (.inr (.inl k))
    have h4 := h (.inr (.inr k))
    simp only [boxForm, boxBound, FunLike.coe_neg, Pi.neg_apply, projE_apply,
      projI_apply] at h1 h2 h3 h4
    exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩

private theorem box_eq_polyhedron : box N rE rI = polyhedron (boxForm N) (boxBound N rE rI) :=
  Set.ext fun _ ↦ mem_box_iff

private theorem norm_le_one_of_mem_box (hrE : 0 ≤ rE) (hrI : 0 ≤ rI) {x : RegionalState N}
    (hx : x ∈ box N rE rI) : ‖x‖ ≤ 1 := by
  have hE : (1 + rE)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hI : (1 + rI)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [norm_prod_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_⟩
  · obtain ⟨⟨h0, h1⟩, -⟩ := hx k
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · obtain ⟨-, ⟨h0, h1⟩⟩ := hx k
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

private theorem isBounded_box (hrE : 0 ≤ rE) (hrI : 0 ≤ rI) :
    Bornology.IsBounded (box N rE rI) :=
  (Metric.isBounded_closedBall (x := (0 : RegionalState N)) (r := 1)).subset fun _ hx ↦
    mem_closedBall_zero_iff.2 (norm_le_one_of_mem_box hrE hrI hx)

/-! ### Main results -/

/-- **The field points into the box on its faces.** Let `τE, τI > 0`, `rE, rI ≥ 0`, let `SE, SI`
take values in `[0, 1]`, and let `F` satisfy the model's equations. Then for every state `x` and
region `k`: `(F x)₁ k ≥ 0` when `x₁ k = 0`, `(F x)₁ k ≤ 0` when `x₁ k = 1 / (1 + rE)`,
`(F x)₂ k ≥ 0` when `x₂ k = 0`, and `(F x)₂ k ≤ 0` when `x₂ k = 1 / (1 + rI)`. The page states
this at the boundary points of the box; it holds at every state.

Source: G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer
(2010), Chapter 11 (not read; unverified). -/
public theorem IsConnectomeField.face (hτE : 0 < τE) (hτI : 0 < τI) (hrE : 0 ≤ rE)
    (hrI : 0 ≤ rI) (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1)
    (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F)
    (x : RegionalState N) (k : Fin N) :
    (x.1 k = 0 → 0 ≤ (F x).1 k) ∧ (x.1 k = (1 + rE)⁻¹ → (F x).1 k ≤ 0) ∧
      (x.2 k = 0 → 0 ≤ (F x).2 k) ∧ (x.2 k = (1 + rI)⁻¹ → (F x).2 k ≤ 0) := by
  obtain ⟨h1, h2⟩ := hF x.1 x.2 k
  simp only [Prod.mk.eta] at h1 h2
  set uE := cEE * x.1 k - cEI * x.2 k + κ * ∑ j, C k j * x.1 j + P k
  set uI := cIE * x.1 k - cII * x.2 k + Q k
  have hE0 := (hSE_range uE).1
  have hE1 := (hSE_range uE).2
  have hI0 := (hSI_range uI).1
  have hI1 := (hSI_range uI).2
  have hcE : 0 < (1 + rE)⁻¹ := inv_pos.2 (by linarith)
  have hcI : 0 < (1 + rI)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hx] at h1
    nlinarith
  · have hc : 1 - rE * x.1 k = x.1 k := by
      rw [hx]
      field_simp
      ring
    rw [hc] at h1
    have : x.1 k * (1 - SE uE) ≥ 0 := mul_nonneg (by rw [hx]; exact hcE.le) (by linarith)
    nlinarith
  · rw [hx] at h2
    nlinarith
  · have hc : 1 - rI * x.2 k = x.2 k := by
      rw [hx]
      field_simp
      ring
    rw [hc] at h2
    have : x.2 k * (1 - SI uI) ≥ 0 := mul_nonneg (by rw [hx]; exact hcI.le) (by linarith)
    nlinarith

/-- The face conditions in polyhedron form. -/
private theorem IsConnectomeField.face_polyhedron (hτE : 0 < τE) (hτI : 0 < τI) (hrE : 0 ≤ rE)
    (hrI : 0 ≤ rI) (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1)
    (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F) :
    ∀ x ∈ polyhedron (boxForm N) (boxBound N rE rI), ∀ i,
      boxForm N i x = boxBound N rE rI i → boxForm N i (F x) ≤ 0 := by
  intro x _ i hi
  rcases i with (k | k) | (k | k)
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := hF.face hτE hτI hrE hrI hSE_range hSI_range x k
    simp only [boxForm, boxBound, FunLike.coe_neg, Pi.neg_apply, projE_apply,
      projI_apply] at hi ⊢
  · have := h1 (by linarith)
    linarith
  · exact h2 hi
  · have := h3 (by linarith)
    linarith
  · exact h4 hi

/-- **Forward invariance of the box.** Let `τE, τI > 0`, `rE, rI ≥ 0`, let `SE, SI` be globally
Lipschitz with values in `[0, 1]`, and let `F` satisfy the model's equations. Every solution `x`
of `x' = F x` on `[0, ∞)` (with `HasDerivAt x (F (x t)) t` for each `t ≥ 0`) with `x 0` in the box
stays in the box for all `t ≥ 0`.

Source: G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer
(2010), Chapter 11 (not read; unverified). -/
public theorem IsConnectomeField.mem_box (hτE : 0 < τE) (hτI : 0 < τI) (hrE : 0 ≤ rE)
    (hrI : 0 ≤ rI) {KE KI : ℝ≥0} (hSE : LipschitzWith KE SE) (hSI : LipschitzWith KI SI)
    (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1) (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F)
    {x : ℝ → RegionalState N} (hx : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t)
    (h0 : x 0 ∈ box N rE rI) {t : ℝ} (ht : 0 ≤ t) : x t ∈ box N rE rI := by
  rw [mem_box_iff] at h0 ⊢
  exact mem_polyhedron_of_hasDerivAt (hF.locallyLipschitz hτE hτI hSE hSI hSE_range hSI_range)
    (hF.face_polyhedron hτE hτI hrE hrI hSE_range hSI_range) hx h0 ht

/-- **Global existence and uniqueness in the box.** Let `τE, τI > 0`, `rE, rI ≥ 0`, let `SE, SI`
be globally Lipschitz with values in `[0, 1]`, and let `F` satisfy the model's equations. For
every initial state `x₀` in the box there is `x : ℝ → RegionalState N` with `x 0 = x₀` that, for
every `t ≥ 0`, lies in the box and has derivative `F (x t)` at `t`. Its derivative
`t ↦ F (x t)` is continuous on `[0, ∞)`, and every solution `y` of `y' = F y` on `[0, ∞)` with
`y 0 = x₀` equals `x` on `[0, ∞)`.

Source: G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer
(2010), Chapter 11 (not read; unverified). -/
public theorem IsConnectomeField.existsUnique_solution (hτE : 0 < τE) (hτI : 0 < τI)
    (hrE : 0 ≤ rE) (hrI : 0 ≤ rI) {KE KI : ℝ≥0} (hSE : LipschitzWith KE SE)
    (hSI : LipschitzWith KI SI) (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1)
    (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F)
    {x₀ : RegionalState N} (hx₀ : x₀ ∈ box N rE rI) :
    ∃ x : ℝ → RegionalState N, x 0 = x₀ ∧
      (∀ t, 0 ≤ t → x t ∈ box N rE rI ∧ HasDerivAt x (F (x t)) t) ∧
      ContinuousOn (fun t ↦ F (x t)) (Ici 0) ∧
      ∀ y : ℝ → RegionalState N, y 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t) →
        EqOn y x (Ici 0) := by
  have hLL := hF.locallyLipschitz hτE hτI hSE hSI hSE_range hSI_range
  have hbd := hF.face_polyhedron hτE hτI hrE hrI hSE_range hSI_range
  -- transport to `Fin N ⊕ Fin N → ℝ`
  let e : (Fin N ⊕ Fin N → ℝ) ≃L[ℝ] RegionalState N :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin N) ℝ ℝ).toContinuousLinearEquiv
  let f' : (Fin N ⊕ Fin N → ℝ) → (Fin N ⊕ Fin N → ℝ) := fun y ↦ e.symm (F (e y))
  let ℓ' := fun i ↦ (boxForm N i).comp (e : (Fin N ⊕ Fin N → ℝ) →L[ℝ] RegionalState N)
  have hmem' : ∀ y, y ∈ polyhedron ℓ' (boxBound N rE rI) ↔
      e y ∈ polyhedron (boxForm N) (boxBound N rE rI) := fun _ ↦ Iff.rfl
  have hLL' : LocallyLipschitz f' :=
    (e.symm : RegionalState N →L[ℝ] (Fin N ⊕ Fin N → ℝ)).lipschitzWith.locallyLipschitz.comp
      (hLL.comp (e : (Fin N ⊕ Fin N → ℝ) →L[ℝ] RegionalState N).lipschitzWith.locallyLipschitz)
  have hP' : Bornology.IsBounded (polyhedron ℓ' (boxBound N rE rI)) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin N ⊕ Fin N → ℝ))
      (r := ‖(e.symm : RegionalState N →L[ℝ] (Fin N ⊕ Fin N → ℝ))‖)).subset fun y hy ↦ ?_
    have hey : e y ∈ box N rE rI := mem_box_iff.2 ((hmem' y).1 hy)
    have h1 := norm_le_one_of_mem_box hrE hrI hey
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(e.symm : RegionalState N →L[ℝ] (Fin N ⊕ Fin N → ℝ)) (e y)‖ := by simp
      _ ≤ ‖(e.symm : RegionalState N →L[ℝ] (Fin N ⊕ Fin N → ℝ))‖ * ‖e y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(e.symm : RegionalState N →L[ℝ] (Fin N ⊕ Fin N → ℝ))‖ * 1 := by gcongr
      _ = _ := mul_one _
  have hbd' : ∀ y ∈ polyhedron ℓ' (boxBound N rE rI), ∀ i,
      ℓ' i y = boxBound N rE rI i → ℓ' i (f' y) ≤ 0 := by
    intro y hy i hi
    have h := hbd (e y) ((hmem' y).1 hy) i hi
    change boxForm N i (e (e.symm (F (e y)))) ≤ 0
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hx₀' : e.symm x₀ ∈ polyhedron ℓ' (boxBound N rE rI) := by
    rw [hmem', ContinuousLinearEquiv.apply_symm_apply]
    exact mem_box_iff.1 hx₀
  obtain ⟨z, hz0, hz⟩ := exists_forward_solution_polyhedron hLL' hP' hbd' 0 hx₀'
  have hxd : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ e (z s)) (F (e (z t))) t := by
    intro t ht
    have h := (e.hasFDerivAt (x := z t)).comp_hasDerivAt t (hz t ht).2
    have hv : (e : (Fin N ⊕ Fin N → ℝ) →L[ℝ] RegionalState N) (f' (z t)) = F (e (z t)) := by
      simp [f']
    rw [hv] at h
    exact h
  refine ⟨fun s ↦ e (z s), by simp [hz0], fun t ht ↦ ⟨?_, hxd t ht⟩, ?_, ?_⟩
  · exact mem_box_iff.2 ((hmem' (z t)).1 (hz t ht).1)
  · exact hLL.continuous.comp_continuousOn fun t ht ↦
      (hxd t ht).continuousAt.continuousWithinAt
  · intro y hy0 hy
    have hP : Bornology.IsBounded (polyhedron (boxForm N) (boxBound N rE rI)) :=
      box_eq_polyhedron (N := N) (rE := rE) (rI := rI) ▸ isBounded_box hrE hrI
    refine eqOn_Ici_of_polyhedron hLL hP hbd hy hxd ?_ ?_
    · rw [hy0]
      exact mem_box_iff.1 hx₀
    · simp [hy0, hz0]

/-- **Box invariance and global well-posedness of the coupled Wilson–Cowan connectome model.**
Take main's model field `F = coupled_wilson_cowan_connectome …` (whose construction also assumes
`N ≥ 1`, nonnegative weights, coupling and structural matrix, and smooth, strictly increasing
gains), with `τE, τI > 0`, `rE, rI ≥ 0`, and gains `SE, SI` that take values in `[0, 1]` and are
globally Lipschitz, the page's added condition. Then:

1. for every state `x` and region `k`, `(F x)₁ k ≥ 0` when `x₁ k = 0`, `(F x)₁ k ≤ 0` when
   `x₁ k = 1 / (1 + rE)`, and the same for the inhibitory coordinate with `rI`;
2. every solution of `x' = F x` on `[0, ∞)` starting in the box stays in it;
3. every initial state in the box has a solution on `[0, ∞)` that stays in the box and has
   continuous derivative, and every solution on `[0, ∞)` from that state equals it there.

Continuous dependence on the initial state is not stated.

Source: G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer
(2010), Chapter 11 (not read; unverified). -/
public theorem coupled_wilson_cowan_box_invariance_and_global_existence (N : ℕ) (hN : 1 ≤ N)
    (cEE cEI cIE cII τE τI rE rI κ : ℝ)
    (hcEE : 0 ≤ cEE) (hcEI : 0 ≤ cEI) (hcIE : 0 ≤ cIE) (hcII : 0 ≤ cII)
    (hτE : 0 < τE) (hτI : 0 < τI) (hrE : 0 ≤ rE) (hrI : 0 ≤ rI) (hκ : 0 ≤ κ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : ∀ k j, 0 ≤ C k j) (P Q : Fin N → ℝ) (SE SI : ℝ → ℝ)
    (hSE_smooth : ContDiff ℝ ∞ SE) (hSI_smooth : ContDiff ℝ ∞ SI)
    (hSE_increasing : StrictMono SE) (hSI_increasing : StrictMono SI)
    (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1) (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    {KE KI : ℝ≥0} (hSE_lip : LipschitzWith KE SE) (hSI_lip : LipschitzWith KI SI) :
    let F := (coupled_wilson_cowan_connectome N hN cEE cEI cIE cII τE τI rE rI κ hcEE hcEI hcIE
      hcII hτE hτI hrE hrI hκ C hC P Q SE SI hSE_smooth hSI_smooth hSE_increasing hSI_increasing
      hSE_range hSI_range).1
    (∀ (x : RegionalState N) (k : Fin N),
      (x.1 k = 0 → 0 ≤ (F x).1 k) ∧ (x.1 k = (1 + rE)⁻¹ → (F x).1 k ≤ 0) ∧
        (x.2 k = 0 → 0 ≤ (F x).2 k) ∧ (x.2 k = (1 + rI)⁻¹ → (F x).2 k ≤ 0)) ∧
    (∀ x : ℝ → RegionalState N, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
      x 0 ∈ box N rE rI → ∀ t, 0 ≤ t → x t ∈ box N rE rI) ∧
    ∀ x₀ ∈ box N rE rI, ∃ x : ℝ → RegionalState N, x 0 = x₀ ∧
      (∀ t, 0 ≤ t → x t ∈ box N rE rI ∧ HasDerivAt x (F (x t)) t) ∧
      ContinuousOn (fun t ↦ F (x t)) (Ici 0) ∧
      ∀ y : ℝ → RegionalState N, y 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t) →
        EqOn y x (Ici 0) := by
  intro F
  have hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F :=
    (coupled_wilson_cowan_connectome N hN cEE cEI cIE cII τE τI rE rI κ hcEE hcEI hcIE
      hcII hτE hτI hrE hrI hκ C hC P Q SE SI hSE_smooth hSI_smooth hSE_increasing hSI_increasing
      hSE_range hSI_range).2.1
  exact ⟨hF.face hτE hτI hrE hrI hSE_range hSI_range,
    fun x hx h0 t ht ↦ hF.mem_box hτE hτI hrE hrI hSE_lip hSI_lip hSE_range hSI_range hx h0 ht,
    fun x₀ hx₀ ↦ hF.existsUnique_solution hτE hτI hrE hrI hSE_lip hSI_lip hSE_range hSI_range
      hx₀⟩

end Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanBoxInvariance
