/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
# Invariant lines and finite equilibria of the SIS model in the plane

For a population of constant size $k$ with births $mk$, per-capita death rate $m$, infectivity
$b$ and recovery rate $c$, the susceptible–infected–susceptible (SIS) model is the quadratic
planar system $\dot x = -bxy - mx + cy + mk$, $\dot y = bxy - (m + c)y$ (`field`), studied on the
whole plane. Write $q = (k, 0)$ and $p = ((m + c)/b, k - (m + c)/b)$.

* `Domains.Biology.Epidemiology.SISPhasePortrait.equilibria`: for $b \ne 0$ and $m \ne 0$, the
  zeros of the field are $q$ and $p$, and the second coordinate of $p$ is positive exactly when
  $(bk - m - c)/b > 0$, that is, when $bk > m + c$ for $b > 0$ and when $bk < m + c$ for $b < 0$.
* `Domains.Biology.Epidemiology.SISPhasePortrait.invariant_lines`: the lines $y = 0$ and
  $x + y = k$ are invariant, and so is the line $x = k$ when $c = bk$.
* `Domains.Biology.Epidemiology.SISPhasePortrait.saddle_node`: for $b \ne 0$, if $m > 0$ and
  $m > bk - c$, or $m < 0$ and $m < bk - c$, then $p$ is a saddle and $q$ a node; if $m > 0$ and
  $m < bk - c$, or $m < 0$ and $m > bk - c$, then $p$ is a node and $q$ a saddle; for $m > 0$,
  $bk > m + c$ exactly when $p$ is a node and $q$ a saddle; and $p = q$ exactly when
  $m = bk - c$. Saddles and nodes are the trace–determinant types
  (`MathlibExt.Biology.Dynamics.PlanarStability.linearType`) of the Jacobian matrix
  (`jacobian`, the derivative of the field by `hasFDerivAt_field`).
-/

public section

namespace Domains.Biology.Epidemiology.SISPhasePortrait

open Set Filter Matrix
open MathlibExt.Biology.Dynamics.PlanarStability (linearType linearType_eq_saddle_iff
  linearType_eq_stableNode_iff linearType_eq_unstableNode_iff)

-- Main's `MathlibExt.Biology.Epidemiology.SIS` is the closed-population model with incidence
-- `β S I / N` and no births or deaths, a different system from the one here.
/-- **Vector field of the SIS model.** For a population of constant size $k$ with births $mk$,
per-capita death rate $m$, infectivity $b$ and recovery rate $c$, the susceptible–infected–
susceptible (SIS) model is the quadratic vector field on $\mathbb{R}^2$

$$(x, y) \mapsto (-bxy - mx + cy + mk,\ bxy - (m + c)y) ,$$

with $x$ the susceptible and $y$ the infected part of the population; a point $(x, y)$ is the
vector with coordinates $x$ and $y$ (indices $0$ and $1$). The field is defined on the whole
plane. The page takes $k > 0$ and $bm \ne 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/sis-epidemic-model/`
`global-phase-portrait-of-the-sis-model-on-the-poincare-disc.md`,
which credits [R. D. S. Oliveira and A. C. Rezende, *Global phase portraits of a SIS model*
(system (1))][oliveira2012global] (not read; unverified). -/
def field (b c m k : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-b * z 0 * z 1 - m * z 0 + c * z 1 + m * k, b * z 0 * z 1 - (m + c) * z 1]

/-- **Vector field of the SIS model, unfolded.** For real $b, c, m, k$ and a point $(x, y)$ of
the plane, the SIS vector field at $(x, y)$ is $(-bxy - mx + cy + mk,\ bxy - (m + c)y)$.

Source: derived here. -/
theorem field_apply (b c m k : ℝ) (z : Fin 2 → ℝ) :
    field b c m k z =
      ![-b * z 0 * z 1 - m * z 0 + c * z 1 + m * k, b * z 0 * z 1 - (m + c) * z 1] := by
  rw [field]

/-- **Jacobian matrix of the SIS vector field.** For real $b, c, m$ and a point $(x, y)$ of the
plane, the matrix of partial derivatives at $(x, y)$ of the SIS vector field (for any $k$, which
it does not involve), with rows $(-by - m,\ -bx + c)$ and $(by,\ bx - (m + c))$.

This reading of the Jacobian matrix as the matrix of partial derivatives of the field is
introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/sis-epidemic-model/`
`global-phase-portrait-of-the-sis-model-on-the-poincare-disc.md`,
which credits [R. D. S. Oliveira and A. C. Rezende, *Global phase portraits of a SIS model*
(system (1))][oliveira2012global] (not read; unverified). -/
def jacobian (b c m : ℝ) (z : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-b * z 1 - m, -b * z 0 + c; b * z 1, b * z 0 - (m + c)]

/-- **Jacobian matrix of the SIS vector field, unfolded.** For real $b, c, m$ and a point
$(x, y)$ of the plane, the Jacobian matrix of the SIS vector field at $(x, y)$ has rows
$(-by - m,\ -bx + c)$ and $(by,\ bx - (m + c))$.

Source: derived here. -/
theorem jacobian_apply (b c m : ℝ) (z : Fin 2 → ℝ) :
    jacobian b c m z = !![-b * z 1 - m, -b * z 0 + c; b * z 1, b * z 0 - (m + c)] := by
  rw [jacobian]

/-- **Derivative of the SIS vector field.** For all real $b, c, m, k$ and every point $z$ of the
plane, the derivative of the SIS vector field at $z$ is the linear map of its Jacobian matrix
at $z$.

Source: derived here. -/
theorem hasFDerivAt_field (b c m k : ℝ) (z : Fin 2 → ℝ) :
    HasFDerivAt (field b c m k)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian b c m z))) z := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun w : Fin 2 → ℝ => -b * w 0 * w 1 - m * w 0 + c * w 1 + m * k) _ _
    convert ((((hx.const_mul (-b)).fun_mul hy).fun_sub (hx.const_mul m)).fun_add
      (hy.const_mul c)).add_const (m * k) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun w : Fin 2 → ℝ => b * w 0 * w 1 - (m + c) * w 1) _ _
    convert ((hx.const_mul b).fun_mul hy).fun_sub (hy.const_mul (m + c)) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

/-! ### Finite equilibria -/

/-- **Finite equilibria of the SIS model.** For real $b, c, m, k$ with $b \ne 0$ and $m \ne 0$,
the zeros of the SIS vector field are the disease-free state $q = (k, 0)$ and the state
$p = ((m + c)/b, k - (m + c)/b)$. The second coordinate of $p$ is positive exactly when
$(bk - m - c)/b > 0$, that is, when $bk > m + c$ for $b > 0$ and when $bk < m + c$ for $b < 0$.
The page also takes $k > 0$; the statement holds without it.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/sis-epidemic-model/`
`global-phase-portrait-of-the-sis-model-on-the-poincare-disc.md`,
which credits [R. D. S. Oliveira and A. C. Rezende, *Global phase portraits of a SIS model*
(system (1), Theorem 1.1, Propositions 3.1–3.3 and Section 4)][oliveira2012global] (not read;
unverified). -/
theorem equilibria {b c m k : ℝ} (hb : b ≠ 0) (hm : m ≠ 0) :
    (∀ z : Fin 2 → ℝ,
        field b c m k z = 0 ↔ z = ![k, 0] ∨ z = ![(m + c) / b, k - (m + c) / b]) ∧
      (0 < k - (m + c) / b ↔ 0 < (b * k - m - c) / b) ∧
      (0 < (b * k - m - c) / b ↔ (0 < b ∧ m + c < b * k) ∨ (b < 0 ∧ b * k < m + c)) := by
  refine ⟨fun z => ?_, ?_, ?_⟩
  · have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [field_apply, hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set x := z 0
    set y := z 1
    rw [show (0 : Fin 2 → ℝ) = ![0, 0] by ext i; fin_cases i <;> rfl]
    simp only [Matrix.vecCons_inj, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : y * (b * x - (m + c)) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h2' with hy | hx
      · left
        refine ⟨?_, hy⟩
        have : m * (k - x) = 0 := by rw [hy] at h1; linear_combination h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hm
        · linarith
      · right
        have hbx : b * x = m + c := by linarith
        have hx' : x = (m + c) / b := by field_simp; linarith
        refine ⟨hx', ?_⟩
        have : m * (k - x - y) = 0 := by linear_combination h1 + y * hbx
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hm
        · rw [← hx']; linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2]; constructor <;> ring
      · rw [h1, h2]
        constructor
        · field_simp
          ring
        · field_simp
          ring
  · have : k - (m + c) / b = (b * k - m - c) / b := by
      field_simp
      ring
    rw [this]
  · rw [div_pos_iff, sub_sub, sub_pos, sub_neg]
    tauto

/-! ### Invariant lines -/

-- A solution of `φ' = g φ` on an order-connected set of times that vanishes once vanishes on the
-- whole set: Grönwall's inequality forward in time, and backward after reversing time.
private theorem eq_zero_of_hasDerivWithinAt {s : Set ℝ} (hs : s.OrdConnected) {φ g : ℝ → ℝ}
    (hφ : ∀ t ∈ s, HasDerivWithinAt φ (g t * φ t) s t) (hg : ContinuousOn g s) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (h0 : φ t₀ = 0) : ∀ t ∈ s, φ t = 0 := by
  have forward : ∀ {ψ h : ℝ → ℝ} {S : Set ℝ}, S.OrdConnected →
      (∀ t ∈ S, HasDerivWithinAt ψ (h t * ψ t) S t) → ContinuousOn h S →
      ∀ a ∈ S, ψ a = 0 → ∀ t ∈ S, a ≤ t → ψ t = 0 := by
    intro ψ h S hS hψ hh a ha hψa t ht hat
    have hsub : Icc a t ⊆ S := hS.out ha ht
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.mono hsub)
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun x => h x * ψ x)
      (K := C) (fun x hx => ((hψ x (hsub hx)).continuousWithinAt).mono hsub) (fun x hx => ?_)
      hψa (fun x hx => ?_) t ⟨hat, le_rfl⟩
    · exact (hψ x (hsub (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE_of_mem hx) hsub)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x (Ico_subset_Icc_self hx)) (norm_nonneg _)
  intro t ht
  rcases le_total t₀ t with h | h
  · exact forward hs hφ hg t₀ ht₀ h0 t ht h
  · set S : Set ℝ := {u | -u ∈ s} with hSdef
    have hS : S.OrdConnected := ⟨fun u hu w hw v hv =>
      hs.out hw hu ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩⟩
    have hψ : ∀ u ∈ S, HasDerivWithinAt (fun u => φ (-u)) (-g (-u) * φ (-u)) S u := by
      intro u hu
      have := (hφ (-u) (by simpa [hSdef] using hu)).comp u
        ((hasDerivAt_neg u).hasDerivWithinAt (s := S)) (fun v hv => by simpa [hSdef] using hv)
      exact this.congr_deriv (by ring)
    have hgS : ContinuousOn (fun u => -g (-u)) S :=
      (hg.comp continuousOn_neg (fun v hv => by simpa [hSdef] using hv)).neg
    have := forward hS hψ hgS (-t₀) (by simpa [hSdef] using ht₀) (by simpa using h0) (-t)
      (by simpa [hSdef] using ht) (neg_le_neg h)
    simpa using this

/-- **Invariant lines of the SIS model.** For real $b, c, m, k$, the lines $y = 0$ and
$x + y = k$ are invariant under the SIS vector field, and so is the line $x = k$ when $c = bk$:
if $\gamma$ is an integral curve of the field on an interval $s$ of times and $\gamma(t_0)$ lies
on one of these lines for some $t_0 \in s$, then $\gamma(t)$ lies on that line for every
$t \in s$. The page takes $k > 0$ and $bm \ne 0$; the statement holds without them.

This reading of invariance through integral curves on intervals of times is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/sis-epidemic-model/`
`global-phase-portrait-of-the-sis-model-on-the-poincare-disc.md`,
which credits [R. D. S. Oliveira and A. C. Rezende, *Global phase portraits of a SIS model*
(system (1), Theorem 1.1, Propositions 3.1–3.3 and Section 4)][oliveira2012global] (not read;
unverified). -/
theorem invariant_lines {b c m k : ℝ} {γ : ℝ → Fin 2 → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (hγ : IsIntegralCurveOn γ (fun _ => field b c m k) s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    (γ t₀ 1 = 0 → ∀ t ∈ s, γ t 1 = 0) ∧
      (γ t₀ 0 + γ t₀ 1 = k → ∀ t ∈ s, γ t 0 + γ t 1 = k) ∧
      (c = b * k → γ t₀ 0 = k → ∀ t ∈ s, γ t 0 = k) := by
  have hcont : ContinuousOn γ s := fun t ht => (hγ t ht).continuousWithinAt
  have hcomp : ∀ i : Fin 2, ∀ t ∈ s,
      HasDerivWithinAt (fun t => γ t i) (field b c m k (γ t) i) s t := fun i t ht =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hγ t ht)
  have hcoord : ∀ i : Fin 2, ContinuousOn (fun t => γ t i) s := fun i =>
    (continuous_apply i).comp_continuousOn hcont
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun hc h0 => ?_⟩
  · refine eq_zero_of_hasDerivWithinAt hs (g := fun t => b * γ t 0 - (m + c)) (fun t ht => ?_)
      (((hcoord 0).const_smul b).sub continuousOn_const) ht₀ h0
    convert hcomp 1 t ht using 1
    rw [field_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro t ht
    have := eq_zero_of_hasDerivWithinAt hs (φ := fun t => γ t 0 + γ t 1 - k)
      (g := fun _ => -m) (fun t ht => ?_) continuousOn_const ht₀ (by simp [h0]) t ht
    · linarith
    · convert ((hcomp 0 t ht).add (hcomp 1 t ht)).sub_const k using 1
      rw [field_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · intro t ht
    have := eq_zero_of_hasDerivWithinAt hs (φ := fun t => γ t 0 - k)
      (g := fun t => -b * γ t 1 - m) (fun t ht => ?_)
      (((hcoord 1).const_smul (-b)).sub continuousOn_const) ht₀ (by simp [h0]) t ht
    · linarith
    · convert (hcomp 0 t ht).sub_const k using 1
      rw [field_apply, hc]
      simp only [Matrix.cons_val_zero]
      ring

/-! ### Saddles and nodes -/

private theorem trace_jacobian_diseaseFree (b c m k : ℝ) :
    (jacobian b c m ![k, 0]).trace = b * k - c - 2 * m := by
  rw [jacobian, trace_fin_two_of]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem det_jacobian_diseaseFree (b c m k : ℝ) :
    (jacobian b c m ![k, 0]).det = -m * (b * k - m - c) := by
  rw [jacobian, det_fin_two_of]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem trace_jacobian_endemic {b c m k : ℝ} (hb : b ≠ 0) :
    (jacobian b c m ![(m + c) / b, k - (m + c) / b]).trace = c - b * k := by
  rw [jacobian, trace_fin_two_of]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

private theorem det_jacobian_endemic {b c m k : ℝ} (hb : b ≠ 0) :
    (jacobian b c m ![(m + c) / b, k - (m + c) / b]).det = m * (b * k - m - c) := by
  rw [jacobian, det_fin_two_of]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

-- A positive determinant `Δ` with `4 Δ ≤ τ ^ 2` is a node (the trace is then nonzero).
private theorem node_of {τ Δ : ℝ} (hΔ : 0 < Δ) (hd : 4 * Δ ≤ τ ^ 2) :
    linearType τ Δ = .stableNode ∨ linearType τ Δ = .unstableNode := by
  rw [linearType_eq_stableNode_iff, linearType_eq_unstableNode_iff]
  rcases lt_or_gt_of_ne (show τ ≠ 0 by rintro rfl; nlinarith) with h | h
  · exact Or.inl ⟨hΔ, h, hd⟩
  · exact Or.inr ⟨hΔ, h, hd⟩

/-- **Saddles and nodes of the SIS model.** Let $b, c, m, k$ be real with $b \ne 0$, write
$q = (k, 0)$ and $p = ((m + c)/b, k - (m + c)/b)$, and write $J_q$, $J_p$ for the Jacobian
matrices of the SIS vector field at $q$ and $p$. The page takes $k > 0$ and $bm \ne 0$; the
statement needs only $b \ne 0$.

1. If $m > 0$ and $m > bk - c$, or $m < 0$ and $m < bk - c$, then $p$ is a saddle and $q$ is a
   node.
2. If $m > 0$ and $m < bk - c$, or $m < 0$ and $m > bk - c$, then $p$ is a node and $q$ is a
   saddle.
3. For $m > 0$, $bk > m + c$ holds exactly when $p$ is a node and $q$ is a saddle.
4. The two equilibria coincide, $p = q$, exactly when $m = bk - c$.

Conventions: in the trace–determinant classification of planar linearizations, an equilibrium
is a saddle when the determinant of its Jacobian matrix is negative (real eigenvalues of opposite
signs), and a node, stable or unstable, when the determinant is positive, the trace is nonzero
and the square of the trace is at least four times the determinant (real nonzero eigenvalues of
the same sign). Reading the page's saddle and node through the trace–determinant type of the
Jacobian is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/sis-epidemic-model/`
`global-phase-portrait-of-the-sis-model-on-the-poincare-disc.md`,
which credits [R. D. S. Oliveira and A. C. Rezende, *Global phase portraits of a SIS model*
(system (1), Theorem 1.1, Propositions 3.1–3.3 and Section 4)][oliveira2012global] (not read;
unverified). -/
theorem saddle_node {b c m k : ℝ} (hb : b ≠ 0) :
    let Jq := jacobian b c m ![k, 0]
    let Jp := jacobian b c m ![(m + c) / b, k - (m + c) / b]
    (((0 < m ∧ b * k - c < m) ∨ (m < 0 ∧ m < b * k - c)) →
        linearType Jp.trace Jp.det = .saddle ∧
          (linearType Jq.trace Jq.det = .stableNode ∨
            linearType Jq.trace Jq.det = .unstableNode)) ∧
      (((0 < m ∧ m < b * k - c) ∨ (m < 0 ∧ b * k - c < m)) →
        (linearType Jp.trace Jp.det = .stableNode ∨
            linearType Jp.trace Jp.det = .unstableNode) ∧
          linearType Jq.trace Jq.det = .saddle) ∧
      (0 < m → (m + c < b * k ↔
        (linearType Jp.trace Jp.det = .stableNode ∨
            linearType Jp.trace Jp.det = .unstableNode) ∧
          linearType Jq.trace Jq.det = .saddle)) ∧
      ((![(m + c) / b, k - (m + c) / b] : Fin 2 → ℝ) = ![k, 0] ↔ m = b * k - c) := by
  intro Jq Jp
  have htq : Jq.trace = b * k - c - 2 * m := trace_jacobian_diseaseFree b c m k
  have hdq : Jq.det = -m * (b * k - m - c) := det_jacobian_diseaseFree b c m k
  have htp : Jp.trace = c - b * k := trace_jacobian_endemic hb
  have hdp : Jp.det = m * (b * k - m - c) := det_jacobian_endemic hb
  rw [htq, hdq, htp, hdp, linearType_eq_saddle_iff, linearType_eq_saddle_iff]
  refine ⟨fun h => ⟨?_, node_of ?_ ?_⟩, fun h => ⟨node_of ?_ ?_, ?_⟩,
    fun hm => ⟨fun hlt => ⟨node_of ?_ ?_, ?_⟩, ?_⟩, ?_⟩
  · rcases h with ⟨hm, hlt⟩ | ⟨hm, hlt⟩ <;> nlinarith
  · rcases h with ⟨hm, hlt⟩ | ⟨hm, hlt⟩ <;> nlinarith
  · nlinarith [sq_nonneg (b * k - c)]
  · rcases h with ⟨hm, hlt⟩ | ⟨hm, hlt⟩ <;> nlinarith
  · nlinarith [sq_nonneg (b * k - c - 2 * m)]
  · rcases h with ⟨hm, hlt⟩ | ⟨hm, hlt⟩ <;> nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (b * k - c - 2 * m)]
  · nlinarith
  · rintro ⟨hN, -⟩
    rw [linearType_eq_stableNode_iff, linearType_eq_unstableNode_iff] at hN
    rcases hN with ⟨hΔ, -⟩ | ⟨hΔ, -⟩ <;> nlinarith
  · rw [Matrix.vecCons_inj, Matrix.vecCons_inj]
    simp only [and_true]
    constructor
    · rintro ⟨h1, -⟩
      field_simp at h1
      linarith
    · intro h
      constructor
      · field_simp
        linarith
      · field_simp
        linarith

end Domains.Biology.Epidemiology.SISPhasePortrait
