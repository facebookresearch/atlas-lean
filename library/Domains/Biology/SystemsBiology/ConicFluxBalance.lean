/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-!
# Second-order cone representation of Michaelis–Menten flux bounds

* `Domains.Biology.SystemsBiology.ConicFluxBalance.le_mmRate_iff`: for $V, K > 0$ and $z \ge 0$,
  the Michaelis–Menten flux bound $v \le V z / (K + z)$ on a real flux $v$ is a hyperbolic
  constraint and a second-order cone constraint.
* `Domains.Biology.SystemsBiology.ConicFluxBalance.convex_setOf_le_mmRate`: for $V, K > 0$, the
  set of feasible pairs $(v, z)$ is convex.
* `Domains.Biology.SystemsBiology.ConicFluxBalance.convex_cfba`: with $V_i, K_i > 0$ for the
  reactions $i \in Q$, the feasible set of conic flux balance analysis is convex.
* `Domains.Biology.SystemsBiology.ConicFluxBalance.not_convex_setOf_le_prod`: for $p \ge 2$
  substrates the product bound is not convex.
* `Domains.Biology.SystemsBiology.ConicFluxBalance.convex_setOf_le_prod_rpow`: for weights
  $\pi_k \ge 0$ with $\sum_k \pi_k \le 1$, the weighted geometric-mean surrogate defines a convex
  set.
* `Domains.Biology.SystemsBiology.ConicFluxBalance.le_prod_rpow_half_iff`: for $v, v_1, v_2 \ge 0$
  and two substrates with equal weights, the geometric-mean bound is a second-order cone
  constraint.
-/

public section

namespace Domains.Biology.SystemsBiology.ConicFluxBalance

open MathlibExt.Biology.Dynamics.MichaelisMenten
open scoped Matrix

/-- **Second-order cone representation of a Michaelis–Menten flux bound.** Let $V > 0$ be a
maximal rate and $K > 0$ a Michaelis constant, and let $z \ge 0$ be a substrate concentration and
$v$ a real flux (the page takes $v \ge 0$). The Michaelis–Menten flux bound
$v \le V z / (K + z)$ is equivalent to the hyperbolic constraint $V K \le (V - v)(K + z)$ with
$V - v \ge 0$, and to the second-order cone constraint

$$
\left\| \begin{pmatrix} 2\sqrt{VK} \\ (V - v) - (K + z) \end{pmatrix} \right\|_2 \le
(V - v) + (K + z),
$$

where $\| \cdot \|_2$ is the Euclidean norm on $\mathbb{R}^2$.

Source: as stated on the repository page [Second-order cone representation of Michaelis–Menten
flux bounds](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/metabolic-networks/conic-flux-balance-analysis/second-order-cone-representation-of-michaelis-menten-flux-bounds.md),
which credits [J. A. Taylor, A. Rapaport and D. Dochain, *Convex representation of metabolic
networks with Michaelis–Menten kinetics* (Equations (2)–(6), Sections 2–4)][taylor2024convex]
(not read; unverified). -/
theorem le_mmRate_iff {V K z v : ℝ} (hV : 0 < V) (hK : 0 < K) (hz : 0 ≤ z) :
    (v ≤ mmRate V K z ↔ V * K ≤ (V - v) * (K + z) ∧ 0 ≤ V - v) ∧
      (v ≤ mmRate V K z ↔
        ‖(!₂[2 * √(V * K), (V - v) - (K + z)] : EuclideanSpace ℝ (Fin 2))‖ ≤
          (V - v) + (K + z)) := by
  have hKz : 0 < K + z := by linarith
  have h1 : v ≤ mmRate V K z ↔ V * K ≤ (V - v) * (K + z) := by
    unfold mmRate
    rw [le_div_iff₀ hKz]
    constructor <;> intro h <;> nlinarith
  have hVK : 0 ≤ V * K := (mul_pos hV hK).le
  have hnorm : ‖(!₂[2 * √(V * K), (V - v) - (K + z)] : EuclideanSpace ℝ (Fin 2))‖ ≤
      (V - v) + (K + z) ↔ V * K ≤ (V - v) * (K + z) ∧ 0 ≤ (V - v) + (K + z) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_pow, Real.sq_sqrt hVK]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨by nlinarith, h0⟩
    · rintro ⟨h, h0⟩
      exact ⟨h0, by nlinarith⟩
  refine ⟨⟨fun h => ⟨h1.1 h, ?_⟩, fun h => h1.2 h.1⟩, ?_⟩
  · linarith [mmRate_lt hV hK hz]
  · rw [hnorm]
    constructor
    · intro h
      have := mmRate_lt hV hK hz
      exact ⟨h1.1 h, by linarith⟩
    · exact fun h => h1.2 h.1

/-- **Michaelis–Menten flux bounds define a convex set.** Let $V > 0$ be a maximal rate and
$K > 0$ a Michaelis constant. The set of pairs $(v, z) \in \mathbb{R}^2$ of a flux and a substrate
concentration with $v \ge 0$, $z \ge 0$ and $v \le V z / (K + z)$ is convex, although the rate law
$z \mapsto V z / (K + z)$ is nonlinear.

Source: as stated on the repository page [Second-order cone representation of Michaelis–Menten
flux bounds](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/metabolic-networks/conic-flux-balance-analysis/second-order-cone-representation-of-michaelis-menten-flux-bounds.md),
which credits [J. A. Taylor, A. Rapaport and D. Dochain, *Convex representation of metabolic
networks with Michaelis–Menten kinetics* (Equations (2)–(6), Sections 2–4)][taylor2024convex]
(not read; unverified). -/
theorem convex_setOf_le_mmRate {V K : ℝ} (hV : 0 < V) (hK : 0 < K) :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ mmRate V K p.2} := by
  rintro ⟨v₁, z₁⟩ ⟨hv₁, hz₁, h₁⟩ ⟨v₂, z₂⟩ ⟨hv₂, hz₂, h₂⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at *
  have hv : 0 ≤ a * v₁ + b * v₂ := by positivity
  have hz : 0 ≤ a * z₁ + b * z₂ := by positivity
  refine ⟨hv, hz, (le_mmRate_iff hV hK hz).2.2 ?_⟩
  have n₁ := (le_mmRate_iff hV hK hz₁).2.1 h₁
  have n₂ := (le_mmRate_iff hV hK hz₂).2.1 h₂
  have hsplit : (!₂[2 * √(V * K), (V - (a * v₁ + b * v₂)) - (K + (a * z₁ + b * z₂))] :
      EuclideanSpace ℝ (Fin 2)) =
      a • (!₂[2 * √(V * K), (V - v₁) - (K + z₁)] : EuclideanSpace ℝ (Fin 2)) +
        b • (!₂[2 * √(V * K), (V - v₂) - (K + z₂)] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp
      linear_combination (-(2 * √(V * K))) * hab
    · simp
      linear_combination (K - V) * hab
  rw [hsplit]
  calc ‖a • (!₂[2 * √(V * K), (V - v₁) - (K + z₁)] : EuclideanSpace ℝ (Fin 2)) +
        b • (!₂[2 * √(V * K), (V - v₂) - (K + z₂)] : EuclideanSpace ℝ (Fin 2))‖
      ≤ a * ‖(!₂[2 * √(V * K), (V - v₁) - (K + z₁)] : EuclideanSpace ℝ (Fin 2))‖ +
          b * ‖(!₂[2 * √(V * K), (V - v₂) - (K + z₂)] : EuclideanSpace ℝ (Fin 2))‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ((V - v₁) + (K + z₁)) + b * ((V - v₂) + (K + z₂)) := by
        gcongr
    _ = (V - (a * v₁ + b * v₂)) + (K + (a * z₁ + b * z₂)) := by
        linear_combination (V + K) * hab

/-- **The conic flux balance analysis problem has a convex feasible set.** Consider a metabolic
network with a finite set $\mathcal R$ of reactions, a set $\mathcal M$ of metabolites, a
stoichiometric matrix $S \in \mathbb{R}^{\mathcal M \times \mathcal R}$, fluxes
$v \in \mathbb{R}^{\mathcal R}$ with bounds $\ell_j \le v_j \le u_j$, and metabolite concentrations
$z \in \mathbb{R}^{\mathcal M}$ with $z \ge 0$ and bounds $a_m \le z_m \le b_m$. Let each reaction
$i$ in a set $Q \subseteq \mathcal R$ be limited by Michaelis–Menten kinetics in its substrate
$z_{\sigma(i)}$, with maximal rate $V_i > 0$ and Michaelis constant $K_i > 0$:
$0 \le v_i \le V_i z_{\sigma(i)} / (K_i + z_{\sigma(i)})$. Then the set of pairs $(v, z)$ with
$S v = 0$ that satisfy all these bounds, the feasible set of conic flux balance analysis, is
convex.

The bounds $\ell, u, a, b$ are arbitrary real vectors.

Source: derived here from the repository page [Second-order cone representation of
Michaelis–Menten flux bounds](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/metabolic-networks/conic-flux-balance-analysis/second-order-cone-representation-of-michaelis-menten-flux-bounds.md),
which credits [J. A. Taylor, A. Rapaport and D. Dochain, *Convex representation of metabolic
networks with Michaelis–Menten kinetics* (Equations (2)–(6), Sections 2–4)][taylor2024convex]
(not read; unverified). -/
theorem convex_cfba {R M : Type*} [Fintype R] (S : Matrix M R ℝ) (ℓ u : R → ℝ) (a b : M → ℝ)
    (Q : Set R) (σ : R → M) (V K : R → ℝ) (hV : ∀ i ∈ Q, 0 < V i) (hK : ∀ i ∈ Q, 0 < K i) :
    Convex ℝ {p : (R → ℝ) × (M → ℝ) | S *ᵥ p.1 = 0 ∧ (∀ j, ℓ j ≤ p.1 j ∧ p.1 j ≤ u j) ∧
      (∀ m, 0 ≤ p.2 m ∧ a m ≤ p.2 m ∧ p.2 m ≤ b m) ∧
      ∀ i ∈ Q, 0 ≤ p.1 i ∧ p.1 i ≤ mmRate (V i) (K i) (p.2 (σ i))} := by
  rintro ⟨v₁, z₁⟩ ⟨hS₁, hb₁, hz₁, hq₁⟩ ⟨v₂, z₂⟩ ⟨hS₂, hb₂, hz₂, hq₂⟩ s t hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at *
  refine ⟨?_, fun j => ?_, fun m => ?_, fun i hi => ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS₁, hS₂, smul_zero,
      smul_zero, add_zero]
  · obtain ⟨l₁, u₁⟩ := hb₁ j
    obtain ⟨l₂, u₂⟩ := hb₂ j
    have e₁ : ℓ j = s * ℓ j + t * ℓ j := by linear_combination (-ℓ j) * hst
    have e₂ : u j = s * u j + t * u j := by linear_combination (-u j) * hst
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left l₁ hs, mul_le_mul_of_nonneg_left l₂ ht]
    · nlinarith [mul_le_mul_of_nonneg_left u₁ hs, mul_le_mul_of_nonneg_left u₂ ht]
  · obtain ⟨n₁, a₁, b₁⟩ := hz₁ m
    obtain ⟨n₂, a₂, b₂⟩ := hz₂ m
    have e₁ : a m = s * a m + t * a m := by linear_combination (-a m) * hst
    have e₂ : b m = s * b m + t * b m := by linear_combination (-b m) * hst
    refine ⟨by positivity, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left a₁ hs, mul_le_mul_of_nonneg_left a₂ ht]
    · nlinarith [mul_le_mul_of_nonneg_left b₁ hs, mul_le_mul_of_nonneg_left b₂ ht]
  · obtain ⟨n₁, h₁⟩ := hq₁ i hi
    obtain ⟨n₂, h₂⟩ := hq₂ i hi
    have h := convex_setOf_le_mmRate (hV i hi) (hK i hi) (x := (v₁ i, z₁ (σ i)))
      (y := (v₂ i, z₂ (σ i))) ⟨n₁, (hz₁ (σ i)).1, h₁⟩ ⟨n₂, (hz₂ (σ i)).1, h₂⟩ hs ht hst
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at h
    exact ⟨h.1, h.2.2⟩

/-- **The product bound for several substrates is not convex.** For a reaction with $p \ge 2$
substrates and individual fluxes $v_1, \dots, v_p \ge 0$, the set of points
$(v, v_1, \dots, v_p) \in \mathbb{R} \times \mathbb{R}^p$ with $v \ge 0$ satisfying the product
bound $v \le \prod_{k=1}^{p} v_k$ is not convex.

Source: as stated on the repository page [Second-order cone representation of Michaelis–Menten
flux bounds](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/metabolic-networks/conic-flux-balance-analysis/second-order-cone-representation-of-michaelis-menten-flux-bounds.md),
which credits [J. A. Taylor, A. Rapaport and D. Dochain, *Convex representation of metabolic
networks with Michaelis–Menten kinetics* (Equations (2)–(6), Sections 2–4)][taylor2024convex]
(not read; unverified). -/
theorem not_convex_setOf_le_prod {p : ℕ} (hp : 2 ≤ p) :
    ¬ Convex ℝ {x : ℝ × (Fin p → ℝ) | (∀ k, 0 ≤ x.2 k) ∧ 0 ≤ x.1 ∧ x.1 ≤ ∏ k, x.2 k} := by
  -- The points `(0, 0, …, 0)` and `(2 ^ p, 2, …, 2)` satisfy the bound, but their midpoint
  -- `(2 ^ (p - 1), 1, …, 1)` does not.
  intro h
  have hp0 : p ≠ 0 := by omega
  have hA : ((0 : ℝ), fun _ : Fin p => (0 : ℝ)) ∈
      {x : ℝ × (Fin p → ℝ) | (∀ k, 0 ≤ x.2 k) ∧ 0 ≤ x.1 ∧ x.1 ≤ ∏ k, x.2 k} :=
    ⟨fun _ => le_rfl, le_rfl, by simp [Finset.prod_const, hp0]⟩
  have hB : ((2 : ℝ) ^ p, fun _ : Fin p => (2 : ℝ)) ∈
      {x : ℝ × (Fin p → ℝ) | (∀ k, 0 ≤ x.2 k) ∧ 0 ≤ x.1 ∧ x.1 ≤ ∏ k, x.2 k} :=
    ⟨fun _ => by norm_num, by positivity, by simp [Finset.prod_const]⟩
  have hmid := h hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h4 : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
  have h3 := hmid.2.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add] at h3
  norm_num at h3
  linarith

/-- **The weighted geometric-mean surrogate defines a convex set.** For a reaction with $p$
substrates, individual fluxes $v_1, \dots, v_p \ge 0$ and weights $\pi_1, \dots, \pi_p \ge 0$
with $\sum_k \pi_k \le 1$, the set of points $(v, v_1, \dots, v_p) \in \mathbb{R} \times
\mathbb{R}^p$ with $v \ge 0$ satisfying the weighted geometric-mean surrogate
$v \le \prod_{k=1}^{p} v_k^{\pi_k}$ of the product bound is convex. For $p = 0$ the surrogate
reads $v \le 1$.

Source: derived here from the repository page [Second-order cone representation of
Michaelis–Menten flux bounds](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/metabolic-networks/conic-flux-balance-analysis/second-order-cone-representation-of-michaelis-menten-flux-bounds.md),
which credits [J. A. Taylor, A. Rapaport and D. Dochain, *Convex representation of metabolic
networks with Michaelis–Menten kinetics* (Equations (2)–(6), Sections 2–4)][taylor2024convex]
(not read; unverified). -/
theorem convex_setOf_le_prod_rpow {p : ℕ} {π : Fin p → ℝ} (hπ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k ≤ 1) :
    Convex ℝ {x : ℝ × (Fin p → ℝ) | (∀ k, 0 ≤ x.2 k) ∧ 0 ≤ x.1 ∧ x.1 ≤ ∏ k, x.2 k ^ π k} := by
  -- Weighted AM-GM, with the slack weight `1 - ∑ π` placed on the value `1`.
  have amgm : ∀ r : Fin p → ℝ, (∀ k, 0 ≤ r k) →
      ∏ k, r k ^ π k ≤ (1 - ∑ k, π k) + ∑ k, π k * r k := by
    intro r hr
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Option (Fin p)))
      (fun i => i.elim (1 - ∑ k, π k) π) (fun i => i.elim 1 r)
      (fun i _ => by cases i <;> simp [hπ, hπ₁]) (by simp [Fintype.sum_option])
      (fun i _ => by cases i <;> simp [hr])
    simpa [Fintype.prod_option, Fintype.sum_option] using h
  rintro ⟨v₁, u₁⟩ ⟨hu₁, hv₁, h₁⟩ ⟨v₂, u₂⟩ ⟨hu₂, hv₂, h₂⟩ s t hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq, Pi.add_apply,
    Pi.smul_apply] at *
  have hw : ∀ k, 0 ≤ s * u₁ k + t * u₂ k := fun k => by
    have := hu₁ k
    have := hu₂ k
    positivity
  refine ⟨hw, by positivity, ?_⟩
  -- Concavity of the weighted geometric mean on the nonnegative orthant.
  have key : s * ∏ k, u₁ k ^ π k + t * ∏ k, u₂ k ^ π k ≤ ∏ k, (s * u₁ k + t * u₂ k) ^ π k := by
    by_cases hG : ∏ k, (s * u₁ k + t * u₂ k) ^ π k = 0
    · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hG
      obtain ⟨hk0, hπk⟩ := (Real.rpow_eq_zero_iff_of_nonneg (hw k)).mp hk
      have e₁ : s * u₁ k = 0 := by nlinarith [mul_nonneg hs (hu₁ k), mul_nonneg ht (hu₂ k)]
      have e₂ : t * u₂ k = 0 := by nlinarith [mul_nonneg hs (hu₁ k), mul_nonneg ht (hu₂ k)]
      have z₁ : s * ∏ k, u₁ k ^ π k = 0 := by
        rcases mul_eq_zero.mp e₁ with h | h
        · rw [h, zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h, Real.zero_rpow hπk]), mul_zero]
      have z₂ : t * ∏ k, u₂ k ^ π k = 0 := by
        rcases mul_eq_zero.mp e₂ with h | h
        · rw [h, zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h, Real.zero_rpow hπk]), mul_zero]
      rw [hG, z₁, z₂, add_zero]
    · have hGpos : 0 < ∏ k, (s * u₁ k + t * u₂ k) ^ π k :=
        lt_of_le_of_ne (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hw k) _) (Ne.symm hG)
      have r₁ := amgm (fun k => u₁ k / (s * u₁ k + t * u₂ k)) fun k => div_nonneg (hu₁ k) (hw k)
      have r₂ := amgm (fun k => u₂ k / (s * u₁ k + t * u₂ k)) fun k => div_nonneg (hu₂ k) (hw k)
      simp only [Real.div_rpow (hu₁ _) (hw _), Real.div_rpow (hu₂ _) (hw _),
        Finset.prod_div_distrib] at r₁ r₂
      have hmix : s * ((1 - ∑ k, π k) + ∑ k, π k * (u₁ k / (s * u₁ k + t * u₂ k))) +
          t * ((1 - ∑ k, π k) + ∑ k, π k * (u₂ k / (s * u₁ k + t * u₂ k))) ≤ 1 := by
        have hterm : ∀ k, s * (π k * (u₁ k / (s * u₁ k + t * u₂ k))) +
            t * (π k * (u₂ k / (s * u₁ k + t * u₂ k))) ≤ π k := fun k => by
          have e : s * (π k * (u₁ k / (s * u₁ k + t * u₂ k))) +
              t * (π k * (u₂ k / (s * u₁ k + t * u₂ k))) =
              π k * ((s * u₁ k + t * u₂ k) / (s * u₁ k + t * u₂ k)) := by ring
          rw [e]
          exact mul_le_of_le_one_right (hπ k) (div_self_le_one _)
        calc s * ((1 - ∑ k, π k) + ∑ k, π k * (u₁ k / (s * u₁ k + t * u₂ k))) +
              t * ((1 - ∑ k, π k) + ∑ k, π k * (u₂ k / (s * u₁ k + t * u₂ k)))
            = (s + t) * (1 - ∑ k, π k) + ∑ k, (s * (π k * (u₁ k / (s * u₁ k + t * u₂ k))) +
                t * (π k * (u₂ k / (s * u₁ k + t * u₂ k)))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              ring
          _ ≤ (s + t) * (1 - ∑ k, π k) + ∑ k, π k := by gcongr with k; exact hterm k
          _ = 1 := by rw [hst]; ring
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left r₁ hs) (mul_le_mul_of_nonneg_left r₂ ht)
      have hdiv : (s * ∏ k, u₁ k ^ π k + t * ∏ k, u₂ k ^ π k) /
          ∏ k, (s * u₁ k + t * u₂ k) ^ π k ≤ 1 := by
        rw [add_div, mul_div_assoc, mul_div_assoc]
        linarith
      rwa [div_le_one hGpos] at hdiv
  calc s * v₁ + t * v₂ ≤ s * ∏ k, u₁ k ^ π k + t * ∏ k, u₂ k ^ π k := by gcongr
    _ ≤ ∏ k, (s * u₁ k + t * u₂ k) ^ π k := key

/-- **For two substrates with equal weights the geometric-mean bound is a second-order cone
constraint.** For a flux $v \ge 0$ and individual fluxes $v_1, v_2 \ge 0$, the weighted
geometric-mean bound $v \le v_1^{1/2} v_2^{1/2}$, the case of two substrates with weights
$\tfrac12$ each, is equivalent to the second-order cone constraint
$\|(2 v, v_1 - v_2)\|_2 \le v_1 + v_2$, where $\| \cdot \|_2$ is the Euclidean norm on
$\mathbb{R}^2$.

Source: as stated on the repository page [Second-order cone representation of Michaelis–Menten
flux bounds](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/metabolic-networks/conic-flux-balance-analysis/second-order-cone-representation-of-michaelis-menten-flux-bounds.md),
which credits [J. A. Taylor, A. Rapaport and D. Dochain, *Convex representation of metabolic
networks with Michaelis–Menten kinetics* (Equations (2)–(6), Sections 2–4)][taylor2024convex]
(not read; unverified). -/
theorem le_prod_rpow_half_iff {v : ℝ} {w : Fin 2 → ℝ} (hv : 0 ≤ v) (hw : ∀ k, 0 ≤ w k) :
    v ≤ ∏ k, w k ^ (1 / 2 : ℝ) ↔
      ‖(!₂[2 * v, w 0 - w 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ w 0 + w 1 := by
  have h0 := hw 0
  have h1 := hw 1
  rw [Fin.prod_univ_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul h0,
    Real.le_sqrt hv (mul_nonneg h0 h1), EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · intro h
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨-, h⟩
    nlinarith

end Domains.Biology.SystemsBiology.ConicFluxBalance
