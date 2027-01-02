/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Order.Interval.Finset.Fin
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Control reproduction with age and immunity structure

The definitions
`WantedExt.Biology.AgeImmunityControlReproductionWanted.agePopulation`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.contactPopulation`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.agingInflow`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.diseaseFreeBalance`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.IsDiseaseFreeEquilibrium`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.infectionMatrix`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.transferMatrix`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.residenceTime`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.agingSurvival`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.ageContribution`,
`WantedExt.Biology.AgeImmunityControlReproductionWanted.basicInfectionMatrix`, and
`WantedExt.Biology.AgeImmunityControlReproductionWanted.basicTransferMatrix`
describe the disease-free equilibrium and its next-generation matrix.

## Main results

* `WantedExt.Biology.AgeImmunityControlReproductionWanted.controlReproductionNumber_eq`:
  the reproduction formula, empty-class contributions, and no-vaccination refinement.

Source: R. M. Carlsson, L. M. Childs, Z. Feng, J. W. Glasser, J. M. Heffernan, J. Li and
G. Röst, "Modeling the waning and boosting of immunity from infection or vaccination",
Journal of Theoretical Biology (2020), Sections 2.1–2.2, Section 3.2, Theorem 1,
and Appendix B, https://doi.org/10.1016/j.jtbi.2020.110265.
-/

@[expose] public section

namespace WantedExt.Biology.AgeImmunityControlReproductionWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open Matrix

/-- Total population of each age at a disease-free state with five susceptible classes. -/
noncomputable def agePopulation {N : ℕ} (T : Fin 5 → Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ := ∑ i, T i k

/-- Contact-weighted population in the denominator of proportionate mixing. -/
noncomputable def contactPopulation {N : ℕ} (A : Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ) : ℝ := ∑ k, A k * agePopulation T k

/-- Aging inflow from the preceding age; the first age has no inflow. -/
noncomputable def agingInflow {N : ℕ} (τ x : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  ∑ m, if m.val + 1 = k.val then τ m * x m else 0

/-- Susceptible balance at a disease-free equilibrium. Classes `0,...,4` are naive,
partially immune, moderately immune, recently vaccinated and fully immune. Births enter
class `0` at age `0`; primary vaccination enters class `3`, and boosters enter class `4`. -/
noncomputable def diseaseFreeBalance {N : ℕ} (τ μ f : Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ) (i : Fin 5) (k : Fin (N + 1)) : ℝ :=
  agingInflow τ (T i) k +
    (if i = 0 ∧ k = 0 then ∑ m, f m * agePopulation T m else 0) +
    (∑ l, if l.val = i.val + 1 then ω l k * T l k else 0) +
    (if i = 3 then ρ 0 k * T 0 k else 0) +
    (if i = 4 then ∑ j : Fin 4, if j ≠ 0 then ρ j k * T j.castSucc k else 0
      else 0) -
    (τ k + μ k + ω i k) * T i k -
    ∑ j : Fin 4, if j.castSucc = i then ρ j k * T i k else 0

/-- All five susceptible balance equations hold, with every infected compartment zero. -/
def IsDiseaseFreeEquilibrium {N : ℕ} (τ μ f : Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ) : Prop :=
  ∀ i k, diseaseFreeBalance τ μ f ω ρ T i k = 0

/-- Derivative of new infections at the disease-free equilibrium under proportionate mixing. -/
noncomputable def infectionMatrix {N : ℕ} (A : Fin (N + 1) → ℝ)
    (α β : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ) :
    Matrix (Fin 4 × Fin (N + 1)) (Fin 4 × Fin (N + 1)) ℝ :=
  fun p q => α p.1 p.2 * A p.2 * T p.1.castSucc p.2 * A q.2 * β q.1 q.2 /
    contactPopulation A T

/-- Removal and aging matrix of the infected equations, with aging rates `τ`, death rates `μ` and
recovery rates `γ`, indexed by pairs $(j, k)$ of an infected immunity class `j` and an age group
`k`: its diagonal entry at $(j, k)$ is $\tau_k + \mu_k + \gamma_{jk}$, its entry in row $(j, k + 1)$
and column $(j, k)$ is $-\tau_k$, and every other entry is zero. -/
noncomputable def transferMatrix {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) :
    Matrix (Fin 4 × Fin (N + 1)) (Fin 4 × Fin (N + 1)) ℝ :=
  fun p q => if p = q then τ p.2 + μ p.2 + γ p.1 p.2
    else if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then -τ q.2 else 0

/-- Mean time spent infected in an age and immunity class before removal or aging. -/
noncomputable def residenceTime {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) (j : Fin 4) (m : Fin (N + 1)) : ℝ :=
  (τ m + μ m + γ j m)⁻¹

/-- Aging-progression factor in infected class `j` from age group `k` to age group `m`:
the product over $s = k, \dots, m - 1$ of $\tau_s / (\tau_s + \mu_s + \gamma_{js})$, with aging
rates `τ`, death rates `μ` and recovery rates `γ`. The product is empty, and equals one, when
$m \le k$. In the competing-rate model, if $k \le m$, all rates are nonnegative and every
denominator along the path is positive, this product is the probability of progressing while
remaining infected. In the general algebraic theorem the factors need not lie in $[0, 1]$. -/
noncomputable def agingSurvival {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) (j : Fin 4) (k m : Fin (N + 1)) : ℝ :=
  ∏ s ∈ Finset.Ico k m, τ s * residenceTime τ μ γ j s

/-- The contribution of infection starting in infected class `j` at age group `k` and transmitting
at age group `m`:
$\alpha_{jk} \cdot A_k \cdot A_m \cdot \beta_{jm} \cdot d \cdot T_j(k) \cdot \pi / D$, where `α` is
susceptibility, `A` the per capita contact rate, `β` infectivity,
$d = 1 / (\tau_m + \mu_m + \gamma_{jm})$ the residence time, `π` the aging survival from `k` to `m`,
$T_j(k)$ the disease-free size of susceptible class `j` at age group `k`, and `D` the
contact-weighted population $\sum_r A_r \cdot P_r$ with $P_r$ the size of age group `r`. The
source's ratio of the contact share of class `j` at age `m` to that class's size is read as
$A_m / D$, also when that class is empty. -/
noncomputable def ageContribution {N : ℕ} (τ μ A : Fin (N + 1) → ℝ)
    (α β γ : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ)
    (j : Fin 4) (k m : Fin (N + 1)) : ℝ :=
  (α j k * A k * A m * β j m * residenceTime τ μ γ j m * T j.castSucc k /
    contactPopulation A T) * agingSurvival τ μ γ j k m

/-- New-infection matrix of the naive-only infected subsystem. -/
noncomputable def basicInfectionMatrix {N : ℕ} (A : Fin (N + 1) → ℝ)
    (α β : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun k m => infectionMatrix A α β T (0, k) (0, m)

/-- Removal and aging matrix of the naive-only infected subsystem. -/
noncomputable def basicTransferMatrix {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun k m => transferMatrix τ μ γ (0, k) (0, m)

private noncomputable def removal {n : ℕ} (τ δ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun m k => if m = k then δ m else if k.val + 1 = m.val then -τ k else 0

private noncomputable def occupation {n : ℕ} (τ δ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun m k => if k ≤ m then (δ m)⁻¹ * ∏ s ∈ Finset.Ico k m, τ s * (δ s)⁻¹ else 0

private theorem occupation_mul_removal {n : ℕ} (τ δ : Fin n → ℝ)
    (hδ : ∀ k, δ k ≠ 0) : occupation τ δ * removal τ δ = 1 := by
  classical
  ext m k
  by_cases hk : k.val + 1 < n
  · let next : Fin n := ⟨k.val + 1, hk⟩
    have hnk : next ≠ k := by
      intro h
      have := congrArg Fin.val h
      simp only [next] at this
      omega
    have hc : ∀ l, removal τ δ l k =
        (if l = k then δ k else 0) + (if l = next then -τ k else 0) := by
      intro l
      by_cases hlk : l = k
      · subst l
        simp [removal, hnk.symm]
      · have hln : l = next ↔ k.val + 1 = l.val := by
          constructor
          · rintro rfl; rfl
          · intro h; apply Fin.ext; exact h.symm
        simp [removal, hlk, hln]
    have hs : (occupation τ δ * removal τ δ) m k =
        occupation τ δ m k * δ k + occupation τ δ m next * (-τ k) := by
      simp only [Matrix.mul_apply]
      simp_rw [hc, mul_add, mul_ite, mul_zero]
      rw [Finset.sum_add_distrib]
      simp
    rw [hs]
    by_cases hmk : m = k
    · subst m
      have hnm : ¬ next ≤ k := by change ¬ k.val + 1 ≤ k.val; omega
      simp [occupation, hnm, hδ]
    · by_cases hkm : k ≤ m
      · have hnm : next ≤ m := by
          change k.val + 1 ≤ m.val
          have : k.val ≠ m.val := fun h => hmk (Fin.ext h.symm)
          change k.val ≤ m.val at hkm
          omega
        have hi : Finset.Ico k m = insert k (Finset.Ico next m) := by
          ext s
          simp only [Finset.mem_Ico, Finset.mem_insert]
          change (k.val ≤ s.val ∧ s.val < m.val) ↔
            s = k ∨ (k.val + 1 ≤ s.val ∧ s.val < m.val)
          constructor
          · intro h
            by_cases hsk : s = k
            · exact Or.inl hsk
            · right
              have : s.val ≠ k.val := fun h => hsk (Fin.ext h)
              omega
          · rintro (hsk | h)
            · subst s
              have : k.val < m.val := by
                change k.val ≤ m.val at hkm
                have : m.val ≠ k.val := fun h => hmk (Fin.ext h)
                omega
              exact ⟨le_rfl, this⟩
            · omega
        have hkn : k ∉ Finset.Ico next m := by
          simp only [Finset.mem_Ico]
          change ¬ (k.val + 1 ≤ k.val ∧ k.val < m.val)
          omega
        simp only [occupation, hkm, hnm, ite_true, hi, Finset.prod_insert hkn,
          Matrix.one_apply_ne hmk]
        field_simp [hδ]
        ring
      · have hnm : ¬ next ≤ m := by
          change ¬ k.val + 1 ≤ m.val
          change ¬ k.val ≤ m.val at hkm
          omega
        simp [occupation, hkm, hnm, Matrix.one_apply_ne hmk]
  · have hc : ∀ l, removal τ δ l k = if l = k then δ k else 0 := by
      intro l
      have hsub : ¬ k.val + 1 = l.val := by have := l.isLt; omega
      by_cases hlk : l = k
      · subst l; simp [removal]
      · simp [removal, hlk, hsub]
    have hs : (occupation τ δ * removal τ δ) m k = occupation τ δ m k * δ k := by
      simp only [Matrix.mul_apply]
      simp_rw [hc, mul_ite, mul_zero]
      simp
    rw [hs]
    by_cases hmk : m = k
    · subst m; simp [occupation, hδ]
    · have hkm : ¬ k ≤ m := by
        change ¬ k.val ≤ m.val
        have := m.isLt
        have : m.val ≠ k.val := fun h => hmk (Fin.ext h)
        omega
      simp [occupation, hkm, Matrix.one_apply_ne hmk]

private theorem removal_inv {n : ℕ} (τ δ : Fin n → ℝ) (hδ : ∀ k, δ k ≠ 0) :
    (removal τ δ)⁻¹ = occupation τ δ :=
  Matrix.inv_eq_left_inv (occupation_mul_removal τ δ hδ)

private theorem transfer_eq {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) (p q : Fin 4 × Fin (N + 1)) :
    transferMatrix τ μ γ p q = if p.1 = q.1 then
      removal τ (fun k => τ k + μ k + γ p.1 k) p.2 q.2 else 0 := by
  classical
  obtain ⟨j, m⟩ := p
  obtain ⟨l, k⟩ := q
  by_cases h : j = l
  · subst l
    simp [transferMatrix, removal, Prod.mk.injEq]
  · simp [transferMatrix, h, Prod.mk.injEq]

private theorem transfer_inv {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ)
    (hExit : ∀ j k, 0 < τ k + μ k + γ j k) (p q : Fin 4 × Fin (N + 1)) :
    (transferMatrix τ μ γ)⁻¹ p q = if p.1 = q.1 then
      occupation τ (fun k => τ k + μ k + γ p.1 k) p.2 q.2 else 0 := by
  classical
  let C : Matrix (Fin 4 × Fin (N + 1)) (Fin 4 × Fin (N + 1)) ℝ :=
    fun p q => if p.1 = q.1 then
      occupation τ (fun k => τ k + μ k + γ p.1 k) p.2 q.2 else 0
  have hC : C * transferMatrix τ μ γ = 1 := by
    ext ⟨j, m⟩ ⟨l, k⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [transfer_eq]
    by_cases h : j = l
    · subst l
      have ho := congrArg (fun B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ => B m k)
        (occupation_mul_removal τ (fun k => τ k + μ k + γ j k)
          (fun k => ne_of_gt (hExit j k)))
      simpa [C, ite_mul, mul_ite, Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq] using ho
    · simp [C, ite_mul, mul_ite, h, Prod.mk.injEq]
  exact congrArg (fun B => B p q) (Matrix.inv_eq_left_inv hC)

private theorem basic_transfer_inv {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ)
    (hExit : ∀ j k, 0 < τ k + μ k + γ j k) :
    (basicTransferMatrix τ μ γ)⁻¹ = occupation τ (fun k => τ k + μ k + γ 0 k) := by
  have h : basicTransferMatrix τ μ γ = removal τ (fun k => τ k + μ k + γ 0 k) := by
    ext m k
    simp [basicTransferMatrix, transfer_eq]
  rw [h, removal_inv τ _ (fun k => ne_of_gt (hExit 0 k))]

private theorem reproduction_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (V : Matrix ι ι ℝ)
    (h : 0 ≤ (v ᵥ* V⁻¹) ⬝ᵥ u) :
    R0 (Matrix.vecMulVec u v) V = (v ᵥ* V⁻¹) ⬝ᵥ u := by
  classical
  let w := v ᵥ* V⁻¹
  let L : Matrix ι Unit ℂ := fun i _ => (u i : ℂ)
  let M : Matrix Unit ι ℂ := fun _ i => (w i : ℂ)
  have hLM : L * M = (Matrix.vecMulVec u w).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [L, M, Matrix.vecMulVec, Matrix.map_apply]
  have hML : M * L = (((w ⬝ᵥ u) • (1 : Matrix Unit Unit ℝ))).map
      (algebraMap ℝ ℂ) := by
    ext i j
    cases i
    cases j
    rw [Matrix.mul_apply]
    simp [L, M, dotProduct, Matrix.map_apply]
  unfold R0
  rw [Matrix.vecMulVec_mul, ← hLM, Matrix.spectralRadius_mul_comm, hML]
  simpa [R0] using (R0_smul_one_of_nonneg (ι := Unit) h (γ := 1) one_pos)

private theorem contribution_nonneg {N : ℕ} (τ μ A : Fin (N + 1) → ℝ)
    (α β γ : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (hA : ∀ k, 0 ≤ A k)
    (hα : ∀ j k, 0 ≤ α j k) (hβ : ∀ j k, 0 ≤ β j k)
    (hT : ∀ i k, 0 ≤ T i k) (hExit : ∀ j k, 0 < τ k + μ k + γ j k)
    (hMixing : 0 < contactPopulation A T) (j : Fin 4) (k m : Fin (N + 1)) :
    0 ≤ ageContribution τ μ A α β γ T j k m := by
  unfold ageContribution agingSurvival residenceTime
  have h1 := hα j k
  have h2 := hA k
  have h3 := hA m
  have h4 := hβ j m
  have h5 := hT j.castSucc k
  have h6 := hExit j m
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun s _ => ?_)
  exact mul_nonneg (hτ s) (inv_nonneg.mpr (hExit j s).le)

private theorem reproduction_full {N : ℕ} (τ μ A : Fin (N + 1) → ℝ)
    (α β γ : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (hA : ∀ k, 0 ≤ A k)
    (hα : ∀ j k, 0 ≤ α j k) (hβ : ∀ j k, 0 ≤ β j k)
    (hT : ∀ i k, 0 ≤ T i k) (hExit : ∀ j k, 0 < τ k + μ k + γ j k)
    (hMixing : 0 < contactPopulation A T) :
    R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
      ∑ j, ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T j k m := by
  classical
  let u : Fin 4 × Fin (N + 1) → ℝ :=
    fun p => α p.1 p.2 * A p.2 * T p.1.castSucc p.2 / contactPopulation A T
  let v : Fin 4 × Fin (N + 1) → ℝ := fun p => A p.2 * β p.1 p.2
  have hF : infectionMatrix A α β T = Matrix.vecMulVec u v := by
    ext p q
    simp only [infectionMatrix, Matrix.vecMulVec, Matrix.of_apply, u, v]
    ring
  have hs : (v ᵥ* (transferMatrix τ μ γ)⁻¹) ⬝ᵥ u =
      ∑ j, ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T j k m := by
    simp only [dotProduct, Matrix.vecMul, Finset.sum_mul,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      rw [transfer_inv τ μ γ hExit]
      simp only [ite_true, occupation, u, v]
      split_ifs with hkm
      · simp only [ageContribution, residenceTime, agingSurvival]
        ring
      · ring
    · intro l hl hlj
      apply Finset.sum_eq_zero
      intro m hm
      rw [transfer_inv τ μ γ hExit]
      simp [hlj]
    · simp
  have hnonneg : 0 ≤ (v ᵥ* (transferMatrix τ μ γ)⁻¹) ⬝ᵥ u := by
    rw [hs]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun m _ => contribution_nonneg τ μ A α β γ T
        hτ hA hα hβ hT hExit hMixing j k m
  rw [hF, reproduction_outer u v _ hnonneg, hs]

private theorem reproduction_basic {N : ℕ} (τ μ A : Fin (N + 1) → ℝ)
    (α β γ : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (hA : ∀ k, 0 ≤ A k)
    (hα : ∀ j k, 0 ≤ α j k) (hβ : ∀ j k, 0 ≤ β j k)
    (hT : ∀ i k, 0 ≤ T i k) (hExit : ∀ j k, 0 < τ k + μ k + γ j k)
    (hMixing : 0 < contactPopulation A T) :
    R0 (basicInfectionMatrix A α β T) (basicTransferMatrix τ μ γ) =
      ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T 0 k m := by
  classical
  let u : Fin (N + 1) → ℝ :=
    fun k => α 0 k * A k * T 0 k / contactPopulation A T
  let v : Fin (N + 1) → ℝ := fun m => A m * β 0 m
  have hF : basicInfectionMatrix A α β T = Matrix.vecMulVec u v := by
    ext k m
    simp only [basicInfectionMatrix, infectionMatrix, Matrix.vecMulVec, Matrix.of_apply,
      Fin.castSucc_zero, u, v]
    ring
  have hs : (v ᵥ* (basicTransferMatrix τ μ γ)⁻¹) ⬝ᵥ u =
      ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T 0 k m := by
    rw [basic_transfer_inv τ μ γ hExit]
    simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [occupation, u, v]
    split_ifs with hkm
    · simp only [ageContribution, residenceTime, agingSurvival, Fin.castSucc_zero]
      ring
    · ring
  have hnonneg : 0 ≤ (v ᵥ* (basicTransferMatrix τ μ γ)⁻¹) ⬝ᵥ u := by
    rw [hs]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ =>
      contribution_nonneg τ μ A α β γ T hτ hA hα hβ hT hExit hMixing 0 k m
  rw [hF, reproduction_outer u v _ hnonneg, hs]

private theorem nonnaive_eq_zero {N : ℕ} (τ μ f : Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ)
    (hEquilibrium : IsDiseaseFreeEquilibrium τ μ f ω ρ T)
    (hNoVaccination : ∀ j k, ρ j k = 0)
    (hExit : ∀ i k, i ≠ 0 → 0 < τ k + μ k + ω i k) :
    ∀ i k, i ≠ 0 → T i k = 0 := by
  classical
  have classes : ∀ r (i : Fin 5), 4 - i.val = r → i ≠ 0 → ∀ k, T i k = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro i hir hi
      have ages : ∀ a (k : Fin (N + 1)), k.val = a → T i k = 0 := by
        intro a
        induction a using Nat.strong_induction_on with
        | ind a ihAge =>
          intro k hka
          have ha : agingInflow τ (T i) k = 0 := by
            apply Finset.sum_eq_zero
            intro m hm
            split_ifs with hmk
            · rw [ihAge m.val (by omega) m rfl, mul_zero]
            · rfl
          have hw : (∑ l : Fin 5, if l.val = i.val + 1 then ω l k * T l k else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro l hl
            split_ifs with hli
            · have hl0 : l ≠ 0 := by
                intro h
                have : l.val = 0 := congrArg Fin.val h
                omega
              rw [ih (4 - l.val) (by omega) l rfl hl0 k, mul_zero]
            · rfl
          have hb := hEquilibrium i k
          simp only [diseaseFreeBalance, ha, hw, hNoVaccination, hi, false_and,
            ite_false, add_zero, zero_mul, ite_self,
            Finset.sum_const_zero, sub_zero, zero_sub] at hb
          exact (mul_eq_zero.mp (neg_eq_zero.mp hb)).resolve_left (ne_of_gt (hExit i k hi))
      exact fun k => ages k.val k rfl
  exact fun i k hi => classes (4 - i.val) i rfl hi k

/-- The control reproduction number for an age- and immunity-structured epidemic under
proportionate mixing is the sum over four infected immunity classes, initiating ages, and
the same or later transmitting ages of susceptibility, contacts, infectivity, residence time,
aging-progression factor (`agingSurvival`, interpreted as a survival probability in the nonnegative
biological regime), and the initiating disease-free class size, divided by total contact-weighted
population. Empty initiating classes contribute zero. When all vaccination rates vanish
and non-naive susceptible exit rates are positive, only the naive susceptible class is
populated at equilibrium. The control reproduction number then equals the basic reproduction
number of the naive-only subsystem and the same sum restricted to that class.

There are `N + 1` age groups and five susceptible immunity classes, and the class sizes form
a disease-free equilibrium. Aging rates `τ`, contact rates `A`, susceptibilities `α`,
infectivities `β`, and equilibrium sizes `T` are nonnegative (death, fertility, recovery, waning,
and vaccination rates need not be nonnegative, nor need final aging or naive waning vanish); the
mixing denominator and infected exit rates are positive. In the
no-vaccination refinement, positive non-naive susceptible exit rates make the
disease-free equilibrium recursions well-defined.
No individual immunity class is required to have positive population.

Source: R. M. Carlsson, L. M. Childs, Z. Feng, J. W. Glasser, J. M. Heffernan, J. Li and
G. Röst, "Modeling the waning and boosting of immunity from infection or vaccination",
Journal of Theoretical Biology (2020), Sections 2.1–2.2, Section 3.2, Theorem 1,
and Appendix B, https://doi.org/10.1016/j.jtbi.2020.110265. -/
public theorem controlReproductionNumber_eq (N : ℕ)
    (τ μ f A : Fin (N + 1) → ℝ) (α β γ : Fin 4 → Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k)
    (hA : ∀ k, 0 ≤ A k) (hα : ∀ j k, 0 ≤ α j k) (hβ : ∀ j k, 0 ≤ β j k)
    (hT : ∀ i k, 0 ≤ T i k)
    (hExit : ∀ j k, 0 < τ k + μ k + γ j k)
    (hMixing : 0 < contactPopulation A T)
    (hEquilibrium : IsDiseaseFreeEquilibrium τ μ f ω ρ T) :
    R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
      ∑ j, ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T j k m ∧
    (∀ j k m, T j.castSucc k = 0 → ageContribution τ μ A α β γ T j k m = 0) ∧
    (∀ (hNoVaccination : ∀ j k, ρ j k = 0)
      (hSusceptibleExit : ∀ i k, i ≠ 0 → 0 < τ k + μ k + ω i k),
      (∀ i k, i ≠ 0 → T i k = 0) ∧
      R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
        R0 (basicInfectionMatrix A α β T) (basicTransferMatrix τ μ γ) ∧
      R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
        ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
          ageContribution τ μ A α β γ T 0 k m)
    := by
  classical
  have hFormula := reproduction_full τ μ A α β γ T hτ hA hα hβ hT hExit hMixing
  refine ⟨hFormula, ?_, fun hNoVaccination hSusceptibleExit => ?_⟩
  · intro j k m hEmpty
    simp [ageContribution, hEmpty]
  · have hOnlyNaive := nonnaive_eq_zero τ μ f ω ρ T hEquilibrium
      hNoVaccination hSusceptibleExit
    have hSum : (∑ j, ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T j k m) =
        ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
          ageContribution τ μ A α β γ T 0 k m := by
      apply Finset.sum_eq_single 0
      · intro j hj hj0
        apply Finset.sum_eq_zero
        intro k hk
        apply Finset.sum_eq_zero
        intro m hm
        have hjCast : j.castSucc ≠ 0 := by
          intro h
          apply hj0
          apply Fin.ext
          simpa using congrArg Fin.val h
        simp [ageContribution, hOnlyNaive j.castSucc k hjCast]
      · simp
    have hNaiveFormula := hFormula.trans hSum
    exact ⟨hOnlyNaive, hNaiveFormula.trans
      (reproduction_basic τ μ A α β γ T hτ hA hα hβ hT hExit hMixing).symm,
      hNaiveFormula⟩

end WantedExt.Biology.AgeImmunityControlReproductionWanted
