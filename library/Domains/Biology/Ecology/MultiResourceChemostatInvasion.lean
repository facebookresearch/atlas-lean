/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.MultiResourceChemostat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invasion fitness and coexistence in the multi-resource chemostat

For the multi-resource chemostat system `CH(n; x₁, …, xₙ)` of
`Domains.Biology.Ecology.MultiResourceChemostat`, Champagnat, Jabin and Méléard single out the
nonnegative equilibria at which every consumer absent from the equilibrium has nonpositive growth
rate (their weak stability condition (3.8)), called saturated here; under their assumptions
(3.1)–(3.2) there is exactly one such equilibrium for distinct traits, and it attracts the
solutions with positive initial densities (their Theorem 3.2). Traits coexist when every density of
that equilibrium is positive, and the invasion fitness of a trait `y` in a resident community is
its per-capita growth rate at the residents' equilibrium resources.

This module defines these objects, with the equilibrium chosen among the saturated equilibria when
there are any, and proves what follows from the equilibrium equations alone: with positive
inflows, the resources and the densities of a coexisting community solve the source's equations
(3.24)–(3.25); and when death rates, consumption efficiencies and inflows are positive, a single
trait that can grow on the full inflow has a saturated equilibrium with positive density, so that
the coexistence domain of one trait is the whole trait space.

## Main definitions

* `IsSaturatedEquilibrium d η g x e`: `e` is a nonnegative equilibrium of `CH(n; x)` at which every
  absent consumer has nonpositive growth rate.
* `saturatedEquilibrium d η g x`: a saturated equilibrium, chosen when there is one, else `0`.
* `coexistenceDomain d η g X n`: the coexistence domain `𝒟ₙ` of distinct traits in `X`.
* `invasionFitness d η g x y`: the invasion fitness `f(y; x₁, …, xₙ)`.

## Main results

* `equilibrium_resources_and_densities`: at an equilibrium with nonzero inflows, the resources are
  `g_k / (1 + ∑_j η_k(x_j) u_j)` and each present consumer satisfies
  `d(xᵢ) = ∑_k η_k(xᵢ) R_k`.
* `isSaturatedEquilibrium_of_mem_coexistenceDomain`: for coexisting traits and positive inflows, the
  chosen equilibrium is saturated and its densities solve the equations (3.24)–(3.25).
* `coexistenceDomain_one`: `𝒟₁` is the whole trait space under (3.1), when death rates,
  consumption efficiencies and inflows are positive.

## Implementation notes

The source's `ū(x)` and `R̄(x)` are the equilibrium of its Theorem 3.2, which exists and is unique
under (3.1)–(3.2) for distinct traits; that theorem is the dependency's statement
`WantedExt.Biology.MultiResourceChemostatWanted.exists_equilibrium_globalConvergence`.
`saturatedEquilibrium` is defined without these assumptions, by choice among the saturated
equilibria, and is `0` when there is none, so that it is the source's equilibrium wherever the
source defines it. The coexistence domain asks for distinct traits, for which the source defines
`ū`.

## References

* [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
  chemostat model* (arXiv:1302.0552v1, Sections 2.4 and 3)][champagnat2013adaptation]
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultiResourceChemostatInvasion

open Domains.Biology.Ecology.MultiResourceChemostat

variable {E : Type*} {n r : ℕ}

/-- **Saturated equilibrium of the chemostat system.** For death rates $d$, consumption
efficiencies $\eta_k$, inflow concentrations $g_k$ and traits $x_1, \dots, x_n$, a state
$e = (u, R)$ of consumer densities $u \in \mathbb R^n$ and resource concentrations
$R \in \mathbb R^r$ is a saturated equilibrium of the system $\mathrm{CH}(n; x_1, \dots, x_n)$
when it is nonnegative, the vector field (`vectorField`) vanishes at it, and every consumer
absent from it has nonpositive growth rate (the source's weak stability condition (3.8)): $u_i = 0$
implies $-d(x_i) + \sum_k \eta_k(x_i) R_k \le 0$.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, system (2.11), p. 11, and Theorem 3.2 with its condition
(3.8), p. 14)][champagnat2013adaptation]. -/
def IsSaturatedEquilibrium (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (e : (Fin n → ℝ) × (Fin r → ℝ)) : Prop :=
  0 ≤ e ∧ vectorField d η g x e = 0 ∧
    ∀ i, e.1 i = 0 → -d (x i) + ∑ k, η k (x i) * e.2 k ≤ 0

open scoped Classical in
/-- **The saturated equilibrium.** For death rates $d$, consumption efficiencies $\eta_k$, inflow
concentrations $g_k$ and traits $x = (x_1, \dots, x_n)$, a saturated equilibrium
$(\bar u(x), \bar R(x))$ of the chemostat system $\mathrm{CH}(n; x)$
(`IsSaturatedEquilibrium`): one chosen among them when there is one, and $0$ when there is none.

Source claims: Under the assumptions (3.1)–(3.2), for distinct traits in the trait space, there is
exactly one saturated equilibrium, which attracts every solution with positive initial densities,
and the source writes $(\bar u(x), \bar R(x))$ for it (Theorem 3.2 and the text after it, p. 14).

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, Theorem 3.2 and the definition of ū(x) and R̄(x) after it,
p. 14)][champagnat2013adaptation]. -/
noncomputable def saturatedEquilibrium (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (x : Fin n → E) : (Fin n → ℝ) × (Fin r → ℝ) :=
  if h : ∃ e, IsSaturatedEquilibrium d η g x e then h.choose else 0

/-- **Coexistence domain.** For death rates $d$, consumption efficiencies $\eta_k$, inflow
concentrations $g_k$ and a trait space $X$, the coexistence domain $\mathcal D_n$ is the set of
families $x = (x_1, \dots, x_n)$ of distinct traits in $X$ that coexist: every density $\bar u_i(x)$
of the chosen saturated equilibrium (`saturatedEquilibrium`, $0$ when there is none) of the
chemostat system $\mathrm{CH}(n; x)$ is positive. The traits are asked to be distinct because the
source defines $\bar u(x)$ for distinct traits only.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, Definition 3.3, p. 14)][champagnat2013adaptation], which
defines $\mathcal D_n$ there for $n \ge 1$, with $\bar u(x)$ the equilibrium densities of its
Theorem 3.2 under its assumptions (3.1)–(3.2). -/
def coexistenceDomain (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ) (X : Set E) (n : ℕ) :
    Set (Fin n → E) :=
  {x | (∀ i, x i ∈ X) ∧ Function.Injective x ∧ ∀ i, 0 < (saturatedEquilibrium d η g x).1 i}

/-- **Invasion fitness.** For death rates $d$, consumption efficiencies $\eta_k$ and inflow
concentrations $g_k$, the invasion fitness of a trait $y$ in the resident community
$x = (x_1, \dots, x_n)$ is its per-capita growth rate at the resource concentrations $\bar R(x)$ of
the chosen saturated equilibrium (`saturatedEquilibrium`, $0$ when there is none) of the chemostat
system $\mathrm{CH}(n; x)$:
$$f(y; x_1, \dots, x_n) = -d(y) + \sum_{k=1}^r \eta_k(y)\, \bar R_k(x).$$
When $\mathrm{CH}(n; x)$ has no saturated equilibrium, $\bar R(x) = 0$ and $f(y; x) = -d(y)$.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, Definition 3.3, equation (3.9), p.
14)][champagnat2013adaptation], which defines $f$ there for distinct traits $x_1, \dots, x_n$ of
its trait space, with $\bar R(x)$ the equilibrium resources of its Theorem 3.2 under its
assumptions (3.1)–(3.2). -/
noncomputable def invasionFitness (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (x : Fin n → E) (y : E) : ℝ :=
  -d y + ∑ k, η k y * (saturatedEquilibrium d η g x).2 k

/-- When a saturated equilibrium exists, the chosen one is saturated. -/
private theorem isSaturatedEquilibrium_saturatedEquilibrium {d : E → ℝ} {η : Fin r → E → ℝ}
    {g : Fin r → ℝ} {x : Fin n → E} (h : ∃ e, IsSaturatedEquilibrium d η g x e) :
    IsSaturatedEquilibrium d η g x (saturatedEquilibrium d η g x) := by
  simp only [saturatedEquilibrium, h, dite_true]
  exact h.choose_spec

/-- **Resources and densities at an equilibrium.** Let $d$, $\eta_k$ and $g_k$ be death rates,
consumption efficiencies and inflow concentrations with every $g_k \ne 0$, and let
$e = (u, R)$ be a zero of the vector field (`vectorField`) of the chemostat system
$\mathrm{CH}(n; x_1, \dots, x_n)$. Then the resources are
$R_k = g_k / (1 + \sum_j \eta_k(x_j) u_j)$ (`equilibriumResources`) for every $k$, and every
consumer with $u_i \ne 0$ satisfies $d(x_i) = \sum_k \eta_k(x_i) R_k$. The source states this for
the nonnegative equilibria with positive inflows; the form for every zero of the vector field with
nonzero inflows is derived here.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, the paragraph after equation (3.3), p.
12)][champagnat2013adaptation]. -/
theorem equilibrium_resources_and_densities {d : E → ℝ} {η : Fin r → E → ℝ} {g : Fin r → ℝ}
    {x : Fin n → E} {e : (Fin n → ℝ) × (Fin r → ℝ)} (hg : ∀ k, g k ≠ 0)
    (he : vectorField d η g x e = 0) :
    (∀ k, e.2 k = equilibriumResources η g x e.1 k) ∧
      ∀ i, e.1 i ≠ 0 → d (x i) = ∑ k, η k (x i) * equilibriumResources η g x e.1 k := by
  have hc : ∀ i, e.1 i * (-d (x i) + ∑ k, η k (x i) * e.2 k) = 0 := fun i => by
    simpa [vectorField] using congrFun (congrArg Prod.fst he) i
  have hr : ∀ k, g k - e.2 k * (1 + ∑ j, η k (x j) * e.1 j) = 0 := fun k => by
    simpa [vectorField] using congrFun (congrArg Prod.snd he) k
  have hres : ∀ k, e.2 k = equilibriumResources η g x e.1 k := by
    intro k
    have hden : 1 + ∑ j, η k (x j) * e.1 j ≠ 0 := by
      intro h0
      have h := hr k
      rw [h0, mul_zero, sub_zero] at h
      exact hg k h
    rw [equilibriumResources, eq_div_iff hden]
    linarith [hr k]
  refine ⟨hres, fun i hi => ?_⟩
  have h := (mul_eq_zero.mp (hc i)).resolve_left hi
  simp only [← hres]
  linarith

/-- **Equilibrium of coexisting traits.** Let $d$, $\eta_k$ and $g_k$ be death rates, consumption
efficiencies and positive inflow concentrations, and let $x = (x_1, \dots, x_n)$ lie in the
coexistence domain $\mathcal D_n$ of a trait space (`coexistenceDomain`). Then the chosen
equilibrium $(\bar u(x), \bar R(x))$ (`saturatedEquilibrium`) is a saturated equilibrium
(`IsSaturatedEquilibrium`), so that one exists, its resources are
$\bar R_k(x) = g_k / (1 + \sum_j \eta_k(x_j) \bar u_j(x))$ (`equilibriumResources`), and its
densities solve
$$d(x_i) = \sum_{k=1}^r \frac{\eta_k(x_i)\, g_k}{1 + \sum_{j=1}^n \eta_k(x_j)\, \bar u_j(x)},
\qquad i = 1, \dots, n.$$
For $n = 2$ these are the equations of the coexistence densities of two traits. The source states
these equations for coexisting distinct traits under its assumptions (3.1)–(3.2); the form for
every family in $\mathcal D_n$ with positive inflows, and the existence of a saturated equilibrium,
are derived here.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, Proposition 3.5, equations (3.22)–(3.23), and equations
(3.24)–(3.25), p. 21)][champagnat2013adaptation]. -/
theorem isSaturatedEquilibrium_of_mem_coexistenceDomain {X : Set E} {d : E → ℝ}
    {η : Fin r → E → ℝ} {g : Fin r → ℝ} {x : Fin n → E} (hg_pos : ∀ k, 0 < g k)
    (hx : x ∈ coexistenceDomain d η g X n) :
    IsSaturatedEquilibrium d η g x (saturatedEquilibrium d η g x) ∧
      (∀ k, (saturatedEquilibrium d η g x).2 k =
        equilibriumResources η g x (saturatedEquilibrium d η g x).1 k) ∧
      ∀ i, d (x i) =
        ∑ k, η k (x i) * equilibriumResources η g x (saturatedEquilibrium d η g x).1 k := by
  have hex : ∃ e, IsSaturatedEquilibrium d η g x e := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨(0, g), ⟨⟨le_rfl, fun k => (hg_pos k).le⟩, ?_, fun i => i.elim0⟩⟩
      refine Prod.ext (funext fun i => i.elim0) (funext fun k => ?_)
      simp [vectorField]
    · by_contra hne
      have h0 := hx.2.2 ⟨0, hn⟩
      simp [saturatedEquilibrium, hne] at h0
  have hsat := isSaturatedEquilibrium_saturatedEquilibrium hex
  obtain ⟨hres, hdens⟩ := equilibrium_resources_and_densities (fun k => (hg_pos k).ne') hsat.2.1
  exact ⟨hsat, hres, fun i => hdens i (hx.2.2 i).ne'⟩

/-- **A single trait coexists.** Let $X$ be a trait space, and let $d$, $\eta_k$ and $g_k$ be
death rates and consumption efficiencies positive on $X$ and positive inflow concentrations, with
$d(y) < \sum_k \eta_k(y) g_k$ for every $y \in X$ (the source's assumption (3.1)). Then the
coexistence domain of one trait (`coexistenceDomain`) is the set of the families $(y)$ of one
trait $y \in X$, that is, $\mathcal D_1 = X$: for every $y \in X$ the chemostat system
$\mathrm{CH}(1; y)$ has a saturated equilibrium, and the density of its chosen saturated
equilibrium (`saturatedEquilibrium`) is positive. The source notes that $\mathcal D_1$ is the
whole trait space under its assumptions (3.1)–(3.2); this form without (3.2), and the existence of
a saturated equilibrium (by the intermediate value theorem), are derived here.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, assumption (3.1), p. 12, Definition 3.3, p. 14, and the
monomorphic case, equation (3.20), p. 20)][champagnat2013adaptation]. -/
theorem coexistenceDomain_one {X : Set E} {d : E → ℝ} {η : Fin r → E → ℝ} {g : Fin r → ℝ}
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y) (hg_pos : ∀ k, 0 < g k)
    (hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k) :
    coexistenceDomain d η g X 1 = {x | x 0 ∈ X} := by
  ext x
  refine ⟨fun hx => hx.1 0, fun hx0 => ?_⟩
  have hx' : ∀ i, x i = x 0 := fun i => by rw [Fin.fin_one_eq_zero i]
  set a := x 0 with ha
  have hηa : ∀ k, 0 < η k a := fun k => hη_pos k a hx0
  have hda : 0 < d a := hd_pos a hx0
  -- The growth rate at the equilibrium resources of density `u`, which decreases from
  -- `∑ η_k g_k > d a` to below `d a`.
  set φ : ℝ → ℝ := fun u => ∑ k, η k a * (g k / (1 + η k a * u)) with hφ
  set M : ℝ := (∑ k, g k) / d a + 1 with hM
  have hgsum : 0 ≤ ∑ k, g k := Finset.sum_nonneg fun k _ => (hg_pos k).le
  have hMpos : 0 < M := by positivity
  have hcont : ContinuousOn φ (Set.Icc 0 M) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun u hu => ?_)
    have := hηa k
    have := hu.1
    positivity
  have hφ0 : d a < φ 0 := by simpa [hφ] using hA3 a hx0
  have hφM : φ M < d a := by
    have hterm : ∀ k, η k a * (g k / (1 + η k a * M)) ≤ g k / M := by
      intro k
      have hη := hηa k
      have hg := hg_pos k
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hMpos]
      nlinarith
    calc φ M ≤ ∑ k, g k / M := Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k, g k) / M := by rw [Finset.sum_div]
      _ < d a := by
        rw [div_lt_iff₀ hMpos, hM]
        have : d a * ((∑ k, g k) / d a + 1) = (∑ k, g k) + d a := by
          field_simp
        nlinarith
  obtain ⟨u, ⟨hu0, -⟩, hu⟩ := intermediate_value_Icc' hMpos.le hcont ⟨hφM.le, hφ0.le⟩
  have hupos : 0 < u := by
    rcases hu0.lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd hu hφ0.ne'
  -- The state with density `u` and the matching resources is a saturated equilibrium.
  have hex : ∃ e, IsSaturatedEquilibrium d η g x e := by
    refine ⟨(fun _ => u, fun k => g k / (1 + η k a * u)), ⟨⟨fun _ => hu0, fun k => ?_⟩,
      Prod.ext (funext fun i => ?_) (funext fun k => ?_), fun i h => absurd h hupos.ne'⟩⟩
    · have := hηa k
      have := hg_pos k
      positivity
    · simp only [vectorField, hx' i, Prod.fst_zero, Pi.zero_apply]
      have : ∑ k, η k a * (g k / (1 + η k a * u)) = d a := hu
      rw [this]
      ring
    · simp only [vectorField, Fin.sum_univ_one, ← ha, Prod.snd_zero, Pi.zero_apply]
      have := hηa k
      have hden : (1 + η k a * u) ≠ 0 := by positivity
      field_simp
      ring
  obtain ⟨hnn, heq, hstab⟩ := isSaturatedEquilibrium_saturatedEquilibrium hex
  refine ⟨fun i => by rw [hx' i]; exact hx0, Function.injective_of_subsingleton x, fun i => ?_⟩
  rw [Fin.fin_one_eq_zero i]
  rcases (hnn.1 0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hres := (equilibrium_resources_and_densities (fun k => (hg_pos k).ne') heq).1
    have h0 : (saturatedEquilibrium d η g x).1 0 = 0 := by simpa using h.symm
    have hR : ∀ k, (saturatedEquilibrium d η g x).2 k = g k := fun k => by
      rw [hres k, equilibriumResources, Fin.sum_univ_one, h0, mul_zero, add_zero, div_one]
    have hs := hstab 0 h0
    simp only [hR] at hs
    linarith [hA3 a hx0]

end Domains.Biology.Ecology.MultiResourceChemostatInvasion
