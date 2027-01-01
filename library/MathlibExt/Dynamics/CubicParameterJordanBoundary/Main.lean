/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Topology.Separation.Connected
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Boundary
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Cluster
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Param
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Periodic

@[expose] public section

namespace MathlibExt.Dynamics.CubicParameterJordanBoundaryWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-052-0019`, dataset id 5300019), CC BY 4.0. Source: Stony Brook Open Problems in Dynamical
Systems, 1992, McMullen III.2.
Source URL: https://www.math.stonybrook.edu/open-problems-dynamical-systems
Status: the source dataset labels it unsolved; since resolved (see the entry metadata). -/

/-- **Cubic family.** For a parameter $\lambda \in \mathbb{C}$, the cubic polynomial map
$f_\lambda : \mathbb{C} \to \mathbb{C}$ is given by $f_\lambda(z) = \lambda z^2 + z^3$.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def cubicFamily (lam z : ℂ) : ℂ := lam * z ^ 2 + z ^ 3

/-- **Critical points of the cubic family.** For $\lambda \in \mathbb{C}$, a point
$c \in \mathbb{C}$ is a critical point of $f_\lambda(z) = \lambda z^2 + z^3$ when $f_\lambda$ has
complex derivative $0$ at $c$, that is, $f_\lambda'(c) = 0$.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def IsCriticalPoint (lam c : ℂ) : Prop := HasDerivAt (cubicFamily lam) 0 c

/-- **Basin of attraction of zero.** For $\lambda \in \mathbb{C}$, the basin of zero of
$f_\lambda(z) = \lambda z^2 + z^3$ is the set of $z \in \mathbb{C}$ whose forward orbit tends to
$0$, that is, $f_\lambda^{n}(z) \to 0$ as $n \to \infty$, where $f_\lambda^{n}$ denotes the
$n$-th iterate of $f_\lambda$.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def basinOfZero (lam : ℂ) : Set ℂ :=
  {z | Filter.Tendsto (fun n : ℕ => (cubicFamily lam)^[n] z) Filter.atTop (nhds (0 : ℂ))}

/-- **Immediate basin of zero.** For $\lambda \in \mathbb{C}$, a set $V \subseteq \mathbb{C}$ is
the immediate basin of zero of $f_\lambda(z) = \lambda z^2 + z^3$ when $0 \in V$, $V$ is contained
in the basin of zero of $f_\lambda$ (the set of $z$ with $f_\lambda^{n}(z) \to 0$), $V$ is
connected, and every connected set $W \subseteq \mathbb{C}$ with $0 \in W$ that is contained in the
basin of zero of $f_\lambda$ satisfies $W \subseteq V$. Thus $V$ is the connected component of $0$
in the basin of zero.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def IsImmediateBasin (lam : ℂ) (V : Set ℂ) : Prop :=
  (0 : ℂ) ∈ V ∧ V ⊆ basinOfZero lam ∧ IsConnected V ∧
    ∀ W : Set ℂ, (0 : ℂ) ∈ W → W ⊆ basinOfZero lam → IsConnected W → W ⊆ V

/-- **Parameters with both critical points in the immediate basin.** The parameter set is the set
of $\lambda \in \mathbb{C}$ for which some immediate basin of zero $V$ of
$f_\lambda(z) = \lambda z^2 + z^3$ contains every critical point of $f_\lambda$.

Since $f_\lambda'(z) = z(3z + 2\lambda)$, the critical points of $f_\lambda$ are $0$ and
$-2\lambda/3$ (equal when $\lambda = 0$), so this asks that both finite critical points lie in
the immediate basin of zero.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def parameterSet : Set ℂ :=
  {lam | ∃ V : Set ℂ, IsImmediateBasin lam V ∧ ∀ c : ℂ, IsCriticalPoint lam c → c ∈ V}

/-- **Parameter components.** A set $U \subseteq \mathbb{C}$ is a parameter component when it is
a connected component of the parameter set, the set of $\lambda \in \mathbb{C}$ for which every
critical point of $f_\lambda(z) = \lambda z^2 + z^3$ lies in the immediate basin of zero of
$f_\lambda$: $U$ is nonempty, contained in the parameter set and connected, and every connected
set $W \subseteq \mathbb{C}$ with $U \subseteq W$ that is contained in the parameter set equals
$U$.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def IsParameterComponent (U : Set ℂ) : Prop :=
  U.Nonempty ∧ U ⊆ parameterSet ∧ IsConnected U ∧
    ∀ W : Set ℂ, U ⊆ W → W ⊆ parameterSet → IsConnected W → W = U

/-- **Jordan curves in the plane.** A set $S \subseteq \mathbb{C}$ is a Jordan curve when there is
a continuous injective map $f$ from the unit circle $\{z \in \mathbb{C} : |z| = 1\}$ to
$\mathbb{C}$ whose image is exactly $S$.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def IsJordanCurve (S : Set ℂ) : Prop :=
  ∃ f : ↥(Metric.sphere (0 : ℂ) 1) → ℂ, Continuous f ∧ Function.Injective f ∧ Set.range f = S

/-- **McMullen's question on Jordan boundaries of cubic parameter components.** Let
$f_\lambda(z) = \lambda z^2 + z^3$ for $\lambda \in \mathbb{C}$. The statement is that for every
parameter component $U$, that is, every connected component of the set of $\lambda$ for which
every critical point of $f_\lambda$ lies in the immediate basin of zero of $f_\lambda$, the
boundary $\partial U$ of $U$ in $\mathbb{C}$ is a Jordan curve.

The source poses this as an open question.

Source: [AMR-052-0019], Stony Brook open problems (1992), McMullen III.2. -/
def conjecture : Prop :=
  ∀ U : Set ℂ, IsParameterComponent U → IsJordanCurve (frontier U)

open Set Metric Filter Topology Bornology
open MathlibExt.Dynamics.CubicParameterJordanBoundary

private theorem isImmediateBasin_iff {lam : ℂ} {V : Set ℂ} :
    IsImmediateBasin lam V ↔ V = immBasin lam := by
  constructor
  · rintro ⟨h0, hs, hc, hm⟩
    exact (subset_immBasin hc.isPreconnected h0 hs).antisymm
      (hm _ (zero_mem_immBasin lam) (immBasin_subset lam) (isConnected_immBasin lam))
  · rintro rfl
    exact ⟨zero_mem_immBasin lam, immBasin_subset lam, isConnected_immBasin lam,
      fun W h0 hs hc => subset_immBasin hc.isPreconnected h0 hs⟩

private theorem isCriticalPoint_iff {lam c : ℂ} : IsCriticalPoint lam c ↔ c = 0 ∨ c = crit lam := by
  have hd : HasDerivAt (cubicFamily lam) (c * (3 * c + 2 * lam)) c := hasDerivAt_cub lam c
  constructor
  · intro h
    rcases mul_eq_zero.1 (hd.unique h) with h0 | h0
    · exact Or.inl h0
    · right; unfold crit; linear_combination h0 / 3
  · rintro (rfl | rfl)
    · exact hd.congr_deriv (by ring)
    · exact hd.congr_deriv (by unfold crit; ring)

private theorem parameterSet_eq : parameterSet = paramSet := by
  ext lam
  simp only [parameterSet, isImmediateBasin_iff, isCriticalPoint_iff, mem_ofPred_eq,
    exists_eq_left, forall_eq_or_imp, forall_eq, zero_mem_immBasin, true_and]
  rfl

private theorem IsParameterComponent.eq_connectedComponentIn {U : Set ℂ}
    (hU : IsParameterComponent U) {lam : ℂ} (hl : lam ∈ U) :
    U = connectedComponentIn paramSet lam := by
  obtain ⟨-, hs, hc, hm⟩ := hU
  rw [parameterSet_eq] at hs hm
  have h1 : U ⊆ connectedComponentIn paramSet lam :=
    hc.isPreconnected.subset_connectedComponentIn hl hs
  exact (hm _ h1 (connectedComponentIn_subset _ _)
    (isConnected_connectedComponentIn_iff.2 (hs hl))).symm

private theorem IsParameterComponent.isParamComp {U : Set ℂ} (hU : IsParameterComponent U) :
    IsParamComp U := by
  obtain ⟨lam, hl⟩ := hU.1
  rw [hU.eq_connectedComponentIn hl]
  exact isParamComp_connectedComponentIn (parameterSet_eq ▸ hU.2.1 hl)

private theorem subsingleton_clusterAt {U : Set ℂ} {Ψ Θ : ℂ → ℂ}
    (h : IsParam U Ψ Θ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : (clusterAt Ψ ζ).Subsingleton := by
  have hconn : IsPreconnected (clusterAt Ψ ζ) :=
    isPreconnected_clusterAt h.diff.continuousOn
      (h.comp.isBounded.subset h.maps.image_subset)
  have hfin : (clusterAt Ψ ζ).Finite → (clusterAt Ψ ζ).Subsingleton := fun hf => by
    by_contra hcon
    exact hconn.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hcon) hf
  by_cases hper : ∃ p, 0 < p ∧ (ζ ^ 2) ^ 2 ^ p = ζ ^ 2
  · obtain ⟨p, hp, he⟩ := hper
    exact hfin (h.periodic hζ hp he)
  by_cases hdy : ∃ m : ℕ, (ζ ^ 2) ^ 2 ^ m = 1
  · obtain ⟨m, hm⟩ := hdy
    refine hfin (h.dyadic hζ (fun h1 => ?_) hm)
    exact hper ⟨1, one_pos, by simp [h1]⟩
  · push Not at hper hdy
    exact h.aperiodic hζ hper hdy

/-- **Roesch's theorem on the boundaries of cubic parameter components.** For the cubic family
$f_\lambda(z) = \lambda z^2 + z^3$ with $\lambda \in \mathbb{C}$, the boundary of every parameter
component is a Jordan curve. Here a parameter component is a connected component of the set of
$\lambda$ for which every critical point of $f_\lambda$ lies in the immediate basin of zero of
$f_\lambda$.

Roesch (Theorem 2) proves that the boundary of every component of
$H = \{a : -a \text{ lies in the basin of } 0\}$ for the family $z^{d-1}(z + da/(d-1))$ is a
Jordan curve; at $d = 3$ the linear change $\lambda = 3a/2$ carries the central component $H_0$
onto the parameter component.

Source:
Pascale Roesch, Hyperbolic components of polynomials with a fixed critical point of maximal
order, Ann. Sci. Ecole Norm. Sup. (4) 40 (2007), arXiv:math/0612172,
https://arxiv.org/abs/math/0612172. Moved from
`OpenConjectures/Dynamics/CubicParameterJordanBoundary`.
-/
public theorem conjecture_holds : conjecture := by
  intro U hU
  obtain ⟨Ψ, Θ, h⟩ := hU.isParamComp.exists_isParam
  have hb : IsBounded (Ψ '' ball 0 1) := h.comp.isBounded.subset h.maps.image_subset
  have hex : ∀ ζ : ℂ, ∃ w, ζ ∈ sphere (0 : ℂ) 1 → clusterAt Ψ ζ = {w} := fun ζ => by
    by_cases hζ : ζ ∈ sphere (0 : ℂ) 1
    · obtain ⟨w, hw⟩ := clusterAt_nonempty hb hζ
      exact ⟨w, fun _ => (subsingleton_clusterAt h hζ).eq_singleton_of_mem hw⟩
    · exact ⟨0, fun h' => absurd h' hζ⟩
  choose g hg using hex
  have hlim : ∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto Ψ (𝓝[ball 0 1] ζ) (𝓝 (g ζ)) := fun ζ hζ =>
    tendsto_of_clusterAt_subset hb (hg ζ hζ).le
  exact exists_circle_param_frontier h.comp.isOpen h.diff.continuousOn h.maps
    h.diff_inv.continuousOn h.maps_inv h.right_inv h.left_inv hlim (h.injOn_boundary hlim)

end MathlibExt.Dynamics.CubicParameterJordanBoundaryWanted
