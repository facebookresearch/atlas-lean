/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Combinatorics.Digraph.SignConsistency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.ODE.CooperativeComparison

/-!
# The signed graph of a dynamical system and orthant monotonicity

For a system `ẋ = f(x)` on `ℝⁿ`, the signed graph has the coordinates `x₁, …, xₙ` as vertices
and an edge `xᵢ → xⱼ`, for `i ≠ j`, of sign `1` (respectively `-1`) when `∂fⱼ/∂xᵢ ≥ 0`
(respectively `≤ 0`) everywhere and `∂fⱼ/∂xᵢ` is nonzero somewhere. Diagonal terms give no edge.

* `InteractionGraphMonotonicity.interactionGraph`: this signed graph.
* `InteractionGraphMonotonicity.OrthantSignCondition f s`: the sign condition
  `sᵢ sⱼ ∂fⱼ/∂xᵢ ≥ 0` everywhere, for all `i ≠ j`, attached to the orthant of `s ∈ {1, -1}ⁿ`.
* `InteractionGraphMonotonicity.IsOrthantMonotone f s`: any two solutions of `ẋ = f(x)` on an
  interval `[0, T]` that start in the orthant order of `s` stay in that order.
* `InteractionGraphMonotonicity.testosteroneField`: the testosterone model of the source.

Main results:

* `InteractionGraphMonotonicity.isOrthantMonotone_iff_orthantSignCondition`: for a continuously
  differentiable `f`, the system is monotone for the orthant order of `s` exactly when the
  orthant sign condition of `s` holds.
* `InteractionGraphMonotonicity.exists_isOrthantMonotone_iff_isBalanced`: for a continuously
  differentiable `f` whose partial derivatives `∂fⱼ/∂xᵢ`, `i ≠ j`, have constant signs, the
  system is monotone for some orthant order exactly when every closed undirected chain of the
  signed graph has parity `1`. The same holds for the sign condition, with no regularity
  assumed (`InteractionGraphMonotonicity.exists_orthantSignCondition_iff_isBalanced`).
* `InteractionGraphMonotonicity.noNegativeLoop_noIncoherentFeedForward_of_isOrthantMonotone`:
  such a monotone system has no closed directed chain of parity `-1`, and any two directed chains
  with the same ends have the same parity.
* `InteractionGraphMonotonicity.degreeOfMonotonicity_interactionGraph_mem_Ioc` and
  `InteractionGraphMonotonicity.degreeOfMonotonicity_interactionGraph_eq_one_iff`: when the
  signed graph has an edge, its degree of monotonicity is defined, lies in `(0, 1]`, and equals
  `1` exactly when some orthant sign condition holds.
* `InteractionGraphMonotonicity.testosterone_negativeLoop_not_isOrthantMonotone`: for positive
  `A`, `c₁`, `c₂`, the signed graph of the testosterone model has a closed directed chain of
  parity `-1`, and the model is monotone for no orthant order.

## Implementation notes

Partial derivatives are `MetaMathlibExt.partialDeriv`, the derivative along a coordinate axis,
read as `0` where the restriction of the function to that axis is not differentiable. A system is
monotone for an orthant order when any two solutions on an interval `[0, T]` that start in that
order stay in it; solutions need not exist for all times. The source's Definition 1 (§III.B,
p. 3) uses the solutions defined for all `t ≥ 0`, and its rule for the edges of its graph is
written for every pair `(i, j)` of indices (§V, pp. 8–9), with no self-loops drawn in its Fig. 6;
here pairs with `i = j` give no edge, following the ATLAS roadmap page *Degree of monotonicity of
a signed network via sign consistency*.

An edge is a structure holding its two indices and the sign conditions on the partial derivative
between them. The lemmas `InteractionGraphMonotonicity.interactionGraph_src`,
`InteractionGraphMonotonicity.interactionGraph_tgt`,
`InteractionGraphMonotonicity.interactionGraph_label`,
`InteractionGraphMonotonicity.orthantSignCondition_def`,
`InteractionGraphMonotonicity.isOrthantMonotone_def` and
`InteractionGraphMonotonicity.testosteroneField_apply` unfold the definitions for other modules.

## References

* R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
  E. Sontag, *A new computationally efficient measure of topological redundancy of biological
  and social networks*, arXiv:1108.6113v2 (2011), §III.B, p. 3; §V, pp. 8–9
-/
public section

namespace Domains.Biology.SystemsBiology.InteractionGraphMonotonicity

open MetaMathlibExt

variable {n : ℕ}

/-- **Edges of the signed graph of a dynamical system.** For a vector field
$f : \mathbb{R}^n \to \mathbb{R}^n$ in the coordinates $x_1, \dots, x_n$ of $\mathbb{R}^n$, an edge
from $x_i$ to $x_j$ consists of distinct indices $i$ and $j$ such that the partial derivative
$\partial f_j / \partial x_i$ is $\ge 0$ at every point of $\mathbb{R}^n$ or $\le 0$ at every point,
and is nonzero at some point. The partial derivative $\partial f_j / \partial x_i$ at $x$ is the
derivative at $t = 0$ of $t \mapsto f_j(x + t e_i)$, where $e_i$ is the $i$-th standard basis vector
of $\mathbb{R}^n$, read as $0$ when this function is not differentiable at $0$.

Source: introduced here, for the edges of the labeled graph of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, pp. 8–9, whose rule there is written for every pair $(i, j)$ of indices; that pairs with $i = j$
give no edge follows the ATLAS roadmap page *Degree of monotonicity of a signed network via sign
consistency*. -/
@[ext]
structure InteractionEdge (f : (Fin n → ℝ) → Fin n → ℝ) where
  /-- The index $i$ of the coordinate $x_i$ at which the edge starts. -/
  src : Fin n
  /-- The index $j$ of the coordinate $x_j$ at which the edge ends. -/
  tgt : Fin n
  /-- The two indices are distinct. -/
  ne : src ≠ tgt
  /-- The partial derivative $\partial f_j / \partial x_i$ is $\ge 0$ everywhere or $\le 0$
  everywhere. -/
  constSign : (∀ x, 0 ≤ partialDeriv (fun y => f y tgt) src x) ∨
    (∀ x, partialDeriv (fun y => f y tgt) src x ≤ 0)
  /-- The partial derivative $\partial f_j / \partial x_i$ is nonzero at some point. -/
  exists_ne_zero : ∃ x, partialDeriv (fun y => f y tgt) src x ≠ 0

theorem finite_interactionEdge (f : (Fin n → ℝ) → Fin n → ℝ) : Finite (InteractionEdge f) :=
  Finite.of_injective (fun e : InteractionEdge f => (e.src, e.tgt)) fun _ _ h =>
    InteractionEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance instFintypeInteractionEdge (f : (Fin n → ℝ) → Fin n → ℝ) :
    Fintype (InteractionEdge f) :=
  haveI := finite_interactionEdge f
  Fintype.ofFinite _

open Classical in
/-- **Signed graph of a dynamical system.** For a vector field $f : \mathbb{R}^n \to \mathbb{R}^n$
of the system $\dot x = f(x)$, the signed graph has the coordinates $x_1, \dots, x_n$ as vertices
and, for $i \ne j$, an edge from $x_i$ to $x_j$ when the partial derivative
$\partial f_j / \partial x_i$ is $\ge 0$ everywhere or $\le 0$ everywhere and is nonzero somewhere.
The edge has sign $1$ when $\partial f_j / \partial x_i \ge 0$ everywhere and sign $-1$ when
$\partial f_j / \partial x_i \le 0$ everywhere. Diagonal terms $\partial f_i / \partial x_i$ give no
edge. The partial derivative $\partial f_j / \partial x_i$ at $x$ is the derivative at $t = 0$ of
$t \mapsto f_j(x + t e_i)$, where $e_i$ is the $i$-th standard basis vector of $\mathbb{R}^n$, read
as $0$ when this function is not differentiable at $0$.

Source: introduced here, for the labeled graph of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, pp. 8–9, whose rule there is written for every pair $(i, j)$ of indices; that diagonal terms
give no edge follows the ATLAS roadmap page *Degree of monotonicity of a signed network via sign
consistency*. -/
noncomputable def interactionGraph (f : (Fin n → ℝ) → Fin n → ℝ) :
    LabeledDigraph (Fin n) (InteractionEdge f) ℤˣ where
  src e := e.src
  tgt e := e.tgt
  label e := if ∀ x, 0 ≤ partialDeriv (fun y => f y e.tgt) e.src x then 1 else -1

-- Unfolds the source map of `interactionGraph`.
@[simp]
theorem interactionGraph_src (f : (Fin n → ℝ) → Fin n → ℝ) (e : InteractionEdge f) :
    (interactionGraph f).src e = e.src := by
  simp only [interactionGraph]

-- Unfolds the target map of `interactionGraph`.
@[simp]
theorem interactionGraph_tgt (f : (Fin n → ℝ) → Fin n → ℝ) (e : InteractionEdge f) :
    (interactionGraph f).tgt e = e.tgt := by
  simp only [interactionGraph]

open Classical in
-- Unfolds the sign of an edge of `interactionGraph`.
theorem interactionGraph_label (f : (Fin n → ℝ) → Fin n → ℝ) (e : InteractionEdge f) :
    (interactionGraph f).label e =
      if ∀ x, 0 ≤ partialDeriv (fun y => f y e.tgt) e.src x then 1 else -1 := by
  simp only [interactionGraph]

/-- **Orthant sign condition.** For a vector field $f : \mathbb{R}^n \to \mathbb{R}^n$ and a sign
vector $s \in \{1, -1\}^n$, which names the orthant order $x \preceq_s y \iff s_i x_i \le s_i y_i$
for all $i$, the orthant sign condition requires $s_i s_j \, \partial f_j / \partial x_i (x) \ge 0$
for all indices $i \ne j$ and all $x \in \mathbb{R}^n$. The partial derivative
$\partial f_j / \partial x_i$ at $x$ is the derivative at $t = 0$ of $t \mapsto f_j(x + t e_i)$,
where $e_i$ is the $i$-th standard basis vector of $\mathbb{R}^n$, read as $0$ when this function is
not differentiable at $0$.

Source: introduced here, for the orthant orders of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§III.B, p. 3. -/
def OrthantSignCondition (f : (Fin n → ℝ) → Fin n → ℝ) (s : Fin n → ℤˣ) : Prop :=
  ∀ i j, i ≠ j → ∀ x, 0 ≤ (((s i * s j : ℤˣ) : ℤ) : ℝ) * partialDeriv (fun y => f y j) i x

-- Unfolds `OrthantSignCondition`.
theorem orthantSignCondition_def (f : (Fin n → ℝ) → Fin n → ℝ) (s : Fin n → ℤˣ) :
    OrthantSignCondition f s ↔
      ∀ i j, i ≠ j → ∀ x, 0 ≤ (((s i * s j : ℤˣ) : ℤ) : ℝ) * partialDeriv (fun y => f y j) i x :=
  Iff.rfl

/-- **Monotone system for an orthant order.** For a vector field $f : \mathbb{R}^n \to \mathbb{R}^n$
and a sign vector $s \in \{1, -1\}^n$, write $x \preceq_s y$ when $s_i x_i \le s_i y_i$ for every
index $i$. The system $\dot x = f(x)$ is monotone for $\preceq_s$ when, for every real number $T$
and all curves $x, y : \mathbb{R} \to \mathbb{R}^n$ that solve $\dot x = f(x)$ on $[0, T]$, that is,
have derivative $f(x(t))$ within $[0, T]$ at every $t \in [0, T]$ (a one-sided derivative at the
endpoints), $x(0) \preceq_s y(0)$ implies $x(t) \preceq_s y(t)$ for every $t \in [0, T]$.

Source: introduced here, for Definition 1 and the orthant orders of R. Albert, B. DasGupta,
R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally
efficient measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2
(2011), §III.B, p. 3, where monotonicity is defined through the solutions for all $t \ge 0$ that the
source assumes to exist. -/
def IsOrthantMonotone (f : (Fin n → ℝ) → Fin n → ℝ) (s : Fin n → ℤˣ) : Prop :=
  ∀ (T : ℝ) (x y : ℝ → Fin n → ℝ),
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t)) (Set.Icc 0 T) t) →
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t) →
    (∀ i, ((s i : ℤ) : ℝ) * x 0 i ≤ ((s i : ℤ) : ℝ) * y 0 i) →
      ∀ t ∈ Set.Icc 0 T, ∀ i, ((s i : ℤ) : ℝ) * x t i ≤ ((s i : ℤ) : ℝ) * y t i

-- Unfolds `IsOrthantMonotone`.
theorem isOrthantMonotone_def (f : (Fin n → ℝ) → Fin n → ℝ) (s : Fin n → ℤˣ) :
    IsOrthantMonotone f s ↔ ∀ (T : ℝ) (x y : ℝ → Fin n → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t) →
      (∀ i, ((s i : ℤ) : ℝ) * x 0 i ≤ ((s i : ℤ) : ℝ) * y 0 i) →
        ∀ t ∈ Set.Icc 0 T, ∀ i, ((s i : ℤ) : ℝ) * x t i ≤ ((s i : ℤ) : ℝ) * y t i :=
  Iff.rfl

theorem interactionGraph_src_ne_tgt (f : (Fin n → ℝ) → Fin n → ℝ) (e : InteractionEdge f) :
    (interactionGraph f).src e ≠ (interactionGraph f).tgt e := by
  simpa using e.ne

-- When each `∂fⱼ/∂xᵢ` with `i ≠ j` has a constant sign, the orthant sign condition of `s` says
-- that `s` makes every edge of the signed graph consistent.
theorem orthantSignCondition_iff {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ i j, i ≠ j → (∀ x, 0 ≤ partialDeriv (fun y => f y j) i x) ∨
      (∀ x, partialDeriv (fun y => f y j) i x ≤ 0)) (s : Fin n → ℤˣ) :
    OrthantSignCondition f s ↔ ∀ e, (interactionGraph f).label e =
      s ((interactionGraph f).src e) * s ((interactionGraph f).tgt e) := by
  constructor
  · rintro hs ⟨i, j, hij, hsign, x₀, hx₀⟩
    simp only [interactionGraph]
    have h := hs i j hij x₀
    split_ifs with hpos
    · have hd : 0 < partialDeriv (fun y => f y j) i x₀ := lt_of_le_of_ne (hpos x₀) (Ne.symm hx₀)
      rcases Int.units_eq_one_or (s i * s j) with hu | hu
      · exact hu.symm
      · rw [hu] at h
        norm_num at h
        linarith
    · have hneg : ∀ x, partialDeriv (fun y => f y j) i x ≤ 0 := hsign.resolve_left hpos
      have hd : partialDeriv (fun y => f y j) i x₀ < 0 := lt_of_le_of_ne (hneg x₀) hx₀
      rcases Int.units_eq_one_or (s i * s j) with hu | hu
      · rw [hu] at h
        norm_num at h
        linarith
      · exact hu.symm
  · intro hs i j hij x
    by_cases hzero : ∀ x, partialDeriv (fun y => f y j) i x = 0
    · rw [hzero x, mul_zero]
    obtain ⟨x₀, hx₀⟩ := not_forall.1 hzero
    have he := hs ⟨i, j, hij, hf i j hij, x₀, hx₀⟩
    simp only [interactionGraph] at he
    split_ifs at he with hpos
    · rw [← he]
      simpa using hpos x
    · have hneg : ∀ x, partialDeriv (fun y => f y j) i x ≤ 0 := (hf i j hij).resolve_left hpos
      rw [← he]
      simpa using hneg x

/-- **Orthant sign conditions and closed undirected chains.** Let
$f : \mathbb{R}^n \to \mathbb{R}^n$ be a vector field such that, for all indices $i \ne j$, the
partial derivative $\partial f_j / \partial x_i$ is $\ge 0$ everywhere or $\le 0$ everywhere. Then
some sign vector $s \in \{1, -1\}^n$ satisfies $s_i s_j \, \partial f_j / \partial x_i \ge 0$
everywhere for all $i \ne j$ if and only if every closed undirected chain of the signed graph of $f$
has parity $1$. The signed graph of $f$ has the coordinates $x_1, \dots, x_n$ as vertices and, for
$i \ne j$, an edge $x_i \to x_j$ of sign $1$ (respectively $-1$) when $\partial f_j / \partial x_i$
is $\ge 0$ (respectively $\le 0$) everywhere and nonzero somewhere; diagonal terms give no edge. A
closed undirected chain follows edges in either direction, from a vertex back to itself, and its
parity is the product of the signs of the edges it traverses, counted with multiplicity. The partial
derivative $\partial f_j / \partial x_i$ at $x$ is the derivative at $t = 0$ of
$t \mapsto f_j(x + t e_i)$, where $e_i$ is the $i$-th standard basis vector of $\mathbb{R}^n$, read
as $0$ when this function is not differentiable at $0$.

Source: derived here. -/
theorem exists_orthantSignCondition_iff_isBalanced {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ i j, i ≠ j → (∀ x, 0 ≤ partialDeriv (fun y => f y j) i x) ∨
      (∀ x, partialDeriv (fun y => f y j) i x ≤ 0)) :
    (∃ s, OrthantSignCondition f s) ↔ (interactionGraph f).IsBalanced := by
  rw [LabeledDigraph.isBalanced_iff_isSignConsistent, LabeledDigraph.isSignConsistent_iff]
  exact exists_congr fun s => orthantSignCondition_iff hf s

private theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private theorem abs_sign (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private theorem sign_cast_mul (u v : ℤˣ) :
    (((u * v : ℤˣ) : ℤ) : ℝ) = ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) := by
  push_cast
  rfl

-- In a system that is monotone for the orthant order of `s` and continuously differentiable near
-- `p`, the orthant sign condition of `s` holds at `p`.
theorem orthantSign_at_of_isOrthantMonotone {f : (Fin n → ℝ) → Fin n → ℝ} {s : Fin n → ℤˣ}
    (hmono : IsOrthantMonotone f s) {p : Fin n → ℝ} (hp : ContDiffAt ℝ 1 f p) {i j : Fin n}
    (hij : i ≠ j) :
    0 ≤ (((s i * s j : ℤˣ) : ℤ) : ℝ) * partialDeriv (fun y => f y j) i p := by
  set σi : ℝ := ((s i : ℤ) : ℝ) with hσi_def
  set σj : ℝ := ((s j : ℤ) : ℝ) with hσj_def
  have hσi : σi * σi = 1 := sign_mul_self (s i)
  set e : Fin n → ℝ := Pi.single i 1 with he_def
  obtain ⟨r, hr, ε, hε, H⟩ :=
    hp.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt (0 : ℝ)
  obtain ⟨α, hα0, hα⟩ := H p (Metric.mem_closedBall_self hr.le)
  have key : ∀ h : ℝ, 0 < h → h ≤ r → 0 ≤ σj * (f (p + (h * σi) • e) j - f p j) := by
    intro h hh hhr
    have hq : p + (h * σi) • e ∈ Metric.closedBall p r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_sign, mul_one, abs_of_pos hh, he_def, Pi.norm_single,
        norm_one, mul_one]
      exact hhr
    obtain ⟨β, hβ0, hβ⟩ := H _ hq
    have hT : (0 : ℝ) < ε / 2 := by positivity
    have sol : ∀ γ : ℝ → Fin n → ℝ,
        (∀ t ∈ Set.Ioo (0 - ε) (0 + ε), HasDerivAt γ (f (γ t)) t) →
        ∀ t ∈ Set.Icc 0 (ε / 2), HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 (ε / 2)) t :=
      fun γ hγ t ht => (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
    have hinit : ∀ k, ((s k : ℤ) : ℝ) * α 0 k ≤ ((s k : ℤ) : ℝ) * β 0 k := by
      intro k
      rw [hα0, hβ0]
      by_cases hk : k = i
      · subst hk
        simp only [he_def, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        nlinarith [hσi]
      · simp [he_def, hk]
    have hmon := hmono (ε / 2) α β (sol α hα) (sol β hβ) hinit
    have h0mem : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
    have hαd : HasDerivAt (fun t => α t j) (f (α 0) j) 0 := hasDerivAt_pi.1 (hα 0 h0mem) j
    have hβd : HasDerivAt (fun t => β t j) (f (β 0) j) 0 := hasDerivAt_pi.1 (hβ 0 h0mem) j
    have hφ := (hβd.sub hαd).const_mul σj
    rw [hα0, hβ0] at hφ
    refine ge_of_tendsto hφ.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have h1 := hmon t ⟨ht.1.le, ht.2.le⟩ j
    have h0 : σj * (β 0 j - α 0 j) = 0 := by
      rw [hα0, hβ0]
      simp [he_def, Ne.symm hij]
    simp only [zero_add, smul_eq_mul, Pi.sub_apply]
    rw [h0, sub_zero]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) (by rw [mul_sub]; linarith)
  have hdf : DifferentiableAt ℝ (fun y => f y j) p :=
    differentiableAt_pi.1 (hp.differentiableAt one_ne_zero) j
  have hline : HasDerivAt (fun h : ℝ => p + (h * σi) • e) (σi • e) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const σi).smul_const e).const_add p
    simpa using this
  have hG : HasDerivAt (fun h : ℝ => σj * f (p + (h * σi) • e) j)
      (σj * fderiv ℝ (fun y => f y j) p (σi • e)) 0 := by
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact hcomp.const_mul σj
  have hpd : fderiv ℝ (fun y => f y j) p (σi • e) = σi * partialDeriv (fun y => f y j) i p := by
    rw [map_smul, partialDeriv_eq_fderiv_apply _ _ _ hdf, smul_eq_mul]
  rw [hpd] at hG
  have hpos : 0 ≤ σj * (σi * partialDeriv (fun y => f y j) i p) := by
    refine ge_of_tendsto hG.tendsto_slope_zero_right ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with h hh
    simp only [zero_add, smul_eq_mul, zero_mul, zero_smul, add_zero]
    rw [← mul_sub]
    exact mul_nonneg (inv_nonneg.2 hh.1.le) (key h hh.1 hh.2)
  rw [sign_cast_mul]
  linarith [hpos, show σj * (σi * partialDeriv (fun y => f y j) i p) =
    σi * σj * partialDeriv (fun y => f y j) i p by ring]

-- `mixPt`, `mixPt_succ`, `norm_mixPt_le` and the telescoping in `sub_eq_sum_slopeAlong` follow the
-- private helpers `truncCoord`, `truncCoord_zero`, `truncCoord_n`, `truncCoord_succ` and
-- `norm_truncCoord_le` of `MathlibExt.Analysis.Calculus.ContinuousPartialsContDiff`, with
-- `mixPt a b k = a + truncCoord k (b - a)`.
-- The point whose coordinates of index less than `k` are those of `b`, the others those of `a`.
private def mixPt (a b : Fin n → ℝ) (k : ℕ) : Fin n → ℝ := fun j => if (j : ℕ) < k then b j else a j

private theorem mixPt_succ (a b : Fin n → ℝ) (k : Fin n) :
    mixPt a b ((k : ℕ) + 1) = mixPt a b k + (b k - a k) • Pi.single k (1 : ℝ) := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [mixPt]
  · have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    have hlt : ((j : ℕ) < k + 1 ↔ (j : ℕ) < k) := by omega
    simp [mixPt, hj, hlt]

private theorem norm_mixPt_le {a b : Fin n → ℝ} {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R)
    (hb : ‖b‖ ≤ R) (k : ℕ) : ‖mixPt a b k‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun j => ?_
  simp only [mixPt]
  split_ifs
  · exact (norm_le_pi_norm b j).trans hb
  · exact (norm_le_pi_norm a j).trans ha

-- The slope of `f i` along the coordinate `k`, from `mixPt a b k` to `mixPt a b (k + 1)`.
private noncomputable def slopeAlong (f : (Fin n → ℝ) → Fin n → ℝ) (a b : Fin n → ℝ)
    (i k : Fin n) : ℝ :=
  if a k = b k then 0 else (f (mixPt a b ((k : ℕ) + 1)) i - f (mixPt a b k) i) / (b k - a k)

private theorem slopeAlong_mul (f : (Fin n → ℝ) → Fin n → ℝ) (a b : Fin n → ℝ) (i k : Fin n) :
    slopeAlong f a b i k * (b k - a k) = f (mixPt a b ((k : ℕ) + 1)) i - f (mixPt a b k) i := by
  unfold slopeAlong
  split_ifs with h
  · rw [mixPt_succ, h, sub_self, zero_smul, add_zero, sub_self, zero_mul]
  · exact div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm h))

private theorem sub_eq_sum_slopeAlong (f : (Fin n → ℝ) → Fin n → ℝ) (a b : Fin n → ℝ)
    (i : Fin n) : f b i - f a i = ∑ k, slopeAlong f a b i k * (b k - a k) := by
  simp_rw [slopeAlong_mul]
  have h1 := Fin.sum_univ_eq_sum_range (fun k => f (mixPt a b (k + 1)) i - f (mixPt a b k) i) n
  have h2 := Finset.sum_range_sub (fun k => f (mixPt a b k) i) n
  have hb : mixPt a b n = b := funext fun j => by simp [mixPt, j.isLt]
  have ha : mixPt a b 0 = a := funext fun j => by simp [mixPt]
  beta_reduce at h1 h2
  rw [h1, h2, hb, ha]

private theorem slopeAlong_sign_nonneg {f : (Fin n → ℝ) → Fin n → ℝ} {s : Fin n → ℤˣ}
    (hf : Differentiable ℝ f) (hs : OrthantSignCondition f s) (a b : Fin n → ℝ) {i k : Fin n}
    (hik : i ≠ k) : 0 ≤ ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) * slopeAlong f a b i k := by
  have hdiff : ∀ w, DifferentiableAt ℝ (fun y => f y i) w := fun w => differentiableAt_pi.1 (hf w) i
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => mixPt a b k + r • Pi.single k (1 : ℝ))
      (Pi.single k (1 : ℝ)) r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const (Pi.single k (1 : ℝ))).const_add (mixPt a b k)
  have hg : ∀ r : ℝ, HasDerivAt
      (fun r : ℝ => ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) * f (mixPt a b k + r • Pi.single k (1 : ℝ)) i)
      (((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) *
        partialDeriv (fun y => f y i) k (mixPt a b k + r • Pi.single k (1 : ℝ))) r := by
    intro r
    have := ((hdiff _).hasFDerivAt.comp_hasDerivAt r (hline r)).const_mul
      (((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ))
    rwa [← partialDeriv_eq_fderiv_apply _ _ _ (hdiff _)] at this
  have hmono : Monotone
      (fun r : ℝ => ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) *
        f (mixPt a b k + r • Pi.single k (1 : ℝ)) i) := by
    refine monotone_of_deriv_nonneg (fun r => (hg r).differentiableAt) fun r => ?_
    rw [(hg r).deriv]
    have := hs k i (Ne.symm hik) (mixPt a b k + r • Pi.single k (1 : ℝ))
    rw [sign_cast_mul] at this
    linarith
  unfold slopeAlong
  split_ifs with h
  · simp
  · have hstep : ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) *
          f (mixPt a b k + (b k - a k) • Pi.single k (1 : ℝ)) i -
        ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) * f (mixPt a b k + (0 : ℝ) • Pi.single k (1 : ℝ)) i =
        ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) *
          (f (mixPt a b ((k : ℕ) + 1)) i - f (mixPt a b k) i) := by
      rw [mixPt_succ, zero_smul, add_zero]
      ring
    rw [mul_div_assoc', ← hstep]
    rcases lt_or_gt_of_ne (sub_ne_zero.2 (Ne.symm h)) with hneg | hpos
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono hneg.le)) hneg.le
    · exact div_nonneg (sub_nonneg.2 (hmono hpos.le)) hpos.le

private theorem abs_slopeAlong_le {f : (Fin n → ℝ) → Fin n → ℝ} (hf : Differentiable ℝ f)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hbound : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) R, ‖fderiv ℝ f z‖ ≤ L)
    {a b : Fin n → ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (i k : Fin n) :
    |slopeAlong f a b i k| ≤ L := by
  unfold slopeAlong
  split_ifs with h
  · simpa using hL
  · have hΔ : 0 < |b k - a k| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
    rw [abs_div, div_le_iff₀ hΔ]
    have hmem : ∀ m : ℕ, mixPt a b m ∈ Metric.closedBall (0 : Fin n → ℝ) R := fun m => by
      rw [mem_closedBall_zero_iff]
      exact norm_mixPt_le hR ha hb m
    have hmvt := (convex_closedBall (0 : Fin n → ℝ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf z) hbound (hmem k) (hmem ((k : ℕ) + 1))
    have hcomp : |f (mixPt a b ((k : ℕ) + 1)) i - f (mixPt a b k) i| ≤
        ‖f (mixPt a b ((k : ℕ) + 1)) - f (mixPt a b k)‖ := by
      have := norm_le_pi_norm (f (mixPt a b ((k : ℕ) + 1)) - f (mixPt a b k)) i
      simpa [Real.norm_eq_abs] using this
    have hstep : ‖mixPt a b ((k : ℕ) + 1) - mixPt a b k‖ = |b k - a k| := by
      rw [mixPt_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one,
        mul_one]
    calc |f (mixPt a b ((k : ℕ) + 1)) i - f (mixPt a b k) i|
        ≤ ‖f (mixPt a b ((k : ℕ) + 1)) - f (mixPt a b k)‖ := hcomp
      _ ≤ L * ‖mixPt a b ((k : ℕ) + 1) - mixPt a b k‖ := hmvt
      _ ≤ L * |b k - a k| := mul_le_mul_of_nonneg_left hstep.le hL

private theorem orthant_le_of_signCondition {f : (Fin n → ℝ) → Fin n → ℝ} {s : Fin n → ℤˣ}
    (hf : ContDiff ℝ 1 f) (hs : OrthantSignCondition f s) {b : ℝ} {x y : ℝ → Fin n → ℝ}
    (hxc : ContinuousOn x (Set.Icc 0 b)) (hyc : ContinuousOn y (Set.Icc 0 b))
    (hxd : ∀ t ∈ Set.Ioc 0 b, HasDerivAt x (f (x t)) t)
    (hyd : ∀ t ∈ Set.Ioc 0 b, HasDerivAt y (f (y t)) t)
    (h0 : ∀ k, ((s k : ℤ) : ℝ) * x 0 k ≤ ((s k : ℤ) : ℝ) * y 0 k) :
    ∀ t ∈ Set.Icc 0 b, ∀ k, ((s k : ℤ) : ℝ) * x t k ≤ ((s k : ℤ) : ℝ) * y t k := by
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  have hR : 0 ≤ max (max Rx Ry) 0 := le_max_right _ _
  obtain ⟨L₀, hL₀⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) (max (max Rx Ry) 0)).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  have hL : 0 ≤ max L₀ 0 := le_max_right _ _
  have hbound : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) (max (max Rx Ry) 0),
      ‖fderiv ℝ f z‖ ≤ max L₀ 0 := fun z hz => (hL₀ z hz).trans (le_max_left _ _)
  have hxR : ∀ t ∈ Set.Icc 0 b, ‖x t‖ ≤ max (max Rx Ry) 0 := fun t ht =>
    (hRx t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hyR : ∀ t ∈ Set.Icc 0 b, ‖y t‖ ≤ max (max Rx Ry) 0 := fun t ht =>
    (hRy t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hσσ : ∀ k, ((s k : ℤ) : ℝ) * ((s k : ℤ) : ℝ) = 1 := fun k => sign_mul_self (s k)
  have key := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := b) (C := n * max L₀ 0)
    (fun t => Matrix.of fun i k => ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) * slopeAlong f (x t) (y t) i k)
    (fun t k => ((s k : ℤ) : ℝ) * (y t k - x t k))
    (fun t k => ((s k : ℤ) : ℝ) * (f (y t) k - f (x t) k))
    (fun k => continuousOn_const.mul (((continuous_apply k).comp_continuousOn hyc).sub
      ((continuous_apply k).comp_continuousOn hxc)))
    (fun t ht k => ((hasDerivAt_pi.1 (hyd t ht) k).sub (hasDerivAt_pi.1 (hxd t ht) k)).const_mul _)
    (fun k => by
      have := h0 k
      simp only [Pi.zero_apply]
      rw [mul_sub]
      linarith)
    (fun t _ => le_of_eq (by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [sub_eq_sum_slopeAlong f (x t) (y t) i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (((s i : ℤ) : ℝ) * slopeAlong f (x t) (y t) i k * (y t k - x t k)) *
        hσσ k))
    (fun t _ i k hik => by
      simp only [Matrix.of_apply]
      exact slopeAlong_sign_nonneg hdf hs _ _ hik)
    (fun t ht i => by
      calc ∑ k, (Matrix.of fun i k => ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) *
              slopeAlong f (x t) (y t) i k) i k
          ≤ ∑ _k : Fin n, max L₀ 0 := Finset.sum_le_sum fun k _ => by
            simp only [Matrix.of_apply]
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_sign, abs_sign, one_mul, one_mul]
            exact abs_slopeAlong_le hdf hR hL hbound (hxR t (Set.Ioc_subset_Icc_self ht))
              (hyR t (Set.Ioc_subset_Icc_self ht)) i k
        _ = n * max L₀ 0 := by simp)
  intro t ht k
  have := key t ht k
  simp only [Pi.zero_apply] at this
  rw [mul_sub] at this
  linarith

-- A continuously differentiable system satisfying the orthant sign condition of `s` is monotone
-- for the orthant order of `s`.
theorem isOrthantMonotone_of_orthantSignCondition {f : (Fin n → ℝ) → Fin n → ℝ} {s : Fin n → ℤˣ}
    (hf : ContDiff ℝ 1 f) (hs : OrthantSignCondition f s) : IsOrthantMonotone f s := by
  intro T x y hx hy h0 t ht k
  have hxc : ContinuousOn x (Set.Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hyc : ContinuousOn y (Set.Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hb : ∀ b, b < T → ∀ t ∈ Set.Icc 0 b, ∀ k,
      ((s k : ℤ) : ℝ) * x t k ≤ ((s k : ℤ) : ℝ) * y t k := fun b hbT =>
    orthant_le_of_signCondition hf hs (hxc.mono (Set.Icc_subset_Icc_right hbT.le))
      (hyc.mono (Set.Icc_subset_Icc_right hbT.le))
      (fun t ht => (hx t ⟨ht.1.le, ht.2.trans hbT.le⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_lt hbT)))
      (fun t ht => (hy t ⟨ht.1.le, ht.2.trans hbT.le⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_lt hbT))) h0
  by_cases htT : t < T
  · exact hb t htT t ⟨ht.1, le_rfl⟩ k
  have htT' : t = T := le_antisymm ht.2 (not_lt.1 htT)
  subst htT'
  rcases eq_or_lt_of_le ht.1 with h00 | htpos
  · subst h00
    exact h0 k
  · have hcont : ContinuousWithinAt
        (fun r => ((s k : ℤ) : ℝ) * y r k - ((s k : ℤ) : ℝ) * x r k) (Set.Icc 0 t) t :=
      ((continuousWithinAt_const.mul (((continuous_apply k).continuousAt).comp_continuousWithinAt
        (hyc t ht))).sub (continuousWithinAt_const.mul
          (((continuous_apply k).continuousAt).comp_continuousWithinAt (hxc t ht))))
    have hlim : Filter.Tendsto (fun r => ((s k : ℤ) : ℝ) * y r k - ((s k : ℤ) : ℝ) * x r k)
        (nhdsWithin t (Set.Iio t)) (nhds (((s k : ℤ) : ℝ) * y t k - ((s k : ℤ) : ℝ) * x t k)) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT htpos]
      exact (hcont.mono Set.Ico_subset_Icc_self).tendsto
    have hge : 0 ≤ ((s k : ℤ) : ℝ) * y t k - ((s k : ℤ) : ℝ) * x t k := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT htpos] with r hr
      have := hb r hr.2 r ⟨hr.1.le, le_rfl⟩ k
      linarith
    linarith

/-- **Orthant monotonicity and the signs of the partial derivatives.** Let
$f : \mathbb{R}^n \to \mathbb{R}^n$ be a continuously differentiable vector field and
$s \in \{1, -1\}^n$ a sign vector, and write $x \preceq_s y$ when $s_i x_i \le s_i y_i$ for every
index $i$. The system $\dot x = f(x)$ is monotone for $\preceq_s$, that is, for every real $T$, any
two curves $x, y : \mathbb{R} \to \mathbb{R}^n$ solving $\dot x = f(x)$ on $[0, T]$ (with derivative
$f(x(t))$ within $[0, T]$ at each $t \in [0, T]$) and satisfying $x(0) \preceq_s y(0)$ satisfy
$x(t) \preceq_s y(t)$ for all $t \in [0, T]$, if and only if
$s_i s_j \, \partial f_j / \partial x_i \ge 0$ everywhere for all indices $i \ne j$, where
$\partial f_j / \partial x_i$ is the partial derivative of the $j$-th component of $f$ in the $i$-th
coordinate.

Source: derived here. -/
theorem isOrthantMonotone_iff_orthantSignCondition {f : (Fin n → ℝ) → Fin n → ℝ}
    {s : Fin n → ℤˣ} (hf : ContDiff ℝ 1 f) :
    IsOrthantMonotone f s ↔ OrthantSignCondition f s :=
  ⟨fun h _ _ hij _ => orthantSign_at_of_isOrthantMonotone h hf.contDiffAt hij,
    isOrthantMonotone_of_orthantSignCondition hf⟩


/-- **Monotonicity criterion for a dynamical system.** Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be a
continuously differentiable vector field such that, for all indices $i \ne j$, the partial
derivative $\partial f_j / \partial x_i$ is $\ge 0$ everywhere or $\le 0$ everywhere. The system
$\dot x = f(x)$ is monotone for the orthant order $\preceq_s$ of some sign vector
$s \in \{1, -1\}^n$, where $x \preceq_s y$ means $s_i x_i \le s_i y_i$ for every $i$: for every real
$T$, any two curves $x, y : \mathbb{R} \to \mathbb{R}^n$ solving $\dot x = f(x)$ on $[0, T]$ (with
derivative $f(x(t))$ within $[0, T]$ at each $t \in [0, T]$) and satisfying $x(0) \preceq_s y(0)$
satisfy $x(t) \preceq_s y(t)$ for all $t \in [0, T]$, if and only if every closed undirected chain
of the signed graph of $f$ has parity $1$. The signed graph of $f$ has the coordinates
$x_1, \dots, x_n$ as vertices and, for $i \ne j$, an edge $x_i \to x_j$ of sign $1$ (respectively
$-1$) when $\partial f_j / \partial x_i$ is $\ge 0$ (respectively $\le 0$) everywhere and nonzero
somewhere; diagonal terms give no edge. A closed undirected chain follows edges in either direction,
from a vertex back to itself, and its parity is the product of the signs of the edges it traverses,
counted with multiplicity. Continuous differentiability of $f$, which the page cited below does not
state, is assumed in line with the source's standing assumption of differentiable $f_i$ with
solutions defined for $t \ge 0$ (§III.B, p. 3).

Source: the ATLAS roadmap page *Degree of monotonicity of a signed network via sign consistency*;
Lemma 2 of R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
E. Sontag, *A new computationally efficient measure of topological redundancy of biological and
social networks*, arXiv:1108.6113v2 (2011), §V, p. 9, states the criterion for the source's graph,
whose rule there is written for every pair $(i, j)$ of indices. -/
theorem exists_isOrthantMonotone_iff_isBalanced {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 1 f) (hsign : ∀ i j, i ≠ j → (∀ x, 0 ≤ partialDeriv (fun y => f y j) i x) ∨
      (∀ x, partialDeriv (fun y => f y j) i x ≤ 0)) :
    (∃ s, IsOrthantMonotone f s) ↔ (interactionGraph f).IsBalanced := by
  rw [← exists_orthantSignCondition_iff_isBalanced hsign]
  exact exists_congr fun s => isOrthantMonotone_iff_orthantSignCondition hf

/-- **Monotone systems have no negative feedback loop and no incoherent feed-forward loop.** Let
$f : \mathbb{R}^n \to \mathbb{R}^n$ be a continuously differentiable vector field such that, for all
indices $i \ne j$, the partial derivative $\partial f_j / \partial x_i$ is $\ge 0$ everywhere or
$\le 0$ everywhere, and let the system $\dot x = f(x)$ be monotone for the orthant order $\preceq_s$
of a sign vector $s \in \{1, -1\}^n$, where $x \preceq_s y$ means $s_i x_i \le s_i y_i$ for every
$i$: for every real $T$, any two curves $x, y : \mathbb{R} \to \mathbb{R}^n$ solving $\dot x = f(x)$
on $[0, T]$ (with derivative $f(x(t))$ within $[0, T]$ at each $t \in [0, T]$) and satisfying
$x(0) \preceq_s y(0)$ satisfy $x(t) \preceq_s y(t)$ for all $t \in [0, T]$. Then in the signed graph
of $f$ no closed directed chain has parity $-1$, and any two directed chains with the same ends have
the same parity. The signed graph of $f$ has the coordinates $x_1, \dots, x_n$ as vertices and, for
$i \ne j$, an edge $x_i \to x_j$ of sign $1$ (respectively $-1$) when $\partial f_j / \partial x_i$
is $\ge 0$ (respectively $\le 0$) everywhere and nonzero somewhere; diagonal terms give no edge. A
directed chain traverses each of its edges from its source to its target, a closed one returns to
its starting vertex, and the parity of a chain is the product of the signs of the edges it
traverses. Continuous differentiability of $f$, which the ATLAS roadmap page *Degree of monotonicity
of a signed network via sign consistency* does not state for this consequence, is assumed in line
with the source's standing assumption of differentiable $f_i$ with solutions defined for $t \ge 0$
(§III.B, p. 3).

Source: R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
E. Sontag, *A new computationally efficient measure of topological redundancy of biological and
social networks*, arXiv:1108.6113v2 (2011), §V, p. 9, where these two consequences of Lemma 2 are
stated for the systems of §III.B. -/
theorem noNegativeLoop_noIncoherentFeedForward_of_isOrthantMonotone {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 1 f) (hsign : ∀ i j, i ≠ j → (∀ x, 0 ≤ partialDeriv (fun y => f y j) i x) ∨
      (∀ x, partialDeriv (fun y => f y j) i x ≤ 0)) {s : Fin n → ℤˣ}
    (hmono : IsOrthantMonotone f s) :
    (∀ v, ¬ ∃ c : (interactionGraph f).Chain v v, c.IsDirected ∧ c.parity = -1) ∧
    (∀ (u v : Fin n) (p q : (interactionGraph f).Chain u v), p.IsDirected → q.IsDirected →
      p.parity = q.parity) := by
  have hb := (exists_isOrthantMonotone_iff_isBalanced hf hsign).1 ⟨s, hmono⟩
  exact ⟨fun v => hb.not_exists_isDirected_parity_eq_neg_one v,
    fun _ _ p q _ _ => hb.parity_eq p q⟩

/-- **Degree of monotonicity of a dynamical system.** Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be a
vector field whose signed graph $G = (V, E, w)$ has at least one edge; $G$ has the coordinates as
vertices and an edge $x_i \to x_j$, for $i \ne j$, of sign $1$ or $-1$ when
$\partial f_j / \partial x_i$ is $\ge 0$ or $\le 0$ everywhere and nonzero somewhere. Then the
degree of monotonicity $\mathsf{M} = |F| / |E|$ of $G$, where $|F|$ is the largest number of edges
$e$ from $u$ to $v$ with $w(e) = L(u) L(v)$ for a vertex labeling $L : V \to \{1, -1\}$, is defined
and satisfies $0 < \mathsf{M} \le 1$. The partial derivative $\partial f_j / \partial x_i$ at $x$ is
the derivative at $t = 0$ of $t \mapsto f_j(x + t e_i)$, where $e_i$ is the $i$-th standard basis
vector of $\mathbb{R}^n$, read as $0$ when this function is not differentiable at $0$.

Source: the ATLAS roadmap page *Degree of monotonicity of a signed network via sign consistency*. -/
theorem degreeOfMonotonicity_interactionGraph_mem_Ioc (f : (Fin n → ℝ) → Fin n → ℝ)
    [Nonempty (InteractionEdge f)] :
    ∃ q, (interactionGraph f).degreeOfMonotonicity = some q ∧ q ∈ Set.Ioc 0 1 :=
  ⟨_, LabeledDigraph.degreeOfMonotonicity_eq_some,
    LabeledDigraph.degreeOfMonotonicity_pos (interactionGraph_src_ne_tgt f)
      LabeledDigraph.degreeOfMonotonicity_eq_some,
    LabeledDigraph.degreeOfMonotonicity_le_one LabeledDigraph.degreeOfMonotonicity_eq_some⟩

/-- **Degree of monotonicity one and orthant sign conditions.** Let
$f : \mathbb{R}^n \to \mathbb{R}^n$ be a vector field such that, for all indices $i \ne j$, the
partial derivative $\partial f_j / \partial x_i$ is $\ge 0$ everywhere or $\le 0$ everywhere, and
whose signed graph has at least one edge; the signed graph has an edge $x_i \to x_j$, for $i \ne j$,
of sign $w = 1$ or $w = -1$ when $\partial f_j / \partial x_i$ is $\ge 0$ or $\le 0$ everywhere and
nonzero somewhere. Then its degree of monotonicity $\mathsf{M} = |F| / |E|$, where $|E|$ is the
number of edges and $|F|$ the largest number of edges $x_i \to x_j$ with $w = L(x_i) L(x_j)$ for a
vertex labeling $L$ with values in $\{1, -1\}$, equals $1$ if and only if some sign vector
$s \in \{1, -1\}^n$ satisfies $s_i s_j \, \partial f_j / \partial x_i \ge 0$ everywhere for all
$i \ne j$. The partial derivative $\partial f_j / \partial x_i$ at $x$ is the derivative at $t = 0$
of $t \mapsto f_j(x + t e_i)$, where $e_i$ is the $i$-th standard basis vector of $\mathbb{R}^n$,
read as $0$ when this function is not differentiable at $0$.

Source: the ATLAS roadmap page *Degree of monotonicity of a signed network via sign consistency*. -/
theorem degreeOfMonotonicity_interactionGraph_eq_one_iff {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ i j, i ≠ j → (∀ x, 0 ≤ partialDeriv (fun y => f y j) i x) ∨
      (∀ x, partialDeriv (fun y => f y j) i x ≤ 0)) [Nonempty (InteractionEdge f)] :
    (interactionGraph f).degreeOfMonotonicity = some 1 ↔ ∃ s, OrthantSignCondition f s := by
  rw [LabeledDigraph.degreeOfMonotonicity_eq_one_iff,
    exists_orthantSignCondition_iff_isBalanced hf]

/-- **Testosterone model.** For real parameters $A, K, b_1, b_2, b_3, c_1, c_2$, the vector field
$f : \mathbb{R}^3 \to \mathbb{R}^3$ of the system $\dot x_1 = A / (K + x_3) - b_1 x_1$,
$\dot x_2 = c_1 x_1 - b_2 x_2$, $\dot x_3 = c_2 x_2 - b_3 x_3$, where the coordinates
$x_1, x_2, x_3$ have the indices $0, 1, 2$ and the quotient $A / (K + x_3)$ is read as $0$ when
$K + x_3 = 0$.

Source: introduced here, for the model of testosterone dynamics (5) of R. Albert, B. DasGupta,
R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally
efficient measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2
(2011), §V, p. 9; the reading of $A / (K + x_3)$ as $0$ when $K + x_3 = 0$ is added here. -/
noncomputable def testosteroneField (A K b₁ b₂ b₃ c₁ c₂ : ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun x => ![A / (K + x 2) - b₁ * x 0, c₁ * x 0 - b₂ * x 1, c₂ * x 1 - b₃ * x 2]

-- Unfolds `testosteroneField`.
theorem testosteroneField_apply (A K b₁ b₂ b₃ c₁ c₂ : ℝ) (x : Fin 3 → ℝ) :
    testosteroneField A K b₁ b₂ b₃ c₁ c₂ x =
      ![A / (K + x 2) - b₁ * x 0, c₁ * x 0 - b₂ * x 1, c₂ * x 1 - b₃ * x 2] := by
  rw [testosteroneField]

section Testosterone

variable {A K b₁ b₂ b₃ c₁ c₂ : ℝ}

private theorem partialDeriv_testosterone_one_zero (x : Fin 3 → ℝ) :
    partialDeriv (fun y => testosteroneField A K b₁ b₂ b₃ c₁ c₂ y 1) 0 x = c₁ := by
  rw [partialDeriv_spec]
  have : (fun t : ℝ => testosteroneField A K b₁ b₂ b₃ c₁ c₂ (x + t • Pi.single 0 (1 : ℝ)) 1) =
      fun t => c₁ * t + (c₁ * x 0 - b₂ * x 1) := by
    funext t
    simp [testosteroneField]
    ring
  rw [this]
  exact ((hasDerivAt_id 0).const_mul c₁ |>.add_const _).deriv.trans (by simp)

private theorem partialDeriv_testosterone_two_one (x : Fin 3 → ℝ) :
    partialDeriv (fun y => testosteroneField A K b₁ b₂ b₃ c₁ c₂ y 2) 1 x = c₂ := by
  rw [partialDeriv_spec]
  have : (fun t : ℝ => testosteroneField A K b₁ b₂ b₃ c₁ c₂ (x + t • Pi.single 1 (1 : ℝ)) 2) =
      fun t => c₂ * t + (c₂ * x 1 - b₃ * x 2) := by
    funext t
    simp [testosteroneField]
    ring
  rw [this]
  exact ((hasDerivAt_id 0).const_mul c₂ |>.add_const _).deriv.trans (by simp)

private theorem partialDeriv_testosterone_zero_two (x : Fin 3 → ℝ) :
    partialDeriv (fun y => testosteroneField A K b₁ b₂ b₃ c₁ c₂ y 0) 2 x =
      -(A / (K + x 2) ^ 2) := by
  rw [partialDeriv_spec]
  have hfun : (fun t : ℝ => testosteroneField A K b₁ b₂ b₃ c₁ c₂ (x + t • Pi.single 2 (1 : ℝ)) 0) =
      fun t => A * (K + x 2 + t)⁻¹ - b₁ * x 0 := by
    funext t
    have h2 : (x + t • (Pi.single 2 1 : Fin 3 → ℝ)) 2 = x 2 + t := by simp
    have h0 : (x + t • (Pi.single 2 1 : Fin 3 → ℝ)) 0 = x 0 := by simp
    simp only [testosteroneField, Matrix.cons_val_zero, h2, h0, div_eq_mul_inv, add_assoc]
  have hinv : deriv (fun t : ℝ => (K + x 2 + t)⁻¹) 0 = -((K + x 2) ^ 2)⁻¹ := by
    have h := deriv_comp_const_add (fun u : ℝ => u⁻¹) (K + x 2) 0
    simp only [add_zero] at h
    rw [h, deriv_inv]
  rw [hfun, deriv_sub_const, deriv_const_mul_field']
  change A * deriv (fun t : ℝ => (K + x 2 + t)⁻¹) 0 = _
  rw [hinv]
  ring

private theorem contDiffAt_testosteroneField {p : Fin 3 → ℝ} (hp : K + p 2 ≠ 0) :
    ContDiffAt ℝ 1 (testosteroneField A K b₁ b₂ b₃ c₁ c₂) p := by
  have h0 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 0) p :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiffAt
  have h1 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 1) p :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 2) p :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiffAt
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact (contDiffAt_const.div (contDiffAt_const.add h2) hp).sub (contDiffAt_const.mul h0)
  · exact (contDiffAt_const.mul h0).sub (contDiffAt_const.mul h1)
  · exact (contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)

end Testosterone

-- Three edges forming a cycle through `a` give a closed directed chain at `a`.
private theorem exists_directed_triangle {V E : Type*} {G : LabeledDigraph V E ℤˣ} {a : V}
    (e₀ e₁ e₂ : E) (h₀ : G.src e₀ = a) (h₁ : G.src e₁ = G.tgt e₀) (h₂ : G.src e₂ = G.tgt e₁)
    (h₃ : G.tgt e₂ = a) :
    ∃ c : G.Chain a a, c.IsDirected ∧ c.parity = G.label e₀ * (G.label e₁ * G.label e₂) := by
  subst h₃
  exact ⟨.forward e₀ h₀ (.forward e₁ h₁ (.forward e₂ h₂ (.nil _))), by simp, by simp⟩

/-- **The testosterone model is monotone for no orthant order.** Let $A, c_1, c_2 > 0$ and let
$K, b_1, b_2, b_3$ be real numbers, and let $f : \mathbb{R}^3 \to \mathbb{R}^3$ be the vector field
of the testosterone model $\dot x_1 = A / (K + x_3) - b_1 x_1$, $\dot x_2 = c_1 x_1 - b_2 x_2$,
$\dot x_3 = c_2 x_2 - b_3 x_3$, with $A / (K + x_3)$ read as $0$ when $K + x_3 = 0$. In the signed
graph of $f$, some closed directed chain from $x_1$ back to $x_1$ has parity $-1$ (a negative
feedback loop); and for no sign vector $s \in \{1, -1\}^3$ is the system monotone for the orthant
order $\preceq_s$, where $x \preceq_s y$ means $s_i x_i \le s_i y_i$ for every $i$: for some real
$T$, some two curves solving $\dot x = f(x)$ on $[0, T]$ (with derivative $f(x(t))$ within $[0, T]$
at each $t \in [0, T]$) satisfy $x(0) \preceq_s y(0)$ but not $x(t) \preceq_s y(t)$ at some
$t \in [0, T]$. The signed graph of $f$ has an edge $x_i \to x_j$, for $i \ne j$, of sign $1$ or
$-1$ when $\partial f_j / \partial x_i$ is $\ge 0$ or $\le 0$ everywhere and nonzero somewhere; a
closed directed chain follows edges from source to target back to its start, and its parity is the
product of the signs of its edges. The partial derivative $\partial f_j / \partial x_i$ at $x$ is
the derivative at $t = 0$ of $t \mapsto f_j(x + t e_i)$, where $e_i$ is the $i$-th standard basis
vector of $\mathbb{R}^3$, read as $0$ when this function is not differentiable at $0$. The
parameters $A$, $c_1$ and $c_2$ are taken positive, which makes each coupling of the loop
$x_1 \to x_2 \to x_3 \to x_1$ nonzero and the loop negative.

Source: R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
E. Sontag, *A new computationally efficient measure of topological redundancy of biological and
social networks*, arXiv:1108.6113v2 (2011), §V, p. 9, (5) and Fig. 6, which states that the system
(5) is monotone for no orthant order; the conditions on the parameters are added here. -/
theorem testosterone_negativeLoop_not_isOrthantMonotone {A K b₁ b₂ b₃ c₁ c₂ : ℝ}
    (hA : 0 < A) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ c : (interactionGraph (testosteroneField A K b₁ b₂ b₃ c₁ c₂)).Chain 0 0,
      c.IsDirected ∧ c.parity = -1) ∧
    ¬ ∃ s, IsOrthantMonotone (testosteroneField A K b₁ b₂ b₃ c₁ c₂) s := by
  set f := testosteroneField A K b₁ b₂ b₃ c₁ c₂ with hfdef
  have h01 : ∀ x, partialDeriv (fun y => f y 1) 0 x = c₁ := partialDeriv_testosterone_one_zero
  have h12 : ∀ x, partialDeriv (fun y => f y 2) 1 x = c₂ := partialDeriv_testosterone_two_one
  have h20 : ∀ x, partialDeriv (fun y => f y 0) 2 x = -(A / (K + x 2) ^ 2) :=
    partialDeriv_testosterone_zero_two
  have hp2 : K + (![0, 0, 1 - K] : Fin 3 → ℝ) 2 = 1 := by simp
  have h20neg : ∀ x, partialDeriv (fun y => f y 0) 2 x ≤ 0 := fun x => by
    rw [h20]
    exact neg_nonpos.2 (div_nonneg hA.le (sq_nonneg _))
  have h20p : partialDeriv (fun y => f y 0) 2 ![0, 0, 1 - K] = -A := by
    rw [h20, hp2]
    norm_num
  constructor
  · classical
    let e₀ : InteractionEdge f := ⟨0, 1, by decide, Or.inl fun x => by rw [h01]; exact hc₁.le,
      0, by rw [h01]; exact hc₁.ne'⟩
    let e₁ : InteractionEdge f := ⟨1, 2, by decide, Or.inl fun x => by rw [h12]; exact hc₂.le,
      0, by rw [h12]; exact hc₂.ne'⟩
    let e₂ : InteractionEdge f := ⟨2, 0, by decide, Or.inr h20neg, ![0, 0, 1 - K],
      by rw [h20p]; exact (neg_neg_of_pos hA).ne⟩
    have l₀ : (interactionGraph f).label e₀ = 1 := by
      change (if ∀ x, 0 ≤ partialDeriv (fun y => f y 1) 0 x then 1 else -1) = 1
      split_ifs with h
      · rfl
      · exact absurd (fun x => by rw [h01]; exact hc₁.le) h
    have l₁ : (interactionGraph f).label e₁ = 1 := by
      change (if ∀ x, 0 ≤ partialDeriv (fun y => f y 2) 1 x then 1 else -1) = 1
      split_ifs with h
      · rfl
      · exact absurd (fun x => by rw [h12]; exact hc₂.le) h
    have l₂ : (interactionGraph f).label e₂ = -1 := by
      change (if ∀ x, 0 ≤ partialDeriv (fun y => f y 0) 2 x then 1 else -1) = -1
      split_ifs with h
      · exact absurd (h ![0, 0, 1 - K]) (by rw [h20p]; linarith)
      · rfl
    obtain ⟨c, hcd, hcp⟩ :=
      exists_directed_triangle (G := interactionGraph f) (a := 0) e₀ e₁ e₂ rfl rfl rfl rfl
    refine ⟨c, hcd, ?_⟩
    rw [hcp, l₀, l₁, l₂]
    decide
  · rintro ⟨s, hs⟩
    have hc : ContDiffAt ℝ 1 f ![0, 0, 1 - K] :=
      contDiffAt_testosteroneField (by rw [hp2]; exact one_ne_zero)
    have a := orthantSign_at_of_isOrthantMonotone hs hc (i := 0) (j := 1) (by decide)
    have b := orthantSign_at_of_isOrthantMonotone hs hc (i := 1) (j := 2) (by decide)
    have c := orthantSign_at_of_isOrthantMonotone hs hc (i := 2) (j := 0) (by decide)
    rw [h01] at a
    rw [h12] at b
    rw [h20p] at c
    rcases Int.units_eq_one_or (s 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s 2) with h2 | h2 <;>
      simp only [h0, h1, h2, mul_one, mul_neg, neg_neg, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, one_mul, neg_mul] at a b c <;>
      linarith

end Domains.Biology.SystemsBiology.InteractionGraphMonotonicity
