/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.SpatialGraphModels
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Fin.VecNotation

/-! # Conway–Gordon intrinsic linking of $K_6$ and intrinsic knotting of $K_7$ -/

@[expose] public section

namespace WantedExt.Topology.SpatialGraphs

open Domains.Chemistry.EnumerationTopology
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (R3)

/-- **Polygonal knot.** A map $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a polygonal knot if it
has period $1$, is polygonal on $[0, 1]$ and is injective on $[0, 1)$.

Source: H. Morishita and R. Nikkuni, *Generalizations of the Conway–Gordon theorems and intrinsic
knotting on complete graphs*, arXiv:1807.02805v2 (2018) (§1, p. 1), which works in the
piecewise-linear category; the parametrization by a map of period $1$ is derived here. -/
def IsPLKnot (γ : ℝ → R3) : Prop :=
  (∀ s, γ (s + 1) = γ s) ∧ IsPolygonalPath γ ∧ Set.InjOn γ (Set.Ico 0 1)

/-- **Standard crossing change.** Let $\gamma_+$ and $\gamma_-$ be polygonal knots, $c$ a point
of $\mathbb{R}^3$, $r > 0$ and $0 \le s_1 < s_2 < s_3 < s_4 < 1$, and write
$P(x, y, z) = c + r\,(x, y, z)$ and $u_{a,b}(s) = 2(s - a)/(b - a) - 1$. The pair is a standard
crossing change in the box $\{p : |p_i - c_i| < r \text{ for } i = 0, 1, 2\}$ if:

1. for $s \in [0, 1]$ outside $[s_1, s_2] \cup [s_3, s_4]$, $\gamma_+(s) = \gamma_-(s)$ and this
   point lies outside the box;
2. for $s \in [s_1, s_2]$, with $u = u_{s_1,s_2}(s)$, $\gamma_+(s) = P(u, 0, (1 - |u|)/2)$ and
   $\gamma_-(s) = P(u, 0, -(1 - |u|)/2)$;
3. for $s \in [s_3, s_4]$, with $u = u_{s_3,s_4}(s)$, $\gamma_+(s) = P(0, u, -(1 - |u|)/2)$ and
   $\gamma_-(s) = P(0, u, (1 - |u|)/2)$.

Source: derived here. -/
def IsCrossingChange (γp γm : ℝ → R3) (c : R3) (r s₁ s₂ s₃ s₄ : ℝ) : Prop :=
  let pt : ℝ → ℝ → ℝ → R3 := fun x y z => c + r • WithLp.toLp 2 ![x, y, z]
  let u : ℝ → ℝ → ℝ → ℝ := fun a b s => 2 * (s - a) / (b - a) - 1
  IsPLKnot γp ∧ IsPLKnot γm ∧ 0 < r ∧ 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₄ ∧ s₄ < 1 ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, s ∉ Set.Icc s₁ s₂ → s ∉ Set.Icc s₃ s₄ →
    γp s = γm s ∧ ¬ ∀ i, |(γp s).ofLp i - c.ofLp i| < r) ∧
  (∀ s ∈ Set.Icc s₁ s₂,
    γp s = pt (u s₁ s₂ s) 0 ((1 / 2) * (1 - |u s₁ s₂ s|)) ∧
    γm s = pt (u s₁ s₂ s) 0 ((-1 / 2) * (1 - |u s₁ s₂ s|))) ∧
  ∀ s ∈ Set.Icc s₃ s₄,
    γp s = pt 0 (u s₃ s₄ s) ((-1 / 2) * (1 - |u s₃ s₄ s|)) ∧
    γm s = pt 0 (u s₃ s₄ s) ((1 / 2) * (1 - |u s₃ s₄ s|))

/-- **Second Conway coefficient.** A function $a$ from subsets of $\mathbb{R}^3$ to $\mathbb{Z}$
is a second Conway coefficient on polygonal knots if, writing $K_\gamma = \gamma([0, 1])$ for
the image of a polygonal knot $\gamma$:

1. $a(K_\gamma) = a(K_\delta)$ whenever some homeomorphism of $\mathbb{R}^3$ maps $K_\gamma$ onto
   $K_\delta$;
2. $a(K_\gamma) = 0$ whenever $K_\gamma$ is unknotted, that is, some homeomorphism of
   $\mathbb{R}^3$ maps it onto the planar unit circle;
3. for every standard crossing change $(\gamma_+, \gamma_-)$ with data $c, r, s_1, \dots, s_4$
   and $P(x, y) = c + r\,(x, y, 0)$, $a(K_{\gamma_+}) - a(K_{\gamma_-})$ equals the sum of the
   Gauss linking integrals of all pairs of arcs, one from each of two closed curves: the first
   made of $\gamma_+$ on $[s_4, s_1 + 1]$ and the segments from $P(-1, 0)$ to
   $P(-\tfrac12, \tfrac12)$ and from $P(-\tfrac12, \tfrac12)$ to $P(0, 1)$, the second of
   $\gamma_+$ on $[s_2, s_3]$ and the segments from $P(0, -1)$ to $P(\tfrac12, -\tfrac12)$ and
   from $P(\tfrac12, -\tfrac12)$ to $P(1, 0)$, each arc parametrized affinely on $[0, 1]$.

Source: H. Morishita and R. Nikkuni, *Generalizations of the Conway–Gordon theorems and intrinsic
knotting on complete graphs*, arXiv:1807.02805v2 (2018) (Theorem 1.1, p. 2), for the second
coefficient of the Conway polynomial of a knot; its characterization by the three conditions above
is derived here. -/
def IsConwayA2 (a : Set R3 → ℤ) : Prop :=
  let img : (ℝ → R3) → Set R3 := fun γ => γ '' Set.Icc 0 1
  let sub : (ℝ → R3) → ℝ → ℝ → ℝ → R3 := fun γ p q t => γ (p + t * (q - p))
  let seg : R3 → R3 → ℝ → R3 := fun x y t => x + t • (y - x)
  let lk0 : (ℝ → R3) → R3 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ c r s₁ s₂ s₃ s₄ =>
    let pt : ℝ → ℝ → R3 := fun x y => c + r • WithLp.toLp 2 ![x, y, 0]
    ([sub γ s₄ (s₁ + 1), seg (pt (-1) 0) (pt (-1 / 2) (1 / 2)),
        seg (pt (-1 / 2) (1 / 2)) (pt 0 1)].map fun α =>
      ([sub γ s₂ s₃, seg (pt 0 (-1)) (pt (1 / 2) (-1 / 2)),
          seg (pt (1 / 2) (-1 / 2)) (pt 1 0)].map fun β => gaussLinkingIntegral α β).sum).sum
  (∀ γ δ : ℝ → R3, IsPLKnot γ → IsPLKnot δ →
    (∃ h : R3 ≃ₜ R3, h '' img γ = img δ) → a (img γ) = a (img δ)) ∧
  (∀ γ : ℝ → R3, IsPLKnot γ → IsUnknottedCurve (img γ) → a (img γ) = 0) ∧
  ∀ (γp γm : ℝ → R3) (c : R3) (r s₁ s₂ s₃ s₄ : ℝ), IsCrossingChange γp γm c r s₁ s₂ s₃ s₄ →
    ((a (img γp) - a (img γm) : ℤ) : ℝ) = lk0 γp c r s₁ s₂ s₃ s₄

/-- **Conway–Gordon intrinsic linking and knotting theorem.**

1. For every polygonal embedding $f$ of the complete graph $K_6$ on $\{0, \dots, 5\}$, the
   linking integrals of the $10$ unordered pairs of vertex-disjoint triangles (each listed with
   the triangle through $0$ first, both oriented by increasing vertex labels) are integers, their
   sum is odd, and some pair has an odd linking integral.
2. A second Conway coefficient on polygonal knots exists, and any two agree on every polygonal
   knot.
3. For every polygonal embedding $f$ of $K_7$ on $\{0, \dots, 6\}$ and every second Conway
   coefficient $a$, the sum of $a$ over the images of the $360$ Hamiltonian cycles of $K_7$, each
   listed once as $(\sigma_0, \dots, \sigma_6)$ with $\sigma_0 = 0$ and $\sigma_1 < \sigma_6$, is
   odd; and the image of some Hamiltonian cycle is not unknotted.

Source: H. Morishita and R. Nikkuni, *Generalizations of the Conway–Gordon theorems and intrinsic
knotting on complete graphs*, arXiv:1807.02805v2 (2018) (Theorem 1.1, pp. 1–2, and the remark after
it, p. 2), crediting J. H. Conway and C. McA. Gordon, *Knots and links in spatial graphs*, J. Graph
Theory 7 (1983), 445–453, for the odd sum of linking numbers in (1), the odd sum of the second
Conway coefficients over the Hamiltonian knots in (3), and the knotted Hamiltonian cycle; E. Flapan,
*Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283 (proof of Theorem 1, pp. 273–274),
for (1). The cited sources do not state (2), the characterization of the second Conway coefficient
by the conditions above; it is part of the target statement to prove here. -/
public theorem_wanted conway_gordon_intrinsic_linking_and_knotting :
    let P : List (List (Fin 6) × List (Fin 6)) :=
      [([0, 1, 2], [3, 4, 5]), ([0, 1, 3], [2, 4, 5]), ([0, 1, 4], [2, 3, 5]),
        ([0, 1, 5], [2, 3, 4]), ([0, 2, 3], [1, 4, 5]), ([0, 2, 4], [1, 3, 5]),
        ([0, 2, 5], [1, 3, 4]), ([0, 3, 4], [1, 2, 5]), ([0, 3, 5], [1, 2, 4]),
        ([0, 4, 5], [1, 2, 3])]
    (∀ f : SpatialGraph (⊤ : SimpleGraph (Fin 6)),
      (∀ p ∈ P, ∃ z : ℤ, f.cycleLinking p.1 p.2 = z) ∧
      (∃ z : ℤ, Odd z ∧ (P.map fun p => f.cycleLinking p.1 p.2).sum = z) ∧
      ∃ p ∈ P, ∃ z : ℤ, Odd z ∧ f.cycleLinking p.1 p.2 = z) ∧
    (∃ a : Set R3 → ℤ, IsConwayA2 a) ∧
    (∀ a b : Set R3 → ℤ, IsConwayA2 a → IsConwayA2 b → ∀ γ : ℝ → R3, IsPLKnot γ →
      a (γ '' Set.Icc 0 1) = b (γ '' Set.Icc 0 1)) ∧
    ∀ f : SpatialGraph (⊤ : SimpleGraph (Fin 7)),
      (∀ a : Set R3 → ℤ, IsConwayA2 a →
        Odd (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => σ 0 = 0 ∧ σ 1 < σ 6),
          a (f.cycleImage (List.ofFn σ)))) ∧
      ∃ σ : Equiv.Perm (Fin 7), ¬ IsUnknottedCurve (f.cycleImage (List.ofFn σ))

end WantedExt.Topology.SpatialGraphs
