/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.RibosomeFlowUniversality
public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Extreme
public import WantedExt.Biology.RibosomeFlowWanted

/-!
# Budgeted rate reductions in the ribosome flow model

The dynamical model uses finite rate vectors. The spectral model takes a sequence but reads
only the entries through index `n`, so we extend the vector by zero beyond the exit rate.
-/

open Filter Set Topology
open WantedExt.Biology.RibosomeFlowUniversalityWanted

namespace WantedExt.Biology.RibosomeFlowWanted

/-- **Optimal down-regulation of the ribosome flow model.** Consider a chain of $n \ge 1$ sites
with positive rates $r_0,\ldots,r_n$ from initiation to exit. The flux through bond $i$ is
$r_i x_i(1-x_{i+1})$ with $x_0=1$ and $x_{n+1}=0$; each site gains its incoming flux and loses
its outgoing flux. From every point of the closed unit cube there is a forward solution. All
such solutions stay in the cube and converge to its unique equilibrium $e$, which is interior
and Lyapunov stable. Derivatives at time zero are from the right.

The output $r_n x_n$ tends to $R(r)=r_n e_n=\zeta^{-2}$, where $\zeta$ is the largest eigenvalue
of the symmetric tridiagonal matrix with zero diagonal and adjacent entries $1/\sqrt{r_i}$.
For a positive unit Perron vector $u$ indexed from zero, the partial derivatives are
$s_i=2u_i u_{i+1}/(\zeta\sqrt{r_i})^3$. On positive rates $\zeta$ is strictly convex, and $R$
is increasing strictly in each rate, homogeneous of degree one, concave and strictly
quasiconcave, but not strictly concave: it is linear on rays.

Every minimizer on a compact convex subset of the positive rates is extreme. Fix a budget
$0<b<\min_i r_i$. Among reductions by nonnegative amounts summing to $b$, the minimizers are
exactly the vertices $v_i=r-b\,\mathbf e_i$ with least output, where $\mathbf e_i$ is the
$i$th coordinate vector. The tangent bound $R(v_i)\le R(r)-b s_i$ does not order these values.

* For equal rates the end bonds are least sensitive and the central bonds most sensitive.
  Exactly the central cuts minimize output: index $n/2$ for even $n$, and both $(n-1)/2$ and
  $(n+1)/2$ for odd $n$.
* If all equilibrium occupancies are $c$, the sole optimal cut is initiation for $c<1/2$
  and exit for $c>1/2$. At $c=1/2$ both cuts are optimal.
* A uniquely most sensitive rate need not be slowest. For $n=2$, $r=(0.99,1,1)$ and $b=0.989$,
  the initiation cut is optimal despite $s_0<s_1$, with $R(v_0)\le 0.001<0.0107\le R(v_1)$.

The distinction between concavity and strict quasiconcavity and the finite-budget
counterexample are corrections from the ATLAS page, not claims credited to the paper.

Source: [Y. Zarai, M. Margaliot and T. Tuller, *Optimal down regulation of mRNA translation*,
Scientific Reports (2017) (The Ribosome Flow Model; Steady-State Spectral Representation,
Theorem 1; Main Results, Problems 1–2, Propositions 1–4, Definition 1, Corollary 1, Remark 1,
Examples 3–4)][zarai2017downregulation] (not read; unverified). -/
theorem_wanted optimal_down_regulation :
    let rates {n : ℕ} (r : Fin (n + 1) → ℝ) (i : ℕ) := if h : i < n + 1 then r ⟨i, h⟩ else 0
    let R (n : ℕ) (r : Fin (n + 1) → ℝ) := ribosomeProductionRate (rates r) n
    let s {n : ℕ} (r : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := lineDeriv ℝ (R n) r (Pi.single i 1)
    let minima {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) := {x ∈ S | IsMinOn (R n) S x}
    let feasible {n : ℕ} (r : Fin (n + 1) → ℝ) (b : ℝ) :=
      {η | ∃ w : Fin (n + 1) → ℝ, 0 ≤ w ∧ ∑ i, w i = b ∧ η = r - w}
    let cut {n : ℕ} (r : Fin (n + 1) → ℝ) (b : ℝ) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
      r - Pi.single i b
    (∀ (n : ℕ) (hn : 0 < n),
      let P := {r : Fin (n + 1) → ℝ | ∀ i, 0 < r i}
      let root (r : Fin (n + 1) → ℝ) := ribosomePerronRoot (rates r) n
      StrictConvexOn ℝ P root ∧ StrictMonoOn (R n) P ∧
      (∀ r ∈ P, ∀ a : ℝ, 0 < a → R n (a • r) = a * R n r) ∧
      ConcaveOn ℝ P (R n) ∧ MathlibExt.Economics.Consumer.StrictQuasiconcaveOn P (R n) ∧
      ¬ StrictConcaveOn ℝ P (R n) ∧
      (∀ S ⊆ P, IsCompact S → Convex ℝ S → minima S ⊆ S.extremePoints ℝ) ∧
      ∀ r ∈ P,
        let cube := Icc (0 : Fin n → ℝ) 1
        let sol (x : ℝ → Fin n → ℝ) := IsIntegralCurveOn x (fun _ => vectorField n r) (Ici 0)
        (∃ e ∈ interior cube, vectorField n r e = 0 ∧ translationRate n hn r e = R n r ∧
          (∀ y ∈ cube, vectorField n r y = 0 → y = e) ∧
          (∀ y ∈ cube, ∃ x, sol x ∧ x 0 = y) ∧
          (∀ x, sol x → x 0 ∈ cube → MapsTo x (Ici 0) cube ∧ Tendsto x atTop (𝓝 e) ∧
            Tendsto (fun t => translationRate n hn r (x t)) atTop (𝓝 (R n r))) ∧
          ∀ ε > 0, ∃ δ > 0, ∀ x, sol x → x 0 ∈ cube → dist (x 0) e < δ →
            ∀ t ≥ 0, dist (x t) e < ε) ∧
        (∃ u : Fin (n + 2) → ℝ, (∀ j, 0 < u j) ∧ ∑ j, (u j) ^ 2 = 1 ∧
          (ribosomeMatrix (rates r) n).mulVec u = root r • u ∧
          ∀ i : Fin (n + 1), HasLineDerivAt ℝ (R n)
            (2 * u i.castSucc * u i.succ / (root r * Real.sqrt (r i)) ^ 3) r (Pi.single i 1)) ∧
        ∀ b : ℝ, 0 < b → (∀ i, b < r i) →
          let Ω := feasible r b
          let v := cut r b
          let mid : Fin (n + 1) := ⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩
          Ω.extremePoints ℝ = range v ∧ (minima Ω).Nonempty ∧
          minima Ω = v '' {i | IsMinOn (R n ∘ v) univ i} ∧
          (∀ i, R n (v i) ≤ R n r - b * s r i) ∧
          ((∀ i j, r i = r j) →
            {i | IsMinOn (s r) univ i} = {0, Fin.last n} ∧
            {i | IsMaxOn (s r) univ i} = {mid, mid.rev} ∧
            (Even n → minima Ω = {v mid}) ∧ (Odd n → minima Ω = {v mid, v mid.rev})) ∧
          ∀ c ∈ Ioo (0 : ℝ) 1, vectorField n r (fun _ => c) = 0 →
            (c < 1 / 2 → minima Ω = {v 0}) ∧
            (1 / 2 < c → minima Ω = {v (Fin.last n)}) ∧
            (c = 1 / 2 → v 0 ∈ minima Ω ∧ v (Fin.last n) ∈ minima Ω)) ∧
    (∃ n > 0, ∃ r : Fin (n + 1) → ℝ, (∀ i, 0 < r i) ∧
      ∃ k, (∀ i, i ≠ k → s r i < s r k) ∧ ∃ j, r j < r k) ∧
    let r : Fin 3 → ℝ := ![0.99, 1, 1]
    let v := cut r 0.989
    s r 0 < s r 1 ∧ v 0 ∈ minima (feasible r 0.989) ∧
      R 2 (v 0) ≤ 0.001 ∧ (0.001 : ℝ) < 0.0107 ∧ 0.0107 ≤ R 2 (v 1)

end WantedExt.Biology.RibosomeFlowWanted
