/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.Connected.PathConnected
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Murrell–Laidler index-1 theorem for chemical transition states -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces MathlibExt.Geometry.MorseTheoryShared

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open scoped Manifold ContDiff

/-- **Morse index as a count of negative Hessian eigenvalues.** As stated by Milnor (1963, Part I,
§2), the target statement to prove here: let $V:\mathbb R^m\to\mathbb R$ be twice continuously
differentiable near $x$, and let $A$ be its Hessian matrix at $x$, with entries
$A_{ij}=D^2V(x)[e_i,e_j]$ for the standard basis $(e_i)$. Then $A$ is symmetric and the Morse index
of $x$, the largest dimension of a subspace on which $D^2V(x)$ is negative definite, equals the
number of negative eigenvalues of $A$ counted with multiplicity.

Source: J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press
(1963), Part I, §2 (the index of a bilinear form) (not read; unverified). -/
public theorem_wanted morseIndex_eq_card_neg_eigenvalues {m : ℕ}
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (hV : ContDiffAt ℝ 2 V x) :
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      localHessian 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    ∃ hA : A.IsHermitian, morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x =
      (Finset.univ.filter fun i : Fin m => hA.eigenvalues i < 0).card

/-- **Invariance of the index under linear changes of coordinates.** As stated by Milnor (1963,
Part I, §2), the target statement to prove here: let $U\subseteq\mathbb R^m$ be open, $V$ of class
$C^2$ on $U$, and $x^\ast\in U$ a nondegenerate critical point of $V$. For every invertible
continuous linear map $L$ of $\mathbb R^m$, the point $Lx^\ast$ is a nondegenerate critical point of
the potential $V\circ L^{-1}$ in the coordinates $y=Lx$, with the same Morse index.

Source: J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press
(1963), Part I, §2 (independence of the index from the coordinate system) (not read; unverified). -/
public theorem_wanted morseIndex_comp_continuousLinearEquiv {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (xstar : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U)
    (hcrit : IsNondegenerateCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V xstar)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsNondegenerateCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (V ∘ L.symm) (L xstar) ∧
      morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (V ∘ L.symm) (L xstar) =
        morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V xstar

/-- **Local sublevel sets at a nondegenerate critical point.** Milnor (1963, Part I, §2, Lemma 2.2)
states the Morse lemma; the target statement to prove here, a consequence of it for local sublevel
sets: let $U\subseteq\mathbb R^m$ be open, $V$ smooth ($C^\infty$) on $U$, and $x^\ast\in U$ a
nondegenerate critical point of Morse index $k$. There is $r_0>0$ such that for every $0<r<r_0$ the
set $N_r=\{x : |x-x^\ast|<r,\ V(x)<V(x^\ast)\}$ (Euclidean norm) is empty if $k=0$; if $k=1$,
contains points $a,b$ not joined by any path in $N_r$ while every point of $N_r$ is joined in $N_r$
to $a$ or to $b$; and is nonempty and path-connected if $k\ge2$.

Source: J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press
(1963), Part I, §2, Lemma 2.2 (the Morse lemma) (not read; unverified). -/
public theorem_wanted local_sublevel_path_components {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ ∞ V U)
    (xstar : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U)
    (hcrit : IsNondegenerateCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V xstar) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      (morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V xstar = 0 →
        Metric.ball xstar r ∩ {x | V x < V xstar} = ∅) ∧
      (morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V xstar = 1 →
        ∃ a ∈ Metric.ball xstar r ∩ {x | V x < V xstar},
          ∃ b ∈ Metric.ball xstar r ∩ {x | V x < V xstar},
            ¬ JoinedIn (Metric.ball xstar r ∩ {x | V x < V xstar}) a b ∧
            ∀ x ∈ Metric.ball xstar r ∩ {x | V x < V xstar},
              JoinedIn (Metric.ball xstar r ∩ {x | V x < V xstar}) x a ∨
                JoinedIn (Metric.ball xstar r ∩ {x | V x < V xstar}) x b) ∧
      (2 ≤ morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V xstar →
        (Metric.ball xstar r ∩ {x | V x < V xstar}).Nonempty ∧
          IsPathConnected (Metric.ball xstar r ∩ {x | V x < V xstar}))

/-- **Murrell–Laidler index-1 theorem.** Murrell and Laidler (1968, abstract p. 371) state that each
activated state is the lowest pass between one pair of valleys; the target statement to prove here,
an index form of that claim resting on the Morse lemma of Milnor (1963, Part I, §2, Lemma 2.2): let
$U\subseteq\mathbb R^m$ be open and path-connected, $V$ smooth ($C^\infty$) on $U$, and $A,B\in U$.
Let $c$ be a real number and $\gamma$ a continuous path in $U$ from $A$ to $B$ such that every
continuous path in $U$ from $A$ to $B$ reaches a value of $V$ at least $c$, and $V(\gamma(t))\le c$
for all $t$; so $c=\inf_\delta\max_tV(\delta(t))$ is the minimax value and $\gamma$ a minimax path.
Suppose $V(A)<c$, $V(B)<c$, the value $c$ is taken along $\gamma$ at exactly one parameter $t^\ast$,
and $\gamma(t^\ast)$ is a nondegenerate critical point of $V$. Then $\gamma(t^\ast)$ has Morse index
exactly $1$.

Source: J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of the
Faraday Society 64 (1968) (abstract, p. 371), which argues from multidimensional potential energy
surfaces that each activated state is the lowest pass between one pair of valleys, so that three
valleys give three separate activated states, <https://doi.org/10.1039/tf9686400371>;
J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
Part I, §2, Lemma 2.2 (the Morse lemma) (not read; unverified). -/
public theorem_wanted murrellLaidler_index_eq_one {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUc : IsPathConnected U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ ∞ V U)
    (A B : EuclideanSpace ℝ (Fin m)) (c : ℝ) (γ : Path A B) (hγU : ∀ t, γ t ∈ U)
    (hc : ∀ δ : Path A B, (∀ t, δ t ∈ U) → ∃ t, c ≤ V (δ t))
    (hγmax : ∀ t, V (γ t) ≤ c) (tstar : unitInterval) (htop : V (γ tstar) = c)
    (huniq : ∀ t, V (γ t) = c → t = tstar) (hA : V A < c) (hB : V B < c)
    (hcrit : IsNondegenerateCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V (γ tstar)) :
    morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V (γ tstar) = 1

end WantedExt.Chemistry.PotentialEnergySurfaces
