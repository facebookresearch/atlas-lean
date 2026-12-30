/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.GlobalStability
public import Mathlib.Basic.Real.ENatENNReal

/-!
# Global stability equals the reciprocal list replicability number (wanted)

Chase, Moran and Yehudayoff show that a class $H$ of binary hypotheses has, as global stability
parameter $\rho(H)$, the reciprocal of its list replicability number $\mathrm{LR}(H)$, and Chase,
Chornomaz, Moran and Yehudayoff state the same for the agnostic variants. The four quantities are
those of `CSLibExt.MachineLearning.PACLearning.GlobalStability`, with values in `ℝ≥0∞` and `ℕ∞`;
the list numbers are read in `ℝ≥0∞`, where $1 / 0 = \infty$ and $1 / \infty = 0$.

## Main statements

* `globalStabilityParameter_eq_inv_listReplicabilityNumber_and_agnostic`:
  $\rho(H) = 1 / \mathrm{LR}(H)$ and $\rho_{\mathrm{agn}}(H) = 1 / \mathrm{LR}_{\mathrm{agn}}(H)$.

## References

* Z. Chase, S. Moran and A. Yehudayoff, "Replicability and Stability in Learning",
  arXiv:2304.03757v2 (2023), Theorem 2; published as *Stability and Replicability in Learning*,
  2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS) (2023),
  pp. 2430–2439, doi 10.1109/focs57990.2023.00148 (not read; unverified).
* Z. Chase, B. Chornomaz, S. Moran and A. Yehudayoff, "Local Borsuk-Ulam, Stability, and
  Replicability", arXiv:2311.01599v1 (2023), Theorem 3, Remark 6 and the paragraph after it;
  published in the Proceedings of the 56th Annual ACM Symposium on Theory of Computing
  (STOC 2024), pp. 1769–1780, doi 10.1145/3618260.3649632 (not read; unverified).
-/

public section

namespace Cslib.MachineLearning.PACLearning

open scoped ENNReal

/-- **Global stability parameter equals the reciprocal list replicability number.** Let $X$ be a
countable measurable space with measurable singletons and $H$ a class of hypotheses
$X \to \mathrm{Bool}$. Then

$$\rho(H) = \frac{1}{\mathrm{LR}(H)} \quad \text{and} \quad
\rho_{\mathrm{agn}}(H) = \frac{1}{\mathrm{LR}_{\mathrm{agn}}(H)}$$

in $[0, \infty]$, where the list numbers, with values in $\{0, 1, 2, \dots\} \cup \{\infty\}$, are
read in $[0, \infty]$ with $1 / 0 = \infty$ and $1 / \infty = 0$. Here a learning rule on samples of
size $n$ is a map from samples of $n$ labelled examples in $X \times \mathrm{Bool}$ to hypotheses,
the error of a hypothesis $h$ under a probability distribution $D$ on $X \times \mathrm{Bool}$ is
the probability under $D$ that $h(x) \ne y$, $D$ is realizable by $H$ when the infimum over
$h \in H$ of the errors of $h$ under $D$ is $0$, and:

* $\rho(H)$ (`globalStabilityParameter`) is the supremum of the $\eta \in [0, \infty]$ such that
  for every $\varepsilon > 0$ there are a sample size $n$ and a learning rule $A$ on samples of
  size $n$ such that for every realizable $D$ some hypothesis $h_D$ of error at most
  $\varepsilon$ under $D$ is the output of $A$ on $n$ independent draws from $D$ with probability
  at least $\eta$;
* $\mathrm{LR}(H)$ (`listReplicabilityNumber`) is the least $L \in \mathbb{N}$ such that for every
  $\varepsilon > 0$ some learning rule acting on samples of every size is $(\varepsilon, L)$-list
  replicable: for each $\delta > 0$ some sample size $n$ ensures that, for every realizable $D$,
  its output on $n$ independent draws from $D$ has probability at least $1 - \delta$ of lying in
  a list of $L$ hypotheses of error at most $\varepsilon$ under $D$; and $\infty$ if there is no
  such $L$;
* $\rho_{\mathrm{agn}}(H)$ (`agnosticGlobalStabilityParameter`) and $\mathrm{LR}_{\mathrm{agn}}(H)$
  (`agnosticListReplicabilityNumber`) are defined in the same way, with every probability
  distribution $D$ in place of the realizable ones and an error at most the infimum over
  $h \in H$ of the errors under $D$ plus $\varepsilon$ in place of an error at most $\varepsilon$.

Source: Z. Chase, S. Moran and A. Yehudayoff, "Replicability and Stability in Learning",
arXiv:2304.03757v2 (2023), Theorem 2 (p. 6), for the realizable equality, which the source states
over a countable $X$ (Section 2, p. 3), for learning rules that may use internal randomness
(Section 2.2, p. 4); its proof (Section 5 and Proposition 11, pp. 12–13) builds each kind of rule
from the other without adding randomness. Published as *Stability and Replicability in Learning*,
2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS) (2023), pp. 2430–2439,
doi 10.1109/focs57990.2023.00148 (not read; unverified).

Source: Z. Chase, B. Chornomaz, S. Moran and A. Yehudayoff, "Local Borsuk-Ulam, Stability, and
Replicability", arXiv:2311.01599v1 (2023), Theorem 3, Remark 6 and the paragraph after it (p. 6),
which state both equalities as $\mathrm{LR}(H) \cdot \rho(H) = 1$ and
$\mathrm{LR}_{\mathrm{agn}}(H) \cdot \rho_{\mathrm{agn}}(H) = 1$ with $\infty \cdot 0 = 1$,
attribute them to Chase, Moran and Yehudayoff and say that their proof of the realizable case
applies in the agnostic setting; its learning rules may be randomized (Section 2.3, p. 5).
Published in the Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024),
pp. 1769–1780, doi 10.1145/3618260.3649632 (not read; unverified).

Here learning rules are deterministic, as in the definitions, and the reciprocal form with
$1 / 0 = \infty$ and $1 / \infty = 0$ replaces the product form. -/
public theorem_wanted globalStabilityParameter_eq_inv_listReplicabilityNumber_and_agnostic
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (H : ConceptClass X Bool) :
    globalStabilityParameter H = (listReplicabilityNumber H : ℝ≥0∞)⁻¹ ∧
      agnosticGlobalStabilityParameter H = (agnosticListReplicabilityNumber H : ℝ≥0∞)⁻¹

end Cslib.MachineLearning.PACLearning
