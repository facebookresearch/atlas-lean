/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.ZoneDomain
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Basic.Real.Basic

/-!
# Zone abstract transformers and shortest-path closure

`zone_transformers_sound_exact` is the statement that the zone transformers of
`CSLibExt.Languages.StaticAnalysis.ZoneDomain` (forgetting a variable, the invertible translation,
the copy with an offset and the difference guard) are sound on every difference-bound matrix and
exact on every nonempty closed one, for bounds in $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$.

## References

* [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
  (not read; unverified)][mine2001new]
* [A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*
  (§4.4) (not read; unverified)][mine2017tutorialjournal]
-/

namespace Cslib.StaticAnalysis

/-- **Soundness and exactness of the zone transformers.** Let $\mathbb{I}$ be $\mathbb{Z}$,
$\mathbb{Q}$ or $\mathbb{R}$, let $v_1, \dots, v_N$ be variables with a zero variable $v_0$
pinned to $0$, and represent a zone by an $(N + 1) \times (N + 1)$ matrix $m$ with entries in
$\mathbb{I} \cup \{+\infty\}$ whose zone $Z(m)$ (`zoneDomain`) is the set of the
assignments $s$ of $v_1, \dots, v_N$ such that $(0, s_1, \dots, s_N)$ satisfies every bound of
$m$; the zone of $\bot$ is empty (`zoneDomainBot`). The closure (`zoneClosure`) runs the
Floyd–Warshall pivots through every index and is $\bot$ when a negative diagonal entry appears.
For a variable $v_k$, an index $\ell \ne k$ of $v_0, \dots, v_N$, indices $i, j$ and a constant
$c \in \mathbb{I}$, consider forgetting $v_k$ (`zoneForget`), the translation $v_k := v_k + c$
(`zoneTranslate`), the copy $v_k := v_\ell + c$ (`zoneCopyOffset`, which is $v_k := c$ for
$\ell = 0$) and the guard $v_j - v_i \le c$ (`zoneGuard`). Write $s[v_k \mapsto t]$ for $s$ with
the value of $v_k$ replaced by $t$, and $s_\ell$ for the value of $v_\ell$, with $s_0 = 0$.
Miné's *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation* (§4.4)
(not read; unverified) states the following, for every $m$:
* the zones of the forgetting, the translation, the copy and the guard contain respectively
  every $s[v_k \mapsto t]$, every $s[v_k \mapsto s_k + c]$, every $s[v_k \mapsto s_\ell + c]$ with
  $s \in Z(m)$, and every $s \in Z(m)$ with $s_j - s_i \le c$;
* if $Z(m)$ is nonempty and $m$ is equal to its closure, then
  1. the forgetting of $v_k$ is closed and has zone $\{s[v_k \mapsto t] \mid s \in Z(m),\ t\}$;
  2. the translation is closed and has zone $\{s[v_k \mapsto s_k + c] \mid s \in Z(m)\}$;
  3. the copy has zone $\{s[v_k \mapsto s_\ell + c] \mid s \in Z(m)\}$;
  4. the guard has zone $\{s \in Z(m) \mid s_j - s_i \le c\}$, and it is $\bot$ exactly when this
     set is empty.

This is `ZoneTransformersSoundExact` for $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new], for the zone representation and the translation, and
[A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation* (§4.4)
(not read; unverified)][mine2017tutorialjournal], for the properties of the transformers. -/
public theorem_wanted zone_transformers_sound_exact :
    ZoneTransformersSoundExact ℤ ∧ ZoneTransformersSoundExact ℚ ∧ ZoneTransformersSoundExact ℝ

end Cslib.StaticAnalysis
