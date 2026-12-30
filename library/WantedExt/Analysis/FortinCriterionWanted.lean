/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Discrete inf-sup stability and Fortin's criterion

For a bounded bilinear form on a product of real Hilbert spaces with the continuous
Ladyzhenskaya–Babuška–Brezzi inf-sup condition, this file records, as a wanted statement, Fortin's
criterion relating the discrete inf-sup condition on a pair of closed subspaces to bounded linear
Fortin operators.

## Main statements

* `MathlibExt.Analysis.FortinCriterionWanted.fortin_criterion`: Fortin's criterion for the
  discrete inf-sup condition.

## Implementation notes

The bilinear form is `b : V →L[ℝ] Q →L[ℝ] ℝ`, with operator norm `‖b‖`. Each inf-sup condition is
stated as $\beta \|q\| \le \|b(\cdot, q)\|$ for every $q$, where $\|b(\cdot, q)\|$ is the norm of
the functional $v \mapsto b(v, q)$ on $V$, respectively on $V_h$. On a nontrivial space that norm is
the supremum of $b(v, q) / \|v\|$ over $v \ne 0$, since $v$ and $-v$ give opposite values. The
displayed inf-sup expressions apply for nontrivial spaces; in all cases the condition means
$\beta \|q\| \le \|b(\cdot, q)\|$ for every $q$, and analogously for the restriction. A Fortin
operator is a bounded linear map `V →L[ℝ] V_h` into the subspace.

## References

* [M. Fortin, *An analysis of the convergence of mixed finite element methods*
  (No. 4, Lemma 4.1 and Proposition 4.1, pp. 346–349) (not read; unverified)][fortin1977analysis]
* [D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*
  (Section 5.4.3, Proposition 5.4.3, pp. 296–298) (not read; unverified)][boffi2013mixed]
-/

@[expose] public section

namespace MathlibExt.Analysis.FortinCriterionWanted

/-- **Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion.** Let $V$
and $Q$ be real Hilbert spaces, let $b : V \times Q \to \mathbb{R}$ be a bounded bilinear form with
norm $\|b\|$ satisfying the continuous Ladyzhenskaya–Babuška–Brezzi (LBB) inf-sup condition with
constant $\beta > 0$:

$$\inf_{q \in Q \setminus \{0\}} \sup_{v \in V \setminus \{0\}}
\frac{b(v, q)}{\|v\|_V \|q\|_Q} \ge \beta.$$

Let $V_h \subset V$ and $Q_h \subset Q$ be closed subspaces. Consider the discrete LBB inf-sup
condition

$$\inf_{q_h \in Q_h \setminus \{0\}} \sup_{v_h \in V_h \setminus \{0\}}
\frac{b(v_h, q_h)}{\|v_h\|_V \|q_h\|_Q} \ge \beta_h > 0$$

and the existence of a bounded linear Fortin operator $\Pi_h : V \to V_h$ satisfying
$b(\Pi_h v, q_h) = b(v, q_h)$ for all $v \in V, q_h \in Q_h$ with
$\|\Pi_h\|_{\mathcal{L}(V, V_h)} \le C_F$.

The displayed inf-sup expressions apply for nontrivial spaces; in all cases the condition means
$\beta \|q\| \le \|b(\cdot, q)\|$ for every $q$, and analogously for the restriction.

M. Fortin, *An analysis of the convergence of mixed finite element methods*
(No. 4, Lemma 4.1 and Proposition 4.1, pp. 346–349) (not read; unverified) states the sufficiency
direction: if such a Fortin operator exists with norm bound $C_F > 0$, then the discrete LBB
inf-sup condition holds with $\beta_h \ge \beta / C_F$.
D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*
(Section 5.4.3, Proposition 5.4.3, pp. 296–298) (not read; unverified) state the necessity
direction: conversely, if the discrete LBB inf-sup condition holds with constant
$\beta_h > 0$, then there exists a linear Fortin operator $\Pi_h : V \to V_h$ with
$\|\Pi_h\|_{\mathcal{L}(V, V_h)} \le \|b\| / \beta_h$.

Source: [M. Fortin, *An analysis of the convergence of mixed finite element methods*
(No. 4, Lemma 4.1 and Proposition 4.1, pp. 346–349) (not read; unverified)][fortin1977analysis];
[D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*
(Section 5.4.3, Proposition 5.4.3, pp. 296–298) (not read; unverified)][boffi2013mixed]. -/
public theorem_wanted fortin_criterion {V Q : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hLBB : ∀ q : Q, β * ‖q‖ ≤ ‖b.flip q‖) (Vh : Submodule ℝ V) (Qh : Submodule ℝ Q)
    (hVh : IsClosed (Vh : Set V)) (hQh : IsClosed (Qh : Set Q)) :
    (∀ CF : ℝ, 0 < CF → ∀ fortin : V →L[ℝ] Vh,
        (∀ (v : V) (q : Qh), b (fortin v) q = b v q) → ‖fortin‖ ≤ CF →
          ∀ q : Qh, β / CF * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖) ∧
      ∀ βh : ℝ, 0 < βh → (∀ q : Qh, βh * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖) →
        ∃ fortin : V →L[ℝ] Vh, (∀ (v : V) (q : Qh), b (fortin v) q = b v q) ∧
          ‖fortin‖ ≤ ‖b‖ / βh

end MathlibExt.Analysis.FortinCriterionWanted
