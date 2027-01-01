/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.CSP.BasicSDPValue
public import MathlibExt.Computability.SemialgebraicInstance

/-!
# Computing the basic SDP value in polynomial time

For a fixed finite family of payoffs with rational values, the value $\operatorname{sdp}(I)$
(`Cslib.Complexity.CSP.PayoffInstance.sdpValue`) of the basic SDP relaxation of an instance $I$ of
the generalized CSP can be computed to within any additive $\eta > 0$ in time polynomial in the size
of $I$ and $\log(1/\eta)$ (`exists_isPolyTime_sdpValue_approx`).

Polynomial time is `MetaMathlibExt.ComplexityTheory.IsPolyTime`, for multi-stack Turing machines on
the canonical bitstring encodings. An instance is given by its number of variables and a list of
constraints with rational weights; natural numbers and rational numbers are encoded in binary.

## References

* [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC 2008)
  (not read; unverified)][raghavendra2008optimal]
* [P. Raghavendra and D. Steurer, *How to Round Any CSP* (FOCS 2009) (not read;
  unverified)][raghavendraSteurer2009round]
-/

@[expose] public section

namespace Cslib.Complexity.CSP

open MetaMathlibExt.ComplexityTheory

/-- **The basic SDP value is computable in polynomial time.** Fix $q \ge 1$, $k \ge 0$, $m \ge 0$
and a family of payoffs $P_0, \dots, P_{m-1} : [q]^k \to [0, 1]$ with rational values. There is a
polynomial-time function with the following property. Let $I$ be an instance of the generalized CSP
of this family on the variables $\{0, \dots, n - 1\}$, listed by finitely many entries, each a
constraint $(i, (v_1, \dots, v_k))$ with a rational weight, such that the probability of every
constraint under $I$ is the sum of the weights of its entries. Given $n$, this list, and a natural
number $r$ written in unary (the list of $r$ copies of `true`), the function returns a rational
number within $2^{-r}$ of $\operatorname{sdp}(I)$, the value of the basic SDP relaxation of $I$.

The encoding of an entry is that of the natural number $i$, the list of the natural numbers
$v_1, \dots, v_k$ and the rational weight, in binary, so the encoding length of the input measures
the size of $I$ plus $r$. This is computing $\operatorname{sdp}(I)$ to within $\eta = 2^{-r}$, and
hence to within any $\eta > 0$, in time polynomial in the size of $I$ and $\log(1/\eta)$. The
payoffs and the weights are rational because the input and the function must have finite
descriptions.

Source: [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC
2008) (not read; unverified)][raghavendra2008optimal]; [P. Raghavendra and D. Steurer, *How to Round
Any CSP* (FOCS 2009) (not read; unverified)][raghavendraSteurer2009round]. -/
public theorem_wanted exists_isPolyTime_sdpValue_approx {q k m : ℕ} [NeZero q]
    (payoff : Fin m → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1)
    (hpayoff : ∀ i y, ∃ s : ℚ, (payoff i y : ℝ) = s) :
    ∃ f : (ℕ × List (ℕ × List ℕ × ℚ)) × List Bool → ℚ, IsPolyTime f ∧
      ∀ (n : ℕ) (I : PayoffInstance (Fin n) payoff) (L : List ((Fin m × (Fin k → Fin n)) × ℚ)),
        (∀ c, (I.constraints c).toReal = ((L.filter fun t ↦ t.1 = c).map Prod.snd).sum) →
        ∀ r : ℕ, |(f ((n, L.map fun t ↦ (t.1.1, List.ofFn fun j ↦ (t.1.2 j : ℕ), t.2)),
          List.replicate r true) : ℝ) - I.sdpValue| ≤ 1 / 2 ^ r

end Cslib.Complexity.CSP
