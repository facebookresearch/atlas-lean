# The intermediate value theorem is strongly Weihrauch equivalent to interval choice

The intermediate value theorem has exactly the uniform computational content of choosing a point from a closed interval given by negative information.

**The problem.** Let $\mathcal C[0,1]$ be the represented space of continuous functions $[0,1] \to \mathbb R$ and $[0,1]$ carry its Cauchy representation, as described in [Representation of continuous functions](representation-of-continuous-functions.md) and [Cauchy representation](cauchy-representation.md), respectively. The [intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) yields the problem

$$
\mathrm{IVT} :\subseteq \mathcal C[0,1] \rightrightarrows [0,1], \qquad \mathrm{IVT}(f) = \{ x \in [0,1] : f(x) = 0 \},
$$

with $\operatorname{dom}(\mathrm{IVT}) = \{ f \in \mathcal C[0,1] : f(0) \cdot f(1) < 0 \}$.

**Theorem (Brattka and Gherardi).** $\mathrm{IVT} \equiv_{sW} \mathrm C_I$, where $\mathrm C_I$ is [interval choice](closed-choice-and-interval-choice.md) and $\equiv_{sW}$ is strong [Weihrauch equivalence](weihrauch-reducibility-of-problems.md). Equivalently, $\mathrm{IVT} \equiv_{sW} \mathrm{CC}_{[0,1]}$.

**Consequences.** Since $\mathrm C_I$ is discontinuous, so is $\mathrm{IVT}$, and in particular no computable procedure finds a zero of every sign-changing continuous function from a name of it. Every computable $f$ in the domain nevertheless has a computable zero. Every single-valued problem into a computable metric space that is Weihrauch reducible to $\mathrm C_I$ is computable. Restricted to functions with a unique zero, $\mathrm{IVT}$ is such a problem, with values in $[0,1]$, so the unique zero is computable uniformly in $f$.

**About the proof.** Both reductions pass through the boundedness formulation of interval choice. A *left name* of a real $a$ is a sequence of rationals $(q_n)$ with $a = \sup_n q_n$, and a *right name* of $b$ is a sequence $(r_n)$ with $b = \inf_n r_n$; one may assume that left names are strictly increasing and right names strictly decreasing. The problem $\mathrm B_I$ asks, given a left name of $a$ and a right name of $b$ with $a \le b$, for a real $x$ with $a \le x \le b$. Its restriction $\mathrm B_I'$ to $a, b \in (0,1)$ is strongly equivalent to it, and $\mathrm B_I' \equiv_{sW} \mathrm B_I \equiv_{sW} \mathrm C_I$.

- *$\mathrm{IVT} \le_{sW} \mathrm B_I$.* Start from $q_0 = 0$ and $r_0 = 1$. At step $n+1$, search for at most $n$ steps for the pair of rationals with $q_n < q_{n+1} < r_{n+1} < r_n$ and $f(q_{n+1}) \cdot f(r_{n+1}) < 0$ that has the smallest difference $r_{n+1} - q_{n+1}$ among those found. If none is found, put $q_{n+1} = q_n$ and $r_{n+1} = r_n$. The limits $y = \sup_n q_n$ and $z = \inf_n r_n$ satisfy $[y,z] \subseteq f^{-1}\{0\}$, so any $x$ with $y \le x \le z$ is a zero of $f$.
- *$\mathrm B_I' \le_{sW} \mathrm{IVT}$.* Take a strictly increasing rational sequence $(q_k)$ and a strictly decreasing rational sequence $(r_k)$ with $y = \sup_k q_k \le \inf_k r_k = z$, and with $0 < q_0$ and $r_0 < 1$. Let $f_n$ be the polygon with vertices

    $$
    (0,-1),\ (q_0, -2^{-1}),\ \dots,\ (q_n, -2^{-n-1}),\ (r_n, 2^{-n-1}),\ \dots,\ (r_0, 2^{-1}),\ (1,1).
    $$

    Strict monotonicity and $0 < q_0 \le q_n < r_n \le r_0 < 1$ list the abscissae in strictly increasing order, so $f_n$ is a function on $[0,1]$. The sequence $(f_n)$ converges effectively to a continuous $f$ with $f(0) \cdot f(1) < 0$ and $f^{-1}\{0\} = [y,z]$, so any zero of $f$ solves the instance.

## Depends on

- [Representation of continuous functions](representation-of-continuous-functions.md)
- [Cauchy representation](cauchy-representation.md)
- [Solving a multivalued problem](solving-a-multivalued-problem.md)
- [Closed choice and interval choice](closed-choice-and-interval-choice.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Proof depends on

- [Realizers of multivalued problems](represented-spaces-and-realizers.md)
- [Cauchy representation](cauchy-representation.md)
- [Computable and continuous problems](computable-and-continuous-problems.md)
- [Closed choice and interval choice](closed-choice-and-interval-choice.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

- Proof prerequisite not yet a page: the boundedness principles B_I and B_I′ on left and right names and their equivalence with interval choice, B_I′ ≡_sW B_I ≡_sW C_I (source Definition 3.2, p. 12; Lemma 3.5, p. 14; Proposition 3.6, pp. 14–15).
- Prerequisites of the consequences paragraph, not yet pages: discontinuity of C_I; C_I is Weihrauch reducible to weak Kőnig's lemma (source Proposition 4.6 together with the compact-choice results of Section 2); and every single-valued weakly computable problem into a computable metric space is computable (source Corollary 2.11, p. 11).

## Sources

- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*, arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definition 6.1 and Theorem 6.2 with its proof, and the list of consequences around them (pp. 28–29); Definition 3.1, item 3, and Definition 3.2 with the remarks on left and right names (p. 12); Lemma 3.5 (p. 14) and Proposition 3.6 (pp. 14–15); Corollary 2.11 (p. 11). Published in Bull. Symbolic Logic 17(1) (2011) 73–117, [doi:10.2178/bsl/1294186663](https://doi.org/10.2178/bsl/1294186663); numbering and pages were checked in arXiv v4 only.
- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Example 1.5 (p. 4) and Theorem 7.34 (p. 27), with the appendix note on Example 4.3 attributing the classification to the Bulletin paper, Theorem 6.2 (p. 53). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11); numbering and pages were checked in arXiv v4 only.
