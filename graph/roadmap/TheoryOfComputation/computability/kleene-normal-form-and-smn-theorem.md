# Kleene's enumeration and s-m-n theorems

There exist a primitive recursive relation $T \subseteq \mathbb{N}^4$ (Kleene's $T$-predicate), a primitive recursive function $U : \mathbb{N} \to \mathbb{N}$, and for every $k \ge 1$ a primitive recursive bijection $j_k : \mathbb{N}^k \to \mathbb{N}$ with primitive recursive projections such that, defining for every $k \ge 1$, every $e \in \mathbb{N}$ and all $x_1, \dots, x_k \in \mathbb{N}$ the partial value

$$\{e\}(x_1, \dots, x_k) \simeq U\bigl(\mu y.\, T(k, e, j_k(x_1, \dots, x_k), y)\bigr)$$

(where $\mu y.\, R(y)$ is the least $y \in \mathbb{N}$ satisfying $R(y)$ if one exists and is undefined otherwise, and $\simeq$ denotes Kleene equality: both sides are undefined, or both are defined and equal), the following two properties hold:

1. *(Enumeration theorem.)* For every $k \ge 1$, the $(k + 1)$-ary partial function $(e, x_1, \dots, x_k) \mapsto \{e\}(x_1, \dots, x_k)$ is partial recursive, and for every $k$-ary partial recursive function $F : \mathbb{N}^k \rightharpoonup \mathbb{N}$ there exists $e \in \mathbb{N}$ such that $F(x_1, \dots, x_k) \simeq \{e\}(x_1, \dots, x_k)$ for all $x_1, \dots, x_k \in \mathbb{N}$.
2. *(Kleene's $S^m_n$ theorem.)* For every $m \ge 1$ and $n \ge 1$, there exists an $(m + 1)$-ary primitive recursive function $S^m_n : \mathbb{N}^{m + 1} \to \mathbb{N}$ such that, for all $e, x_1, \dots, x_m, y_1, \dots, y_n \in \mathbb{N}$,

    $$\{S^m_n(e, x_1, \dots, x_m)\}(y_1, \dots, y_n) \simeq \{e\}(x_1, \dots, x_m, y_1, \dots, y_n).$$

## Remarks

In van Oosten's register-machine presentation, $j_1$ is the identity and $j_{k + 1}(x_1, \dots, x_{k + 1}) = j(j_k(x_1, \dots, x_k), x_{k + 1})$ for the diagonal pairing bijection $j(a, b) = \frac{1}{2}(a + b)(a + b + 1) + a$ (Section 2.1.1, Definition 2.1.4, pp. 10–11), $T(k, e, x, y)$ states that $e$ codes a register-machine program and $y$ codes a terminating computation of that program on input $j^k_1(x), \dots, j^k_k(x)$, and $U(y)$ extracts the first register's final value (Section 2.3, pp. 17–19). When $e$ does not code a register-machine program, setting $S^m_n(e, x_1, \dots, x_m) = e$ leaves both sides undefined (Theorem 2.4.1, p. 20). Sørensen and Urzyczyn recall Kleene's normal form with projection $\pi_2$ and $S^m_n$ for $m, n \ge 0$ without proof (Section 11.5, p. 177). The [parametrized s-m-n theorem](exists-computable-code.md) produces a computable map into partial recursive codes; Kleene's $S^m_n$ theorem stated here gives primitive recursive functions $S^m_n$ as required by the realizer constructions for [the first](../../Logic/proof-theory/heyting-arithmetic/realizer-of-the-first-implicational-axiom-scheme.md) and [second](../../Logic/proof-theory/heyting-arithmetic/realizer-of-the-second-implicational-axiom-scheme.md) implicational axiom schemes.

## Depends on

No page: the statement uses only primitive recursive and partial recursive functions on $\mathbb{N}$.

## Proof depends on

None.

## Sources

- J. van Oosten, *Basic Computability Theory*, lecture notes, Department of Mathematics, Utrecht University, 1993, revised 2013, <https://webspace.science.uu.nl/~ooste110/syllabi/compthmoeder.pdf>: Chapter 2, Section 2.1.1, Definition 2.1.4, p. 11 ($j_k$ and projections); Section 2.2, Definition 2.2.1, pp. 16–17 (Kleene equality and partial recursive functions); Section 2.3, Theorem 2.3.1, pp. 17–19 (Kleene's $T$-predicate, $U$ and the Enumeration Theorem); Section 2.4, Theorem 2.4.1, p. 20 (Kleene's $S^m_n$-theorem with primitive recursive $S^m_n$).
- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 11.5, p. 177 (recalling Kleene's normal form theorem and $S^m_n$ theorem).
