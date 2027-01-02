# Khrapchenko's theorem: $\Omega(n^2)$ De Morgan formula lower bound for Parity

The De Morgan formula size of any Boolean function is bounded below by the normalized edge density between its accepting and rejecting inputs in the Boolean hypercube, giving a tight $\Omega(n^2)$ lower bound for the $n$-bit parity function.

**Theorem (Khrapchenko, 1971).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function, let $A \subseteq f^{-1}(0)$ and $B \subseteq f^{-1}(1)$ be nonempty subsets, and let $H(A, B) = \{(x, y) \in A \times B : d_H(x, y) = 1\}$ be the set of Hamming-distance-$1$ pairs between $A$ and $B$. Then the minimum leaf count $L(f)$ (the minimum number of input-leaf occurrences—which is one more than the minimum number of binary $\land$/$\lor$ gates in a De Morgan formula for $f$ without constant leaves, and is at most $\mathrm{size}(f) + 1$) of any De Morgan formula (over $\{\land, \lor, \neg\}$) computing $f$ satisfies

$$
L(f) \ge \frac{|H(A, B)|^2}{|A| \cdot |B|}.
$$

In particular, for $n\ge1$ and the $n$-bit parity function $\mathrm{PARITY}_n(x) = \bigoplus_{i=1}^n x_i$, taking $A = \mathrm{PARITY}_n^{-1}(0)$ and $B = \mathrm{PARITY}_n^{-1}(1)$ yields $L(\mathrm{PARITY}_n) \ge n^2$.

## Depends on

- [Is Formula](../../minimum-circuit-size-problem/is-formula.md)
- [Leaf Size](../../minimum-circuit-size-problem/leaf-size.md)

## Proof depends on

None.

## Expansion

Using the De Morgan formula circuit model ([formulas](../../minimum-circuit-size-problem/is-formula.md) and [leaf count](../../minimum-circuit-size-problem/leaf-size.md)), define Khrapchenko's formal-complexity measure $\mu(f) = \max_{\varnothing\ne A \subseteq f^{-1}(0),\, \varnothing\ne B \subseteq f^{-1}(1)} |H(A, B)|^2 / (|A|\,|B|)$ for nonconstant functions, set $\mu(f)=0$ for constants, and prove by structural induction on De Morgan formulas (with negations pushed to input literals) that: (1) $\mu(x_i) = \mu(\neg x_i) = 1$ since each literal changes on at most one incident hypercube edge per input; and (2) $\mu$ is subadditive under $\land$ and $\lor$ via Cauchy–Schwarz (splitting $A = A_1 \cup A_2$ for $f_1 \land f_2$ or $B = B_1 \cup B_2$ for $f_1 \lor f_2$ yields $\mu(f_1 \land f_2) \le \mu(f_1) + \mu(f_2)$). Conclude $L(f) \ge \mu(f)$, and evaluate on $\mathrm{PARITY}_n$ for $n\ge1$, where $|A| = |B| = 2^{n-1}$ and $|H(A, B)| = n \cdot 2^{n-1}$.

## Sources

- V. M. Khrapchenko, "A method of determining lower bounds for the complexity of $\Pi$-schemes", *Mathematical Notes* 10(1) (1971), 474–479.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 6.
