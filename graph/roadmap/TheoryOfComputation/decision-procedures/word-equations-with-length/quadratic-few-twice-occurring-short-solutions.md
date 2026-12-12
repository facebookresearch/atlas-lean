# Few twice-occurring variables bound quadratic solution length

For a quadratic word equation, the length of a minimal solution is the equation length times a double-exponential function only of the number of variables that occur twice.

Let $\alpha = \beta$ be a quadratic word equation over a terminal alphabet $\Sigma$ with at least two letters. Write

$$
V_2 = \bigl|\{x \in \mathrm{var}(\alpha\beta) : |\alpha\beta|_x = 2\}\bigr|.
$$

If the equation has a solution, it has one for which every chain in its [chains representation](quadratic-chain-representation.md) has length at most

$$
2^{\,2^{O(V_2^4)}}.
$$

Moreover, every minimal solution $h$, where variables may be mapped to the empty word and minimality ranges over all such solutions, satisfies

$$
|h(\alpha)| \le |\alpha\beta|\, 2^{\,2^{O(V_2^4)}}.
$$

The constants hidden by the $O(V_2^4)$ notation are absolute; the source gives no explicit numerical value.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Chains representation of a quadratic solution](quadratic-chain-representation.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Doubly exponential bound on length-minimal solutions](../word-equation-algorithms/minimal-solutions/doubly-exponential-bound-on-length-minimal-solutions.md)

## Expansion

The discussion immediately preceding Proposition 16 says that its chain-length and minimal-solution estimates are derived from the known double-exponential upper bound for minimal solutions of general word equations. The proceedings version then states Proposition 16 without a separate proof. It does not identify Proposition 2 or the chain-square lemma as the steps that remove dependence on the equation length, so this page records no more detailed proof route.

No sharper bound or uniform constant is asserted here.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 4, the discussion immediately preceding Proposition 16 (crediting the general upper bound on minimal-solution lengths), and Proposition 16 (the chain and minimal-solution bounds in terms of $V_2$).
