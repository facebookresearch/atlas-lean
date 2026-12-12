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

- [A square in a chain word makes a quadratic solution nonminimal](quadratic-chain-word-square-nonminimal.md)
- [Doubly exponential bound on length-minimal solutions](../word-equation-algorithms/minimal-solutions/doubly-exponential-bound-on-length-minimal-solutions.md)

## Expansion

Variables occurring once can first be replaced by their values in a minimal solution: Proposition 2 produces an equation of length less than $2|\alpha\beta|$ over the twice-occurring variables and a minimal solution of the same length. Variables mapped to the empty word can likewise be deleted before applying a bound stated for nonerasing length-minimal solutions. The chains framework then uses the general double-exponential bound together with the chain-word shortening lemma to make the bound depend on $V_2$, not on the total number of symbols in the equation.

The MFCS 2019 proceedings version states the resulting estimate as Proposition 16 and explains the ingredients preceding it, but does not print a separate proof of that proposition. No sharper bound or uniform constant is asserted here.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Proposition 2 (removing once-occurring variables), Section 3, Lemma 11 (chain-word shortening), and Proposition 16 with the discussion immediately preceding it (chain and minimal-solution bounds in terms of $V_2$).
