# A square in a chain word makes a quadratic solution nonminimal

If a chain word of a solution of a quadratic word equation contains two consecutive copies of the same nonempty word, then the solution is not minimal.

Let $E$ be the quadratic word equation $\alpha = \beta$ and let $h : (\mathrm{var}(\alpha\beta) \cup \Sigma)^* \to \Sigma^*$ be a solution. If some chain word in the [chains representation](quadratic-chain-representation.md) of $h$ has a factor $uu$ with $u \ne \varepsilon$, then there is another solution $h'$ with

$$
|h'(\alpha)| < |h(\alpha)|.
$$

Minimality here ranges over all solutions, including those that erase variables; it is not the [length-minimality](../word-equation-algorithms/minimal-solutions/length-minimal-solution.md) among nonerasing solutions.

## Depends on

- [Chains representation of a quadratic solution](quadratic-chain-representation.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Filling positions characterize word-equation solutions](filling-positions-characterize-solutions.md)

## Expansion

Choose a shortest repeated pair of similar consecutive subchains. Corresponding positions in the two copies have equal occurrence labels at offsets differing by a common positive distance. The proof deletes the intervening equal factor from the affected occurrences of each variable. The filling-position correspondences show that the two evaluated sides remain equal, and the common positive distance makes the resulting solution strictly shorter.

The MFCS 2017 proceedings proof calls this Lemma 14. It prints the deletion argument in detail, while omitting the proofs of its two elementary position claims (Claims 15 and 16) for space. The MFCS 2019 paper restates the result as Lemma 11 in the chain-word terminology above.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 3, Definition 10 and Lemma 11.
- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 4, Lemma 14 and its proof (including Claims 15 and 16).
