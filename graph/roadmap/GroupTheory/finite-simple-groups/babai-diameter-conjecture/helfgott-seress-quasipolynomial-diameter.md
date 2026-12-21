# Helfgott–Seress quasipolynomial diameter bound for $A_n$ and $S_n$

There exists an absolute constant $C > 0$ such that for every integer $n \ge 3$, the alternating group $A_n$ and symmetric group $S_n$ satisfy $\mathrm{diam}(G) \le \exp\bigl(C (\log n)^4 \log \log n\bigr)$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 3$ and $G \in \{A_n, S_n\}$, the worst-case Cayley diameter satisfies

$$\mathrm{diam}(G) \le \exp\!\left(C (\log n)^4 \log \log n\right),$$

where $\log$ is the natural logarithm. This quasipolynomial bound holds uniformly over all generating sets and breaks the $\exp(\sqrt{n \ln n})$ element-order barrier of Babai and Seress (1988).

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on


- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/simplicity-of-alternating-groups/alternating-group-simple.md)
- [Babai–Seress reduction of transitive permutation group diameter to alternating factors](babai-seress-transitive-diameter-reduction.md)
- [Lower bound on the size of a separating set for permutations](permutation-set-base-size-bound.md)
- [A stabilizer-chain lower bound on the number of cosets met by a product set](permutation-stabilizer-chain-coset-count.md)
- [Conjugation either yields a pointwise fixer or produces many elements](conjugation-creation-dichotomy.md)

## Expansion

1. **Stabilizer setup and descent.** The [base-size bound](permutation-set-base-size-bound.md) and the [stabilizer-chain coset count](permutation-stabilizer-chain-coset-count.md) give the initial counting estimates. Expand the remaining Pyber-style small-base and split-set arguments, including the passage from coset counts to restrictions of setwise stabilizers and the pointwise-stabilizer intersections. Account for the small-support existence argument of Lemma 3.19 and its conversion to a short word in the descent of Lemma 6.3.
2. **Growth and creation.** The [conjugation dichotomy](conjugation-creation-dichotomy.md) gives the creation step. Expand how the proof uses the created elements to lengthen a stabilizer chain while keeping its successive image sets large, including the exit and descent alternatives of Proposition 6.4. This is growth of chain length under passage to a larger product set, not a dichotomy between quasipolynomial tripling and concentration in stabilizer cosets.
3. **Splitting, double transitivity, and alternating actions.** Expand Babai's splitting argument (Proposition 5.2 and Corollary 5.3) for extending the chain. Separately account for the alternating action on a large subset of the stabilized tuple (Lemma 3.18), the giant action on the large orbit when a large alternating section is present (Lemma 3.11), and the short generators of a doubly transitive subgroup on that orbit (Corollary 4.7). Explain how the existing Babai–Seress reduction (their Theorem 1.4, cited as Theorem 1.1 by Helfgott and Seress) enters Lemma 6.3 and the induction on smaller degrees.
4. **Exit and word-length bound.** Track the length needed to obtain a nonidentity element moving at most $\varepsilon n$ points for a fixed $\varepsilon<1/3$. This is the exit used in the source; it does not require a 3-cycle or an element of support $O(\log n)$. Expand the use of the Babai–Beals–Seress small-support diameter bound (Theorem 1.4), the iteration and recurrence estimates of Proposition 6.5 and Theorem 6.6, and the extra odd generator needed to pass from coverage of $A_n$ to coverage of $S_n$.

## Sources

- H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*, Ann. of Math. 179(2) (2014), 611–658, Main Theorem, [DOI: 10.4007/annals.2014.179.2.4](https://doi.org/10.4007/annals.2014.179.2.4).
