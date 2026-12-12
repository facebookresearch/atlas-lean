# Chains representation of a quadratic solution

The chains representation of a solution of a quadratic word equation records how equal positions are linked through the two sides and through the two occurrences of each repeated variable; its chain words retain the order of the variable occurrences along those links.

Let $E$ be the quadratic word equation $\alpha = \beta$ and let $h$ be a solution. Use the relative positions, neighbours and siblings from [filling the positions](filling-positions-characterize-solutions.md). A **chain** is a sequence $r_1,\ldots,r_m$ such that:

1. $r_1$ belongs to a constant or to a variable occurring once in $\alpha\beta$;
2. $r_2$ is the neighbour of $r_1$;
3. after an internal position, move to its sibling and then to that sibling's neighbour; and
4. $r_m$ belongs to a constant or to a variable occurring once in $\alpha\beta$.

Quadraticity makes every internal position belong to a variable with exactly two occurrences, so its sibling is unique. For an internal position $(x,i,d)$ retain only $(x,i)$. The word formed by these labels for $r_2,\ldots,r_{m-1}$ is the **chain word** of the chain. Two subchains are **similar** when they have the same chain word.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Filling positions characterize word-equation solutions](filling-positions-characterize-solutions.md)

## Proof depends on

None.

## Expansion

When every filling-position equivalence class contains a constant position, each nonconstant position with a sibling lies in exactly one chain, while each constant position and each position without a sibling occurs at an endpoint of two dual chains. The sum of the chain lengths therefore controls the length of the solution. Reversing a chain and exchanging internal positions with their siblings gives its dual.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 3, Definition 6 (chains representation), Remarks 7–9 (coverage, dual chains and the regular case), and Definition 10 (chain words and similarity).
