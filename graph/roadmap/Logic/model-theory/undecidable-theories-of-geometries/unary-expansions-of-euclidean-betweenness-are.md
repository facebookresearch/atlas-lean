# Unary expansions of Euclidean betweenness are Π¹₁-hard

For every n ≥ 2, the first-order theory of all expansions of (ℝⁿ, β) by one unary predicate is Π¹₁-hard; in particular the monadic Π¹₁-theory of (ℝⁿ, β) is not arithmetical.

**Theorem (Kuusisto, Meyers and Virtema).** Let $n \ge 2$. The first-order theory of the [unary expansion class](affine-betweenness-structures.md) $\mathcal E(\mathbb R^n, \beta)$ of the Euclidean betweenness structure is $\Pi^1_1$-hard. Consequently the monadic $\Pi^1_1$-theory of $(\mathbb R^n, \beta)$, the set of sentences $\forall P_1 \cdots \forall P_k\,\varphi$, a block of universal quantifiers over sets followed by a first-order $\varphi$ in $\{\beta, P_1, \dots, P_k\}$, true in $(\mathbb R^n, \beta)$ (the logic $\forall$MSO of Section 2.2), is not arithmetical (Corollary 4.17).

This refutes a conjecture of Aiello and van Benthem.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/computability/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Labelled recurrence grids are uniformly interpretable in Euclidean Cartesian frames](labelled-recurrence-grids-are-interpretable-in-euclidean-cartesian-frames.md)

## Expansion

The proof follows that of the [$\Sigma^0_1$-hardness theorem](unary-expansions-of-planar-betweenness-are.md), interpreting labeled recurrence grids instead of supergrids (Lemma 4.14), and reduces the complement of Harel's recurrent tiling problem, which is $\Sigma^1_1$-complete: does a tile set tile the quadrant with a designated tile occurring infinitely often in the first column? A complete expansion links pages for that $\Sigma^1_1$-completeness (Harel; Theorem 2.3 of the source) and for the interpretation of recurrence grids (Lemma 4.14).

- Prove that $t$-recurrent $T$-tilability of the grid is expressed by a first-order sentence $\varphi_{(t, T)}$, computable from $(t, T)$, on expansions of the recurrence grid (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Lemma 2.6).
- Prove that $S$-labelled Cartesian frames with domain $\mathbb R^n$ are defined among the expansions $(\mathbb R^n, \beta, P, p_0, p_x, p_y)$ by a first-order sentence computable from $S$ (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Lemma 4.12).
- Prove that a uniform interpretation $I$ of a class $\mathcal A$ in a class $\mathcal C$ satisfies, for every first-order sentence $\varphi$ of the vocabulary of $\mathcal A$: some structure of $\mathcal A$ satisfies $\varphi$ if and only if some structure of $\mathcal C$ satisfies $I(\varphi)$ (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Lemma 2.1).
- Prove that $(t, T)$ is a positive instance of the recurrent tiling problem if and only if some expansion of $(\mathbb R^n, \beta)$ to the vocabulary $\{\beta, P, p_0, p_x, p_y\}$ satisfies $\varphi^T_{\mathrm{Cf}} \wedge K(\varphi_{(t, T)})$, where $\varphi^T_{\mathrm{Cf}}$ is the sentence defining the $T$-labelled Cartesian frames and $K$ is the interpretation of labelled recurrence grids in labelled Cartesian frames (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, proof of Theorem 4.16).
- Find a source for the last step: replacing $p_0$, $p_x$ and $p_y$ by existentially quantified variables and negating the result reduces the complement of the recurrent tiling problem to the first-order theory of the unary expansion class of $(\mathbb R^n, \beta)$.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, pp. 1–23, <https://doi.org/10.2168/LMCS-9(4:26)2013>; numbers from arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Section 4: Lemma 4.14, Theorem 4.16 and Corollary 4.17; Theorem 2.3 (recurrent tiling).
- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1):224–248, 1986, <https://doi.org/10.1145/4904.4993>: $\Sigma^1_1$-completeness of the recurrent tiling problem, as recalled in Section 2.4 (Theorem 2.3) of the version of the first source read.
