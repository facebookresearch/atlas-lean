# Post correspondence reduces to finite satisfiability of FO² with two total preorders

Let $I = (u_1, v_1), \ldots, (u_k, v_k)$, with $u_j, v_j \in \{0, 1\}^*$, be an instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), and recall that a [solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of $I$ is a non-empty finite sequence $i_1, \ldots, i_m$ with $u_{i_1} \cdots u_{i_m} = v_{i_1} \cdots v_{i_m}$. A *total preorder* is a reflexive, transitive and total binary relation. For every instance $I$ there is a sentence $\varphi_I$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$ over two binary symbols $\precsim_1, \precsim_2$ and finitely many unary symbols, computable from $I$, such that $\varphi_I$ has a finite model in which $\precsim_1$ and $\precsim_2$ are total preorders if and only if $I$ has a solution.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

None.

## Expansion

- Define the unary relations $U$ and $V$ marking the positions of the two words (Schwentick and Zeume, proof of Theorem 4.2).
- Define the unary relations $A_0, A_1$ marking the letter at each position (Schwentick and Zeume, proof of Theorem 4.2).
- Define the unary relations $W_1, \ldots, W_k$ marking the index of the word each position belongs to (Schwentick and Zeume, proof of Theorem 4.2).
- Define the unary relations $P_1, \ldots, P_\ell$ marking the position within that word (Schwentick and Zeume, proof of Theorem 4.2).
- Define the intended model $M(\vec\imath)$ of a solution $\vec\imath$ (Schwentick and Zeume, proof of Theorem 4.2).
- Define the conditions that the sentence $\varphi_{\mathrm{symbols}}$ expresses (Schwentick and Zeume, proof of Theorem 4.2).
- Define the conditions that the sentence $\varphi_{\mathrm{words}}$ expresses (Schwentick and Zeume, proof of Theorem 4.2).
- Define the conditions that the sentence $\varphi_{\mathrm{order}}$ expresses (Schwentick and Zeume, proof of Theorem 4.2).
- Prove that the conditions of $\varphi_{\mathrm{symbols}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\precsim_1$, $\precsim_2$ and the unary symbols (stated without proof in Schwentick and Zeume, proof of Theorem 4.2).
- Prove that the conditions of $\varphi_{\mathrm{words}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\precsim_1$, $\precsim_2$ and the unary symbols (stated without proof in Schwentick and Zeume, proof of Theorem 4.2).
- Prove that the conditions of $\varphi_{\mathrm{order}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\precsim_1$, $\precsim_2$ and the unary symbols (stated without proof in Schwentick and Zeume, proof of Theorem 4.2).
- Prove that if $\vec\imath$ is a solution of $I$, then $M(\vec\imath)$ is a model of $\varphi_I = \varphi_{\mathrm{symbols}} \wedge \varphi_{\mathrm{words}} \wedge \varphi_{\mathrm{order}}$ (stated without proof in Schwentick and Zeume, proof of Theorem 4.2).
- Prove that $\varphi_I$ is computable from $I$ (stated without proof in Schwentick and Zeume, proof of Theorem 4.2).

## Sources

- T. Schwentick and T. Zeume, "Two-variable logic with two order relations", *Logical Methods in Computer Science* 8(1), Paper 15, 2012, doi:10.2168/LMCS-8(1:15)2012; read as arXiv:1110.1439v3, <https://arxiv.org/abs/1110.1439v3>: Theorem 4.2 and its proof.
