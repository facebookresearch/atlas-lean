# Post correspondence reduces to finite satisfiability of FO² with two linear orders and a total preorder

Let $I = (u_1, v_1), \ldots, (u_k, v_k)$, with $u_j, v_j \in \{0, 1\}^*$, be an instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), and recall that a [solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of $I$ is a non-empty finite sequence $i_1, \ldots, i_m$ with $u_{i_1} \cdots u_{i_m} = v_{i_1} \cdots v_{i_m}$. A *total preorder* is a reflexive, transitive and total binary relation. For every instance $I$ there is a sentence $\varphi_I$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$ over binary symbols $\leq_1, \leq_2, \precsim_3$ and finitely many unary symbols, computable from $I$, such that $\varphi_I$ has a finite model in which $\leq_1$ and $\leq_2$ are linear orders and $\precsim_3$ is a total preorder if and only if $I$ has a solution.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

None.

## Expansion

- Prove that the instance $h(I)$ over the alphabet $\{0, 1, 0', 1'\}$, obtained by the homomorphism $h(0) = 00'$, $h(1) = 11'$, has a solution if and only if $I$ has one (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Define the unary relations $U$ and $V$ marking the positions of the two words (Schwentick and Zeume, proof of Theorem 4.3).
- Define the unary relations $A_0, A_1$ marking the letter at each position (Schwentick and Zeume, proof of Theorem 4.3).
- Define the unary relation $M$ marking the positions that carry a marked letter $0'$ or $1'$ (Schwentick and Zeume, proof of Theorem 4.3).
- Define the unary relations $W_1, \ldots, W_k$ marking the index of the word each position belongs to (Schwentick and Zeume, proof of Theorem 4.3).
- Define the unary relations $P_1, \ldots, P_\ell$ marking the position within that word (Schwentick and Zeume, proof of Theorem 4.3).
- Define the intended model $M(\vec\imath)$ of a solution $\vec\imath$ of $h(I)$ (Schwentick and Zeume, proof of Theorem 4.3).
- Define the conditions that the sentence $\varphi_{\mathrm{words}}$ expresses, over $\precsim_3$ in place of $\precsim_2$, with every element of a $\precsim_3$-class $E$ of index $j$ lying in $U$ and in exactly one $P_p$ with $p \le |u_j|$, or in $V$ and in exactly one $P_p$ with $p \le |v_j|$ (Schwentick and Zeume, proof of Theorem 4.3).
- Define the formula $\varphi_3(x, y)$, which says that $x \prec_3 y$, or $x \sim_3 y$ with $x \in P_i$ and $y \in P_j$ for some $i < j$ (Schwentick and Zeume, proof of Theorem 4.3).
- Define the conditions that the sentence $\varphi_{2\text{-order}}$ expresses (Schwentick and Zeume, proof of Theorem 4.3).
- Define the conditions that the sentence $\varphi_{\mathrm{symbols}}$ expresses (Schwentick and Zeume, proof of Theorem 4.3).
- Prove that the conditions of $\varphi_{\mathrm{words}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\leq_1$, $\leq_2$, $\precsim_3$ and the unary symbols (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Prove that the conditions of $\varphi_{2\text{-order}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\leq_1$, $\leq_2$, $\precsim_3$ and the unary symbols (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Prove that the conditions of $\varphi_{\mathrm{symbols}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\leq_1$, $\leq_2$, $\precsim_3$ and the unary symbols (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Prove that in every model of $\varphi_{\mathrm{words}}$ the formula $\varphi_3$ induces a linear order on the elements of $U$ and on the elements of $V$ (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Prove that in every model of $\varphi_{\mathrm{words}}$ the orders that $\varphi_3$ induces on $U$ and on $V$ begin with an unmarked element, alternate between unmarked and marked elements and end with a marked element (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Prove that if $\vec\imath$ is a solution of $h(I)$, then $M(\vec\imath)$ is a model of $\varphi_I = \varphi_{\mathrm{symbols}} \wedge \varphi_{\mathrm{words}} \wedge \varphi_{2\text{-order}}$ (stated without proof in Schwentick and Zeume, proof of Theorem 4.3).
- Prove that $\varphi_I$ is computable from $I$ (not covered in Schwentick and Zeume, proof of Theorem 4.3).

## Sources

- T. Schwentick and T. Zeume, "Two-variable logic with two order relations", *Logical Methods in Computer Science* 8(1), Paper 15, 2012, doi:10.2168/LMCS-8(1:15)2012; read as arXiv:1110.1439v3, <https://arxiv.org/abs/1110.1439v3>: Theorem 4.3 and its proof.
