# Post correspondence reduces to finite satisfiability of FO² with two linear orders and a total preorder

Let $I = (u_1, v_1), \ldots, (u_k, v_k)$, with $u_j, v_j \in \{0, 1\}^*$, be an instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), and recall that a [solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of $I$ is a non-empty finite sequence $i_1, \ldots, i_m$ with $u_{i_1} \cdots u_{i_m} = v_{i_1} \cdots v_{i_m}$. A *total preorder* is a reflexive, transitive and total binary relation. For every instance $I$ there is a sentence $\varphi_I$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$ over binary symbols $\leq_1, \leq_2, \precsim_3$ and finitely many unary symbols, computable from $I$, such that $\varphi_I$ has a finite model in which $\leq_1$ and $\leq_2$ are linear orders and $\precsim_3$ is a total preorder if and only if $I$ has a solution.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

None.

## Expansion

- Prove that the instance $h(I)$ over the alphabet $\{0, 1, 0', 1'\}$, obtained by the homomorphism $h(0) = 00'$, $h(1) = 11'$, has a solution if and only if $I$ has one (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define, for a solution $\vec\imath = i_1, \ldots, i_m$ of $h(I)$ with $u = u'_{i_1} \cdots u'_{i_m} = v'_{i_1} \cdots v'_{i_m} = v$, where $(u'_j, v'_j) = (h(u_j), h(v_j))$, the intended model $M(\vec\imath)$: its universe is the set of the $2|u|$ positions $u[1], \ldots, u[|u|]$ of $u$ and $v[1], \ldots, v[|u|]$ of $v$; $u[1] <_1 v[1] <_1 u[2] <_1 v[2] <_1 \cdots <_1 u[|u|] <_1 v[|u|]$; $v[1] <_2 u[1] <_2 v[2] <_2 u[2] <_2 \cdots <_2 v[|u|] <_2 u[|u|]$; the classes of $\precsim_3$ are the sets $C_j$ of the positions of $u'_{i_j}$ in $u$ and of $v'_{i_j}$ in $v$, with $C_i \prec_3 C_j$ for $i < j$; and its unary relations are those of the next steps (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the unary relations $U$ and $V$ of $M(\vec\imath)$: $U$ is the set of positions of $u$ and $V$ the set of positions of $v$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the unary relations $A_0$ and $A_1$ of $M(\vec\imath)$: a position is in $A_\sigma$ exactly when it carries $\sigma$ or $\sigma'$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the unary relation $M$ of $M(\vec\imath)$ as the set of positions that carry a marked letter $0'$ or $1'$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the unary relations $W_1, \ldots, W_k$ of $M(\vec\imath)$: if position $i$ of $u$ lies in the factor $u'_{i_t}$ and $i_t = j$, then $u[i] \in W_j$, and likewise for $v$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the unary relations $P_1, \ldots, P_\ell$ of $M(\vec\imath)$, where $\ell$ is the greatest length of $u'_1, \ldots, u'_k, v'_1, \ldots, v'_k$: if position $i$ of $u$ is the $p$th position of its factor $u'_{i_t}$, then $u[i] \in P_p$, and likewise for $v$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the conditions of $\varphi_{\mathrm{words}}$: every $\precsim_3$-class $E$ has an index $j$ such that all elements of $E$ are in $W_j$, every element of $E$ lies in $U$ and in exactly one $P_p$ with $p \le |u'_j|$, or in $V$ and in exactly one $P_p$ with $p \le |v'_j|$, for each $p \le |u'_j|$ the set $E \cap P_p \cap U$ has exactly one element $e$, and for each $p \le |v'_j|$ the set $E \cap P_p \cap V$ has exactly one element $e$, where in both cases $e \in A_\sigma$ exactly when the $p$th letter of the word is $\sigma$ or $\sigma'$, and $e \in M$ exactly when that letter is marked (Schwentick and Zeume, 2012, proofs of Theorems 4.2 and 4.3).
- Define the formula $\varphi_3(x, y)$, which says that $x \prec_3 y$, or $x \sim_3 y$ with $x \in P_i$ and $y \in P_j$ for some $i < j$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the conditions of $\varphi_{2\text{-order}}$: for all $x, y \in U$, $x <_1 y$ if and only if $x <_2 y$, and $x <_2 y$ if and only if $\varphi_3(x, y)$; and likewise for all $x, y \in V$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Define the conditions of $\varphi_{\mathrm{symbols}}$, where $\varphi_{\mathrm{bi}}(x, y)$ says that $x \le_1 y$ and $y \le_2 x$: for positions $x \ne y$, $\varphi_{\mathrm{bi}}(x, y)$ holds only if $x \in U$, $y \in V$ and $x$ and $y$ agree on $A_0$, $A_1$ and $M$; for every position $x$ there is a position $y$ with $\varphi_{\mathrm{bi}}(x, y)$; and for every position $y$ there is a position $x$ with $\varphi_{\mathrm{bi}}(x, y)$ (Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that the conditions of $\varphi_{\mathrm{words}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\leq_1$, $\leq_2$, $\precsim_3$ and the unary symbols (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that the conditions of $\varphi_{2\text{-order}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\leq_1$, $\leq_2$, $\precsim_3$ and the unary symbols (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that the conditions of $\varphi_{\mathrm{symbols}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\leq_1$, $\leq_2$, $\precsim_3$ and the unary symbols (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that in every model of $\varphi_{\mathrm{words}}$ the formula $\varphi_3$ induces a linear order on the elements of $U$ and on the elements of $V$ (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that in every model of $\varphi_{\mathrm{words}}$ the orders that $\varphi_3$ induces on $U$ and on $V$ begin with an unmarked element, alternate between unmarked and marked elements and end with a marked element (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that if $\vec\imath$ is a solution of $h(I)$, then $M(\vec\imath)$ is a model of $\varphi_I = \varphi_{\mathrm{symbols}} \wedge \varphi_{\mathrm{words}} \wedge \varphi_{2\text{-order}}$ (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.3).
- Prove that $\varphi_I$ is computable from $I$ (not covered in Schwentick and Zeume, 2012, proof of Theorem 4.3).

## Sources

- T. Schwentick and T. Zeume, "Two-variable logic with two order relations", *Logical Methods in Computer Science* 8(1), Paper 15, 2012, doi:10.2168/LMCS-8(1:15)2012; read as arXiv:1110.1439v3, <https://arxiv.org/abs/1110.1439v3>: Theorem 4.3 and its proof.
