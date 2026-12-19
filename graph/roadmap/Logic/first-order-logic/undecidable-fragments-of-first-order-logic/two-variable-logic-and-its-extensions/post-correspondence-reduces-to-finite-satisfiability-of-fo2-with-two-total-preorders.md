# Post correspondence reduces to finite satisfiability of FO² with two total preorders

Let $I = (u_1, v_1), \ldots, (u_k, v_k)$, with $u_j, v_j \in \{0, 1\}^*$, be an instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), and recall that a [solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of $I$ is a non-empty finite sequence $i_1, \ldots, i_m$ with $u_{i_1} \cdots u_{i_m} = v_{i_1} \cdots v_{i_m}$. A *total preorder* is a reflexive, transitive and total binary relation. For every instance $I$ there is a sentence $\varphi_I$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$ over two binary symbols $\precsim_1, \precsim_2$ and finitely many unary symbols, computable from $I$, such that $\varphi_I$ has a finite model in which $\precsim_1$ and $\precsim_2$ are total preorders if and only if $I$ has a solution.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

None.

## Expansion

- Define, for a solution $\vec\imath = i_1, \ldots, i_m$ of $I$ with $u = u_{i_1} \cdots u_{i_m} = v_{i_1} \cdots v_{i_m} = v$, the intended model $M(\vec\imath)$: its universe is the set of the $2|u|$ positions $u[1], \ldots, u[|u|]$ of $u$ and $v[1], \ldots, v[|u|]$ of $v$; the classes of $\precsim_1$ are the sets $S_i = \{u[i], v[i]\}$, with $S_i \prec_1 S_j$ for $i < j$; the classes of $\precsim_2$ are the sets $C_j$ of the positions of $u_{i_j}$ in $u$ and of $v_{i_j}$ in $v$, with $C_i \prec_2 C_j$ for $i < j$; and its unary relations are those of the next steps (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the unary relations $U$ and $V$ of $M(\vec\imath)$: $U$ is the set of positions of $u$ and $V$ the set of positions of $v$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the unary relations $A_0$ and $A_1$ of $M(\vec\imath)$: a position is in $A_\sigma$ exactly when it carries the symbol $\sigma$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the unary relations $W_1, \ldots, W_k$ of $M(\vec\imath)$: if position $i$ of $u = u_{i_1} \cdots u_{i_m}$ lies in the factor $u_{i_t}$ and $i_t = j$, then $u[i] \in W_j$, and likewise for $v$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the unary relations $P_1, \ldots, P_\ell$ of $M(\vec\imath)$, where $\ell$ is the greatest length of $u_1, \ldots, u_k, v_1, \ldots, v_k$: if position $i$ of $u = u_{i_1} \cdots u_{i_m}$ is the $p$th position of its factor $u_{i_t}$, then $u[i] \in P_p$, and likewise for $v$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the conditions of $\varphi_{\mathrm{symbols}}$: every $\precsim_1$-class contains exactly one element of $U$ and exactly one element of $V$, and the elements of each $\precsim_1$-class agree on $A_0$ and on $A_1$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the conditions of $\varphi_{\mathrm{words}}$: every $\precsim_2$-class $E$ has an index $j$ such that all elements of $E$ are in $W_j$, for each $p \le |u_j|$ the set $E \cap P_p \cap U$ has exactly one element $e$, and $e \in A_\sigma$ exactly when the $p$th letter of $u_j$ is $\sigma$, and for each $p \le |v_j|$ the set $E \cap P_p \cap V$ has exactly one element $e$, and $e \in A_\sigma$ exactly when the $p$th letter of $v_j$ is $\sigma$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Define the conditions of $\varphi_{\mathrm{order}}$: for all $e_1, e_2 \in U$, $e_1 \prec_2 e_2$ implies $e_1 \prec_1 e_2$, and $e_1 \prec_1 e_2$ implies that $e_1 \prec_2 e_2$, or $e_1 \sim_2 e_2$ with $e_1 \in P_p$ and $e_2 \in P_q$ for some $p < q$; and likewise for all $e_1, e_2 \in V$ (Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Prove that the conditions of $\varphi_{\mathrm{symbols}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\precsim_1$, $\precsim_2$ and the unary symbols (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Prove that the conditions of $\varphi_{\mathrm{words}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\precsim_1$, $\precsim_2$ and the unary symbols (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Prove that the conditions of $\varphi_{\mathrm{order}}$ are expressible by an $\mathrm{FO}^2$ sentence over $\precsim_1$, $\precsim_2$ and the unary symbols (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Prove that if $\vec\imath$ is a solution of $I$, then $M(\vec\imath)$ is a model of $\varphi_I = \varphi_{\mathrm{symbols}} \wedge \varphi_{\mathrm{words}} \wedge \varphi_{\mathrm{order}}$ (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.2).
- Prove that $\varphi_I$ is computable from $I$ (stated without proof in Schwentick and Zeume, 2012, proof of Theorem 4.2).

## Sources

- T. Schwentick and T. Zeume, "Two-variable logic with two order relations", *Logical Methods in Computer Science* 8(1), Paper 15, 2012, doi:10.2168/LMCS-8(1:15)2012; read as arXiv:1110.1439v3, <https://arxiv.org/abs/1110.1439v3>: Theorem 4.2 and its proof.
