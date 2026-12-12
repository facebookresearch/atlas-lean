# Every string constraint is equisatisfiable with two straight-line formulas

For every string constraint $\Psi$ in the source's syntax, built as a conjunction of regular-membership constraints and transducer constraints $(t_0, t) \in R(T)$ between concatenations of variables, one can effectively construct two straight-line formulas $\Psi_1$ and $\Psi_2$, using fresh variables, such that

$$
\Psi \text{ is satisfiable} \quad\Longleftrightarrow\quad \Psi_1 \wedge \Psi_2 \text{ is satisfiable}.
$$

This is equisatisfiability of the conjunction, not equality of the individual solution relations. First combine memberships on a variable by regular-language intersection. Then, for each relational atom $\varphi : (t_0, t) \in R(T)$, introduce its own fresh variable $u_\varphi$: put $(u_\varphi, t_0) \in \mathrm{Id}$ in $\Psi_1$ and $(u_\varphi, t) \in R(T)$ in $\Psi_2$. Thus every relational atom in either formula has one fresh variable on its output side, while its input term contains only original variables and never a fresh output. The fresh outputs are pairwise distinct, so both formulas have the required straight-line order.

## Depends on

- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)
- [String constraints with concatenation and transducers](string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 2, Lemma 1; full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix A (construction and proof of equisatisfiability).
