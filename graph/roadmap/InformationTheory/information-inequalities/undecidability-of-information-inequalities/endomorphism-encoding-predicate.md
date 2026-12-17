# The conditional independence predicate for an endomorphism

Let $\mathbf A=(A_i)_{i\in E}$ have the index set of the Fano–non-Fano condition, and let $\mathbf A,U$ have a joint law with finite support. Write $X\simeq_Z Y$ if $X\perp X\mid(Y,Z)$ and $Y\perp Y\mid(X,Z)$; thus either variable can be recovered almost surely from the other together with $Z$. Write $Q(X,Y)$ if there are finite-support auxiliaries $B,C,D$ satisfying both $\operatorname{tri}(X,B,C)$ and $\operatorname{tri}(Y,B,D)$. The predicate $\operatorname{end}_{1,2}(\mathbf A,U)$ holds if $\operatorname{fnf}(\mathbf A)$ holds and there are finite-support variables $V,W$ for which

$$
\begin{gathered}
Q(U,A_1),\quad Q(V,A_1),\quad Q(W,A_1),\\
U\simeq_{A_2}A_1,\quad V\simeq_{A_{23}}A_1,\quad U\simeq_{A_3}V,\quad W\simeq_{A_2}A_{13},\quad U\simeq_{A_3}W.
\end{gathered}
$$

All witnesses, with a separate triple of auxiliaries allowed for each occurrence of $Q$, are taken in a joint extension of the prescribed law of $(\mathbf A,U)$.

## Depends on

- [The Fano–non-Fano condition](fano-non-fano-condition.md)
- [The triple recoverability and independence condition](tri-condition.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)

## Proof depends on

None.

## Sources

- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication", IEEE Transactions on Information Theory 69 (2023), 3493–3510, doi:10.1109/TIT.2023.3247570; arXiv:2205.11461v3, Section III.B, equation (13) and the auxiliary predicates immediately following it, p. 8.
