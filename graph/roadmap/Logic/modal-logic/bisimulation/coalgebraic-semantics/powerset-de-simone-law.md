# De Simone law in the powerset Kleisli category

Fix a set $L$ and a signature $\Sigma$ consisting of operation symbols $f$ of finite arities $\operatorname{ar}(f)$. Regard $\Sigma$ as the set functor $\Sigma X=\coprod_{f\in\Sigma}X^{\operatorname{ar}(f)}$, and let $\Sigma^*X$ be the set of finite terms with variables in $X$. Put $BX=(L\times X)+1$, with $1=\{*\}$ and disjoint coproducts. Let $\rho_X:\Sigma(X+BX)\to\mathcal P(B\Sigma^*X)$ be a pre-De Simone law for the powerset monad (direct images on functions, singleton unit, and union multiplication).

View each $\rho_X$ as a relation $\bar\rho_X$ by relating an input to each member of its output set. For a relation $R\subseteq U\times V$, write $\bar\Sigma R$ for the relation that matches the same operation symbol and relates corresponding arguments by $R$. Write $\overline{\Sigma^*}R$ for the relation that matches identical term shapes and relates variables at corresponding occurrences by $R$. Write $\bar B R$ for the relation that matches equal labels with $R$-related states, and that matches $*$ only with $*$. The coproduct $R+\bar B R$ uses $R$ and $\bar B R$ on their respective summands and contains no cross-summand pairs.

For a set $X$, let $\mathcal P_+X$ be the set of its nonempty subsets and let $i_X$ relate $A\in\mathcal P_+X$ to $x\in X$ exactly when $x\in A$. In this setting, $\rho$ is a De Simone law when, for every set $X$,

$$
\bar B(\overline{\Sigma^*}i_X)\circ\bar\rho_{\mathcal P_+X}
=\bar\rho_X\circ\bar\Sigma(i_X+\bar B i_X),
$$

where $\circ$ is relational composition, with the right-hand factor applied first.

## Depends on

- [Completed traces in the powerset Kleisli category](completed-traces-in-kleisli-powerset.md)
- [Pre-De Simone law](pre-de-simone-law.md)

## Proof depends on

None.

## Sources

- R. Jourde, H. Urbat, S. Goncharov, S. Tsampas and J. Forster, "Compositionality in Coalgebraic Trace Semantics", CONCUR 2026, LIPIcs 391 (2026), doi:10.4230/LIPIcs.CONCUR.2026.38, arXiv:2605.18285v1, Definitions 5.10 and 5.14, Proposition 5.11, Section 6.1, and Proposition 6.1.
