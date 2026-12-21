# The threshold μp-calculus

The threshold μp-calculus adds probabilistic next and primitive probability bounds to the modal μ-calculus, unlike the [quantitative modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md). Its qualitative formulas can be used as quantitative formulas; a PCTL-style probability bound turns a quantitative formula back into a qualitative one.

Let $M$ be a labeled [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) on a countable set $S$, finitely branching in the sense that $R(s)=\{t:P(s,t)>0\}$ is finite for every $s$. Each row of $P$ sums to $1$, so $R(s)$ is nonempty. The underlying [Kripke model](../../kripke-semantics/kripke-model.md) has accessibility $R$ and valuation $V(p)=\{s:p\in L(s)\}$.

Take $J\in\{>,\ge\}\times[0,1]$, atoms $p$, and variables $X$ from a countable supply. The two sorts have the grammar

$$\begin{aligned}
\Psi &::= p\mid\neg p\mid\Psi\vee\Psi\mid\Psi\wedge\Psi\mid[\Phi]_J\mid\mu X.\Psi\mid\nu X.\Psi,\\
\Phi &::= \Psi\mid X\mid\Phi\vee\Phi\mid\Phi\wedge\Phi\mid\Diamond\Phi\mid\Box\Phi\mid\bigcirc\Phi\mid\mu X.\Phi\mid\nu X.\Phi.
\end{aligned}$$

Here $\Psi$ is qualitative, $\Phi$ is quantitative, and a bare variable is only a quantitative constructor. Both binders bind the named variable in their body. A closed qualitative formula is what Castro, Kilmurray and Piterman call a formula of the logic.

An environment $\rho$ assigns each variable a function $S\to[0,1]$. Denotations $\llbracket F\rrbracket^M_\rho$ are functions $S\to[0,1]$, with these clauses:

- $p$, $\neg p$ and $X$ denote $\chi_{V(p)}$, $1-\chi_{V(p)}$ and $\rho(X)$, respectively, where $\chi_A$ is the $0$–$1$ indicator of $A$.
- $\vee$ and $\wedge$ are pointwise maximum and minimum. The modalities $\Diamond F$ and $\Box F$ take the maximum and minimum, respectively, of the values of $F$ over $R(s)$.
- The value of $\bigcirc F$ at $s$ is $\sum_{t\in R(s)} P(s,t)\llbracket F\rrbracket^M_\rho(t)$.
- $[F]_J$ has value $1$ at $s$ exactly when the value of $F$ at $s$ meets $J$: it is greater than $a$ for $J=({>},a)$ and at least $a$ for $J=({\ge},a)$. Otherwise it has value $0$.
- $\mu X.F$ and $\nu X.F$ denote the least and greatest fixed points of $f\mapsto\llbracket F\rrbracket^M_{\rho[f/X]}$ on the pointwise complete lattice $[0,1]^S$, where $\rho[f/X]$ replaces the value of $X$ by $f$. This operator is monotone.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, p. 212 (countable Markov chains, finite successor sets, and positive transition support); §3, pp. 213–214, grammar (1) and the denotational clauses (syntax, assignments, monotonicity and Knaster–Tarski).
