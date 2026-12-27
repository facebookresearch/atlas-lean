# Relational Sigma-1 definitions and strong separation of enumerable pairs

Call a subset of $\mathbb N$ recursively enumerable if some machine halts on exactly the inputs belonging to the set. Let $P,Q\subseteq\mathbb N$ be recursively enumerable and satisfy $P\cap Q=\varnothing$; either may be empty.

There are relational $\Delta_0$ formulas $\alpha(x,v)$ and $\beta(x,v)$ with free variables among the distinct variables $x,v$, such that for every $n\in\mathbb N$,

$$
\begin{aligned}
n\in P &\quad\Longleftrightarrow\quad \mathcal N\models(\exists v)\alpha(\overline n,v),\\
n\in Q &\quad\Longleftrightarrow\quad \mathcal N\models(\exists v)\beta(\overline n,v).
\end{aligned}
$$

There is a single relational $\Sigma_1$ formula $\varphi(x)$ with no free variable other than possibly $x$ that strongly separates $P$ from $Q$: for every $n\in\mathbb N$,

$$
\begin{aligned}
n\in P &\quad\Longrightarrow\quad \mathrm R^{\sim}\vdash_{\mathrm{QL}_0}\varphi(\overline n),\\
n\in Q &\quad\Longrightarrow\quad \mathrm R^{\sim}\vdash_{\mathrm{QL}_0}\neg\varphi(\overline n).
\end{aligned}
$$

The notation with $\overline n$ denotes substitution for the free occurrences of $x$. Neither condition prescribes provability at an input outside $P\cup Q$.

## Depends on

- [Relational Robinson arithmetic over QL0](relational-robinson-arithmetic-over-ql0.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Standard-model soundness and bounded numerical completeness for relational Robinson arithmetic](relational-robinson-standard-model-agreement.md)

## Sources

- Guillermo Badia, Petr Cintula, Petr Hájek, and Andrew Tedder, "How Much Propositional Logic Suffices for Rosser’s Essential Undecidability Theorem?", arXiv:2006.12275v1, <https://arxiv.org/abs/2006.12275v1>, Section 4, Lemma 5 (strong separation) and Proof 4.2 (relational bounded matrices defining the two sets).
