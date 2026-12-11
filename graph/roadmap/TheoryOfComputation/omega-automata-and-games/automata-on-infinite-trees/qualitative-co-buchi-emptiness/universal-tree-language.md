# Universal qualitative co-Büchi acceptance of a tree

A tree automaton over a finite alphabet $\Sigma$ consists of a finite state set $Q$, an initial state $q_{\mathrm{in}}$, and a relation $\Delta\subseteq Q\times\Sigma\times Q\times Q$. For a tree $t:\{0,1\}^*\to\Sigma$, a run is a labeling $\rho:\{0,1\}^*\to Q$ with $\rho(\varepsilon)=q_{\mathrm{in}}$ and $(\rho(u),t(u),\rho(u0),\rho(u1))\in\Delta$ at every node $u$.

Fix $F\subseteq Q$. Give branches the fair-coin measure $\mu$: the branches beginning with $u$ have measure $2^{-|u|}$. Write $b{\upharpoonright}n$ for the length-$n$ prefix of $b$. The tree belongs to the universal qualitative co-Büchi language $L_{\forall}(A,F)$ if **for every run** $\rho$ on $t$,

$$
\mu\bigl(\{b\in\{0,1\}^\omega : \rho(b{\upharpoonright}n)\in F\text{ for only finitely many }n\}\bigr)=1.
$$

The probability is over branches of the fixed run; there is no probability distribution on the universally quantified runs.

## Depends on

- [Tree automata on infinite trees](../tree-automata-on-infinite-trees.md)
- [Bernoulli product measure on configuration space](../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.5 (runs, coin-flipping measure and universal semantics).
