# Denotational and game semantics of pLμ⊙ under Martin's axiom

Assume ZFC and $\mathrm{MA}(\aleph_1)$. Let $\mathcal L$ have countably many labels and process states, with countably many distributions $d$ such that $p\xrightarrow{a}d$ for each $p,a$. For each state $p$, each $[0,1]$-valued variable interpretation $\rho$, and each pLμ⊙ formula $F$ represented in product normal form, the denotation and both values of Mio's associated two-player stochastic meta-parity game agree:

$$
[\![F]\!]_\rho(p)=\mathrm{Val}_{\downarrow}(\mathcal G^F_\rho)(\langle p,F\rangle)
=\mathrm{Val}_{\uparrow}(\mathcal G^F_\rho)(\langle p,F\rangle).
$$

Here the denotation extends pLμ with pointwise product $xy$ and coproduct $1-(1-x)(1-y)$. In product normal form binders have distinct variables, no variable occurs both free and bound, and the two immediate subformulas at each product or coproduct are syntactically distinct. At those positions the outer game generates both subplays independently; players in the outer game use only the history along their own branch. On the resulting tree the inner parity game gives Player 2 the choice of branch at a product and Player 1 the choice at a coproduct. The payoff for a pair of outer strategies is the probability of producing a tree on which Player 1 wins that inner game; the lower and upper values use the supremum–infimum and infimum–supremum, respectively.

## Depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)
- [Martin's axiom](../../../../SetTheory/forcing/martin-s-axiom/martin-axiom.md), with parameter $\aleph_1$.
- [Stochastic tree game arenas and branching plays](stochastic-tree-game-arena.md)
- [Winning set of a stochastic meta-parity game](meta-parity-winning-set.md)

## Expansion

- State the stochastic tree game and its strategy-induced law, the inner parity winning set, and the pLμ⊙ evaluation-game construction on a countable PLTS as statement prerequisites (§4, Definitions 4.4–4.18; §5, Definitions 5.1–5.3 and the construction on pp. 18–19). Reuse the ordinary parity winning condition for the inner game where applicable; the outer game does not have a single path as its outcome.
- Separate the meta-parity value equations (Theorem 4.22), the unfolding of the winning set up to $\omega_1$ (§6, Theorem 6.7, Lemma 6.8 and Proposition 6.10), and the robustness argument for Markov branching plays (§7 and §8) as proof prerequisites. Record the two uses of $\mathrm{MA}(\aleph_1)$: universal measurability of the $\Delta^1_2$ winning set and $\omega_1$-continuity of the relevant measures (Theorems 2.10 and 4.20; §8.1).

## Sources

- M. Mio, “Probabilistic modal μ-calculus with independent product”, *Logical Methods in Computer Science* 8(4:18) (2012), doi:[10.2168/LMCS-8(4:18)2012](https://doi.org/10.2168/LMCS-8(4:18)2012), Definition 2.2, p. 5 (countability conventions); Theorem 2.10, p. 7; §3, p. 8 (denotation); §4, pp. 10–17; Theorem 5.5 and its game construction in §5, pp. 18–19; §§6–8.1, pp. 21–34 (unfolding and robustness).
