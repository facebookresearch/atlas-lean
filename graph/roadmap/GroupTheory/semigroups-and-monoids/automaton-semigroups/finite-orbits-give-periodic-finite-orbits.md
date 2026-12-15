# Finite orbits give ultimately periodic finite orbits

Let $\mathcal T=(Q,\Sigma,\delta)$ be an [S-automaton](automaton-semigroups.md), and let $\alpha\in\Sigma^\omega$ have finite orbit $Q^*\circ\alpha$.

There exist $u\in\Sigma^*$ and $v\in\Sigma^+$ such that $Q^*\circ uv^\omega$ is finite and $v$ contains every letter that appears infinitely often in $\alpha$.

If, in addition, $\mathcal T$ is [complete and reversible](automaton-semigroups.md), these $u$ and $v$ can be chosen so that $Q^*\circ v^\omega$ is finite.

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)

## Proof depends on

None.

## Expansion

- Define the orbit $Q^*\circ\alpha$ of an infinite word $\alpha$ under products of states of an S-automaton $(Q,\Sigma,\delta)$ (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define the dual automaton $\partial\mathcal T$ of an S-automaton $\mathcal T$ by interchanging its states and alphabet (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define the reversal $\partial w$ of a finite word $w$ (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define the set $\operatorname{Pre}\alpha$ of finite prefixes of an infinite word $\alpha$ (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define suffix-closed sets of finite state sequences (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define prefix-closed sets of finite input words (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define the equivalence quotient $K/L$ for a set $K$ of state sequences and a set $L$ of finite words (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Define the right action $\boldsymbol p\cdot u$ of a finite input word $u$ on a state sequence $\boldsymbol p$ (D'Angeli, Francoeur, Rodaro and Wächter, §2).
- Prove that, for every S-automaton $\mathcal T=(Q,\Sigma,\delta)$, every suffix-closed $K\subseteq Q^*$ and every $\alpha\in\Sigma^\omega$, $|K/\operatorname{Pre}\alpha|=\infty$ if and only if $|K\circ\alpha|=\infty$ (stated without proof in D'Angeli, Francoeur, Rodaro and Wächter, §2, Proposition 2.6; used without proof in §4, proof of Proposition 4.1).
- Prove that, for every S-automaton $\mathcal T=(Q,\Sigma,\delta)$, every suffix-closed $K\subseteq Q^*$ and every prefix-closed $L\subseteq\Sigma^*$, $|K/L|=\infty$ if and only if $|\partial L/\partial K|=\infty$ (stated without proof in D'Angeli, Francoeur, Rodaro and Wächter, §2, Proposition 2.7; used without proof in §4, proof of Proposition 4.1).
- Prove that, for every complete and reversible S-automaton $\mathcal T=(Q,\Sigma,\delta)$ and every $u\in\Sigma^*$, the map $\boldsymbol p\mapsto\boldsymbol p\cdot u$ on $Q^*\cup Q^\omega$ is a length-preserving bijection (stated without proof in D'Angeli, Francoeur, Rodaro and Wächter, §2, Fact 2.3; used without proof in §4, proof of Proposition 4.1).

## Sources

- Daniele D'Angeli, Dominik Francoeur, Emanuele Rodaro and Jan Philipp Wächter, "On the orbits of automaton semigroups and groups", *Algebra and Discrete Mathematics* 33(1), 2022, pp. 1–29, doi:[10.12958/adm1692](https://doi.org/10.12958/adm1692), §4, Proposition 4.1 and its proof; §2, the definition of the dual automaton, Fact 2.3 and Propositions 2.6 and 2.7.
