# Finite orbits give ultimately periodic finite orbits

Let $\mathcal T=(Q,\Sigma,\delta)$, with $Q$ finite and nonempty and $\Sigma$ finite, be an [S-automaton](../synchronous-transducer-state-actions/synchronous-automaton.md), and let $\alpha\in\Sigma^\omega$ have finite orbit $Q^*\circ\alpha=\{\boldsymbol q\circ\alpha\mid\boldsymbol q\in Q^*,\ \boldsymbol q\circ\alpha\text{ defined}\}$, where $\boldsymbol q\circ\alpha$ is the image of $\alpha$ under the [action](../synchronous-transducer-state-actions/state-action.md) of the state sequence $\boldsymbol q$.

There exist $u\in\Sigma^*$ and $v\in\Sigma^+$ such that $Q^*\circ uv^\omega$ is finite and $v$ contains every letter that appears infinitely often in $\alpha$.

If, in addition, $\mathcal T$ is [complete](../synchronous-transducer-state-actions/complete.md) and [reversible](../synchronous-transducer-state-actions/reversible.md), these $u$ and $v$ can be chosen so that $Q^*\circ v^\omega$ is finite.

## Depends on

- [Synchronous automaton](../synchronous-transducer-state-actions/synchronous-automaton.md)
- [Complete synchronous transitions](../synchronous-transducer-state-actions/complete.md)
- [Reversible synchronous transitions](../synchronous-transducer-state-actions/reversible.md)
- [State action](../synchronous-transducer-state-actions/state-action.md)

## Proof depends on

None.

## Expansion

- Define the *dual* of an automaton $\mathcal T=(Q,\Sigma,\delta)$ as $\partial\mathcal T=(\Sigma,Q,\partial\delta)$, where $\partial\delta$ has a transition $a\xrightarrow{p/q}b$ for each transition $p\xrightarrow{a/b}q$ of $\delta$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 7).
- Define the *reverse* of a finite word $w=a_1\cdots a_\ell$ as $\partial w=a_\ell\cdots a_1$, and $\partial L=\{\partial w\mid w\in L\}$ for a language $L$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv pp. 3–4).
- Define $\operatorname{Pre}\alpha$ as the set of finite words $u$ with $\alpha=ux$ for some word $x$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 3).
- Define a language $K$ to be *suffix-closed* if every suffix of every word of $K$ lies in $K$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 3).
- Define a language $L$ to be *prefix-closed* if every prefix of every word of $L$ lies in $L$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 3).
- Define, for $L\subseteq\Sigma^*$, the equivalence $\boldsymbol p\equiv_L\boldsymbol q$ on $Q^*$ by $\boldsymbol p\circ u=\boldsymbol q\circ u$ (or both undefined) for all $u\in L$, and $K/L=\{[\boldsymbol p]_L\mid\boldsymbol p\in K\}$ for $K\subseteq Q^*$; symmetrically, for $K\subseteq Q^*$, define $u\equiv_K v$ on $\Sigma^*$ by $u\circ_\partial\boldsymbol p=v\circ_\partial\boldsymbol p$ (or both undefined) for all $\boldsymbol p\in K$, where $\circ_\partial$ is the action of the dual automaton $\partial\mathcal T$, and $L/K=\{[u]_K\mid u\in L\}$ for $L\subseteq\Sigma^*$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 9).
- Define the right action $\boldsymbol p\cdot u$ as the state sequence $\boldsymbol q$ reached when $\boldsymbol p$ reads $u$, that is, the cross diagram with $\boldsymbol p$ on the left, $u$ on top, $\boldsymbol p\circ u$ below and $\boldsymbol q$ on the right holds; it is undefined when $\boldsymbol p\circ u$ is (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv pp. 5–6).
- Define, for $K\subseteq Q^*$ and $\alpha\in\Sigma^\omega$, the *$K$-orbit* $K\circ\alpha=\{\boldsymbol q\circ\alpha\mid\boldsymbol q\in K,\ \boldsymbol q\circ\alpha\text{ defined}\}$ (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, arXiv p. 8).
- Prove that, for every S-automaton $\mathcal T=(Q,\Sigma,\delta)$, every suffix-closed $K\subseteq Q^*$ and every $\alpha\in\Sigma^\omega$, $|K/\operatorname{Pre}\alpha|=\infty$ if and only if $|K\circ\alpha|=\infty$ (used without proof in D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, Proposition 2.6, arXiv p. 9, citing D. D'Angeli, D. Francoeur, E. Rodaro and J. P. Wächter, *Infinite automaton semigroups and groups have infinite orbits*, J. Algebra 553 (2020), 119–137, Proposition 2.4).
- Prove that, for every S-automaton $\mathcal T=(Q,\Sigma,\delta)$, every suffix-closed $K\subseteq Q^*$ and every prefix-closed $L\subseteq\Sigma^*$, $|K/L|=\infty$ if and only if $|\partial L/\partial K|=\infty$ (used without proof in D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, Proposition 2.7, arXiv p. 9, citing D. D'Angeli, D. Francoeur, E. Rodaro and J. P. Wächter, *Infinite automaton semigroups and groups have infinite orbits*, J. Algebra 553 (2020), 119–137, Proposition 3.1).
- Prove that, for every complete and reversible S-automaton $\mathcal T=(Q,\Sigma,\delta)$ and every $u\in\Sigma^*$, the map $\boldsymbol p\mapsto\boldsymbol p\cdot u$ on $Q^*\cup Q^\omega$ is a length-preserving bijection (stated without proof in D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, Fact 2.3, arXiv p. 8).

## Sources

- Daniele D'Angeli, Dominik Francoeur, Emanuele Rodaro and Jan Philipp Wächter, "On the orbits of automaton semigroups and groups", *Algebra and Discrete Mathematics* 33(1), 2022, pp. 1–29, doi:[10.12958/adm1692](https://doi.org/10.12958/adm1692); read in arXiv:2007.10273v1 ([arXiv](https://arxiv.org/abs/2007.10273v1)), whose numbering and pages are used: §4, Proposition 4.1 and its proof; §2, the definition of the dual automaton, Fact 2.3 and Propositions 2.6 and 2.7.
