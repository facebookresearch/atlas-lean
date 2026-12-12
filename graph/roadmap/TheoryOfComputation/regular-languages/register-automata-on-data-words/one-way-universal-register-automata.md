# One-way universal register automata

A one-way universal register automaton reads a data word from left to right, stores data in registers and compares the current datum with them; all its branching is conjunctive, so it accepts a word exactly when every branch of its computation does.

**Data words.** A *data word* $\sigma$ over a finite alphabet $\Sigma$ is a nonempty finite or infinite word $\mathrm{str}(\sigma)$ over $\Sigma$ together with an equivalence relation $\sim_\sigma$ on its positions. Write $\lvert\sigma\rvert$ for its length, which is $\omega$ when the word is infinite, $\sigma(i)$ for the letter at position $i$ and $[i]_{\sim_\sigma}$ for the class of $i$, for $0 \le i < \lvert\sigma\rvert$; the classes play the role of *data*. A *register valuation* for $\sigma$ is a finite partial map $v$ from the positive integers to the classes of $\sim_\sigma$, and an *$n$-register valuation* when $\mathrm{dom}(v) \subseteq \{1, \dots, n\}$; registers outside $\mathrm{dom}(v)$ are undefined, which is how the initial valuation $\emptyset$ leaves all of them.

**Transition formulae.** Fix a finite alphabet $\Sigma$, a finite set $Q$ of locations and $n \in \mathbb{N}$ registers. The tests are

$$B(\Sigma, n) = \{a : a \in \Sigma\} \cup \{\mathrm{end}\} \cup \{\uparrow_r\ :\ 1 \le r \le n\},$$

and the transition formulae available to a one-way universal automaton are

$$\bot, \qquad \top, \qquad q \wedge q', \qquad q \triangleleft \beta \triangleright q', \qquad \mathbf{X}q, \qquad \overline{\mathbf{X}}q, \qquad \downarrow_r q$$

for $q, q' \in Q$, $\beta \in B(\Sigma, n)$ and $1 \le r \le n$. Write $\Delta_{1U}(\Sigma, Q, n)$ for this set.

**Automata.** A *one-way universal $n$-register automaton* ($\mathrm{URA}_n$) is a tuple $\langle \Sigma, Q, q_I, n, \delta, \rho, \gamma \rangle$ where $\Sigma$ is a finite alphabet, $Q$ a finite set of locations, $q_I \in Q$ the initial location, $n$ the number of registers, $\delta : Q \to \Delta_{1U}(\Sigma, Q, n)$ the transition function, $\rho : Q \to \mathbb{N}$ assigns *ranks* so that $\rho(q') \le \rho(q)$ whenever $q'$ occurs in $\delta(q)$, and $\gamma : Q \to \mathbb{N}$ assigns *heights* so that every location occurring in $\delta(q)$ has height less than $\gamma(q)$ whenever $\delta(q)$ is of the form $q' \triangleleft \beta \triangleright q''$, $\downarrow_r q'$ or $q' \wedge q''$. These are exactly the register automata of Demri and Lazić that are *one-way* (no $\delta(q)$ tests $\mathrm{beg}$ or moves to the previous position) and *universal* (no $\delta(q)$ is a disjunction $q' \vee q''$).

**Weak games.** A *weak game* is a tuple $\langle P, P_1, P_2, \to, \rho \rangle$: a set $P$ of positions, a partition of $P$ into the positions $P_1$ and $P_2$ of players $1$ and $2$, a successor relation ${\to} \subseteq P \times P$ under which every position has finitely many successors, and ranks $\rho : P \to \mathbb{N}$ with $\rho(p) \ge \rho(p')$ whenever $p \to p'$. A *play* is a sequence $p_0 p_1 \cdots$ with $p_i \to p_{i+1}$ throughout; it is *complete* when it ends at a position with no successor or is infinite, and the limit rank of an infinite play is the value its ranks eventually take. A complete play is winning for player $1$ when it ends at a position of player $2$, or is infinite with even limit rank, and winning for player $2$ under the opposite conditions. A *strategy* for a player from a position $p$ is a tree of finite plays of the game, rooted at the one-position play $p$, in which a play ending at one of that player's positions that has at least one successor has exactly one child, and a play ending at a position of the other player has one child $\pi p'$ for each successor $p'$; a *play by* the strategy is a member of the tree or an infinite sequence all of whose nonempty prefixes are members, and the strategy is *winning* when every complete play by it is winning for that player.

**Acceptance.** The *acceptance game* of $\mathcal{A} = \langle \Sigma, Q, q_I, n, \delta, \rho, \gamma \rangle$ over a data word $\sigma$ over $\Sigma$ is the weak game whose positions are the triples $\langle i, q, v \rangle$ with $0 \le i < \lvert\sigma\rvert$, $q \in Q$ and $v$ an $n$-register valuation for $\sigma$, whose rank at $\langle i, q, v \rangle$ is $\rho(q)$, and whose ownership and successors are given below. The tests hold as follows: $\sigma, i \models_v a$ iff $\sigma(i) = a$; $\sigma, i \models_v \mathrm{end}$ iff $i + 1 = \lvert\sigma\rvert$, so never on an infinite data word; and $\sigma, i \models_v {\uparrow_r}$ iff $r \in \mathrm{dom}(v)$ and $i \in v(r)$.

| $\delta(q)$ | owner of $\langle i, q, v \rangle$ | successors of $\langle i, q, v \rangle$ |
|---|---|---|
| $q' \triangleleft \beta \triangleright q''$ | irrelevant | $\{\langle i, q', v \rangle\}$ if $\sigma, i \models_v \beta$, and $\{\langle i, q'', v \rangle\}$ otherwise |
| $\downarrow_r q'$ | irrelevant | $\{\langle i, q', v[r \mapsto [i]_{\sim_\sigma}] \rangle\}$ |
| $q' \wedge q''$ | player $2$ | $\{\langle i, q', v \rangle, \langle i, q'', v \rangle\}$ |
| $\top$ | player $2$ | none |
| $\bot$ | player $1$ | none |
| $\mathbf{X}q'$ | player $1$ when $i + 1 = \lvert\sigma\rvert$ | $\{\langle i + 1, q', v \rangle\}$ when $i + 1 < \lvert\sigma\rvert$, and none otherwise |
| $\overline{\mathbf{X}}q'$ | player $2$ when $i + 1 = \lvert\sigma\rvert$ | $\{\langle i + 1, q', v \rangle\}$ when $i + 1 < \lvert\sigma\rvert$, and none otherwise |

Ownership matters only where a position has no successor or where the player chooses, so it is left unspecified in the first two rows; player $2$ resolves the conjunctive branchings. The two forms of head movement differ only at a last position, where $\mathbf{X}q'$ is rejecting and $\overline{\mathbf{X}}q'$ is accepting.

A *run* of $\mathcal{A}$ over $\sigma$ is a strategy for player $1$ from the initial position $\langle 0, q_I, \emptyset \rangle$; it is *accepting* when it is winning, and $\mathcal{A}$ *accepts* $\sigma$ when it has an accepting run. The language $L^{<\omega}(\mathcal{A})$ (respectively $L^{\omega}(\mathcal{A})$) is the set of finite (respectively infinite) data words over $\Sigma$ that $\mathcal{A}$ accepts.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used: Section 2.1 (data words), Section 2.2 (register valuations), Section 2.4 (weak games, plays, strategies and winning), Section 2.5 (transition formulae, register automata with ranks and heights, the one-way, universal and deterministic restrictions, acceptance games with the table of Figure 2, runs and acceptance) and Section 2.7 (languages and nonemptiness).
- Andrzej S. Murawski, Steven J. Ramsay and Nikos Tzevelekos, "Bisimilarity in fresh-register automata", *Logical Methods in Computer Science* 21(1), 2025, paper 13, doi:[10.46298/lmcs-21(1:13)2025](https://doi.org/10.46298/lmcs-21(1:13)2025); read in [arXiv:2005.06411v5](https://arxiv.org/abs/2005.06411v5), whose numbering is used: Definition 8.2, which names this class $\mathrm{URA}_n$ and lists the same tuple and transition formulae without the rank and height functions.
