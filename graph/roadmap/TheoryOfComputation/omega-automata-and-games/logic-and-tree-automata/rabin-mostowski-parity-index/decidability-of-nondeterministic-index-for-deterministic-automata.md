# Decidability of the nondeterministic parity index for deterministic tree automata

Under the max-parity convention of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), identify a deterministic parity tree automaton $\mathcal{A} = \langle \Sigma, Q, q_I, \mathrm{Tr}, \mathrm{rank} \rangle$ over a finite nonempty alphabet $\Sigma$ with the deterministic parity word automaton $\mathcal{A}_w = \langle \Sigma \times \{0, 1\}, Q, q_I, \mathrm{Tr}_w, \mathrm{rank} \rangle$ on labeled paths, where $\mathrm{Tr}_w = \{q \xrightarrow{a, 0} q_0,\; q \xrightarrow{a, 1} q_1 \mid (q, a, q_0, q_1) \in \mathrm{Tr}\}$. A state $q \in Q$ is *productive* if $\mathcal{A}$ accepts some tree from initial state $q$. In the graph of $\mathcal{A}_w$, write $a \stackrel{k}{\rightsquigarrow} b$ for a nonempty path from $a$ to $b$ whose maximal state rank is $k$; two paths from $a$ *split at $a$* if their first transitions leave $a$ on the same letter $\sigma \in \Sigma$ with opposite directions $0 \ne 1$.

For each Mostowski index $(\iota, n)$ with $\iota \in \{0, 1\}$, define the family $P(\iota, n)$ of *forbidden flower patterns* in $\mathcal{A}_w$ (up to adding an even shift $2\alpha$, $\alpha \in \mathbb{N}$, to all indicated ranks):

- $P(1, 2)$: a state $a$ with two loops $a \stackrel{1+2\alpha}{\rightsquigarrow} a$ and $a \stackrel{2+2\alpha}{\rightsquigarrow} a$ (not required to split);
- $P(0, 1)$: a state $a$ with two loops $a \stackrel{0+2\alpha}{\rightsquigarrow} a$ and $a \stackrel{1+2\alpha}{\rightsquigarrow} a$ that split at $a$;
- $P(0, 2)$: a state $a$ with three loops $a \stackrel{0+2\alpha}{\rightsquigarrow} a$, $a \stackrel{1+2\alpha}{\rightsquigarrow} a$, and $a \stackrel{2+2\alpha}{\rightsquigarrow} a$ such that the first two split at $a$;
- $P(1, 3)$: states $a, b, c, d$ (where $a$ and $b$ need not be distinct) with a loop $a \stackrel{1+2\alpha}{\rightsquigarrow} a$ and paths $a \rightsquigarrow b$, $b \rightsquigarrow c$, $b \rightsquigarrow d$, $c \rightsquigarrow a$, and $d \rightsquigarrow a$ such that $b \rightsquigarrow c \rightsquigarrow a \rightsquigarrow b$ is a $(2 + 2\alpha)$-loop, $b \rightsquigarrow d \rightsquigarrow a \rightsquigarrow b$ is a $(3 + 2\alpha)$-loop, and these two loops split at $b$;
- for $n \ge 4$, $P(1, n)$ is obtained from a $P(1, n - 1)$ pattern (with shift $2\alpha$) by adding a loop $a \stackrel{n+2\alpha}{\rightsquigarrow} a$;
- for $n \ge 3$, $P(0, n)$ is obtained from a $P(0, n - 1)$ pattern (with shift $2\alpha$) by adding a loop $a \stackrel{n+2\alpha}{\rightsquigarrow} a$.

A pattern is *productive* if every state occurring on its distinguished nodes and paths is productive. Let $\overline{(\iota, n)}$ denote the dual index of $(\iota, n)$, so that $(1, m)$ and $(0, m - 1)$ are dual for $m \ge 1$.

**Theorem.** Let $\mathcal{A}$ be a deterministic parity tree automaton over $\Sigma$ and let $(\iota, n)$ be a Mostowski index with $\iota \in \{0, 1\}$ and $n > \iota$. Then $L(\mathcal{A})$ is $(\iota, n)$-feasible if and only if $\mathcal{A}$ contains no productive $P(\overline{(\iota, n)})$ pattern. Consequently, given a deterministic parity tree automaton $\mathcal{A}$, it is decidable whether $L(\mathcal{A})$ is $(\iota, n)$-feasible, and the minimal nondeterministic Mostowski index of $L(\mathcal{A})$ is effectively computable in time polynomial in $|\mathcal{A}|$ once the productive states of $\mathcal{A}$ are determined (in complexity class $P^{\mathrm{UP} \cap \mathrm{co\text{-}UP}}$).

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

- [Strictness of the nondeterministic Mostowski index hierarchy on infinite trees](strictness-of-nondeterministic-mostowski-hierarchy.md)

## Remarks

The source's claims beyond the statement above. Computing the productive states of a deterministic parity tree automaton reduces to parity tree automaton nonemptiness, which is equivalent to parity game solving; after removing unproductive states, the rank-lifting transform $\widehat{\mathcal{A}} = \mathcal{A}\uparrow^0\uparrow^1\cdots\uparrow^{n+1}$ and pattern search run in time polynomial in $|\mathcal{A}|$ (Niwiński and Walukiewicz, authors' preliminary copy, Section 5, p. 12). The special case of deciding whether a deterministic Rabin tree automaton recognizes a nondeterministic Büchi tree language was previously shown decidable by Urbański, and in polynomial time (given productive states) by Walukiewicz (Niwiński and Walukiewicz, Section 1, p. 2, citing T. F. Urbański, *On deciding if deterministic Rabin language is in Büchi class*, ICALP 2000, LNCS 1853, pp. 663–674 (not read; unverified); Walukiewicz, author's preliminary copy, Section 7, Theorem 7.3, p. 14).

## Sources

- D. Niwiński and I. Walukiewicz, "Deciding Nondeterministic Hierarchy of Deterministic Tree Automata", *Electronic Notes in Theoretical Computer Science* 123 (2005), pp. 195–208, doi:10.1016/j.entcs.2004.05.015 (not read; unverified); read as the authors' preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-det-hier.pdf>), whose page numbers are used: Section 2, pp. 3–4 (deterministic tree automaton $\mathcal{A}$ and labeled-path word automaton $\mathcal{A}_w$, writing $\{l, r\}$ for $\{0, 1\}$), Section 3, pp. 6–8 (forbidden flower patterns $P(\iota, n)$ and Theorem 3.1, p. 8), Section 4, Theorem 4.1, p. 9, and Section 5, p. 12 (decision procedure and $P^{\mathrm{UP} \cap \mathrm{co\text{-}UP}}$ complexity).
- I. Walukiewicz, "Deciding low levels of tree-automata hierarchy", *Electronic Notes in Theoretical Computer Science* 67 (2002), pp. 61–75, doi:10.1016/S1571-0661(04)80541-3 (not read; unverified); read as the author's preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-wollic.pdf>), whose page numbers are used: Section 7, Theorem 7.3, p. 14 (polynomial-time decision for the Büchi level $(0, 1)$ under min-parity when all states are productive).
