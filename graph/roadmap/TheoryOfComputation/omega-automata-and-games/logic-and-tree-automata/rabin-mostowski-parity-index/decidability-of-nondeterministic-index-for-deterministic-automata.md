# Decidability of the nondeterministic parity index for deterministic tree automata

Under the max-parity convention of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), a state $q \in Q$ of a deterministic parity tree automaton $\mathcal{A} = (Q, \Sigma, q_I, \Delta, c)$ over a finite nonempty alphabet $\Sigma$ is *productive* if $\mathcal{A}$ accepts at least one infinite binary tree from initial state $q$.

**Theorem.** Given a deterministic parity tree automaton $\mathcal{A}$ over a finite nonempty alphabet $\Sigma$ and a Mostowski index $(\iota, n)$ with $\iota \in \{0, 1\}$, it is decidable whether $L(\mathcal{A})$ is $(\iota, n)$-feasible, and the set of all minimal normalized nondeterministic Mostowski indices of $L(\mathcal{A})$ (with respect to $\sqsubseteq$) is effectively computable. Once the productive states of $\mathcal{A}$ are determined, the remaining computation runs in time polynomial in $|\mathcal{A}|$; because computing productive states reduces to parity tree automaton nonemptiness, the decision procedure lies in $P^{\mathrm{UP} \cap \mathrm{co\text{-}UP}}$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

- [Strictness of the nondeterministic Mostowski index hierarchy on infinite trees](strictness-of-nondeterministic-mostowski-hierarchy.md)
- [Rabin's basis theorem](../../automata-on-infinite-trees/rabin-s-basis-theorem.md)
- [Solving mean-payoff games and parity games is in UP ∩ coUP](../../quantitative-games/mean-payoff-and-parity-games-are-in-up-and-coup.md)
- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Remarks

The source's claims beyond the statement above. Niwiński and Walukiewicz's decision procedure reduces the graph of $\mathcal{A}$ to productive states, computes in polynomial time the rank-lifted automaton $\widehat{\mathcal{A}} = \mathcal{A}\uparrow^0\uparrow^1\cdots\uparrow^n\uparrow^{n+1}$ (where $n$ is the maximal rank of $\mathcal{A}$), and searches $\widehat{\mathcal{A}}$ in polynomial time for the forbidden flower patterns $P(\iota, k)$ ($k \le n$) defined in Section 3 (authors' preliminary copy, Section 3, pp. 6–8, Section 4, pp. 9–12, and Section 5, p. 12). The special case of deciding whether a deterministic Rabin tree automaton recognizes a nondeterministic Büchi tree language was previously shown decidable by Urbański (Niwiński and Walukiewicz, Section 1, p. 2, citing T. F. Urbański, *On deciding if deterministic Rabin language is in Büchi class*, ICALP 2000, LNCS 1853, pp. 663–674 (not read; unverified)). Separately, for a deterministically recognizable tree language presented by a deterministic parity tree automaton with all states productive, deciding whether it is recognized by a nondeterministic Büchi tree automaton runs in polynomial time (Walukiewicz, author's preliminary copy, Section 7, Theorem 7.3, p. 14).

## Sources

- D. Niwiński and I. Walukiewicz, "Deciding Nondeterministic Hierarchy of Deterministic Tree Automata", *Electronic Notes in Theoretical Computer Science* 123 (2005), pp. 195–208, doi:10.1016/j.entcs.2004.05.015 (not read; unverified); read as the authors' preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-det-hier.pdf>), whose page numbers are used: Section 1, p. 2 (problem statement and decidability), Section 2, pp. 3–4 (deterministic tree automata and labeled-path word automata), Section 3, pp. 6–8 (productive states, forbidden flower patterns $P(\iota, n)$, and Theorem 3.1, p. 8), Section 4, Theorem 4.1 and Lemmas 4.2–4.7, pp. 9–12, and Section 5, p. 12 (decision procedure via productive-state reduction and $\widehat{\mathcal{A}}$, and $P^{\mathrm{UP} \cap \mathrm{co\text{-}UP}}$ complexity).
- I. Walukiewicz, "Deciding low levels of tree-automata hierarchy", *Electronic Notes in Theoretical Computer Science* 67 (2002), pp. 61–75, doi:10.1016/S1571-0661(04)80541-3 (not read; unverified); read as the author's preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-wollic.pdf>), whose page numbers are used: Section 7, Theorem 7.3, p. 14 (polynomial-time decision for the Büchi level $(0, 1)$ under min-parity for a deterministic parity tree automaton with all states productive).
