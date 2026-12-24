# Concurrent game structures with partial observation

Fix a set $\mathrm{AP}$ of atomic propositions. A *concurrent game structure with partial observation* (CGSO) over $\mathrm{AP}$ is a tuple

$$
\mathcal{C} = \langle Q, R, \ell, \mathrm{Agt}, \mathcal{M}, \mathrm{Mov}, \mathrm{Edge}, (\sim_a)_{a \in \mathrm{Agt}} \rangle
$$

where:

- $\langle Q, R, \ell \rangle$ is a finite-state Kripke structure over $\mathrm{AP}$, with a finite set $Q$ of states, a transition relation $R \subseteq Q \times Q$ and a state-labeling function $\ell : Q \to 2^{\mathrm{AP}}$;
- $\mathrm{Agt} = \{a_1, \dots, a_p\}$ is a finite set of agents;
- $\mathcal{M} = \{m_1, \dots, m_r\}$ is a finite nonempty set of moves;
- $\mathrm{Mov} : Q \times \mathrm{Agt} \to 2^{\mathcal{M}} \setminus \{\varnothing\}$ assigns to each state $q \in Q$ and agent $a \in \mathrm{Agt}$ a nonempty set of available moves;
- $\mathrm{Edge} : Q \times \mathcal{M}^{\mathrm{Agt}} \to Q$ is a transition table mapping each state $q \in Q$ and move vector $\mathbf{m} \in \mathcal{M}^{\mathrm{Agt}}$ to a state $q' = \mathrm{Edge}(q, \mathbf{m})$ satisfying $(q, q') \in R$;
- for each $a \in \mathrm{Agt}$, $\sim_a$ is an [equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) on $Q$, called the *observation relation* of agent $a$.

Under the standing convention of Laroussinie, Markey and Sangnier, every move is available to every agent at every state, that is, $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q \in Q$ and $a \in \mathrm{Agt}$. For a move vector $\mathbf{m} \in \mathcal{M}^{\mathrm{Agt}}$ and $a \in \mathrm{Agt}$, write $\mathbf{m}[a]$ for the move of agent $a$ in $\mathbf{m}$.

An observation family $(\sim_a)_{a \in \mathrm{Agt}}$ is *uniform* if $\sim_a = \sim_{a'}$ for all $a, a' \in \mathrm{Agt}$. A CGSO $\mathcal{C}$ is a *turn-based game structure with partial observation* (TBGSO) if there exists a mapping $\mathrm{Own} : Q \to \mathrm{Agt}$ such that for every $q \in Q$ and all move vectors $\mathbf{m}, \mathbf{m}' \in \mathcal{M}^{\mathrm{Agt}}$, whenever $\mathbf{m}[\mathrm{Own}(q)] = \mathbf{m}'[\mathrm{Own}(q)]$, one has $\mathrm{Edge}(q, \mathbf{m}) = \mathrm{Edge}(q, \mathbf{m}')$.

A *finite path* (or *history*) in $\mathcal{C}$ is a finite nonempty sequence $\rho = q_0 q_1 \cdots q_k$ of states ($k \ge 0$) with $(q_i, q_{i+1}) \in R$ for all $0 \le i < k$; its length is $|\rho| = k + 1$, its $i$-th state ($0 \le i < |\rho|$) is $\rho(i) = q_i$, its last state is $\mathrm{last}(\rho) = q_k$, and its prefix up to position $i$ is $\rho_{\le i} = q_0 \cdots q_i$. An *infinite path* (or *run*) is an infinite sequence $\rho = q_0 q_1 \cdots$ of states such that every finite prefix is a finite path. Write $\mathrm{Path}$ and $\mathrm{InfPath}$ for the sets of finite and infinite paths of $\mathcal{C}$. For $a \in \mathrm{Agt}$, two finite paths $\rho, \rho' \in \mathrm{Path}$ are *$a$-equivalent*, written $\rho \sim_a \rho'$, if $|\rho| = |\rho'|$ and $\rho(i) \sim_a \rho'(i)$ for every $0 \le i < |\rho|$.

Under the convention $\mathrm{Mov}(q, a) = \mathcal{M}$, a *strategy* for agent $a \in \mathrm{Agt}$ is a function $f_a : \mathrm{Path} \to \mathcal{M}$ (with general $\mathrm{Mov}$, requiring $f_a(\rho) \in \mathrm{Mov}(\mathrm{last}(\rho), a)$ for every $\rho \in \mathrm{Path}$). It is *memoryless* if $f_a(\rho) = f_a(\rho')$ whenever $\mathrm{last}(\rho) = \mathrm{last}(\rho')$, in which case it is identified with a function $f_a : Q \to \mathcal{M}$. It is *compatible* (with $\sim_a$) if $f_a(\rho) = f_a(\rho')$ for all $\rho, \rho' \in \mathrm{Path}$ with $\rho \sim_a \rho'$. A *strategy* $f_A = \{f_a\}_{a \in A}$ for a coalition $A \subseteq \mathrm{Agt}$ assigns a strategy $f_a$ to each $a \in A$, and is *compatible* (resp. *memoryless*) if each $f_a$ is. Write $\mathrm{Strat}(A)$ for all strategies of $A$, $\mathrm{Strat}^\sim(A)$ for the compatible strategies of $A$, and $\mathrm{Strat}^\sim_0(A)$ for the compatible memoryless strategies of $A$.

Given a coalition strategy $f_A$ and a finite path $\pi \in \mathrm{Path}$, an infinite path $\rho \in \mathrm{InfPath}$ *respects* $f_A$ from $\pi$ if $\rho(i) = \pi(i)$ for all $0 \le i < |\pi|$ and, for every $i \ge |\pi| - 1$, there exists a move vector $\mathbf{m} \in \mathcal{M}^{\mathrm{Agt}}$ (with $\mathbf{m}[b] \in \mathrm{Mov}(\rho(i), b)$ for all $b \in \mathrm{Agt}$) such that $\mathbf{m}[a] = f_a(\rho_{\le i})$ for every $a \in A$ and $\rho(i + 1) = \mathrm{Edge}(\rho(i), \mathbf{m})$. Write $\mathrm{Out}(\pi, f_A)$ for the set of infinite paths respecting $f_A$ from $\pi$. For strategies $g_A$ of $A$ and $f_B$ of $B$, the *update* $g_A \circ f_B$ is the strategy for $A \cup B$ taking $g_c$ for $c \in A$ and $f_c$ for $c \in B \setminus A$; the *restriction* $(f_B)|_A$ is $\{f_b\}_{b \in B \cap A}$ and the *revocation* $(f_B)_{\setminus A}$ is $\{f_b\}_{b \in B \setminus A}$.

## Remarks

The source's claims beyond the statement above. Laroussinie, Markey and Sangnier define CGSOs as finite-state structures with finite move sets and assume without loss of generality (with respect to the existence of specific strategies) that $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q \in Q$ and $a \in \mathrm{Agt}$ (Section 2.1, Definition 1 and the paragraph below it, p. 44). Notice that when $Q \neq \varnothing$ and $\mathcal{M} \neq \varnothing$, the requirement $(q, \mathrm{Edge}(q, \mathbf{m})) \in R$ forces $R$ to be total on $Q$; when $Q = \varnothing$, no path or state exists at which a formula can be evaluated, and in a TBGSO with $Q \neq \varnothing$ the existence of $\mathrm{Own} : Q \to \mathrm{Agt}$ forces $\mathrm{Agt} \neq \varnothing$. On p. 45 the source prints $\mathrm{last}(\rho) = \rho(|\rho|)$ and writes $|\pi| \le i < |\rho| - 1$ for the positions controlled by $f_A$ along a finite or infinite extension of $\pi$; with $0$-based indexing ($0 \le i < |\rho|$), the last element of a finite path $\rho$ is $\rho(|\rho| - 1)$, and the first transition after $\pi$ leaves position $|\pi| - 1$ (matching the `Out` convention on [ATL with strategy contexts](../atl-with-strategy-contexts.md)).

The full-observation counterparts of these notions in the parent folder are [Game](../game.md), [Is Turn Based](../is-turn-based.md), [Strategy](../strategy.md), [Update](../update.md), [Revoke](../revoke.md) and [Is Outcome](../is-outcome.md). The notions above are stated separately because they differ from those: the sets of states and moves are finite, every move is available to every agent at every state, each agent has an observation relation, and strategies may be required to be compatible with it.

## Depends on

- [ATL with strategy contexts](../atl-with-strategy-contexts.md)
- [Kripke model](../../../modal-logic/kripke-semantics/kripke-model.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 2.1, Definition 1 and pp. 44–45.
