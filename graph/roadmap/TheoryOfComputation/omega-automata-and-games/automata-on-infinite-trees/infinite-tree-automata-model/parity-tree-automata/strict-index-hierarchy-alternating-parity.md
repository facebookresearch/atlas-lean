# Strictness of the index hierarchy for alternating parity tree automata

Allowing more priorities strictly increases the power of alternating parity automata on infinite binary trees; equivalently, the alternation-depth hierarchy of the modal mu-calculus is strict on binary trees.

**Theorem (Arnold, 1999).** We use Arnold's conventions. Binary trees over a finite alphabet $A$ are maps $t : \{1, 2\}^{\ast} \to A$; $T_A$ is the set of all of them. For $n \ge 1$, an alternating parity automaton of *type* $n$ is $\mathcal{A} = (A, Q, \delta, n, r)$ with finite state set $Q$, rank function $r : Q \to \{1, \dots, n\}$, and $\delta(q, a)$ a nonempty finite disjunction of nonempty finite conjunctions of atoms in $Q \times \{1, 2\}$ (so $\mathrm{true}$ and $\mathrm{false}$ do not occur and every branch of a run is infinite). A run from state $q$ on $t$ is a tree of states whose root is $q$ and whose children at a node reading the letter $a$ realize one conjunction of $\delta(q, a)$, each atom $(q', x)$ sending a child in state $q'$ to subtree $x$. A branch is *$\mu$-accepting* if the least rank of a state occurring infinitely often on it is even, and *$\nu$-accepting* if it is odd; $L^{\mu}_{\mathcal{A}}(q)$ and $L^{\nu}_{\mathcal{A}}(q)$ are the sets of trees with a run from $q$ all of whose branches are $\mu$-accepting, respectively $\nu$-accepting. Let $\Sigma_n$ (respectively $\Pi_n$) be the family of tree languages $L^{\mu}_{\mathcal{A}}(q)$ (respectively $L^{\nu}_{\mathcal{A}}(q)$) for automata $\mathcal{A}$ of type $n$ over finite alphabets.

Let $A_n = \{c_i, d_i : 1 \le i \le n\}$ and $T_n = T_{A_n}$. A tree $t \in T_n$ defines a game: a token starts at the root; at a node $u$ with $t(u) \in \{c_1, \dots, c_n\}$ player $C$ moves it to $u1$ or $u2$, and at a node with $t(u) \in \{d_1, \dots, d_n\}$ player $D$ does. A play is a branch, and $D$ wins it if the least index $i$ of the letters occurring infinitely often on it is even. Let $W^{\mu}_n \subseteq T_n$ be the set of trees on which $D$ has a winning strategy, and $W^{\nu}_n$ the analogous set when $D$ wins with the least index odd. Then for every $n \ge 1$,

$$
W^{\mu}_n \in \Sigma_n \setminus \Pi_n \qquad \text{and} \qquad W^{\nu}_n \in \Pi_n \setminus \Sigma_n .
$$

Since $\Pi_n \subseteq \Sigma_{n+1}$ and $\Sigma_n \subseteq \Pi_{n+1}$ (shift every rank up by one) and $\Sigma_n \subseteq \Sigma_{n+1}$, $\Pi_n \subseteq \Pi_{n+1}$, it follows that $\Sigma_n \subsetneq \Sigma_{n+1}$ and $\Pi_n \subsetneq \Pi_{n+1}$ for every $n \ge 1$: the index hierarchy of alternating parity tree automata on binary trees is strict.

## Expansion

*Membership.* $W^{\mu}_n = L^{\mu}_{\mathcal{W}_n}(q_1)$ for the automaton $\mathcal{W}_n$ with states $q_1, \dots, q_n$, $r(q_i) = i$, $\delta(q, c_i) = (q_i, 1) \wedge (q_i, 2)$ and $\delta(q, d_i) = (q_i, 1) \vee (q_i, 2)$ for every state $q$; it guesses a strategy for $D$ and checks that it wins. So $W^{\mu}_n \in \Sigma_n$, and similarly $W^{\nu}_n \in \Pi_n$.

*Reduction.* For an automaton $\mathcal{A}$ of type $n$ over $A$ and a state $q$, define $G_{\mathcal{A}, q} : T_A \to T_n$ recursively: $G_{\mathcal{A}, q}(a(t_1, t_2))$ is the finite binary tree of the formula $\delta(q, a)$ (written with binary $\vee$ and $\wedge$) in which $\wedge$ is relabelled $c_{r(q)}$, $\vee$ is relabelled $d_{r(q)}$, and each leaf $(q', x)$ is replaced by $G_{\mathcal{A}, q'}(t_x)$. Then $t \in L^{\mu}_{\mathcal{A}}(q)$ if and only if $G_{\mathcal{A}, q}(t) \in W^{\mu}_n$ (and likewise for $\nu$): winning strategies of $D$ on $G_{\mathcal{A}, q}(t)$ correspond to accepting runs. Assuming without loss of generality that each $\delta(q, a)$ has a disjunction at its root, $G_{\mathcal{A}, q}$ is a contraction for the usual ultrametric on trees ($\Delta(t, t') \le 2^{-k}$ iff $t$ and $t'$ agree on all nodes of length less than $k$), with Lipschitz constant $1/2$.

*Diagonal argument, with the correct sign.* By Muller–Schupp complementation by dualization (exchanging $\vee$ and $\wedge$), $T_A \setminus L^{\mu}_{\mathcal{A}}(q) = L^{\nu}_{\bar{\mathcal{A}}}(q)$, so a language is in $\Sigma_n$ iff its complement is in $\Pi_n$. Suppose $W^{\mu}_n \in \Pi_n$. Then $T_n \setminus W^{\mu}_n \in \Sigma_n$, so $T_n \setminus W^{\mu}_n = L^{\mu}_{\mathcal{A}}(q)$ for some automaton $\mathcal{A}$ of type $n$ over the alphabet $A_n$. The contraction $G_{\mathcal{A}, q} : T_n \to T_n$ has a fixed point $t^{\ast}$ by Banach's fixed point theorem ($T_n$ is complete), and the reduction gives, positively,

$$
t^{\ast} \in L^{\mu}_{\mathcal{A}}(q) \iff G_{\mathcal{A}, q}(t^{\ast}) \in W^{\mu}_n \iff t^{\ast} \in W^{\mu}_n .
$$

Since $L^{\mu}_{\mathcal{A}}(q) = T_n \setminus W^{\mu}_n$, this says $t^{\ast} \notin W^{\mu}_n \iff t^{\ast} \in W^{\mu}_n$, a contradiction. The case of $W^{\nu}_n$ is symmetric.

Via the standard index-preserving translations between alternating parity automata and the modal $\mu$-calculus, this gives the strictness of the $\mu$-calculus alternation-depth hierarchy on binary trees, the form in which Arnold titles the result; Bradfield had earlier proved strictness of the modal $\mu$-calculus alternation hierarchy by a different, descriptive-set-theoretic method.

Key unstated prerequisites needed before this node is ready for formalization:

- Alternating parity automata of type $n$, runs, and the $\mu$/$\nu$ acceptance conventions above
- Complementation by dualization: $T_A \setminus L^{\mu}_{\mathcal{A}}(q) = L^{\nu}_{\bar{\mathcal{A}}}(q)$, which rests on determinacy of the acceptance games
- The reduction $t \in L^{\theta}_{\mathcal{A}}(q) \iff G_{\mathcal{A}, q}(t) \in W^{\theta}_n$ and the contraction property of $G_{\mathcal{A}, q}$
- Banach's fixed point theorem on the complete ultrametric space $T_n$

## Depends on

- [Parity Tree Automaton](parity-tree-automaton.md)
- [The Rabin–Mostowski parity index problem for infinite-tree automata](../../../logic-and-tree-automata/rabin-mostowski-parity-index-problem.md)

## Proof depends on

- [Parity Tree Automaton](parity-tree-automaton.md)
- [Parity games on arbitrary arenas are positionally determined](../../../muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)
- [Muller–Schupp simulation theorem for alternating tree automata](../../../alternating-automata/muller-schupp-alternating-tree-simulation.md)

## Sources

- A. Arnold, "The μ-calculus alternation-depth hierarchy is strict on binary trees", *RAIRO Theoretical Informatics and Applications* 33 (1999), 329–339, [https://doi.org/10.1051/ita:1999121](https://doi.org/10.1051/ita:1999121) (Section 1 for the automata, the families $\Sigma_n$, $\Pi_n$ and the languages $W^{\theta}_n$; Proposition 2.1 for the reduction; Propositions 3.1–3.2 and Theorem 3.3 for the diagonal argument).
- J. C. Bradfield, "The modal mu-calculus alternation hierarchy is strict", *Theoretical Computer Science* 195 (1998), 133–153, [https://doi.org/10.1016/S0304-3975(97)00217-X](https://doi.org/10.1016/S0304-3975(97)00217-X) (main theorem: strictness of the modal mu-calculus alternation hierarchy).
