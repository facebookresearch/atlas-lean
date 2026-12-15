# Hashiguchi's limitedness theorem for distance automata

It is decidable whether a distance automaton, a nondeterministic automaton with transition costs zero or one, assigns bounded cost to all the words it accepts.

**Theorem (Hashiguchi, 1982).** A *distance automaton* over a finite alphabet $\Sigma$ is a nondeterministic finite automaton $\mathcal{A} = (Q, \Sigma, \Delta, I, F)$ with finite state set $Q$, transitions $\Delta \subseteq Q \times \Sigma \times Q$, initial states $I \subseteq Q$ and final states $F \subseteq Q$, together with a cost $c(t) \in \{0, 1\}$ for each transition $t \in \Delta$. The cost of a run is the sum of the costs of its transitions, a natural number. For a word $w$ let $d(w) \in \mathbb{N} \cup \{\infty\}$ be the minimum cost of an accepting run on $w$ (from a state of $I$ to a state of $F$), with $d(w) = \infty$ exactly when $w \notin L(\mathcal{A})$, the language of words with an accepting run. The automaton is *limited* if there is $b \in \mathbb{N}$ with $d(w) \le b$ for every $w \in L(\mathcal{A})$; words without accepting runs impose no condition (an automaton with $L(\mathcal{A}) = \emptyset$ is limited). There is an algorithm deciding, for a given distance automaton, whether it is limited; moreover, if it is limited, then $d(w) \le B(|Q|)$ for all $w \in L(\mathcal{A})$, where $B$ is a computable function of the number of states alone.

## Expansion

In matrix form, $d$ is computed over the tropical semiring $(\mathbb{N} \cup \{\infty\}, \min, +)$: the letter $a$ has the $Q \times Q$ matrix $\mu(a)$ with $\mu(a)_{pq}$ the least cost of a transition $(p, a, q)$, or $\infty$ if there is none, and $d(w) = \min_{p \in I,\, q \in F} \mu(w)_{pq}$ for $\mu(w) = \mu(a_1) \cdots \mu(a_k)$. Hashiguchi's original proof is a direct combinatorial analysis of runs. The algebraic proof of Leung, described here, abstracts costs to the finite semiring $\mathbb{S} = \{0, 1, \omega, \infty\}$, linearly ordered by $0 < 1 < \omega < \infty$, with addition $\min$ and multiplication $\max$. The map sending $0 \mapsto 0$, every positive integer to $1$ and $\infty \mapsto \infty$ is a semiring morphism, so the value $\infty$ still means "no run" while $1$ means "some run of positive bounded cost"; the extra value $\omega$ means "runs exist, but their cost grows without bound", and it is kept distinct from $\infty$. For an idempotent matrix $E$ over $\mathbb{S}$ the *stabilization* $E^{\sharp}$ is defined by $E^{\sharp}_{pq} = \min_{r} \max(E_{pr}, (E_{rr})^{\sharp}, E_{rq})$, where $0^{\sharp} = 0$, $1^{\sharp} = \omega^{\sharp} = \omega$ and $\infty^{\sharp} = \infty$; it records which entries of high powers of the represented cost matrices stay bounded. Let $\mathcal{M}$ be the least set of matrices containing the abstracted letter matrices and closed under products and under stabilization of idempotents; $\mathcal{M}$ is finite and computable. Leung proves that $\mathcal{A}$ is limited if and only if no $M \in \mathcal{M}$ has $\min_{p \in I,\, q \in F} M_{pq} = \omega$. Both directions compare matrices of $\mathcal{M}$ with actual cost matrices $\mu(w)$: a witness $\omega$ yields accepted words of unbounded distance, and conversely every family of accepted words of unbounded distance produces, by a Ramsey-type factorization of long words into idempotent blocks, a matrix of $\mathcal{M}$ with value $\omega$. A bound $B(|Q|)$ follows from the same analysis (Hashiguchi's proof gives an explicit one).

Key unstated prerequisites needed before this node is ready for formalization:

- The tropical semiring $(\mathbb{N} \cup \{\infty\}, \min, +)$ and the matrix representation $d(w) = \min_{p \in I, q \in F} \mu(w)_{pq}$.
- The finite semiring $\{0, 1, \omega, \infty\}$ with $\min$ and $\max$, the abstraction morphism from the tropical semiring, and the stabilization of idempotent matrices.
- Leung's criterion: $\mathcal{A}$ is limited if and only if no matrix of the stabilization closure takes the value $\omega$ between an initial and a final state.
- A Ramsey-type (or factorization-forest) decomposition of long words into factors with idempotent images, used to relate unbounded distances to stabilizations.

## Depends on

- [Weighted automata over a semiring](../part-01/weighted-automata-over-a-semiring.md)

## Proof depends on

- [Weighted automata over a semiring](../part-01/weighted-automata-over-a-semiring.md)

## Sources

- K. Hashiguchi, "Limitedness theorem on finite automata with distance functions", *Journal of Computer and System Sciences* 24(2) (1982), 233–244, [https://doi.org/10.1016/0022-0000(82)90051-4](https://doi.org/10.1016/0022-0000(82)90051-4) (main theorem: decidability of limitedness and the bound in terms of the number of states).
- H. Leung, "Limitedness theorem on finite automata with distance functions: an algebraic proof", *Theoretical Computer Science* 81(1) (1991), 137–145, [https://doi.org/10.1016/0304-3975(91)90321-r](https://doi.org/10.1016/0304-3975(91)90321-r) (main result: an algebraic proof of the limitedness theorem through matrices over a finite semiring and stabilization).
