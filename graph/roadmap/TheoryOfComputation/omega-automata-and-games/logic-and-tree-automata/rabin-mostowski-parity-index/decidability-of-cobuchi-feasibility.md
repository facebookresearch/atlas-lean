# Decidability of nondeterministic co-Büchi feasibility

Under the max-parity convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), a *nondeterministic co-Büchi tree automaton* is a nondeterministic parity tree automaton with priority set $\{0, 1\}$ (equivalently, a nondeterministic tree automaton with a subset $F \subseteq Q$ of states that may occur only finitely often on every infinite branch of an accepting run; under the min-parity convention this is priority index $[1, 2]$).

**Theorem.** Given an [alternating parity tree automaton](alternating-and-weak-parity-tree-automata.md) $\mathcal{A}$ over infinite binary trees (and in particular a nondeterministic parity tree automaton), it is decidable whether there exists a nondeterministic co-Büchi tree automaton $\mathcal{A}'$ such that $L(\mathcal{A}) = L(\mathcal{A}')$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md)

## Proof depends on

- [Colcombet–Löding reduction of the parity index problem to uniform universality](colcombet-loding-reduction-to-uniform-universality.md)

## Expansion

This page becomes ready once planned pages are added and linked under `## Proof depends on` for alternating $B$-cost automata and cost-function domination $\preceq$ and equivalence $\approx$ on infinite trees (Colcombet, Kuperberg, Löding, and Vanden Boom, CSL 2013, Section 2.1, pp. 218–219, and Section 2.3, pp. 220–221), the cost-function form of the Colcombet–Löding reduction (Section 4.1, Theorem 4, p. 222), and decidability of $f \preceq g$ when $f$ is given by a parity or $B$-co-Büchi automaton and $g$ is given by a parity, $B$-Büchi, or nondeterministic $B$-parity automaton (Section 5.1, Theorem 7, pp. 225–226).

## Sources

- T. Colcombet, D. Kuperberg, C. Löding, and M. Vanden Boom, "Deciding the weak definability of Büchi definable tree languages", *22nd EACSL Annual Conference on Computer Science Logic (CSL 2013)*, LIPIcs 23, Schloss Dagstuhl, 2013, pp. 215–230, doi:10.4230/LIPIcs.CSL.2013.215: Section 1, pp. 216–217 (max-parity co-Büchi convention $P = \{0, 1\}$ and statement of the decision problem), Section 2.1, p. 219 (co-Büchi condition), and Section 5.2, Theorem 9, p. 226 (decidability of nondeterministic co-Büchi feasibility via Theorem 4 and Theorem 7).
