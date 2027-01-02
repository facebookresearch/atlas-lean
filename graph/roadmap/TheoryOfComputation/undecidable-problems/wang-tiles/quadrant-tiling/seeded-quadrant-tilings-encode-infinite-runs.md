# Tilings of the quadrant with an origin tile encode the infinite runs of a Turing machine

**Machines.** A nondeterministic Turing machine $M$ consists of a finite set $Q$ of states with an initial state $q_0$, a finite tape alphabet $\Sigma$ that contains a blank $\square$ and an end
marker $\triangleright$, and a set $\delta$ of transitions $(q, a) \to (r, b, d)$ with $q, r \in Q$, $a, b \in \Sigma$ and $d \in \{\mathrm{L}, \mathrm{R}\}$. A configuration consists of a tape
$c \colon \{1, 2, \dots\} \to \Sigma$, a head position $p \ge 1$ and a state $q$. A step by the transition $(q, c(p)) \to (r, b, d)$ writes $b$ into cell $p$, moves the head to $p + 1$ or $p - 1$, and
changes the state to $r$; it is allowed only if the new position is at least $1$. The initial configuration has $c(1) = \triangleright$, $c(i) = \square$ for $i \ge 2$, $p = 1$ and the state $q_0$. An
**infinite run** is an infinite sequence of configurations, beginning with the initial one, in which each term arises from the previous one by a step. The machine **respects the end marker** if every
transition $(q, \triangleright) \to (r, b, d)$ has $b = \triangleright$ and $d = \mathrm{R}$, and no transition $(q, a) \to (r, \triangleright, d)$ has $a \ne \triangleright$.

**Statement.** For every machine $M$ that respects the end marker one can compute a finite structure $\mathbb{T}$, a tile system for the quadrant with an origin constraint as in
[Undecidability of tiling the quadrant with an origin constraint, as a statement](../../../np-completeness/satisfiability/constraint-satisfaction-problems/promise-and-quantified-csp/blp-and-aip-solvability/seeded-quadrant-tiling.md), and a map
$\kappa \colon T \to \Sigma \times (Q \cup \{\ast\})$ with the following property. For every homomorphism $\tau \colon \Gamma \to \mathbb{T}$, and for $t \ge 0$, let $c_t$ be the configuration whose cell $i$
contains the first component of $\kappa(\tau(i, t + 1))$, and whose head is at the unique $i$ with second component $q \ne \ast$, in the state $q$. Then $c_0, c_1, \dots$ is an infinite run of $M$, and
$\tau \mapsto (c_t)_{t \ge 0}$ is a bijection from the homomorphisms $\Gamma \to \mathbb{T}$ onto the infinite runs of $M$.

In particular $\Gamma \to \mathbb{T}$ if and only if $M$ has an infinite run.

## Depends on

- [Undecidability of tiling the quadrant with an origin constraint, as a statement](../../../np-completeness/satisfiability/constraint-satisfaction-problems/promise-and-quantified-csp/blp-and-aip-solvability/seeded-quadrant-tiling.md)

## Proof depends on

- [Tilings of the quadrant with an origin tile encode the infinite runs from a given word](seeded-quadrant-tilings-encode-runs-from-a-word.md), for the empty word, with the same conventions; the proof does not need that the blank and the end marker are different

## Related results

- [A deterministic machine gives at most one tiling of the quadrant with an origin tile](deterministic-machines-give-at-most-one-seeded-quadrant-tiling.md)

## Expansion

The case of runs that start from a given finite word and the deterministic case have pages of their own, listed above. No further steps need pages.

## Sources

- The result is derived here.
