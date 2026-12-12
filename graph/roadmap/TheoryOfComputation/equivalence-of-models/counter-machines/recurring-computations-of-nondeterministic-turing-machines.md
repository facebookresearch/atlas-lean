# Recurring computations of nondeterministic Turing machines are Σ¹₁-complete

Whether a nondeterministic Turing machine, started on the empty tape, has an infinite computation that enters its start state infinitely often is a $\Sigma^1_1$-complete problem.

**Definitions.** As in the source, a *nondeterministic Turing machine* $T$ has a finite tape alphabet $\Sigma$ containing a blank symbol $\flat$, a finite set $V$ of states, disjoint from $\Sigma$, with a start state $q_0 \in V$, and a yield function $\delta : \Sigma \times V \times \Sigma \to 2^{(\Sigma \cup V)^3}$. A *configuration* is a word $x \sigma q \tau z$ with $x, z \in \Sigma^*$, $\sigma, \tau \in \Sigma$ and $q \in V$: the tape holds $x \sigma \tau z$ and blanks elsewhere, the state is $q$, and the head reads $\tau$, the symbol after the state; words that differ only in blanks at either end represent the same configuration. The configuration $x \sigma q \tau z$ can be followed by the word $x y^R z$ for each $y \in \delta(\sigma, q, \tau)$ for which that word is a configuration, where $y^R$ is $y$ written backwards. On the empty tape, $T$ starts in the configuration $\flat q_0 \flat$. A *computation* of $T$ starting on the empty tape is an infinite sequence of configurations that begins with $\flat q_0 \flat$ and in which each configuration can be followed by the next; it *repeats its start state infinitely often* if the state is $q_0$ in infinitely many of its configurations.

**Theorem.** Let $T_0, T_1, T_2, \dots$ be an effective enumeration of the nondeterministic Turing machines. The set

$$
G = \{m \in \mathbb{N} \mid T_m \text{, starting on the empty tape, has a computation that repeats its start state infinitely often}\}
$$

is [$\Sigma^1_1$-complete](../../degrees-and-hierarchies/analytical-class-sigma-1-1.md) (Proposition 5.1 of the source).

The source sketches the proof. Membership: $m \in G$ exactly when there is a function $f$ with $f(0)$ the code of the empty-tape configuration of $T_m$ such that for every $x$ some $y$ codes a legal segment of computation of $T_m$ from the configuration coded by $f(x)$ to the configuration coded by $f(x + 1)$, both in the start state. Hardness: by the [normal form for $\Sigma^1_1$ sets](sigma-1-1-normal-form-with-consecutive-values.md), it suffices to treat formulas $\exists f\, (f(0) = 1 \wedge \forall x\; g(f(x), f(x + 1)))$ with $g$ recursive; for such a formula, a machine that, starting on the empty tape, writes $x = 0$ and $f(x) = 1$, then keeps increasing $x$ while guessing a value for $f(x + 1)$ that satisfies $g$ and reenters its start state whenever it finds one, repeats its start state infinitely often exactly when the formula is true.

## Depends on

- [The analytical class $\Sigma^1_1$ and $\Sigma^1_1$-hardness under many-one reductions](../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [A normal form for Σ¹₁ sets through consecutive values of a function](sigma-1-1-normal-form-with-consecutive-values.md)

## Sources

- D. Harel, A. Pnueli and J. Stavi, "Propositional dynamic logic of nonregular programs", *Journal of Computer and System Sciences* 26(2):222–243, 1983, doi:[10.1016/0022-0000(83)90014-4](https://doi.org/10.1016/0022-0000(83)90014-4): Section 5, Proposition 5.1 and its proof sketch, and the description of configurations and the yield function, pp. 234–235.
