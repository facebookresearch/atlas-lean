# The register automaton of a two-counter machine detects computations reaching the last state

On an input listing transitions of a two-counter machine, the machine's register automaton outputs a nonzero polynomial exactly when the transitions form a computation from the initial configuration that ends in the last state, and it computes the constant function $0$ exactly when that state is unreachable.

**Theorem.** Let $M$ be a two-counter machine with states $1, \dots, n$, and let $M'$ be its [register automaton](register-automaton-of-a-two-counter-machine.md) over the composition algebra $\mathcal C = (\mathbb Q[x], +, \times, \circ)$. Then $M'$ is [deterministic](deterministic.md) and its input is [monadic](monadic.md). For every $m \ge 0$ and all transitions $\tau_1, \dots, \tau_m$ of $M$, the input tree $\tau_m(\tau_{m-1}(\cdots \tau_1(\bot) \cdots))$, which $M'$ reads from $\bot$ upwards, so $\tau_1$ first, has exactly one output in the [semantics](semantics.md) of $M'$; it is a nonzero polynomial if $\tau_1, \dots, \tau_m$ is a computation from $(1, 0, 0)$ that ends in state $n$, and the zero polynomial otherwise. The function defined by $M'$ is the constant function $0$ if and only if state $n$ is not reachable from state $1$ in $M$.

## Depends on

- [The register automaton of a two-counter machine](register-automaton-of-a-two-counter-machine.md)
- [Composition algebra](composition-algebra.md)
- [Tree](tree.md)
- [Determinism](deterministic.md)
- [Monadic input](monadic.md)
- [Semantics](semantics.md)

## Proof depends on

None.

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 4, pp. 15–16 (the invariants of the registers after $m$ steps, the inductive argument over the steps read, the choice of the output function, and Lemma 19), and p. 17 (the automaton is deterministic and reads words over the transitions).
