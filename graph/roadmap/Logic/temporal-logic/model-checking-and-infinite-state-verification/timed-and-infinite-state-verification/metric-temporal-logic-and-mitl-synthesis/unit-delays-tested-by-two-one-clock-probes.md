# Two one-clock probes test unit delays in the synchronous semantics

Let $\mathcal{S}$ be a [deterministic channel machine](deterministic-channel-machines.md). One can compute

- a finite timed automaton $\mathcal{A}$ with one clock $x$, in which every guard is trivial or one of $x < 1$, $x \le 1$, $x > 1$, $x \ge 1$, and in
  which every transition with a nontrivial guard resets $x$;
- a matrix $\psi$ over three trace variables $\pi_a, \pi_b, \pi_c$ in which all temporal intervals are $[0, \infty)$;

such that, in the synchronous mode of the
[model-checking judgment for HyperMTL](../../../temporal-specification/finite-timed-hypermtl-model-checking.md), $L(\mathcal{A})$ satisfies
$\exists \pi_a\, \forall \pi_b\, \forall \pi_c\, \psi$ if and only if $\mathcal{S}$ has a [unit-delay run](unit-delay-runs-of-channel-machines.md).

## Depends on

- [Model checking a finite timed automaton against HyperMTL](../../../temporal-specification/finite-timed-hypermtl-model-checking.md)
- [Halting computations of channel machines as runs with unit delays](unit-delay-runs-of-channel-machines.md)
- [Deterministic channel machines](deterministic-channel-machines.md)

## Proof depends on

- [Pointwise truth of finite HyperMTL matrices](../../../temporal-specification/asynchronous-extensions-of-hyperltl/finite-hypermtl-pointwise-matrix-truth.md)

## Expansion

A good expansion adds one page for the automaton and its language, and one for the list of the patterns that $\psi$ forbids.

## Sources

- The result is derived here. A model with four one-clock probes and a formula with this prefix are used in H.-M. Ho, R. Zhou and
  T. M. Jones, "On Verifying Timed Hyperproperties", TIME 2019, LIPIcs 147, article 20,
  doi:[10.4230/LIPIcs.TIME.2019.20](https://doi.org/10.4230/LIPIcs.TIME.2019.20), the proof of Theorem 14, pp. 20:12–13 (not read;
  unverified).
