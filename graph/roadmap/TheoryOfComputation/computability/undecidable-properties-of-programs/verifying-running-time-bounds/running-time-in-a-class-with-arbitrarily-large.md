# Running time in a class with arbitrarily large constants cannot be verified

For every class of time bounds that contains arbitrarily large constant functions, such as $O(1)$, polynomial time or
exponential time, no algorithm decides whether a given Turing machine has running time bounded by a function of the class.

**Theorem.** Let $\mathcal{F}$ be a class of functions $\mathbb{N} \to \mathbb{R}_{\ge 0}$ that contains constant functions
with arbitrarily large values. Then both problems $\mathrm{HALT}_{\mathcal{F}}$ (multi-tape machines) and
$\mathrm{HALT}^1_{\mathcal{F}}$ (one-tape machines) of
[deciding whether a machine runs in time T(n) for some T in the class](turing-machines-running-within-a-time-bound.md)
are undecidable.

In particular, for both models the problems for the classes $O(1)$, $\mathsf{P}$, $\mathsf{EXP}$ and $O(T(n))$ with
$T(n) = \Omega(1)$ are undecidable: no algorithm decides whether a Turing machine runs in constant time.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Decidability by multi-stack machines](../../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Transfer of multi-stack decidability along many-one reductions](../halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Closure of multi-stack decidability under complement](../../decidable-and-recognizable-predicates/not.md)
- [The multi-tape reduction for a fixed bound $T(n) \ge n+1$ at every length](verifying-a-time-bound-for-multi-tape-machines.md)
- [The one-tape reduction for a fixed bound $T(n) \ge n+1$ at every length with $T(n) = \Omega(n\log n)$](verifying-an-n-log-n-time-bound-for-one-tape.md)

## Expansion

- Undecidability of halting on the empty input for a one-tape machine given by its code, rather than halting on a
  given word for a fixed machine.
- A computable map from a one-tape machine $H$ to a step-counting machine in each model. Both counters halt on all
  inputs, in constant time if $H$ halts on the empty input. Otherwise each takes at least $n+1$ steps on every input
  of length $n$, and the one-tape counter also takes $\Omega(n\log n)$ steps.
- The totality guarantee of the fixed-bound reductions in their respective ranges. If $H$ does not halt on the empty
  input, the output machine runs within $n+1$ steps on multiple tapes and within $T(n)$ steps on one tape. If $H$
  halts on the empty input, each output machine diverges on some input.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Theorem 3.4 and Corollaries 3.5 and 3.6 (multi-tape), Theorem 4.2 and Corollaries 4.3 and 4.4 (one-tape).
