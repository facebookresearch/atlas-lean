# Determinization of one-counter nets

Whether a nondeterministic one-counter net has an equivalent deterministic one depends on how the initial counter is quantified. The deterministic net starts at zero in each of the following three decision problems; in the all-counter problem it may be chosen separately for each initial counter.

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Undecidability of zero-determinizability: proof obligation](zero-determinizability-is-undecidable.md)
- [Undecidability of all-counter determinizability: proof obligation](all-counters-determinizability-is-undecidable.md)
- [Determinizability for some initial counter is undecidable](some-counter-determinizability-is-undecidable.md)

## The reductions

The zero-counter argument in §4.1 starts from finiteness of lossy reachability and requires a net for invalid reversed runs. The proof obligations below distinguish the zero-start convention, the recognition problem, and the comparison with deterministic nets. The fresh-letter reduction in §4.2 relates the zero-counter and all-counter problems independently of those obligations.

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [Finiteness from zero under the guarded zero-test convention: proof obligation](zero-start-finiteness-is-undecidable.md)
- [Recognition of invalid reversed runs: proof obligation](net-for-invalid-reversed-runs.md)
- [Correctness of the reduction to zero-determinizability: proof obligation](finite-reachability-and-zero-determinization.md)
- [A fresh initial letter reduces zero-determinizability to all-counter determinizability](prefix-reduction-to-all-counters.md)

The some-counter proof instead starts from halting of a two-counter machine.

- [The one-counter net for two-counter halting](two-counter-halting-net.md)
- [The two-branch net has no deterministic equivalent at any initial counter](two-branch-counter-gadget.md)
- [Two-counter halting reduces to determinizability at some initial counter](halting-reduction-to-some-counter.md)

## Uniform determinization and singleton alphabets

Almagor and Yeshurun proved that uniform determinizability over general alphabets is Ackermann-hard and left its decidability open in 2022. Over a singleton alphabet every one-counter net is $0$-, $\forall$- and $\exists$-determinizable, and uniform determinizability is decidable.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4, Theorems 6, 7, 9 and 10; §5, Theorems 17 and 24; §6, p. 18:16.
