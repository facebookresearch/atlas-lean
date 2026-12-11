# Determinization of one-counter nets

Whether a nondeterministic one-counter net has an equivalent deterministic one depends on how the initial counter is quantified. The deterministic net starts at zero in each of the following three undecidable problems; in the all-counter problem it may be chosen separately for each initial counter.

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Zero-determinizability of one-counter nets is undecidable](zero-determinizability-is-undecidable.md)
- [Determinizability for every initial counter is undecidable](all-counters-determinizability-is-undecidable.md)
- [Determinizability for some initial counter is undecidable](some-counter-determinizability-is-undecidable.md)

## The reductions

The zero-counter proof uses finiteness of a lossy machine's reachability set, via a net that reads its runs backwards. A fresh initial letter then reduces the zero-counter problem to the all-counter problem.

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [Finiteness of lossy reachability from zero is undecidable](zero-start-finiteness-is-undecidable.md)
- [A one-counter net recognizes invalid reversed runs](net-for-invalid-reversed-runs.md)
- [Finite reachability characterizes zero-determinizability of the reversed-run net](finite-reachability-and-zero-determinization.md)
- [A fresh initial letter reduces zero-determinizability to all-counter determinizability](prefix-reduction-to-all-counters.md)

The some-counter proof instead starts from halting of a two-counter machine.

- [The one-counter net for two-counter halting](two-counter-halting-net.md)
- [The two-branch net has no deterministic equivalent at any initial counter](two-branch-counter-gadget.md)
- [Two-counter halting reduces to determinizability at some initial counter](halting-reduction-to-some-counter.md)

## Uniform determinization and singleton alphabets

Almagor and Yeshurun proved that uniform determinizability over general alphabets is Ackermann-hard and left its decidability open in 2022. Over a singleton alphabet every one-counter net is $0$-, $\forall$- and $\exists$-determinizable, and uniform determinizability is decidable.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4, Theorems 6, 7, 9 and 10; §5, Theorems 17 and 24; §6, p. 18:16.
