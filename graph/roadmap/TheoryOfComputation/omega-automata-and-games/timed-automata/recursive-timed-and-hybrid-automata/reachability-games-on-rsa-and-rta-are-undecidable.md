# Reachability games on recursive stopwatch and timed automata are undecidable

No algorithm decides reachability games on recursive stopwatch automata with two stopwatches, or on glitch-free ones with three; under
bounded time, the games stay undecidable on three-clock recursive timed automata and on glitch-free recursive stopwatch automata
with four stopwatches.

**Theorem (Krishna, Manasa and Trivedi).** The reachability game problem for [recursive hybrid automata](recursive-hybrid-automata-and-their-reachability.md) is
undecidable for:

1. unrestricted recursive stopwatch automata with $2$ stopwatches;
2. glitch-free recursive stopwatch automata with $3$ stopwatches;
3. unrestricted recursive timed automata with $3$ clocks, under bounded time;
4. glitch-free recursive stopwatch automata with $4$ stopwatches, under bounded time.

All four results hold even for hierarchical automata. Cases 3 and 4 have pages of their own:
[three-clock recursive timed automata](time-bounded-games-on-three-clock-rta.md) and
[glitch-free recursive stopwatch automata with four stopwatches](time-bounded-games-on-glitch-free-rsa.md).

## Remarks

The source's claims beyond the statement above.

Reachability games on glitch-free recursive stopwatch automata that have at most two stopwatches are decidable (Theorem 2, p. 252), which the source states without proof. Under bounded
time, unrestricted recursive stopwatch automata with $3$ stopwatches also have undecidable reachability games, which the source
derives from case 3 (Lemma 3).

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Three-clock recursive timed automata have undecidable time-bounded reachability games](time-bounded-games-on-three-clock-rta.md)
- [Glitch-free recursive stopwatch automata with four stopwatches have undecidable time-bounded reachability games](time-bounded-games-on-glitch-free-rsa.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

Cases 1 and 2, without a time bound, are not proved in the version read, which sketches only the time-bounded cases (Section 4)
and refers to the authors' manuscript arXiv:1406.7289 (not read; unverified) for the rest. A good expansion adds a page for each of
them, reducing halting of two-counter machines to it.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, in *Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, pp. 245–259, 2014, doi:[10.4204/EPTCS.161.21](https://doi.org/10.4204/EPTCS.161.21); read as arXiv:1408.5968v1, <https://arxiv.org/abs/1408.5968v1>, which carries the published pagination: Theorems 1 and 2 (Section 3.3, p. 252; the details of Theorem 2 are left to the authors' manuscript arXiv:1406.7289 (not read; unverified)), the undecidability proofs of Section 4 (pp. 252–258) and Lemma 3 (p. 258).
