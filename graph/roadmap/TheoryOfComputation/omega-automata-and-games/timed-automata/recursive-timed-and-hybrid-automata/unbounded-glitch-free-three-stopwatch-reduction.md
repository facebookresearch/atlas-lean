# The unbounded reduction with three glitch-free stopwatches

The proof obligation for three glitch-free stopwatches is to encode a two-counter machine, started at its first instruction with both counters zero, as a reachability game with no deadline. Each variable has rate zero or one at each location. A call must pass all variables by value or all by reference, and the calls must respect a strict ordering of components. Verify that the first player can force a target visit exactly when the machine halts.

## Construction to verify

At entry to an instruction, $x=1/(2^c3^d)$ represents the counter values $c,d$ and $y=z=0$. The construction in the full version uses calls by value: the invoked component checks a chosen delay, and on return all three caller values are restored. For a zero test on $d$, the proposed component attempts to recognize a power of two by repeated doubling. On the nonzero branch it remains to show that each required doubling can finish and that the component reaches the nonzero exit. Verify the zero exit separately, and show that return preserves the encoded counters in both cases. Connect the instruction components and use the one-player reachability instance as a game with all choices assigned to the first player.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, Theorem 1(2), p. 252, and §4, Definition 3.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §4.2, Lemma 2 and Figure 4; §5.3, Lemma 9.
