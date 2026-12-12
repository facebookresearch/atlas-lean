# Pebble transducers with atoms

Let $A$ be an infinite alphabet of atoms, and let $\Sigma$ and $\Gamma$ be finite alphabets of ordinary input and output symbols. The input and output alphabets are the disjoint unions $\Sigma \sqcup A$ and $\Gamma \sqcup A$, respectively. A pebble transducer with atoms is a [stack-disciplined MSO pebble transducer](pebble-transducer-stack-discipline.md) with the following interpretation and output rules. When [representing atoms by finite-alphabet blocks](atom-oblivious-functions-have-unique-deatomization.md), take $A$ countably infinite so that such an injective representation exists.

The MSO formulas see the order of input positions and unary letter predicates only for letters in $\Sigma$. A position carrying an atom satisfies none of those predicates. Equality of positions is still available, but the formulas have no predicate for comparing the atom values at two positions. Each state specifies either an ordinary output letter of $\Gamma$ or the instruction to copy the atom under the head. In the latter case the configuration emits the atom at the last stack position, or emits the empty word if the stack is empty or its head is on an ordinary letter. The outputs are concatenated in configuration order. No instruction creates a new atom or copies directly from a lower pebble.

## Depends on

- [Stack discipline for MSO pebble transducers](pebble-transducer-stack-discipline.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 3.1, “Pebble transducers with atoms”, including footnote 6.
