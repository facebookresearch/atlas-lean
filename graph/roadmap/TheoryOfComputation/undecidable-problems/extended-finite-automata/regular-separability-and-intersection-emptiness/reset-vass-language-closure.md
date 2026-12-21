# Effective closure properties of reset VASS languages

Let $\mathcal R$ be the class of languages of reset VASS with final-state acceptance. A rational transduction from $\Sigma^*$ to $\Gamma^*$, for finite alphabets $\Sigma$ and $\Gamma$, is a relation described by a finite-state transducer whose edges each read an input word and emit an output word, either of which may be empty. A pair is in the relation if a run from the initial state to a final state reads the first word and emits the second. For $L\subseteq\Sigma^*$, its image consists of all outputs on inputs from $L$.

**Lemma.** From a reset VASS presenting $L$ and a finite transducer one can compute a reset VASS for the rational image of $L$. From two reset VASS over a common alphabet one can compute reset VASS for the union and intersection of their languages. Every regular language presented by a finite automaton can also be effectively presented by a reset VASS.

## Depends on

- [Reset vector addition systems with final-state acceptance](reset-vector-addition-systems.md)

## Proof depends on

- Finite-state product constructions with independent empty-word moves, and subdivision of word-labeled edges into letter-labeled edges and empty-word moves (Definition 2.1 and Lemma 4.3 of the source).

## Proof

To take a rational image, subdivide the reset VASS labels and the transducer input labels so that each shared label is one letter or the empty word. Put the original counter operation or output word on one edge of its subdivision, using neutral operations or empty outputs on the others. In the product, synchronize shared letters and allow empty-word steps on either component independently. The product keeps the reset VASS counters and reads the transducer's output labels. Its final states are pairs of final states. Every product run projects to a reset VASS run and a transducer run with the same shared word, and any two such runs can be aligned letter by letter, interleaving their empty-word steps between the matched letters.

For intersection, use the same synchronization on the two input labels and keep the two counter vectors disjoint. If a synchronized step changes two counters, implement it by two consecutive edges through a fresh nonfinal state with no other continuation, reading the synchronized letter only once. The completed step is possible exactly when both counter operations are possible. For union, a fresh initial state chooses a component by an empty-word edge without changing any counter. All of these constructions can add a dummy counter for neutral edges when needed.

A finite automaton is the special case where a dummy counter is never changed and the original final states are kept.

## Sources

- R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019, [published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51). ArXiv:1908.04038v1, Definition 2.1, Lemma 4.3, and the inclusion of regular languages in the proof of Lemma 4.6.
