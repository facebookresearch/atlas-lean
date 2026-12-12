# Automaton semigroups and monoids

The states of a finite deterministic synchronous transducer with a nonempty state set act by [partial length-preserving, prefix-compatible maps](is-word-action.md) on words. Their composition closure is the generated semigroup; admitting the empty product gives the generated monoid, which is the union of the identity map with the generated semigroup. Multiplication composes actions with the right factor acting first.

An abstract semigroup or monoid is an automaton semigroup or monoid precisely when it has [such a presentation](is-automaton-algebra-iff.md). A complete presentation is equivalently given by a [Mealy machine](../../../TheoryOfComputation/regular-languages/automata-and-expressions/sequential-transducers-mealy-and-moore-machines/mealy-machine.md), and every generated action of a complete transducer is total. Each state's Mealy action uses `runOut` from that state, independently of the machine's chosen start state. The state set is nonempty, while the alphabet may be empty. Presentations quantify semigroups and multiplicative equivalences, including for the monoid variants; when the source is a monoid, these equivalences also preserve its identity.

There is a uniform algorithm deciding the [word problem](word-problem.md) of complete Mealy automata from an encoded complete table and two nonempty state words.

## Sources

- D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237 (2020), 15–52, doi:10.1007/s11856-020-1972-5; read as arXiv:1712.07408v3, <https://arxiv.org/abs/1712.07408v3>: Section 2 (automata, determinism, completeness, S-automata and the generated semigroups, with Remark 2.1 on complete and partial automata) of arXiv:1712.07408v3.
- P. Gillibert, "The finiteness problem for automaton semigroups is undecidable", *International Journal of Algebra and Computation* 24 (2014), no. 1, 1–9, doi:10.1142/S0218196714500015; read as arXiv:1304.2295v2, <https://arxiv.org/abs/1304.2295v2>: Section 2 (Mealy automata and the extension of the transition and output maps to words) and the introduction (decidability of the word problem) of arXiv:1304.2295v2.
