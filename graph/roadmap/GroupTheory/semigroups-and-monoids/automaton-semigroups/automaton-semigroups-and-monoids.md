# Automaton semigroups and monoids

The states of a finite deterministic synchronous
transducer with a nonempty state set act by partial length-preserving, prefix-compatible maps
on words. Their composition closure is the generated semigroup; admitting the empty product
gives the generated monoid. An abstract algebra is an automaton semigroup or monoid precisely
when it has such a presentation. Completeness is equivalent to a presentation by a Mealy
machine, and makes every generated action total. Each state's Mealy action uses `runOut`
from that state, independently of the machine's chosen start state. The alphabet may be empty.
Multiplication composes actions with the right factor acting first. Presentations quantify
semigroups and multiplicative equivalences, including for the monoid variants; when the source
is a monoid, these equivalences also preserve its identity.

There is a uniform algorithm deciding the word problem of complete (Mealy) automata, given an
encoded complete table and two nonempty state words: `ComputablePred WordProblem`.

The finiteness hypotheses on `Q` and `A` are kept because the statement is about finite
transducers; the proof does not need them.

## Sources

- D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", §2 and Remark 2.1, arXiv:1712.07408v3, https://doi.org/10.1007/s11856-020-1972-5 (not read; unverified). See also P. Gillibert, "The finiteness problem for automaton semigroups is undecidable", introduction and §2, arXiv:1304.2295v2, https://doi.org/10.1142/S0218196714500015 (not read; unverified).
