# Computing an encoded DFA from a regular expression

The input to regular intersection emptiness is a DFA, whereas the reductions in Wolf’s §§2–4 specify regular languages. Passing from such a regular expression to an instance of the decision problem requires computing finite automaton data, not just knowing that some DFA recognizes the same language.

## Depends on

- [Encoded regular expressions](../decision-procedures-for-regular-expressions/encoded-regex.md)
- [Encoded DFA](../encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../encoded-finite-automata/language.md)

## Proof depends on

- [Antimirov partial derivatives](../../regular-languages/automata-and-expressions/derivatives-of-regular-expressions/antimirov-partial-derivatives.md)
- [The partial derivative automaton](../../regular-languages/automata-and-expressions/derivatives-of-regular-expressions/pder-automaton-accepts-and-finite.md)
- [Assembling an encoded DFA is primitive recursive](../encoded-finite-automata/primrec-mk.md)

## Expansion

For a finite alphabet supplied as a list of distinct letters, give a total procedure taking a regular expression over those letters to the start state, accepting-state list and transition table of an encoded DFA. Prove that the output accepts exactly the words denoted by the input. For a construction via partial derivatives, verify finite reachability, number the reachable states effectively, and produce those lists.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §1, Definition 1 and the paragraph before §2 (p. 2); proofs of Theorems 1–3 and Corollary 1 (pp. 3–5).
