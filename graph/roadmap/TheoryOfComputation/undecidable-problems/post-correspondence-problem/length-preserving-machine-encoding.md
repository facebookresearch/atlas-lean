# Encoding Turing machines with length-preserving rewriting

Karandikar and Schnoebelen attribute the hardness of regular-to-regular reachability for length-preserving semi-Thue systems to “encoding Turing machines in semi-Thue systems”. The proof obligation here is the encoding for this restriction: every rule has equally long sides, and the start and target sets of words are regular languages.

## Expansion

Identify a source for the effective construction of the rules and the two regular languages, and for its correctness in both directions. A simulation with length-changing rules addresses a different problem.

## Depends on

- [Halting of a single-tape machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [One-step rewriting](../string-rewriting-systems/step.md)
- [Derivations in a string rewriting system](../string-rewriting-systems/derives.md)
- [Regular languages and finite automata](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §7, p. 11, proof of Theorem 20, paragraph introducing the reachability problem. It names the encoding but does not give the simulation rules.
