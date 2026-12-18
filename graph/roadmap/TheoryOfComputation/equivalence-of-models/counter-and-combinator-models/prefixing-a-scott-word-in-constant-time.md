# Prefixing a Scott word in constant time

Fix a finite alphabet $A$ and a symbol $a\in A$. There is a λ-term for prefixing $a$ such that, given a continuation value $k$ and the Scott code for any $w\in A^*$, it reaches $k\,\ulcorner aw\urcorner_A$ in a number of β-steps bounded independently of $w$. The bound is for the construction of the word, not for evaluating the continuation on it.

## Depends on

- [Scott encoding of symbols and words](scott-encoding-of-symbols-and-words.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

No separate proof prerequisite.

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, pp. 35–36 (the constant-cost character operation and the continuation parameter).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §4, Lemma 4.1 (prefixing a fixed character).
