# Accepting computations of a Turing machine as a unary conjunctive language

For a deterministic Turing machine $T$ let an *accepting computation* of $T$ be the finite sequence of configurations from the start configuration on an input to an accepting configuration.

There is an algorithm that, given a deterministic Turing machine $T$, constructs an integer $k \ge 2$, an injective encoding of the accepting computations of $T$ by nonempty strings of base-$k$ digits that do not begin with $0$, and two [conjunctive grammars](conjunctive-grammars.md) over $\{a\}$, such that with

$$
\mathrm{VALC}(T) = \{a^m : m \ge 1 \text{ and the base-}k \text{ notation of } m \text{ encodes an accepting computation of } T\}
$$

the first grammar generates $\mathrm{VALC}(T)$ and the second generates its complement $a^* \setminus \mathrm{VALC}(T)$.

As $T$ is deterministic, $\mathrm{VALC}(T)$ has exactly one element for each input that $T$ accepts. In particular $\mathrm{VALC}(T)$ is empty if and only if $T$ accepts no input.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)

## Expansion

A good expansion first compares the statement with Theorem 3 and Lemma 8 of the paper of Jeż and Okhotin: the machine model, the admissible bases $k$, the encoding of computations and the exact form of the complement. It then gives pages for:

- trellis automata, that is one-way real-time cellular automata, over an alphabet of digits;
- the theorem that the numbers whose base-$k$ notation is accepted by a trellis automaton form a unary conjunctive language, with a grammar constructed from the automaton;
- the trellis automata that recognize the encodings of accepting computations of $T$ and the other strings of digits.

## Sources

- A. Jeż and A. Okhotin, *Conjunctive grammars over a unary alphabet: undecidability and unbounded growth*, Theory of Computing Systems 46(1) (2010), 27–58, <https://doi.org/10.1007/s00224-008-9139-5>, Theorem 3 and Lemma 8 (not read; unverified).
