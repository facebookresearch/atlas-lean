# The valid computations of a Turing machine form a trellis automaton language

The source asserts that for every Turing machine some encoding of its accepting computations makes the language of valid computations a trellis automaton language; the encoding and the construction are not fixed there.

Let $T$ be a Turing machine with input alphabet $\Omega$. For $w \in L(T)$, let $C_T(w) \in \Gamma^*$ be a representation of an accepting computation of $T$ on $w$ as a string over an auxiliary alphabet $\Gamma$. The language of valid accepting computations of $T$ is

$$
\mathrm{VALC}(T) = \{\, w \backslash C_T(w) \;:\; w \in \Omega^*,\ C_T(w) \text{ is an accepting computation} \,\}
$$

over the alphabet $\Omega \cup \Gamma \cup \{\backslash\}$.

**Assertion of the source (Proposition 1).** For every Turing machine $T$ there exists an encoding $C_T : \Omega^* \to \Gamma^*$ of its computations such that $\mathrm{VALC}(T)$ is recognized by a [trellis automaton](trellis-automata.md). The source attributes the proposition to its reference [13], A. Okhotin, "On the equivalence of linear conjunctive grammars to trellis automata", and gives no proof.

## Depends on

- [Trellis automata](trellis-automata.md)

## Proof depends on

None.

## Expansion

The source fixes neither the encoding $C_T$ nor the Turing machine model, and Proposition 1 asserts no effectiveness; the reference it cites mentions the fact in its introduction without an encoding or a proof. The pages below it need more than the proposition gives: that the trellis automaton can be computed from $T$ (its Lemma 8 says "effectively constructed"), that $\mathrm{VALC}(T)$ is empty exactly when $L(T)$ is, and that it is a single string when $L(T) = \{\varepsilon\}$ (the proof of its Theorem 5). A good expansion fixes a Turing machine model and an encoding of computations from a primary source that proves the language of valid computations is recognized by a trellis automaton under a fixed encoding (Ibarra and Kim 1984 and Culik, Gruska and Salomaa 1984 are candidates to check), states the language explicitly, proves that the automaton is computable from $T$ together with the two properties above, and then replaces this page by those results.

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Proposition 1 of Section 5.
- A. Okhotin, "On the equivalence of linear conjunctive grammars and trellis automata", *RAIRO Theoretical Informatics and Applications* 38(1), 2004, pp. 69–88, doi:10.1051/ita:2004004, read at <https://www.numdam.org/item/10.1051/ita:2004004.pdf>: the introduction (p. 70) lists the language of accepting computations of any Turing machine among the languages of the family of trellis automaton languages, without an encoding or a proof, and Section 2.2 recalls the restricted Turing machines of Ibarra and Kim.
