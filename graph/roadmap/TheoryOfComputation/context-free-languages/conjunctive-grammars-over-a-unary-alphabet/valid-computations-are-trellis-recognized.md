# The valid computations of a Turing machine form a trellis automaton language

For every Turing machine there is an encoding of its accepting computations whose valid-computation language is recognized by a trellis automaton.

Let $T$ be a Turing machine with input alphabet $\Omega$. For $w \in L(T)$, let $C_T(w) \in \Gamma^*$ be a representation of an accepting computation of $T$ on $w$ as a string over an auxiliary alphabet $\Gamma$. The language of valid accepting computations of $T$ is

$$
\mathrm{VALC}(T) = \{\, w \backslash C_T(w) \;:\; w \in \Omega^*,\ C_T(w) \text{ is an accepting computation} \,\}
$$

over the alphabet $\Omega \cup \Gamma \cup \{\backslash\}$.

**Theorem (Okhotin; Proposition 1 of the source).** For every Turing machine $T$ there exists an encoding $C_T : \Omega^* \to \Gamma^*$ of its computations such that $\mathrm{VALC}(T)$ is recognized by a [trellis automaton](trellis-automata.md).

## Depends on

- [Trellis automata](trellis-automata.md)

## Proof depends on

None.

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Proposition 1 of Section 5, where it is attributed to A. Okhotin, "On the equivalence of linear conjunctive grammars to trellis automata", reference [13] of that paper.
- A. Okhotin, "On the equivalence of linear conjunctive grammars and trellis automata", *RAIRO Theoretical Informatics and Applications* 38(1), 2004, pp. 69–88, doi:10.1051/ita:2004004, read at <https://www.numdam.org/item/10.1051/ita:2004004.pdf>: the introduction (p. 70) lists the language of accepting computations of any Turing machine among the languages of the family that the paper shows to coincide with the trellis automaton languages.
