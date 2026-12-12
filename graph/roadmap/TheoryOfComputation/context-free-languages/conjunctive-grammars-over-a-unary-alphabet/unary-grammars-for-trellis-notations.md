# Unary conjunctive grammars for the numbers whose notations a trellis automaton accepts

For every trellis automaton on base-$k$ notations that accepts no string with a leading zero, a conjunctive grammar over $\{a\}$ generates the unary notations of exactly the accepted numbers.

**Corollary (Jeż and Okhotin; Corollary 1 of the source).** Let $k \ge 2$ and let $M$ be a [trellis automaton](trellis-automata.md) over $\Sigma_k = \{0, \dots, k-1\}$ with $L(M) \cap 0\Sigma_k^* = \varnothing$. Then one can effectively construct a [conjunctive grammar](conjunctive-grammars.md) over the alphabet $\{a\}$ that generates the language $\{a^n : \text{the } k\text{-ary notation of } n \text{ is in } L(M)\}$.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)
- [Trellis automata](trellis-automata.md)

## Proof depends on

- [Unary equations for notations recognized by trellis automata](unary-equations-for-trellis-notations.md)
- [Nonterminal Languages eq lfp](nonterminal-languages-eq-lfp.md)

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Corollary 1 of Section 4 and the sentence that introduces it.
