# Whether a two-tape automaton accepts a word paired with a cyclic shift is undecidable

The two tapes advance together. For words $x=x_1\cdots x_m$ and $y=y_1\cdots y_m$ of the same length $m\ge 0$,
$x\times y$ denotes the word $[x_1,y_1]\cdots[x_m,y_m]$ of letter pairs. The words are *conjugate* if
$x=uv$ and $y=vu$ for some words $u,v$. Either factor may be empty, and the two words need not be distinct.

**Theorem (ACCEPTS-GENERAL-SHIFT).** There is no algorithm that, given a finite automaton $M$ over a
finite alphabet of pairs $\Sigma\times\Sigma$, decides whether

$$
(uv)\times(vu)\in L(M)\qquad\text{for some }u,v\in\Sigma^*.
$$

Here $M$ is given as an [encoded NFA](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md)
and $L(M)$ is its accepted language.

## Remarks

The source's claims beyond the statement above. Endrullis, Shallit and Smith first test the
[shift problem with a padding letter](accepts-shift.md) for a shift of zero: the pairs $x\times x$
with $x$ over the unpadded alphabet form a regular language. If this test fails, they
[filter the automaton](filtering-padded-conjugates.md) before testing for conjugate words
(§5, proof of Theorem 7).

In contrast, given a deterministic finite automaton over $\Sigma$, one can decide whether it accepts
both $uv$ and $vu$ as separate words for some $u,v\in\Sigma^*$ with $uv\ne vu$ (§5, Theorem 8).

## Depends on

- [Encoded NFA](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md)
- [Language of an encoded NFA](../../../decision-procedures/encoded-finite-automata/language-2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance of a shift by a padding letter is undecidable](accepts-shift.md)
- [Emptiness of NFAs is decidable](../../../decision-procedures/encoded-finite-automata/tm2-decidable-language-eq-zero.md)
- [Filtering conjugate pairs by a padding letter](filtering-padded-conjugates.md)

## Sources

- J. Endrullis, J. Shallit and T. Smith, *Undecidability and Finite Automata*, DLT 2017, LNCS 10396.
  Read in [arXiv:1702.01394v2](https://arxiv.org/abs/1702.01394v2): §3, definition of the product of words;
  §5, definition of conjugates, Theorem 7 and its proof, and Theorem 8.
