# Filtering conjugate pairs by a padding letter

Let $\Gamma$ be a finite alphabet, $c\notin\Gamma$ a letter and $\Sigma=\Gamma\cup\{c\}$. Write
$x\times y$ for the sequence of corresponding letter pairs of two equal-length words. Let $M$ be a
finite automaton over $\Sigma^2$ whose accepted language $L(M)$ contains no $x\times x$ with
$x\in\Gamma^*$.

**Lemma.** There is an algorithm that, given $\Gamma,c,M$ as above, constructs a finite automaton $M'$
with language

$$
L(M')=L(M)\cap\{(sc^i)\times(c^jt):s,t\in\Gamma^*,\ i,j\ge 1,\ |s|+i=j+|t|\}.
$$

Then $M'$ accepts a pair of conjugate words, that is, $(uv)\times(vu)$ for some $u,v\in\Sigma^*$,
if and only if $M$ accepts $(zc^n)\times(c^nz)$ for some $z\in\Gamma^*$ and integer $n\ge 0$.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 7 (§5), every conjugate pair
accepted by $M'$ has the padded form with $n\ge 1$. In particular, the proof allows both words to
consist entirely of copies of $c$, taking $z$ to be the empty word.

## Depends on

- [Encoded NFA](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md)
- [Language of an encoded NFA](../../../decision-procedures/encoded-finite-automata/language-2.md)

## Proof depends on

None.

## Sources

- J. Endrullis, J. Shallit and T. Smith, *Undecidability and Finite Automata*, DLT 2017, LNCS 10396.
  Read in [arXiv:1702.01394v2](https://arxiv.org/abs/1702.01394v2): §3, product of words and ACCEPTS-SHIFT;
  §5, definition of conjugates and the construction of $M'$ and both implications in the proof of Theorem 7.
