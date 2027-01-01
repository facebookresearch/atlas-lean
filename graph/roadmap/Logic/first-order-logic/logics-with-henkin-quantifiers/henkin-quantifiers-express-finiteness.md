# Henkin quantifiers express finiteness

First-order logic cannot say that the universe is finite. With the single [Henkin quantifier](henkin-quantifiers.md) $\mathsf{H}_2$ added, it can.

**Theorem.**

1. For $n \ge 0$, a formula $\varphi$ and a structure $M$: $M \models \mathsf{H}_n\,\varphi$ iff there are $f_1, \dots, f_n : M \to M$ with $M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(x_1), \dots, f_n(x_n))$.
2. Likewise $M \models \mathsf{E}_n\,\varphi$ iff there are $g_1, \dots, g_n, h_1, \dots, h_n : M \to M$ with $M \models \forall x_1 x_2\, \varphi(x_1, x_2, g_1(x_1), \dots, g_n(x_1), h_1(x_2), \dots, h_n(x_2))$.
3. The [finiteness sentence](finiteness-sentence.md) of $L_\emptyset(\mathsf{H}_2)$, $\neg \exists t\, \mathsf{H}_2 x_1 y_1 x_2 y_2\, ((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge y_1 \ne t)$, holds in a nonempty universe $M$ iff $M$ is finite.
4. For no vocabulary $\sigma$ is there a first-order $\sigma$-sentence that is true in exactly the finite nonempty $\sigma$-structures.

## Depends on

- [H](h.md)
- [E](e.md)
- [Formula](formula.md)
- [Henkin quantifier semantics](realize.md)
- [Realize](realize-2.md)
- [The finiteness sentence of $L_\emptyset(\mathsf{H}_2)$](finiteness-sentence.md)

## Proof sketch

Items 1 and 2 unfold the semantics: a function of the one allowed argument is the same as a function $M \to M$. For item 3, the matrix forces the two witness functions to agree and to be injective, and the last conjunct says that their value is never $t$; so the sentence without the negation says that some injection $M \to M$ misses a point, that is, $M$ is infinite. Item 4 is the compactness theorem: a sentence with arbitrarily large finite models has an infinite one.

## Sources

- K. Zdanowski, "One Henkin quantifier in the empty vocabulary suffices for undecidability", *Fundamenta Informaticae* 164(4):375–386, 2019, doi:10.3233/FI-2019-1774; read as arXiv:1612.07154v1, <https://arxiv.org/abs/1612.07154v1>: Section 2 (the quantifiers $\mathsf{H}_n$ and $\mathsf{E}_n$ and the sentence that expresses finiteness).
