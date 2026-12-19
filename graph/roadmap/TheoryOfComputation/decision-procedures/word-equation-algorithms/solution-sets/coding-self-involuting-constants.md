# Coding self-involuting constants

Let $D$ be the constant alphabet of a free monoid with involution $a\mapsto\widetilde a$. Choose a set $D_+$ containing one representative of each letter orbit. Form a new alphabet from $D_+$ and a disjoint copy $\overline{D_+}$, with the involution interchanging the copies. The encoding $\iota$ maps a two-letter orbit $a,\widetilde a$ to $a,\bar a$, respectively, and a fixed letter $a=\widetilde a$ to the two-letter word $a\bar a$. In both alphabets the involution on a word reverses its letter order and applies the letter involution.

In a system of equations encode the constants on both sides and constrain each variable to the regular language $\iota(D^*)$. The decoding homomorphism $\eta$ sends $a$ to $a$ and sends $\bar a$ to $\widetilde a$ on a two-letter orbit, or to $\varepsilon$ on a fixed-letter orbit. An original constraint $\rho(\sigma(X))=m$, tested by a homomorphism to a finite monoid, is pulled back along $\eta$. Decoding gives a bijection from the encoded solution set to the original one.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [An involution on letters induces one on words](../word-involution-involutive.md)

## Proof depends on

None.

## Expansion

Separate the code and its decoding from the finite-monoid recognition of $\iota(D^*)$ and the conversion of a recognizing homomorphism to one respecting involution. For the latter, §3.4 lifts $\rho$ to $x\mapsto(\rho(x),\rho(\bar x)^T)$ in the product of the recognizing monoid with its opposite. Section 3.3 recovers the original outputs by adjoining the decoding map to the finite control.

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), §§1.1 and 3.3–3.4, especially the construction of $\iota,\eta$ and the two reductions following it.
