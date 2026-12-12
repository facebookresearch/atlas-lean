# The special circular word problem reduces to the conjugate PCP

For every pair $(T_x,w_{0,x})$ produced by the normalized phase-deterministic semi-Thue construction, one can effectively construct finite alphabets $X_x,Y_x$ and morphisms

$$
h_x,g_x:X_x^*\longrightarrow Y_x^*
$$

such that

$$
w_{0,x}\mathrel{\to_{T_x}^+}w_{0,x}
\quad\Longleftrightarrow\quad
\text{$(h_x,g_x)$ has a nonempty conjugate-PCP solution.}
$$

Before defining the morphisms, the source factors both cross-phase restart rules through fresh intermediate symbols. Writing $\overline{w_{0,x}}$ for the overlined start word, the normal terminal word restarts into the overlined phase as

$$
u\to s\to\overline{w_{0,x}},
$$

and the overlined terminal word restarts into the normal phase as

$$
\overline{u}\to\overline{s}\to w_{0,x}.
$$

Lemmas 4.3 and 4.4 encode and recover these two cross-phase chains; their proof words explicitly pass through the intermediate restart symbol in each direction.

The domain alphabet $X_x$ contains one letter for every rewriting rule of $T_x$, besides fixed control letters. Its size therefore varies with the input: the construction supplies no fixed bound on $|X_x|$, equivalently on the number of word pairs in the domino presentation. The page also claims no fixed bound on the target alphabet $Y_x$.

## Depends on

- [Blank-tape halting reduces to a phase-deterministic circular derivation](conjugate-pcp-phase-circular-undecidable.md)
- [The conjugate Post correspondence problem](conjugate-pcp-definition.md)

## Proof depends on

- [Conjugate morphism images are stable under cyclic shifts of the preimage](conjugate-pcp-cyclic-shift-invariance.md)

## Expansion

The proof occupies most of Section 4. A further expansion should separate Lemma 4.3, which encodes a circular derivation as a conjugate solution, from Lemma 4.4, which uses the desynchronizing letters and the two border markers to recover a circular derivation from every conjugate solution.

## Remarks

The table in Section 4 labels its target as the eight symbols `a, b, d, e, f, #, $, £`, but its displayed images still contain configuration words involving state symbols, border markers and the intermediate restart symbol. Section 3 explicitly binary-encodes the tape letters but does not give an encoding of all these remaining symbols or prove that such an encoding preserves and reflects conjugate solutions. The printed construction therefore does not by itself settle an eight-symbol target restriction, which is not claimed here.

In the proof of Lemma 4.4 on p. 7, the sentence “$h(g)$ must contain both $d$ and $e$” is a typographical error: the surrounding argument and the next sentence require “$h(w)$”.

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: the factorization of the restart rule through $s$ at the end of Section 3 on p. 5; the morphism table in Section 4 on p. 6; Lemma 4.2 on pp. 6–7; Lemma 4.3 on pp. 7–8; and Lemma 4.4 on pp. 8–9 of the published version.
