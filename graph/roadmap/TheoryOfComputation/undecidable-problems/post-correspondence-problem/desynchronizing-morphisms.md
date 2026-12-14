# Left and right desynchronizing morphisms

Let $Y$ and $Z$ be alphabets and let $s \in Z^*$ be a nonempty word. The *left desynchronizing morphism* $\ell_s$
and the *right desynchronizing morphism* $r_s$ are the morphisms $\ell_s, r_s : Y^* \to (Y \cup Z)^*$ given on
letters by

$$\ell_s(a) = sa \quad \text{and} \quad r_s(a) = as \qquad \text{for all } a \in Y .$$

They differ by one copy of $s$: every word $w \in Y^*$ satisfies

$$\ell_s(w) \, s = s \, r_s(w) .$$

Constructions for the Post correspondence problem use them for a single letter $s = d$ and for its square
$s = d^2$. The source writes the codomain as $(Y \cup \{s\})^*$, for the word $s$ read as a letter.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 3 (the two desynchronizing morphisms, the identity $\ell_s(w) \cdot s = s \cdot r_s(w)$, and their use for $s = d$ and $s = d^2$). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
