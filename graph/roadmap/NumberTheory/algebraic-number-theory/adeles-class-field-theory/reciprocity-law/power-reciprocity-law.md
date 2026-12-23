# Power reciprocity law

Let $n \ge 2$ and let $K$ be a number field that contains the group $\mu_n$ of $n$-th roots of unity.

For a finite prime $\mathfrak{p}$ of $K$ that does not divide $n$ and an element $a$ of $K$ that is a unit at $\mathfrak{p}$, the *$n$-th power residue symbol* $\left(\frac{a}{\mathfrak{p}}\right)_n$ is the unique element of $\mu_n$ with

$$\left(\frac{a}{\mathfrak{p}}\right)_n \equiv a^{(N\mathfrak{p} - 1)/n} \pmod{\mathfrak{p}},$$

where $N\mathfrak{p}$ is the number of elements of the residue field. It is $1$ exactly when $a$ is an $n$-th power modulo $\mathfrak{p}$. For a fractional ideal $\mathfrak{b} = \prod_{\mathfrak{p}} \mathfrak{p}^{e_{\mathfrak{p}}}$ whose primes do not divide $n$ and at which $a$ is a unit, put $\left(\frac{a}{\mathfrak{b}}\right)_n = \prod_{\mathfrak{p}} \left(\frac{a}{\mathfrak{p}}\right)_n^{e_{\mathfrak{p}}}$, and for $b \in K^\times$ write $\left(\frac{a}{b}\right)_n$ for the symbol of the principal ideal $(b)$.

For a place $v$ of $K$ and $a, b \in K_v^\times$, the *Hilbert symbol* $(a, b)_v \in \mu_n$ is defined by

$$\phi_v(a)(\beta) = (a, b)_v \, \beta,$$

where $\beta$ is an $n$-th root of $b$ in an algebraic closure of $K_v$ and $\phi_v \colon K_v^\times \to \mathrm{Gal}(K_v^{\mathrm{ab}}/K_v)$ is the local Artin map, normalized so that a uniformizer acts on unramified extensions as the Frobenius automorphism. At a real place, where $n = 2$, the map $\phi_v$ sends the negative numbers to complex conjugation, and at a complex place the symbol is $1$. The symbol does not depend on the choice of $\beta$.

**Theorem.** Let $a, b \in K^\times$ be relatively prime to each other and to $n$: at every finite prime $\mathfrak{p}$ of $K$, at most one of the valuations $v_{\mathfrak{p}}(a)$, $v_{\mathfrak{p}}(b)$, $v_{\mathfrak{p}}(n)$ is different from $0$. Then

$$\left(\frac{a}{b}\right)_n \left(\frac{b}{a}\right)_n^{-1} = \prod_{v \mid n \infty} (a, b)_v ,$$

the product being over the places of $K$ that divide $n$ or are infinite.

For $K = \mathbb{Q}$ and $n = 2$ this is the law of quadratic reciprocity for the Jacobi symbol, with its sign given by the Hilbert symbols at $2$ and at $\infty$.

**Proof.** The global reciprocity law gives the product formula $\prod_v (a, b)_v = 1$ over all places $v$, because the idèle of $a \in K^\times$ is principal and so acts trivially on $K(\beta)$. At a finite place $\mathfrak{p}$ not dividing $n$, the symbol $(a, b)_{\mathfrak{p}}$ is $1$ when $a$ and $b$ are units, equals $\left(\frac{b}{\mathfrak{p}}\right)_n^{v_{\mathfrak{p}}(a)}$ when $b$ is a unit, and equals $\left(\frac{a}{\mathfrak{p}}\right)_n^{-v_{\mathfrak{p}}(b)}$ when $a$ is a unit. So the places dividing $a$ contribute $\left(\frac{b}{a}\right)_n$, the places dividing $b$ contribute $\left(\frac{a}{b}\right)_n^{-1}$, and the remaining places are those dividing $n \infty$.

## Depends on

- [Local class field theory: the local Artin map](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory.md)
- [Places of a number field](../places-of-a-number-field/place.md)

## Proof depends on

- [Global reciprocity law](global-reciprocity-law.md)

## Expansion

This page is still to be broken down. A good expansion has definition pages for the $n$-th power residue symbol and for the Hilbert symbol of a local field that contains the $n$-th roots of unity, pages for the bilinearity and antisymmetry of the Hilbert symbol and for its value at places not dividing $n$, a page for the product formula, and then the law itself. The explicit evaluation of the symbols at the places dividing $n$, which turns the law into formulas such as the quadratic, cubic and Eisenstein reciprocity laws, belongs on pages of its own. For $n = 2$ the symbol $(a, b)_v$ is the [Hilbert symbol of the field](../../../p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/hilbert-symbol.md) $K_v$, and for $K = \mathbb{Q}$ the product formula is [Hilbert's product formula over $\mathbb{Q}$](../../../p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/hilbert-symbol-product-formula.md); a good expansion states both facts.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 9, pp. 457–458, which asks for the reciprocity law for $l$-th power residues in any number field. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- E. Artin, *Beweis des allgemeinen Reziprozitätsgesetzes*, Abh. Math. Sem. Univ. Hamburg 5 (1927), 353–363, for the general reciprocity law, from which the proof above deduces the law.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, 1999, Chapter V, §3 (the Hilbert symbol) and Chapter VI, §8 (the reciprocity law of the power residues).
- J. Tate, *Problem 9: The general reciprocity law*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 311–322.
