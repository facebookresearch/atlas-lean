# Unbalanced expanders from Parvaresh–Vardy codes

Let $\mathbb{F}_q$ be a finite field, let $n, m, h$ be positive integers, and let $E(Y)$ be an irreducible polynomial of degree $n$ over $\mathbb{F}_q$. Identify $\mathbb{F}_q^n$ with the polynomials over $\mathbb{F}_q$ of degree at most $n - 1$, and for such a polynomial $f$ write $f_i = f^{h^i} \bmod E$. The *Parvaresh–Vardy graph* is the bipartite multigraph with neighbor function $\Gamma \colon \mathbb{F}_q^n \times \mathbb{F}_q \to \mathbb{F}_q^{m+1}$,

$$
\Gamma(f, y) = \bigl(y, f_0(y), f_1(y), \dots, f_{m-1}(y)\bigr).
$$

**Theorem (Guruswami, Umans and Vadhan).** The Parvaresh–Vardy graph is a [$(K_{\max}, A)$ vertex expander](seeded-extractors-condensers-and-unbalanced-expanders.md) for $K_{\max} = h^m$ and $A = q - (n - 1)(h - 1)m$.

## Depends on

- [Seeded extractors, lossless condensers and unbalanced vertex expanders](seeded-extractors-condensers-and-unbalanced-expanders.md)

## Proof depends on

None.

## Proof sketch

A multigraph $\Gamma \colon [N] \times [D] \to [M]$ is an $(=K, A)$ vertex expander exactly when every set $T$ of at most $AK - 1$ right vertices has at most $K - 1$ left vertices all of whose neighbors lie in $T$ (Lemma 3.2). Given such a $T$, with $K \le h^m$, the proof finds a nonzero polynomial $Q(Y, Y_1, \dots, Y_m)$ that vanishes on $T$, is not divisible by $E$, and uses only the monomials $Y^i M_j(Y_1, \dots, Y_m)$ with $0 \le i \le A - 1$ and $0 \le j \le K - 1$, where $M_j = Y_1^{j_0} \cdots Y_m^{j_{m-1}}$ for the base-$h$ digits $j = j_0 + j_1 h + \dots + j_{m-1} h^{m-1}$; this is possible because there are $AK > |T|$ such monomials. For every $f$ whose neighbors all lie in $T$, the univariate polynomial $Q(Y, f_0(Y), \dots, f_{m-1}(Y))$ has degree at most $(A - 1) + (n - 1)(h - 1)m < q$ and vanishes at all $q$ points of $\mathbb{F}_q$, so it is zero. Reducing modulo $E$, $f$ is a root of $Q^*(Z) = Q(Y, Z, Z^h, \dots, Z^{h^{m-1}}) \bmod E$ over the field $\mathbb{F}_q[Y]/(E)$; since $M_j(Z, Z^h, \dots, Z^{h^{m-1}}) = Z^j$, $Q^*$ is nonzero of degree at most $K - 1$.

## Sources

- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Section 3.1, the construction (1), Definition 3.1, Lemma 3.2 and Theorem 3.3 with its proof.
- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Section 5.4, the construction (5.9), Proposition 5.33 and Theorem 5.34 with its proof.
