# Complex spinor representations and Weyl chirality decomposition

The complex Clifford algebra $\mathbb{C}\ell_n$ acts irreducibly on the complex Dirac spinor space $\Delta_n$ of dimension $2^{\lfloor n/2 \rfloor}$; in even dimensions $n = 2m$, the normalized complex volume element $\omega_{\mathbb{C}}$ splits $\Delta_{2m}$ into two inequivalent irreducible chiral (Weyl) half-spinor representations $\Delta_{2m}^+ \oplus \Delta_{2m}^-$.

Let $p, q \ge 0$ with $n = p + q \ge 1$, and restrict the irreducible $\mathbb{C}$-algebra representation(s) of $\mathbb{C}\ell_n = C\ell(p, q) \otimes_{\mathbb{R}} \mathbb{C}$ to $\mathrm{Spin}(p, q) \subset \mathbb{C}\ell_n^+$.

1. **Odd dimension $n = 2m + 1$:** $\mathbb{C}\ell_{2m+1} \cong M_{2^m}(\mathbb{C}) \oplus M_{2^m}(\mathbb{C})$ has two inequivalent irreducible representations of complex dimension $2^m$, whose restrictions to $\mathbb{C}\ell_{2m+1}^+ \cong M_{2^m}(\mathbb{C})$ (and hence to $\mathrm{Spin}(p, q)$) are isomorphic and define a single irreducible complex **Dirac spinor representation** $\Delta_{2m+1}$ of dimension $2^m$.
2. **Even dimension $n = 2m$ and chirality operator:** $\mathbb{C}\ell_{2m} \cong M_{2^m}(\mathbb{C})$ has a unique (up to isomorphism) irreducible complex representation $\Delta_{2m}$ of dimension $2^m$. Given an oriented orthonormal basis $\{e_1, \dots, e_{2m}\}$ of $\mathbb{R}^{p, q}$ ($p$ positive and $q$ negative basis vectors), define the **complex chirality element**

$$
\omega_{\mathbb{C}} = i^{\,q - m}\, e_1 e_2 \cdots e_{2m} \in \mathbb{C}\ell_{2m}^+,
$$

which satisfies $\omega_{\mathbb{C}}^2 = 1$ in every signature $(p, q)$ (and reduces directly to $\omega_{\mathbb{C}} = i^m e_1 \cdots e_{2m}$ in the negative-definite convention $p = 0, q = 2m$), commutes with $\mathbb{C}\ell_{2m}^+$, and anticommutes with $\mathbb{R}^{p, q}$.

3. **Weyl half-spinors:** The $\pm 1$ eigenspaces of $\omega_{\mathbb{C}}$ decompose $\Delta_{2m}$ as a direct sum of two inequivalent irreducible $\mathrm{Spin}(p, q)$-representations of complex dimension $2^{m-1}$,

$$
\Delta_{2m} = \Delta_{2m}^+ \oplus \Delta_{2m}^-, \qquad \Delta_{2m}^\pm = \{s \in \Delta_{2m} : \omega_{\mathbb{C}}\, s = \pm s\},
$$

called the positive and negative **chiral (Weyl) half-spinor representations**. Clifford multiplication by any vector maps $\Delta_{2m}^\pm$ into $\Delta_{2m}^\mp$, and for any non-null vector ($Q(v) \ne 0$) it induces a linear isomorphism $\Delta_{2m}^+ \xrightarrow{\sim} \Delta_{2m}^-$.

## Depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)

## Proof depends on

- [Atiyah–Bott–Shapiro classification of real and complex Clifford algebras](../clifford-structure-and-classification/atiyah-bott-shapiro-classification-table.md)
- [Volume element and center of a nondegenerate Clifford algebra](../clifford-structure-and-classification/clifford-volume-element-and-center.md)
- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 1.
- P. Deligne, *Notes on Spinors*, in *Quantum Fields and Strings: A Course for Mathematicians*, Vol. 1, American Mathematical Society / IAS, 1999, pp. 99–135.
