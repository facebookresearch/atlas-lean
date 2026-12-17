# Explicit local Langlands correspondence for GL₂ over a non-archimedean local field

Kutzko's local Langlands correspondence for $\mathrm{GL}_2(F)$ establishes a unique bijection between irreducible smooth representations of $\mathrm{GL}_2(F)$ and two-dimensional Frobenius-semisimple Weil–Deligne representations of $W_F$, explicitly matching principal series, Steinberg, and supercuspidal classes.

Let $F$ be a non-archimedean local field of characteristic $0$ (a finite extension of $\mathbb{Q}_p$) with Weil group $W_F$, local reciprocity isomorphism $\mathrm{Art}_F \colon F^\times \xrightarrow{\sim} W_F^{\mathrm{ab}}$ sending uniformizers to geometric Frobenius elements, and nontrivial additive character $\psi \colon F \to \mathbb{C}^\times$. Identify smooth characters $\chi$ of $F^\times$ with one-dimensional representations of $W_F$ via $\tilde{\chi} = \chi \circ \mathrm{Art}_F^{-1}$.

**Theorem (Local Langlands correspondence for $\mathrm{GL}_2(F)$, Kutzko).** There exists a unique bijection $\mathrm{rec}_2 \colon \mathcal{A}_2(F) \to \mathcal{G}_2(F)$ from isomorphism classes of irreducible smooth representations of $\mathrm{GL}_2(F)$ to isomorphism classes of two-dimensional Frobenius-semisimple complex Weil–Deligne representations $(r, N)$ of $W_F$ that preserves twists by characters, matches central character with determinant ($\det(\mathrm{rec}_2(\pi)) = \tilde{\omega}_\pi$), and preserves $L$- and $\varepsilon$-factors of pairs ($L(s, \pi \times \chi) = L(s, \sigma \otimes \tilde{\chi})$ and $\varepsilon(s, \pi \times \chi, \psi)$ equals $\varepsilon(s, \sigma \otimes \tilde{\chi}, \psi)$ for $\sigma = \mathrm{rec}_2(\pi)$ for all smooth characters $\chi$ of $F^\times$). Explicitly:

1. **Irreducible principal series** $i_{G,B}(\chi_1 \otimes \chi_2)$ ($\chi_1\chi_2^{-1} \ne \lvert \cdot \rvert_F^{\pm 1}$) correspond to decomposable representations with trivial monodromy $(r, N) = (\tilde{\chi}_1 \oplus \tilde{\chi}_2, 0)$; in the unramified case, $r(\mathrm{Frob}_F)$ has conjugacy class equal to the Satake parameter $A_\pi = \mathrm{diag}(\chi_1(\varpi), \chi_2(\varpi))$.
2. **One-dimensional characters** $\chi \circ \det$ correspond to $(\tilde{\chi}|\cdot|^{1/2} \oplus \tilde{\chi}|\cdot|^{-1/2}, 0)$.
3. **Twisted Steinberg representations** $\mathrm{St}_2 \otimes (\chi \circ \det)$ correspond to indecomposable two-dimensional Weil–Deligne representations $(\tilde{\chi}|\cdot|^{1/2} \oplus \tilde{\chi}|\cdot|^{-1/2}, N)$ with nonzero nilpotent monodromy $N \ne 0$ (the special representations $\tilde{\chi} \otimes \mathrm{Sp}(2)$).
4. **Supercuspidal representations** correspond bijectively to irreducible two-dimensional representations $(r, 0)$ of $W_F$ (for $p \ne 2$, every such $r$ is induced from a character of $W_E$ for a quadratic extension $E/F$; for $p = 2$, primitive tetrahedral and octahedral projective images also occur).

Moreover, for every infinite-dimensional $\pi$ with $\mathrm{rec}_2(\pi) = (r, N)$, the Casselman conductor exponent $c(\pi)$ equals the Weil–Deligne conductor exponent $a(r, N) = a(r) + \dim V^{I_F} - \dim(\ker N)^{I_F}$ (where $a(r)$ is the Artin–Swan conductor of $r$; in particular, for the untwisted Steinberg representation $a(r) = 0$ while $\dim V^{I_F} - \dim(\ker N)^{I_F} = 2 - 1 = 1 = c(\mathrm{St}_2)$).

## Depends on

- [Classification of irreducible smooth representations of GL₂ over a non-archimedean local field](gl2-local-classification-and-steinberg.md), for the four disjoint families of irreducible smooth representations of $\mathrm{GL}_2(F)$
- [Casselman's newvector theorem and local conductor for GL₂](gl2-qp-casselman-newvector-and-conductor.md), for the local conductor exponent $c(\pi)$
- [Local Langlands correspondence for GLₙ](../representations-of-p-adic-gl-n/local-langlands-correspondence-for-gl-n.md), for the general $\mathrm{GL}_n$ local Langlands characterization specializing to $n = 2$
- [Weil–Deligne representations](../../../NumberTheory/algebraic-number-theory/galois-representations/l-adic-representations/weil-deligne-representations/weil-deligne-representations.md), for two-dimensional Frobenius-semisimple Weil–Deligne representations $(r, N)$
- [Local class field theory: the local Artin map](../../../NumberTheory/p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory.md), for the local reciprocity map $\mathrm{Art}_F$

## Proof depends on

- [Local Langlands correspondence for GLₙ](../representations-of-p-adic-gl-n/local-langlands-correspondence-for-gl-n.md), for existence and uniqueness via $L$- and $\varepsilon$-factors of pairs
- [Classification of irreducible smooth representations of GL₂ over a non-archimedean local field](gl2-local-classification-and-steinberg.md), for reducing the explicit matching on non-supercuspidals to principal series and Steinberg
- [Unramified local Euler factor and Satake parameter for GL₂(ℚ_p)](gl2-qp-unramified-euler-factor-and-satake-parameter.md), for matching unramified Satake parameters with $r(\mathrm{Frob}_F)$
- [Casselman's newvector theorem and local conductor for GL₂](gl2-qp-casselman-newvector-and-conductor.md), for matching Casselman and Artin conductors via $\varepsilon$-factors

## Sources

- P. Kutzko, "The Langlands conjecture for GL₂ of a local field", Ann. of Math. (2) 112 (1980), 381–412, Main Theorem, pp. 381–383 ([DOI](https://doi.org/10.2307/1971151)).
- C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der mathematischen Wissenschaften 335, Springer, 2006, Chapter 8, §33–§34 (Local Langlands correspondence for $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1007/3-540-31511-X)).
- J. Tate, "Number theoretic background", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, §4.1–§4.2 ([AMS](https://www.ams.org/books/pspum/033.2/)).
