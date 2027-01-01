# A uniform improvement of Lech’s inequality in dimension at least two when the reduced completion has multiplicity greater than one

Let $(R,\mathfrak m)$ be a commutative Noetherian local ring of Krull dimension $d\ge 2$. First complete $R$ at $\mathfrak m$, obtaining $\widehat R=\varprojlim_{j\ge 1} R/\mathfrak m^j$; then remove the nilpotents by forming $A=(\widehat R)_{\mathrm{red}}=\widehat R/\sqrt{(0)}$, with the radical taken in $\widehat R$.

For an $\mathfrak m$-primary ideal $I$, its colength is the module length $\ell_R(R/I)$. Write $e(I)$ for its Hilbert–Samuel multiplicity in $R$:

$$
e(I)=d!\lim_{j\to\infty}\frac{\ell_R(R/I^j)}{j^d}.
$$

For a local ring, the notation $e(R)$ uses its maximal ideal, so $e(R)=e(\mathfrak m)$; likewise $e(A)$ is computed in $A$ at its own maximal ideal.

**Theorem (Ma–Smirnov, Theorem 3 = Theorem 14).** Suppose $e(A)>1$. There is a real number $\varepsilon>0$, depending on $R$ but not on $I$, for which every $\mathfrak m$-primary ideal $I$ satisfies

$$
e(I)\;\le\; d!\,\bigl(e(R)-\varepsilon\bigr)\,\ell_R(R/I).
$$

The hypothesis uses $e(A)$, whereas the coefficient on the right uses $e(R)$. The same $\varepsilon$ works at every colength.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md), [Local ring](../../local-rings-and-residue-fields/local-ring.md) and [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md) specify the ring and the dimension $d$.
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md) gives the meaning of $\mathfrak m$-primary; take the [Length of a module](../filtrations-and-hilbert-functions/module-length.md) for the quotient $R/I$.
- [Hilbert–Samuel multiplicity](../filtrations-and-hilbert-functions/hilbert-samuel-multiplicity.md) defines $e(I)$, $e(R)$ and $e(A)$.
- The inverse limit is [The adic completion of a module as compatible residues](../../adic-and-derived-completion/adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md), applied with $I=\mathfrak m$ and $M=R$; the quotient defining $A$ removes the [Nilradical of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md) from that completion.

## Proof depends on

- [Associativity formula for multiplicities](../filtrations-and-hilbert-functions/associativity-formula.md)
- Theorem 12 supplies the two-dimensional bound for a complete ring of multiplicity greater than one that is regular at its minimal primes; Corollary 13 uses a general linear section and induction to obtain the bound in dimension $d\ge 2$ when the completion is regular at its minimal primes (v2, pp. 5–6).
- The proof on p. 7 invokes the reduction argument of [4, proof of Corollary 5.9] with Corollary 13 in place of the equal-characteristic input: after completion, a uniform saving on the reduction yields a saving on at least one top-dimensional component for each $I$, and the associativity formula and the classical bound on the other components give a positive saving independent of $I$.

## Related results

- [Hilbert–Samuel function of a module over a Noetherian local ring](../filtrations-and-hilbert-functions/hilbert-samuel-function.md), [The Hilbert–Samuel function is eventually polynomial](../filtrations-and-hilbert-functions/hilbert-samuel-polynomial.md), and [Hilbert–Samuel multiplicity](../filtrations-and-hilbert-functions/hilbert-samuel-multiplicity.md) describe the length function and its leading coefficient. The [Associativity formula for multiplicities](../filtrations-and-hilbert-functions/associativity-formula.md) explains the weights of the components.
- [Lech's conjecture](../../../../Algebra/not-yet-classified/lech-multiplicity-conjecture-for-flat-local-exte/statement-holds.md) compares the multiplicities of two local rings related by a flat local homomorphism. The uniform inequality here compares ideals in one ring.

## Expansion

A good expansion links, under Proof depends on, these results, which have no page yet:

- Lech's inequality $e(I)\le d!\,e(R)\,\ell_R(R/I)$ for every $\mathfrak m$-primary ideal $I$.
- Ma–Smirnov, Theorem 12 (v2, pp. 5–6): the bound for a two-dimensional complete local ring of multiplicity greater than one that is regular at its minimal primes.
- Ma–Smirnov, Corollary 13 (v2, pp. 5–6): the bound in dimension $d\ge 2$ when $e(R)>1$ and $\widehat R$ is regular at its minimal primes.

## Sources

- L. Ma and I. Smirnov, *Uniform Lech’s inequality*, *Proc. Amer. Math. Soc.* **151** (2023), no. 6, 2387–2397. DOI `10.1090/proc/16304`; Zbl 1511.13026. Locators for [arXiv:2203.06739v2](https://arxiv.org/abs/2203.06739v2): Theorem 3, p. 2; Definition 5, p. 3; Theorem 12 and Corollary 13, pp. 5–6; Theorem 14 and its proof, p. 7.
- For the reduction argument cited there as [4]: C. Huneke, L. Ma, P. H. Quy and I. Smirnov, *Asymptotic Lech’s inequality*, *Adv. Math.* **372** (2020), 107296. DOI `10.1016/j.aim.2020.107296`; proof of Corollary 5.9 in [arXiv:1907.08344v2](https://arxiv.org/abs/1907.08344v2), p. 24.
