# Cohen structure theorem

Let $(R, \mathfrak m)$ be a local ring that is complete, meaning that $R \to
\varprojlim_n R/\mathfrak m^n$ is an isomorphism, and whose maximal ideal is finitely generated.
Then $R$ is isomorphic to a quotient

$$
\Lambda[[x_1, \ldots, x_n]]/I
$$

of a power series ring in finitely many variables, where $\Lambda$ is either a field or a
[Cohen ring](cohen-ring.md). Such an $R$ is Noetherian.

When $R$ contains a field, that is, when $\mathbb Q \subseteq R$ or $pR = 0$ for the characteristic
$p$ of the residue field, a coefficient ring of $R$ is a field mapping isomorphically onto the
residue field, and $\Lambda$ can be taken to be that field.

## Proof sketch

First one builds a coefficient ring $\Lambda \subseteq R$, a complete local subring mapping onto
the residue field with maximal ideal $p\Lambda$, by lifting the residue field successively to
$R/\mathfrak m^n$ using formal smoothness of field extensions over the prime field (or of
$\Lambda/p^n$ over $\mathbb Z/p^n$). Then a finite generating set $x_1, \ldots, x_n$ of
$\mathfrak m$ gives a map $\Lambda[[x_1, \ldots, x_n]] \to R$, which is surjective by
completeness.

## Expansion

Define the ring of formal power series in finitely many variables $x_1, \ldots, x_n$ over a commutative ring $\Lambda$.

## Depends on

- [Cohen ring](cohen-ring.md)
- [Adically complete modules](adically-complete-module.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Formal smoothness of field extensions in characteristic zero](formally-smooth-field-extensions-in-characteristic-zero.md)
- [Formal smoothness of quotients of a Cohen ring](formally-smooth-cohen-ring-quotients.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.160 (The Cohen structure theorem), Definition 10.160.1,
  Lemma 10.160.3, Definition 10.160.4 with the remarks after it, and Theorem 10.160.8 with its
  proof, <https://stacks.math.columbia.edu/tag/0323>.
