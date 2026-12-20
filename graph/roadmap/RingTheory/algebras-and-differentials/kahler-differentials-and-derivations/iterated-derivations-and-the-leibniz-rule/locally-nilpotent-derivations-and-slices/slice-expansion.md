# Expansion in a slice with coefficients in the kernel

Let $B$ be a nonzero commutative algebra over a characteristic-zero field, $D$ a locally nilpotent derivation over that field, and $s$ a slice. With $\pi_s$ the projection onto the constants defined using $s$, every $b\in B$ satisfies

$$ b=\sum_{i\geq0}\frac{\pi_s(D^i(b))}{i!}s^i.$$

In this expression the coefficients belong to $\ker D$ and only finitely many terms contribute for each $b$.

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Local nilpotence of a derivation](local-nilpotence.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Projection onto the constants using a slice](slice-projection.md)

## Proof depends on

- [Projection onto the constants using a slice](slice-projection.md)
- [The degree measured by a locally nilpotent derivation](degree.md)

## Expansion

The proof uses induction on the last nonzero iterate, the product rule on powers of a slice, and the value of the projection on constants.

## Sources

- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §4, Lemma 4.3 and its induction proof, p. 6, following Lemma 4.2.
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), *Matematicheskii Sbornik* **216** (2025), no. 4, 3–34, DOI `10.4213/sm10094` (English translation, *Sbornik: Mathematics* **216**, 456–484). Locators in arXiv:2306.00510v1: §2, p. 5, for the slice condition and the resulting polynomial description on a domain, not this coefficient formula.
