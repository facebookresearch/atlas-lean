# Projection onto the constants using a slice

Let $B$ be a nonzero commutative algebra over a field $k$ of characteristic zero. Suppose $D$ is a locally nilpotent $k$-derivation with a slice $s$. The formula

$$\pi_s(b)=\sum_{i\geq0}\frac{(-s)^i}{i!}D^i(b)$$

defines a $k$-algebra homomorphism with image $\ker D$. It fixes every element of $\ker D$ and sends $s$ to zero. In particular, if $b_1,\ldots,b_m$ generate $B$ over $k$, then $\pi_s(b_1),\ldots,\pi_s(b_m)$ generate $\ker D$ over $k$. Each displayed sum has only finitely many nonzero terms.

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Local nilpotence of a derivation](local-nilpotence.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Finitely generated algebra](../../../generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md)

## Proof depends on

- [Factorial-normalized iterated Leibniz rule](../iterated-leibniz-rule/iterate-mul-div.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Local nilpotence of a derivation](local-nilpotence.md)
- [The exponential map of a locally nilpotent derivation](exponential-algebra-map.md)

## Expansion


Use [the exponential map of a locally nilpotent derivation](exponential-algebra-map.md) to obtain the algebra map into $B[T]$. What remains is to evaluate at $T=-s$, show by termwise differentiation and cancellation that the image lies in $\ker D$, and check that the map fixes the constants and kills the slice. The generation claim then follows by taking the images of the algebra generators (Derksen, §4, Lemma 4.2 and its proof, p. 5).

## Sources

- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §3, pp. 4–5, exponential algebra map; §4, Lemma 4.2 and proof, p. 5.
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), *Matematicheskii Sbornik* **216** (2025), no. 4, 3–34, DOI `10.4213/sm10094` (English translation, *Sbornik: Mathematics* **216**, 456–484). Locators in arXiv:2306.00510v1: §2, Definition 2.4, p. 5, for the slice hypothesis, not the projection formula.
