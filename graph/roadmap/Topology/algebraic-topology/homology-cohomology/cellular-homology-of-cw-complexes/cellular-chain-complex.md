# The cellular chain complex of a CW complex

Let $X^n$ be the skeleta of a CW complex and put $X^{-1}=\varnothing$.
The cellular chain group in degree $n$ is $H_n(X^n,X^{n-1};\mathbb Z)$.
For $n\geq 1$ the differential is the composite

$$
H_n(X^n,X^{n-1};\mathbb Z)\xrightarrow{\partial}
H_{n-1}(X^{n-1};\mathbb Z)\longrightarrow
H_{n-1}(X^{n-1},X^{n-2};\mathbb Z).
$$

Exactness for the skeleta gives $d^2=0$. Choosing an orientation for each
cell identifies each chain group with the free abelian group on its cells.
For constant coefficients in an abelian group $G$, tensor this complex
over $\mathbb Z$ with $G$.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md): the chosen cell attachments give the successive skeleta.
- [Relative homology](../singular-homology-theory/singular-homology/relative-homology.md)
- [The long exact sequence of a pair](../singular-homology-theory/singular-homology/homology-long-exact-sequence-pair.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [A good pair and its quotient](../singular-homology-theory/singular-homology/good-pair-quotient-homology.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Cellular Homology,” Lemma 2.34(a) and the construction before Theorem 2.35; “Homology with Coefficients”.
