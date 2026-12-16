# Morava K-theory

Fix a prime $p$ and an integer $n>0$. Choose polynomial generators
$t_j\in\pi_{2j}MU_{(p)}$ for $j>0$, with $t_{p^i-1}=v_i$ chosen from the
$p$-typical summand, and put $t_0=p$. In $MU_{(p)}$-modules let $M(j)$ be
the cofiber of multiplication by $t_j$ on $MU_{(p)}$:
$\Sigma^{2j}MU_{(p)}\xrightarrow{t_j} MU_{(p)}\to M(j)$. Define

$$
K(n)=MU_{(p)}[v_n^{-1}]\wedge_{MU_{(p)}}
     \mathop{\bigwedge\nolimits_{MU_{(p)}}}_{j\ge0,\;j\ne p^n-1} M(j).
$$

The localized module is the telescope
$R\to\Sigma^{-d}R\to\Sigma^{-2d}R\to\cdots$, where $R=MU_{(p)}$,
$d=2(p^n-1)$, and the arrows are desuspensions of multiplication
by $v_n$. The infinite relative smash is the filtered colimit of
finite relative smashes along the unit maps. The quotient kills $p$ and all the chosen
generators except $v_n$, giving

$$
\pi_*K(n)=\mathbb F_p[v_n^{\pm1}],\qquad |v_n|=2(p^n-1).
$$

The factors admit unital homotopy-associative multiplications over
$MU_{(p)}$. The resulting unit map $MU_{(p)}\to K(n)$ gives a complex
orientation whose formal group has height $n$. At odd primes the
multiplication can be chosen homotopy commutative; at $p=2$ one uses the
homotopy-associative orientation and cannot assume homotopy commutativity.
The height and coefficient conditions characterize the **underlying
spectrum** among complex-oriented ring spectra; they do not specify a
unique multiplication. Set $K(0)=H\mathbb Q$.

The coefficient ring is a graded field. For the chosen multiplication,
the external product gives
$K(n)_*(X\wedge Y)\cong K(n)_*X\otimes_{K(n)_*}K(n)_*Y$, using the
right and left coefficient actions respectively. Thus two spectra with
nonzero $K(n)$-homology have smash product with nonzero $K(n)$-homology.

## Depends on

- [Complex cobordism](../complex-oriented-cohomology/complex-cobordism.md)
- [The Brown–Peterson spectrum](../complex-oriented-cohomology/brown-peterson-spectrum.md), for the choice of the $p$-typical generators.
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Relative smash product of module spectra](relative-smash-of-module-spectra.md)
- [Complex orientations](../complex-oriented-cohomology/complex-orientation.md)
- [Height of a formal group law](../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)
- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology-and-cohomology-theories/generalized-homology.md)

## Proof depends on

- [Quillen’s theorem](../complex-oriented-cohomology/quillen-theorem.md), for the polynomial generators of the coefficient ring.

## Sources

- Jacob Lurie, [*Morava E-Theory and Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture22.pdf), Lecture 22, Lemma 2, Definition 5 and Warning 6.
- Jacob Lurie, [*Uniqueness of Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Lecture 24, Definition 3, Remark 6 and Proposition 11, for the graded-field property, Künneth isomorphism and underlying equivalence.
