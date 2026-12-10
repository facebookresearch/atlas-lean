# Character induced from the quadratic torus

Let $F=\mathbb F_q$ have odd order, $E=\mathbb F_{q^2}$, and $G=\mathrm{GL}_2(F)$. Embed $K=E^\times$ in $G$ by multiplication on $E$. For any character $\nu:K\to\mathbb C^\times$, let $T_\nu=\operatorname{Ind}_K^G\mathbb C_\nu$, where $\mathbb C_\nu$ is the line with character $\nu$. Its trace at $g\in G$ is as follows. For $x\in F^\times$, $\nu(x)$ is evaluated using $F^\times\subset E^\times$.

| Type of $g$ | $\operatorname{tr}T_\nu(g)$ |
| --- | --- |
| Scalar $xI$ | $q(q-1)\nu(x)$ |
| One Jordan block of size two over $F$ | $0$ |
| Two distinct eigenvalues in $F$ | $0$ |
| Irreducible characteristic polynomial, with roots $z,z^q\in E$ | $\nu(z)+\nu(z^q)$ |

## Depends on

- [The quadratic torus in finite GL₂ of odd characteristic](quadratic-torus.md)
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)
- [The one-dimensional representation of a character](../../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)
- [Character of a representation](../characters-of-representations/representation-character.md)
- [Conjugacy class](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/jordan-block.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Character of an induced representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-of-an-induced-representation.md)

## Expansion

Attach [Conjugacy classes of GL₂ over a finite field of odd order](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/conjugacy-classes.md).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ copy, §5.25.4, definition on p. 141 and induced-character calculation on p. 142; §5.25.1, pp. 136–137, for the elliptic eigenvalues.
