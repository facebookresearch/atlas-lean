# Computing a Frobenius root from coefficients in a basis

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. Assume in addition that $R$ is free over $R^q=\{a^q:a\in R\}$ and choose an $R^q$-basis $v_1,\ldots,v_N$ of $R$. Let $h_1,\ldots,h_s$ generate an ideal $I$. Write each generator in this basis as

$$h_i=\sum_{j=1}^N a_{ij}^{q}v_j\quad(a_{ij}\in R).$$

Then $I^{[1/q]}$ is generated over $R$ by the **$a_{ij}$**, not by their $q$th powers. The resulting ideal does not depend on the chosen basis or generating family.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [The least ideal defining a Frobenius root](least-root.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Coefficient powers in a containing Frobenius power](coefficient-powers.md)
- [A Frobenius membership test for the prime exponent](prime-frobenius-membership.md)
- [The least ideal defining a Frobenius root](least-root.md)
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Evaluation of the dual basis](../../../../LinearAlgebra/linear-maps-and-duality/dual-bases-of-perfect-pairings/dual-basis-apply.md), for the coordinate functionals of the chosen finite free basis.

- Faithful flatness of Frobenius in the source’s setting, §2 notation, arXiv:math/0607660v2, p. 3.
- The basis and generating-family independence stated in the remark following Proposition 2.5, arXiv:math/0607660v2, p. 5.

## Expansion

The remaining step is the iterated Frobenius membership test: for every ideal $J$ of $R$, every $u\in R$, and every integer $e\geq1$,

$$
u^{p^e}\in J^{[p^e]}\quad\Longleftrightarrow\quad u\in J.
$$

The source explicitly states the test for $p$ in §2 notation and uses the test for $q=p^e$ in the proof of Proposition 2.5. The iteration step to be recorded is iteration of [the prime-exponent membership test](prime-frobenius-membership.md) using, for every integer $r\geq1$, the identity $(J^{[p^r]})^{[p]}=J^{[p^{r+1}]}$ from [Generators and iteration of Frobenius powers](generators-and-iteration.md). The source passages do not state this iterated membership result separately, so it remains an open proof dependency.

[Coefficient powers in a containing Frobenius power](coefficient-powers.md) records the dual-basis calculation before the membership test. It gives membership of $a_{ij}^q$ in $J^{[q]}$; the open iterated test is the step needed to obtain $a_{ij}\in J$.

These source steps are in M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61, §2 notation and §2.1, proof of Proposition 2.5; the open copy arXiv:math/0607660v2 (1 May 2007) has the prime-exponent test on p. 3 and the proof on pp. 5–6.

## Related results

- [Injectivity of Frobenius iterates in a reduced ring](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/reduced-rings.md)
- [An ideal is the contraction of its faithfully flat extension](https://github.com/facebookresearch/atlas-lean/blob/daf86fa32d38215cbf0b4c9e13e3a06bffb654d2/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/contracting-an-extended-ideal.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Proposition 2.5, equation (2) and the remark following it, p. 5; proof, pp. 5–6. Freeness over the entire subring of $q$th powers is an additional hypothesis.
