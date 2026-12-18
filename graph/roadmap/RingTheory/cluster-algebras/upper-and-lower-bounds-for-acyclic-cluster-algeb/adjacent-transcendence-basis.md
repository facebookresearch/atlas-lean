# An adjacent cluster is a transcendence basis

Let $\Sigma$ be a BFZ seed of rank $n\ge 1$ with cluster $\mathbf x=(x_1,\ldots,x_n)$, coefficient ring $D=\mathbb Z[\mathbb P]$ for a torsion-free abelian group $\mathbb P$, and ambient field $\mathcal F$. Put $K=\operatorname{Frac}(D)$. For $1\le j\le n$ let $P_j$ be the exchange polynomial in direction $j$.

Replacing $x_j$ by $x'_j=P_j(\mathbf x)/x_j$ and leaving the other entries fixed gives a transcendence basis $\mathbf x^{(j)}$ of $\mathcal F$ over $K$.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [Transcendence basis](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md)

## Proof depends on

- [Algebraic independence](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) of the initial cluster over $K$
- [Transcendence degree](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md)
- The finite family criterion `Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite` for a family over whose generated algebra the ambient field is algebraic

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L487 "Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite") for the finite family criterion.

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* **126** (2005), 1–52. Locations in arXiv:math/0305434v3 (21 January 2004): §1.1, pp. 2–3, (1.1)–(1.3) and the assertion immediately after (1.3).
