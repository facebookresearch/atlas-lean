# Under the axiom, R^D is the algebra of dual numbers

Let $\mathcal E$ be cartesian closed with finite limits, and let $R$ be a commutative ring
object satisfying the Kock–Lawvere axiom. Define the **dual-number $R$-algebra** $R[\epsilon]$
to have underlying object $R\times R$, coordinatewise addition, scalar inclusion
$r\mapsto(r,0)$, unit $(1,0)$ and multiplication

$$
(a,b)(c,e)=(ac,ae+bc).
$$

Here $R[\epsilon]$ is notation for this explicitly defined ring object; no existence of an
algebraic quotient or a categorical colimit is assumed. Its distinguished element
$\epsilon=(0,1)$ satisfies $\epsilon^2=0$.

With the pointwise $R$-algebra structure on $R^D$, the canonical map

$$
\alpha:R[\epsilon]\longrightarrow R^D,
\qquad (a,b)\longmapsto[d\longmapsto a+d\,b]
$$

is an $R$-algebra isomorphism. Without assuming the axiom, this same map is an $R$-algebra
homomorphism; its being an isomorphism is precisely Axiom 1. The vanishing of $d^2$ removes the
term $be\,d^2$ in the pointwise product. No invertibility of $2$ or other integer is needed.

## Depends on

- [The Kock–Lawvere axiom](kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.1, Proposition 1.1, (1.2), and Corollary 1.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
