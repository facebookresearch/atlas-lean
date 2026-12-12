# Lin–Wald closed-universe recollapse theorem for Bianchi IX

Bianchi IX cosmologies whose matter obeys the dominant energy condition and has non-negative total pressure cannot expand forever: every such model reaches a maximal expansion, recollapses, and lasts only a finite proper time.

Setting: units $c = 8\pi G = 1$, $\Lambda = 0$. $(M,g)$ is a spatially homogeneous solution of $G_{ab} = T_{ab}$ of Bianchi type IX, $g = -dt^2 + h_{ij}(t)\sigma^i\sigma^j$ on $I \times S^3$, with $\sigma^i$ left-invariant one-forms on $SU(2) \cong S^3$, $d\sigma^1 = \sigma^2 \wedge \sigma^3$ and cyclic permutations; $t$ is proper time along the geodesic normal $n$. Write $K$ for the mean curvature of the homogeneous slices and $(t_-, t_+)$ for the maximal interval of existence of the homogeneous solution. The matter satisfies the dominant energy condition and the non-negative pressure condition $\sum_{i=1}^3 T_{ab}e_i^a e_i^b \ge 0$ for any orthonormal frame $e_i$ orthogonal to $n$.

**Theorem (Lin–Wald 1989, 1990).** If $K(t_0) > 0$ for some $t_0$, then there is $t_1 \in (t_0, t_+)$ with $K(t_1) = 0$; after $t_1$ the mean curvature is negative and $t_+ < \infty$. In addition $t_- > -\infty$, so $t_+ - t_- < \infty$: every Bianchi IX model of this kind expands from an initial singularity to a maximum volume and recollapses within finite proper time. The 1989 paper proves this for diagonal metrics $h_{ij}$; the 1990 paper for general Bianchi IX metrics.

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Derive the Bianchi IX Einstein equations with the Hamiltonian constraint $\tfrac23K^2 = 2\rho + \sigma_{ab}\sigma^{ab} - \mathcal{R}$, $\mathcal{R}$ the scalar curvature of the left-invariant metric on $S^3$.
2. Derive the Raychaudhuri equation $\dot K = -\tfrac13K^2 - \sigma_{ab}\sigma^{ab} - \tfrac12(\rho + \textstyle\sum_i p_i)$ and note that the matter assumptions imply $\dot K \le -\tfrac13K^2$.
3. Deduce that once $K < 0$ it diverges to $-\infty$ in finite proper time, and that $K \to +\infty$ in finite proper time to the past, giving $t_\pm$ finite once recollapse is shown.
4. Compute $\mathcal{R}$ for left-invariant metrics on $SU(2)$ and show it is positive only near isotropy.
5. Prove the key estimates bounding the anisotropy and the volume growth while $K > 0$, showing that $K$ cannot stay positive forever.
6. Extend from diagonal to general Bianchi IX metrics using the momentum constraint.

## Sources

- X.-F. Lin and R. M. Wald, "Proof of the closed-universe-recollapse conjecture for diagonal Bianchi type-IX cosmologies", Physical Review D 40 (1989), 3280–3286. DOI: 10.1103/PhysRevD.40.3280. Main theorem.
- X.-F. Lin and R. M. Wald, "Proof of the closed-universe recollapse conjecture for general Bianchi type-IX cosmologies", Physical Review D 41 (1990), 2444–2448. DOI: 10.1103/PhysRevD.41.2444. General case.
