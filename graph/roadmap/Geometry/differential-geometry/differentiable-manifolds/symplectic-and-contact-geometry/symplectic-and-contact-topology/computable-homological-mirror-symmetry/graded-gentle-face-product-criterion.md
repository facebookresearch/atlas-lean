# Face-product criterion for a graded gentle category

**Theorem (Bocklandt, Theorem 6.3(3)).** Let $Q$ be a dimer model. Its rectified quiver $RQ$ has a vertex at the midpoint of each arrow of $Q$. For each face of $Q$, draw an arrow from each midpoint on the boundary to the next midpoint in counterclockwise order. These face boundaries give the positive cycles of $RQ$. The gentle category $\operatorname{Gtl}(RQ)$ is the complex path category of $RQ$ modulo the products of consecutive arrows on each positive cycle, including the pair across the end of the cyclic list. Its path basis consists of the identity paths and the nontrivial paths that contain no such forbidden pair.

Assume $RQ$ is **well-behaved**: if both endpoints of an arrow are vertices of a positive cycle, that arrow belongs to the cycle. Fix an integer grading refining the canonical $\mathbb{Z}/2$-grading of §5.1 and having degree sum $\ell-2$ on each positive cycle of length $\ell$. For a dimer, refinement means every arrow of $RQ$ has odd degree: at each face corner of $Q$, both arrows are traversed with their directions or both are traversed against them. Extend the grading to paths by addition, with degree zero on identity paths. Write paths from right to left, let $h$ and $t$ denote the head and tail of an arrow or path, and write $1_v$ for the identity path at a vertex $v$.

Use the cohomological $A_\infty$ sign convention with ordinary path composition as the binary operation. In the identity on homogeneous inputs $x_1,\ldots,x_n$, the term inserting the $m$-ary operation after the first $r$ inputs and before the final $u$ inputs, with $r+m+u=n$, has sign $(-1)^{r+mu+(2-m)\sum_{a=1}^r\deg x_a}$.

Let $\widetilde\mu$ be a minimal, strictly unital $A_\infty$-structure on $\operatorname{Gtl}(RQ)$ with $\deg\widetilde\mu^k=2-k$ and $\widetilde\mu^2(p,q)=pq$ for composable paths $p,q$. Thus $\widetilde\mu^1=0$, and operations of arity greater than two vanish on tuples containing an identity. For each positive cycle $c=\beta_1\cdots\beta_\ell$, suppose there is a nonzero complex scalar $\lambda_c$ such that for all integers $i\le j$, with the arrow subscripts read modulo $\ell$,

$$
\widetilde\mu^{j-i+1}(\beta_i,\ldots,\beta_j)=
\begin{cases}
\lambda_c 1_{h(\beta_i)} & \text{if } j-i+1=\ell,\\
0 & \text{otherwise}.
\end{cases}
$$

Then $\widetilde\mu$ is $A_\infty$-isomorphic to Bocklandt's face-reduction structure $\mu$. Its operations are specified on tuples of nonzero basis paths and extended multilinearly; $\mu^1=0$ and $\mu^2$ is the path product in $\operatorname{Gtl}(RQ)$. Bocklandt's face-reduction rule starts with a composable tuple of nonzero basis paths $\rho_1,\ldots,\rho_k$, where $k\ge 2$. Choose a positive cycle $\beta_1\cdots\beta_\ell$ and a position $1\le i<k$ with $h(\beta_1)=t(\rho_i)$ and $t(\beta_\ell)=h(\rho_{i+1})$. The rule applies only when both $\rho_i\beta_1$ and $\beta_\ell\rho_{i+1}$ are nonzero in $\operatorname{Gtl}(RQ)$. It gives

$$
\mu^{k+\ell-2}(\rho_1,\ldots,\rho_i\beta_1,\beta_2,\ldots,\beta_{\ell-1},\beta_\ell\rho_{i+1},\ldots,\rho_k)
=(-1)^s\mu^k(\rho_1,\ldots,\rho_k),
\qquad s=\ell(\deg\rho_1+\cdots+\deg\rho_i+k-i).
$$

On a basis tuple of arity greater than two, the product is zero if no face reduction applies.

## Depends on

- [Zigzag consistency of a dimer model](zigzag-consistency-of-a-dimer-model.md)
- [Wrapped Fukaya categories of punctured surfaces via gentle algebras](wrapped-fukaya-category-of-punctured-surfaces-via-gentle-algebras.md)

## Sources

- R. Bocklandt, *Noncommutative mirror symmetry for punctured surfaces*, Trans. Amer. Math. Soc. 368 (2016), 429–469, [doi:10.1090/tran/6375](https://doi.org/10.1090/tran/6375). [arXiv:1111.3392v2](https://arxiv.org/pdf/1111.3392), §§5.1–5.2, Lemma 5.4, Definition 5.5, the opening reduction rule of §6, Remark 6.2, and Theorem 6.3(3).
