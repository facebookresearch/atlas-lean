# Uniform computable definability of projection-valued measure tuples in tracial von Neumann algebras

**Lemma (Arulseelan and Manzoor).** Fix integers $n, m \ge 2$. For a tracial von Neumann algebra $(\mathcal{N}, \tau)$ and a tuple $\bar e = (e_x^a)_{x \in \{1,\dots,n\},\, a \in \{1,\dots,m\}} \in (\mathcal{N}_1)^{nm}$ in the operator-norm unit ball $\mathcal{N}_1$ of $\mathcal{N}$, define the computable quantifier-free $\mathcal{L}_{\mathrm{Tr}}$-formula

$$\varphi_{n,m}(\bar e) := \max\Big(\max_{x,a} \|e_x^a - (e_x^a)^*\|_2,\; \max_{x,a} \|(e_x^a)^2 - e_x^a\|_2,\; \max_x \Big\|\sum_{a=1}^m e_x^a - 1\Big\|_2\Big),$$

and its zero set

$$X_{n,m}^{\mathcal{N}} := \{\bar e \in (\mathcal{N}_1)^{nm} : \varphi_{n,m}(\bar e) = 0\}.$$

Then $X_{n,m}^{\mathcal{N}}$ is nonempty (for instance $e_x^1 = 1$ and $e_x^a = 0$ for $a \ge 2$) and consists precisely of the $n$-tuples of $m$-outcome projection-valued measures in $\mathcal{N}$ (self-adjoint projections summing to $1$ are automatically pairwise orthogonal). Moreover, the assignment $\mathcal{N} \mapsto X_{n,m}^{\mathcal{N}}$ is uniformly definable relative to the theory $T_{\mathrm{Tr}}$ of tracial von Neumann algebras with a computable modulus: equipping $(\mathcal{N}_1)^{nm}$ with the product metric $d(\bar a, \bar b) = \max_{x,a} \|a_x^a - b_x^a\|_2$ (or any computably equivalent product metric), there exists a computable function $\delta : \mathbb{Q}^{>0} \to \mathbb{Q}^{>0}$ (depending only on $n$ and $m$) such that for every tracial von Neumann algebra $(\mathcal{N}, \tau)$, every $\bar a \in (\mathcal{N}_1)^{nm}$, and every rational $\varepsilon > 0$,

$$\varphi_{n,m}(\bar a) < \delta(\varepsilon) \implies d(\bar a, X_{n,m}^{\mathcal{N}}) \le \varepsilon.$$

## Remarks

The source's claims beyond the statement above. Arulseelan and Manzoor (arXiv:2508.21709v2, proof of Lemma 3.3, p. 5) note that this follows from de la Salle's orthogonalization theorem for von Neumann algebras (Theorem 1.2 of arXiv:2103.14126v2), or alternatively by carrying over verbatim to arbitrary tracial von Neumann algebras the spectral-projection stability induction proved for matrix algebras $M_d(\mathbb{C})$ by Kim, Paulsen, and Schafhauser (Lemmas 3.4 and 3.5 of arXiv:1707.01016v1, pp. 6-8).

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Orthogonalization of positive operator-valued measures in von Neumann algebras](orthogonalization-of-povms-in-von-neumann-algebras.md)

## Sources

- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 3.2, Lemma 3.3, p. 5.
- M. de la Salle, "Orthogonalization of Positive Operator Valued Measures", *Comptes Rendus. Mathématique* 360:549-560, 2022, doi:10.5802/crmath.326 (not read; unverified); read as arXiv:2103.14126v2, <https://arxiv.org/abs/2103.14126v2>: Section 1, Theorem 1.2 (p. 2), and Section 3 (pp. 4-8).
- S.-J. Kim, V. Paulsen, and C. Schafhauser, "A synchronous game for binary constraint systems", *Journal of Mathematical Physics* 59(3):032201, 2018, doi:10.1063/1.4996867 (not read; unverified); read as arXiv:1707.01016v1, <https://arxiv.org/abs/1707.01016v1>: Section 3, Lemmas 3.4 and 3.5, pp. 6-8 (finite-matrix case).
