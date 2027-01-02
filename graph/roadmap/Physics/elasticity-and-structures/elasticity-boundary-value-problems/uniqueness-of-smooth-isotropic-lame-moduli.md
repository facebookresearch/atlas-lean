# Global uniqueness of smooth isotropic Lamé moduli, as a statement

Let $\Omega\subset\mathbb R^3$ be bounded, open and connected, with smooth boundary: near each boundary point there is an open partial homeomorphism of the ambient space with smooth coordinate map and inverse, sending the marked point to $y_1=0$ and flattening $\Omega$ to $y_1>0$ within its source. For $j=1,2$, let $\lambda_j,\mu_j$ be real functions smooth on open neighborhoods of $\overline\Omega$, with $\mu_j>0$ and $3\lambda_j+2\mu_j>0$ everywhere on $\overline\Omega$.

Represent $H^1(\Omega;\mathbb R^3)$ as the closure of globally smooth displacement jets $(u,\partial_1u,\partial_2u,\partial_3u)$ in the product of the four $L^2(\Omega;\mathbb R^3)$ spaces. The zero-trace subspace is the closure of the jets with compact support contained in $\Omega$. Boundary data are the **quotient** by that subspace, not an asserted identification with a chart-defined boundary Sobolev space. Use $\epsilon(u)_{ij}=(\partial_j u_i+\partial_i u_j)/2$ and

$$
a_{\lambda,\mu}(u,v)=\int_\Omega[\lambda\,\operatorname{div}u\operatorname{div}v+2\mu\,\textstyle\sum_{i,j}\epsilon(u)_{ij}\epsilon(v)_{ij}]\,dx.
$$

For datum $f$, the solution jet has trace $f$ and satisfies $a_{\lambda,\mu}(u,v)=0$ for every zero-trace test $v$. The formal statement's totalized definition selects such a solution when one exists and a representative of $f$ otherwise. It defines $\Lambda_{\lambda,\mu}(f,g)=a_{\lambda,\mu}(u,v_g)$ using a representative $v_g$ of $g$. The physical interpretation requires existence of the variational solution and independence of the choice of $v_g$; neither is an extra hypothesis of the target.

This is the statement that, if the two full pairings $\Lambda_{\lambda_j,\mu_j}$ agree for **all** pairs of quotient data, then $\lambda_1(x)=\lambda_2(x)$ and $\mu_1(x)=\mu_2(x)$ for every $x\in\Omega$. No reconstruction algorithm, partial-boundary measurement, or boundary-norm equivalence is asserted.

Imanuvilov, Uhlmann and Yamamoto (2012, introduction) recalled that, for the three-dimensional case, Nakamura and Uhlmann, and independently Eskin and Ralston, "proved uniqueness for both Lamé coefficients provided that $\mu$ is close to a positive constant"; their own three-dimensional uniqueness result, from partial Cauchy data, also assumes that $\mu$ is a priori close to a constant (abstract). The statement here makes no such assumption. A proof of the statement here has been claimed in an OpenAI preprint, "Global Uniqueness for the Smooth Isotropic Elasticity Inverse Problem" (24 September 2026).

## Proof depends on

- [Classical full Cauchy data for the isotropic Lamé system](classical-full-cauchy-data-for-the-isotropic-lame-system.md)
- [Boundary traction reciprocity for the isotropic Lamé system](lame-boundary-traction-reciprocity.md)

## Expansion

The classical boundary setup consists of [full displacement–traction data](classical-full-cauchy-data-for-the-isotropic-lame-system.md) and [traction reciprocity](lame-boundary-traction-reciprocity.md). Establish the transfer from the quotient pairing to the classical data and complete the boundary reduction (Section 2 of the cited preprint). Add the augmented system and its analytic estimates (Section 3), physical solutions realizing local transport frames (Section 4), matching of the leading transports (Section 5), and coefficient recovery with its finite-type uniqueness lemma (Section 6).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Elasticity.global_uniqueness` in the challenge file [lean/ComparatorChallenges/ElasticityUniqueness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ElasticityUniqueness.lean#L24-L104), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ElasticityUniqueness.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/372.md)
- O. Imanuvilov, G. Uhlmann and M. Yamamoto, *On uniqueness of Lamé coefficients from partial Cauchy data in three dimensions*, Inverse Problems 28 (2012), 125002, <https://doi.org/10.1088/0266-5611/28/12/125002>: abstract and introduction; read in the arXiv version, titled *On reconstruction of Lamé coefficients from partial Cauchy data in three dimensions*, <https://arxiv.org/abs/1205.4436>.
- OpenAI, *Global Uniqueness for the Smooth Isotropic Elasticity Inverse Problem* (24 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Global-Uniqueness-for-the-Smooth-Isotropic-Elasticity-Inverse-Problem-September-24-2026/article.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
