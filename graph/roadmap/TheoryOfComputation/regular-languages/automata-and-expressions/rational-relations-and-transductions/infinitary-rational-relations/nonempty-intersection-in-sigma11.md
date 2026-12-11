# Nonempty intersection of infinitary rational relations is in Σ¹₁

Let $R(\mathcal T_z)$ be the relation on infinite words accepted by the Büchi transducer of index $z$. The set

$$
\{(z,z')\in\mathbb N^2 : R(\mathcal T_z)\cap R(\mathcal T_{z'})\ne\varnothing\}
$$

belongs to $\Sigma^1_1$.

**Proof.** The reduction is given by an injective computable function $\Phi:\mathbb N^2\to\mathbb N$. Writing $L(M_e)$ for the $\omega$-language accepted by the Büchi Turing machine of index $e$, one has

$$
R(\mathcal T_z)\cap R(\mathcal T_{z'})\ne\varnothing
\quad\Longleftrightarrow\quad
L(M_{\Phi(z,z')})\ne\varnothing.
$$

## Depends on

- [Infinitary rational relations recognized by Büchi transducers](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy and 1-reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Nonemptiness of Büchi Turing machine ω-languages is in Σ¹₁](buchi-turing-nonemptiness-in-sigma11.md)

## Sources

- Olivier Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7) (2012), 1481–1497, [doi:10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1), §4.1, Definition 4.1, p. 9, and the first reduction in the proof of Theorem 4.2, p. 10.
