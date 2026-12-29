# Definable closure in locally polynomially bounded structures (Jones–Wilkie)

Let $\overline{M} = (M, <, +, \cdot, 0, 1)$ be a real closed field, let $\mathcal{F}$ be a family of smooth total functions $f : M^n \to M$ (of various arities $n \ge 1$), and let $\mathcal{F}^{\mathrm{res}}$ be the collection of all restrictions $f|_B$ of functions $f \in \mathcal{F}$ to bounded open boxes $B \subseteq M^n$. Write $\mathcal{M} = (\overline{M}, \mathcal{F})$ and $\mathcal{M}_0 = (\overline{M}, \mathcal{F}^{\mathrm{res}})$. The structure $\mathcal{M}$ is called *locally polynomially bounded* (LPB) if $\mathcal{M}$ is o-minimal with a model-complete theory and $\mathcal{M}_0$ is polynomially bounded (for every unary function $g : M \to M$ definable in $\mathcal{M}_0$, there exists $N \in \mathbb{N}$ such that $|g(x)| \le x^N$ for all sufficiently large $x \in M$).

Let $\widetilde{\mathcal{F}}$ be the smallest collection of functions containing $\mathcal{F}$ and all polynomials over $\mathbb{Q}$ that is closed under $\mathbb{Q}$-algebra operations and partial differentiation, let $R_n$ ($n \ge 1$) be the $\mathbb{Q}$-algebra of $n$-ary functions in $\widetilde{\mathcal{F}}$, and for a tuple $\bar{a} \in M^p$ ($p \ge 0$), let $R_n^{\bar{a}}$ be the $\mathbb{Q}$-algebra of $n$-ary functions $\bar{x} \mapsto f(\bar{a}, \bar{x})$ with $f \in R_{p+n}$ (taking $R_n^{()} = R_n$ when $p = 0$). An element $b \in M$ is *$\mathcal{F}$-defined over $\bar{a}$* if there exist an integer $n \ge 1$, functions $f_1, \dots, f_n \in R_n^{\bar{a}}$, and a tuple $\bar{b} = (b_1, \dots, b_n) \in M^n$ with $b = b_i$ for some $i \in \{1, \dots, n\}$ such that $f_1(\bar{b}) = \dots = f_n(\bar{b}) = 0$ and the gradients $\nabla f_1(\bar{b}), \dots, \nabla f_n(\bar{b})$ are linearly independent in $M^n$ (equivalently, the Jacobian determinant $\det(\partial f_k / \partial x_j(\bar{b}))_{1 \le k,j \le n}$ is nonzero).

1. **Invariance under elementary equivalence.** If $\mathcal{M} = (\overline{M}, \mathcal{F})$ is locally polynomially bounded and $\mathcal{N} = (\overline{N}, \mathcal{G})$ is a structure in the same language (with $\overline{N}$ a real closed field) such that $\mathcal{M} \equiv \mathcal{N}$, then $\mathcal{N}$ is also locally polynomially bounded.
2. **Characterization of definable closure.** Let $\mathcal{M} = (\overline{M}, \mathcal{F})$ be locally polynomially bounded. For every $p \ge 0$, every $\bar{a} \in M^p$, and every $b \in M$,

    $$
    b \in \operatorname{dcl}(\bar{a}; \mathcal{M}) \iff b \text{ is } \mathcal{F}\text{-defined over } \bar{a}.
    $$

    In particular, the relation of being $\mathcal{F}$-defined over defines a pregeometry on $M$.

## Depends on

- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

- Regular zero-point construction for $\mathbb{Q}$-algebras of locally tame smooth functions closed under partial differentiation in definably complete expansions of real closed fields (Jones and Wilkie, `arXiv:math/0701523v2`, §1, Theorem 1.4, pp. 4–6, using definable connectedness of $M$ and $M^n$ and the implicit function theorem in the o-minimal polynomially bounded reduct $\mathcal{M}_0$)
- Miller's growth dichotomy and orders-of-vanishing results for polynomially bounded o-minimal structures (Jones and Wilkie, `arXiv:math/0701523v2`, §1–2, pp. 1, 3, 7–8, citing Miller 1994 and 1996 (not read; unverified))

## Remarks

Jones and Wilkie (`arXiv:math/0701523v2`, §1, p. 2, and §2, p. 7) observe that the real exponential field $\mathbb{R}_{\exp} = (\overline{\mathbb{R}}, \{\exp\})$ is locally polynomially bounded, with polynomially bounded reduct $(\overline{\mathbb{R}}, \exp|_{[0,1]})$. Krapp (2024, *Bull. Lond. Math. Soc.* 56(3), §3, Proposition 3.5, p. 911) applies this to every model $(K, E) \models T_{\exp}$, noting that $(K, \{E\})$ is locally polynomially bounded and concluding $\operatorname{dcl}(B; (K, E)) = \operatorname{CL}_K^E(B)$.

## Sources

- G. O. Jones and A. J. Wilkie, "Locally polynomially bounded structures", *Bulletin of the London Mathematical Society* 40(2) (2008), 239–248, doi:10.1112/blms/bdn004 (not read; unverified), read in arXiv:math/0701523v2 (22 January 2007, <https://arxiv.org/abs/math/0701523v2>), whose numbering and page numbers are used: §1, Definition 1.1, Proposition 1.2, Lemma 1.3, and Theorem 1.4, pp. 1–6; §2, Theorem 2.1, pp. 7–8; §3, Definition 3.1 and Theorem 3.2, p. 9.
- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §3, Proposition 3.5, p. 911 (applying Jones and Wilkie, Theorem 4.2 in the published numbering, to $(K, \{E\}) \models T_{\exp}$).
