# Uniform interpretability of classes and theories

Let $\mathcal{L}$, $\mathcal{L}_0$ and $\mathcal{L}_1$ be first-order languages (with equality), and take all structures to be nonempty.

**Unnested atomic formulas.** An *unnested atomic $\mathcal{L}$-formula* is an atomic $\mathcal{L}$-formula of one of the four forms $x_i = x_j$, $x_i = c$ (for a constant symbol $c \in \mathcal{L}$), $f(x_{i_1}, \dots, x_{i_k}) = x_j$ (for a $k$-ary function symbol $f \in \mathcal{L}$), or $R(x_{i_1}, \dots, x_{i_k})$ (for a $k$-ary relation symbol $R \in \mathcal{L}$).

**Interpretation of one structure in another.** For an $\mathcal{L}_1$-structure $A$ and an $\mathcal{L}_0$-structure $B$, an *interpretation* of $B$ in $A$ (of dimension $n \ge 1$) consists of:

1. an $\mathcal{L}_1$-formula $\delta(x_1, \dots, x_n)$;
2. for every unnested atomic $\mathcal{L}_0$-formula $\phi(y_1, \dots, y_m)$, an $\mathcal{L}_1$-formula $\phi'(\bar x_1, \dots, \bar x_m)$ in disjoint $n$-tuples $\bar x_1, \dots, \bar x_m$ of distinct variables;
3. a surjective function $f : \delta(A^n) \to B$ (so $\delta(A^n)$ is nonempty because $B$ is nonempty),

such that for every unnested atomic $\mathcal{L}_0$-formula $\phi(y_1, \dots, y_m)$ and all $\bar a_1, \dots, \bar a_m \in \delta(A^n)$,

$$
B \models \phi(f(\bar a_1), \dots, f(\bar a_m)) \iff A \models \phi'(\bar a_1, \dots, \bar a_m).
$$

We say $B$ is *interpretable* in $A$ if such an interpretation exists, and *interpretable in $A$ with parameters* if $B$ is interpretable in the expanded $\mathcal{L}_1(S)$-structure $A$ for some subset $S \subseteq A$. When $\mathcal{L}_0$ and $\mathcal{L}_1$ are recursively presented (in particular when they are finite), an interpretation is *recursive* if the map $\phi \mapsto \phi'$ is computable.

**Uniform interpretability of classes.** Now suppose $\mathcal{L}_0$ and $\mathcal{L}_1$ are finite, $K_0$ is a class of nonempty $\mathcal{L}_0$-structures, and $K_1$ is a class of nonempty $\mathcal{L}_1$-structures.

- $K_0$ is *uniformly interpretable* in $K_1$ if there exist a single $\mathcal{L}_1$-formula $\delta(x_1, \dots, x_n)$ ($n \ge 1$) and $\mathcal{L}_1$-formulas $\phi'(\bar x_1, \dots, \bar x_m)$ for all unnested atomic $\mathcal{L}_0$-formulas $\phi$ such that for every $B \in K_0$ there exist $A \in K_1$ and a surjective $f_{AB} : \delta(A^n) \to B$ satisfying the equivalence above for all unnested atomic $\phi$ and all $\bar a_i \in \delta(A^n)$.
- $K_0$ is *uniformly interpretable with parameters* in $K_1$ if there is a finite (possibly empty) expansion $\mathcal{L}_1'$ of $\mathcal{L}_1$ by constant symbols such that $K_0$ is uniformly interpretable in the class of $\mathcal{L}_1'$-expansions of members of $K_1$.
- $K_0$ is *uniformly interpretable in the strict sense* in $K_1$ if $K_0$ is uniformly interpretable in $K_1$ via $\delta$ and $\phi \mapsto \phi'$ and, in addition, for every $A \in K_1$ there exist $B \in K_0$ and a surjective $f_{AB} : \delta(A^n) \to B$ satisfying the same equivalence for all unnested atomic $\phi$ and all $\bar a_i \in \delta(A^n)$.

**Interpretability of theories.** For a theory $T$ in a finite language $\mathcal{L}$ (closed under semantic consequence), let $\mathbb{K}_T$ be the class of all nonempty $\mathcal{L}$-structures satisfying $T$. An $\mathcal{L}_0$-theory $T_0$ is *interpretable* (respectively *interpretable with parameters*, *interpretable in the strict sense*) in an $\mathcal{L}_1$-theory $T_1$ if $\mathbb{K}_{T_0}$ is uniformly interpretable (respectively uniformly interpretable with parameters, uniformly interpretable in the strict sense) in $\mathbb{K}_{T_1}$.

## Remarks

The source's claims beyond the statement above. Tyrrell cites W. Hodges, *Model Theory*, 1993, p. 58, p. 212 and §5.3 Remark 4 (not read; unverified) for Definitions A.1, A.2 and A.3 (2023, pp. 108–109). For finite $\mathcal{L}_0$ and $\mathcal{L}_1$, every interpretation has an equivalent recursive presentation: choose fixed templates for equality and the finitely many symbols, then use capture-free substitution to translate unnested atomic formulas. The original choice of translations need not be computable. Tyrrell notes that uniform interpretability with parameters coincides with Yu. L. Ershov's relative elementary definability (*Decision Problems and Constructivizable Models*, 1980, pp. 271–272, not read; unverified) and is preserved when enlarging $K_1$ to a larger class $K_1^* \supseteq K_1$ (Remark A.7, p. 110). He credits the presentation of Definitions A.11 and A.12 to E. Hrushovski, referring to Hodges, pp. 221–222 (not read; unverified) (p. 112). In the arXiv preprint (Section 2, Definitions 2.1, 2.2, 2.4 and 2.5, pp. 2–3), Tyrrell writes atomic $\mathcal{L}_0$-formulae in place of unnested atomic $\mathcal{L}_0$-formulae.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.1, Definitions A.1, A.2, A.3 and A.6 and Remark A.7, pp. 108–110; Appendix A.2, Definitions A.11 and A.12, p. 112.
- B. Tyrrell, "Finite Undecidability in Fields II: PAC, PRC & PpC Fields", [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2) (9 June 2023): Section 2, Definitions 2.1, 2.2, 2.4 and 2.5 and Remark 2.3, pp. 2–3; published as *Finite undecidability in PAC and PRC fields*, *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465 (not read; unverified).
