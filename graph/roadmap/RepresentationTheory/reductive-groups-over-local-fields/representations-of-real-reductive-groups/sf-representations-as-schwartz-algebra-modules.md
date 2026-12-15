# SF-representations as non-degenerate Schwartz algebra modules

Let $G$ be a [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md) with a scale structure $[s]$ and a left [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) $dg$. The assignment that sends an SF-representation $(\pi, E)$ of $G$ to the algebra representation $\Pi$ of the Schwartz algebra $\mathcal{S}(G)$ on $E$ given by the [vector-valued integral](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md) $\Pi(f\,dg)v = \int_G f(g)\,\pi(g)v\,dg$ is an equivalence from the category of SF-representations of $G$ onto the category of non-degenerate continuous algebra representations of $\mathcal{S}(G)$ on Fréchet spaces.

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md)

## Proof depends on

- [Dixmier–Malliavin theorem](dixmier-malliavin-theorem.md)

## Expansion

- Define a scale on $G$: a function $s \colon G \to \mathbb{R}^+$ such that $s$ and $1/s$ are locally bounded and $s(gh) \le s(g)s(h)$ for all $g, h \in G$ (Bernstein and Krötz (2014), §2.1).
- Define a scale structure on $G$: the class $[s]$ of a scale $s$ for the equivalence $s \sim s'$ when $s \le C s'^N$ and $s' \le C s^N$ for some $C > 0$ and $N \in \mathbb{N}$ (Bernstein and Krötz (2014), §2.1).
- Define an $[s]$-bounded seminorm of a representation $(\pi, E)$ of $G$: a seminorm $p$ on $E$ for which the action $G \times (E, p) \to (E, p)$ is continuous and the operator seminorms satisfy $\lVert \pi(g) \rVert_p \le C s(g)^N$ for all $g \in G$, for some $C > 0$ and $N \in \mathbb{N}$ (Bernstein and Krötz (2014), §2.3).
- Define an F-representation of $(G, [s])$: a representation $(\pi, E)$ on a Fréchet space $E$ whose topology is induced by a countable family of $[s]$-bounded seminorms (Bernstein and Krötz (2014), Definition 2.6).
- Define a smooth vector of an F-representation $(\pi, E)$: a vector $v \in E$ whose orbit map $g \mapsto \pi(g)v$ is smooth (Bernstein and Krötz (2014), Definition 2.11).
- Define an SF-representation: an F-representation $(\pi, E)$ such that $E$ equals its space $E^\infty$ of smooth vectors as topological vector spaces (Bernstein and Krötz (2014), Definition 2.14).
- Define the algebra $\mathcal{R}(G)$ of rapidly decreasing continuous measures: the complex Borel measures $\mu$ on $G$ whose orbit map $g \mapsto (\lambda_g)_*\mu$ under left translation is continuous and with $s^n \in L^1(G, |\mu|)$ for every $n \in \mathbb{N}$, under convolution (Bernstein and Krötz (2014), §2.5).
- Define the Schwartz algebra $\mathcal{S}(G)$: the measures $f\,dg$ with $f \in C^\infty(G)$ and $s^n L_u R_v f \in L^1(G)$ for all $u, v$ in the [universal enveloping algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md) of the Lie algebra of $G$ and all $n \in \mathbb{N}$ (Bernstein and Krötz (2014), §2.5).
- Define a non-degenerate module over an algebra $\mathcal{A}$ without unit: an $\mathcal{A}$-module $M$ with $\mathcal{A}M = M$ (Bernstein and Krötz (2014), §2.5).
- Prove that every F-representation $(\pi, E)$ integrates to a continuous algebra representation $\mathcal{R}(G) \times E \to E$, $(\mu, v) \mapsto \int_G \pi(g)v \, d\mu(g)$ (stated without proof in Bernstein and Krötz (2014), §2.5).
- Prove that $\Pi(\mathcal{S}(G))E = E$ for every SF-representation $(\pi, E)$ (Bernstein and Krötz (2014), Remark 2.19).
- Prove that the subrepresentation and the quotient representation of an F-representation on a closed $G$-invariant subspace are F-representations (stated without proof in Bernstein and Krötz (2014), Lemma 2.9).
- Prove that for a Fréchet space $E$ the completed projective tensor product $\mathcal{S}(G) \hat\otimes_\pi E$, with $G$ acting by left translation on the first factor, is an SF-representation (stated without proof in Bernstein and Krötz (2014), proof of Proposition 2.20).
- Prove that for a non-degenerate continuous algebra representation $\Pi$ of $\mathcal{S}(G)$ on a Fréchet space $E$ the map $\mathcal{S}(G) \hat\otimes_\pi E \to E$, $f \otimes v \mapsto \Pi(f)v$, is a continuous surjection whose kernel is a closed $G$-invariant subspace (stated without proof in Bernstein and Krötz (2014), proof of Proposition 2.20).
- Prove that the representation of $G$ that $E$ inherits as this quotient is smooth and that its integrated form is $\Pi$ (not covered in Bernstein and Krötz (2014), proof of Proposition 2.20).
- Prove that a continuous linear map between SF-representations of $G$ commutes with the actions of $G$ exactly when it commutes with the actions of $\mathcal{S}(G)$ (not covered in Bernstein and Krötz (2014), proof of Proposition 2.20).

## Sources

- J. Bernstein and B. Krötz, "Smooth Fréchet globalizations of Harish-Chandra modules", Israel J. Math. 199 (2014), 45–111, arXiv:0812.1684 (version 3): §2.1, §2.3 with Definition 2.6 and Lemma 2.9, §2.4 with Definitions 2.11 and 2.14, and §2.5 with Remark 2.19 and Proposition 2.20 and its proof.
