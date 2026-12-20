# Galois algebras of commutative residuated frames and simple-equation satisfaction

Let $\mathbf{W} = (W, W', N, \cdot, 1)$ be a [commutative residuated frame](commutative-residuated-frames.md) with Galois connection $({}^\triangleright, {}^\triangleleft)$, closure operator $\gamma(X) = X^{\triangleright\triangleleft}$, and Galois algebra $\mathbf{W}^+$.

1. The pair $({}^\triangleright, {}^\triangleleft)$ is a Galois connection between $(\mathcal{P}(W), \subseteq)$ and $(\mathcal{P}(W'), \subseteq)$ (in particular, $\gamma(X_1) \subseteq \gamma(X_2) \iff X_2^\triangleright \subseteq X_1^\triangleright$ for all $X_1, X_2 \subseteq W$). The closure operator $\gamma$ is a nucleus on the powerset residuated lattice $(\mathcal{P}(W), \cap, \cup, \cdot, \to, \{1\})$, meaning that $\gamma(\gamma(X) \cdot \gamma(Y)) = \gamma(X \cdot Y)$ and $\gamma(\gamma(X) \cup \gamma(Y)) = \gamma(X \cup Y)$ for all $X, Y \subseteq W$. Consequently, $\gamma$ is a $\{\cdot, \vee, 1\}$-homomorphism from $\mathcal{P}(W)$ to $\mathbf{W}^+$, and $\mathbf{W}^+$ is a [commutative residuated lattice](../simple-and-spineless-equations-over.md) ($\mathbf{W}^+ \in \mathsf{CRL}$).
2. For every [simple equation](../simple-and-spineless-equations-over.md) $[D]$, $\mathbf{W}^+$ satisfies $[D]$ ($\mathbf{W}^+ \models [D]$) if and only if $\mathbf{W}$ satisfies the frame condition $(D)$ ($\mathbf{W} \models (D)$).

## Depends on

- [Commutative residuated frames and Galois algebras](commutative-residuated-frames.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 4 and Section 5, Theorem 5.1 of arXiv:2005.00645v1.
- Nikolaos Galatos and Peter Jipsen, "Residuated frames with applications to decidability", *Transactions of the American Mathematical Society* 365(3):1219–1249, 2013, doi:10.1090/S0002-9947-2012-05573-5; read as the electronically published version (<https://math.chapman.edu/~jipsen/summerschool/Galatos%20Jipsen%202013%20Residuated%20Frames%20with%20Applications.pdf>, 31 pp.): Lemmas 1.2–1.5 (pp. 3–4), Lemma 2.1 and Section 2 (p. 5), and Theorem 3.10 (pp. 15–16).
