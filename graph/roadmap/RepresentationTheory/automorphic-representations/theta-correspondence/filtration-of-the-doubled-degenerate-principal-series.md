# Filtration of the doubled degenerate principal series

**Lemma (Gan–Takeda, Lemma 3.2 and (3.1)).** Let $F$ be a non-archimedean local field of characteristic not $2$, and let $E/F$ be a quadratic field extension. Let $W$ be a skew-Hermitian space over $E$ of dimension $n$ and Witt index $q$, and let $W^-$ be the same space with its form negated. Fix a splitting character $\chi_V$ of $E^\times$ associated with a Hermitian space $V$. Write $G=\mathrm{U}(W)\times\mathrm{U}(W^-)$, and let $Q_\Delta$ be the stabilizer of the diagonal maximal isotropic subspace $\Delta W$ in $\mathrm{U}(W\oplus W^-)$. For $s\in\mathbb C$, let $I(s)$ be the normalized induction from $Q_\Delta$ of $(\chi_V\circ\det_E)|\det_E|_E^s$ on its Levi $\mathrm{GL}(\Delta W)$, where $|\cdot|_E$ is the normalized absolute value of $E$.

The restriction of $I(s)$ to $G$ admits a filtration by $G$-subrepresentations

$$
0=I_{-1}(s)\subseteq I_0(s)\subseteq\cdots\subseteq I_q(s)=I(s)|_G.
$$

For $0\le t\le q$, choose an isotropic subspace $X_t\subset W$ of dimension $t$. Write $Q_t$ for its stabilizer in each unitary factor, using the same underlying subspace in $W^-$. The Levi factors are $\mathrm{GL}(X_t)\times\mathrm{U}(W_{n-2t})$ and $\mathrm{GL}(X_t)\times\mathrm{U}(W_{n-2t}^-)$, where $W_{n-2t}=X_t^\perp/X_t$ has its induced form. Put $\eta_t(b)=\chi_V(\det_E b)|\det_E b|_E^{s+t/2}$ for $b\in\mathrm{GL}(X_t)$. On the space $\mathcal S_t=C_c^\infty(\mathrm{U}(W_{n-2t}))$ of compactly supported locally constant functions, the two smaller unitary groups act by

$$
((h_1,h_2)\cdot f)(x)=\chi_V(\det_E h_2)f(h_1^{-1}xh_2),
$$

using the identification of the unitary groups of a form and its negative. With these actions on the Levi and trivial action of the unipotent radicals, the graded piece is

$$
I_t(s)/I_{t-1}(s)\cong\operatorname{Ind}_{Q_t\times Q_t}^{G}\bigl((\eta_t\boxtimes\eta_t)\otimes\mathcal S_t\bigr),
$$

where induction is normalized and $\boxtimes$ places one character on each general linear factor. At $t=0$ the stabilizers are the whole unitary groups and the general linear factors are trivial. Thus $I_0(s)$ is $C_c^\infty(\mathrm{U}(W))$ with left–right translation twisted by $\chi_V\circ\det_E$ on the second factor, independently of $s$.

## Depends on

- [Splitting characters and the Weil representation of unitary dual pairs](weil-representation-of-unitary-dual-pairs.md), for the splitting character $\chi_V$
- [Parabolic induction and Jacquet functors](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for normalized parabolic induction

## Sources

- W. T. Gan and S. Takeda, “A proof of the Howe duality conjecture”, J. Amer. Math. Soc. 29 (2016), 473–493, [arXiv:1407.1995v4](https://arxiv.org/abs/1407.1995v4), §2.1 for the field hypothesis, §§2.4 and 2.8 for the conventions and splitting character, and §3.2, Lemma 3.2 and (3.1) for the filtration and its graded pieces.
