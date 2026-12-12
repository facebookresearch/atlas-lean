# Multilinear arithmetization of Oracle 3-SAT

Replacing the Boolean oracle $A : \{0,1\}^m \to \{0,1\}$ by its multilinear extension $\tilde{A} : \mathbb{F}^m \to \mathbb{F}$ converts Oracle 3-SAT satisfiability (for an arbitrary Boolean formula $\psi$) into a low-degree zero-sum identity over $\{0,1\}^{r + 3m}$ verifiable by sum-check.

## Statement

Let $\psi(z, i_1, i_2, i_3, b_1, b_2, b_3)$ be an Oracle 3-SAT instance, a Boolean formula with $s = r + 3m = \mathrm{poly}(n)$, and let $\mathbb{F}$ be a finite prime field of size $|\mathbb{F}| > 4 s$. Let $P_\psi$ be the standard arithmetization of $1 - \psi$, a polynomial of total degree at most the size of $\psi$ (so $P_\psi = 0$ on Boolean inputs iff $\psi = 1$). Then a Boolean function $A : \{0,1\}^m \to \{0,1\}$ satisfies $\psi$ on every tuple if and only if its unique multilinear extension $\tilde{A} : \mathbb{F}^m \to \mathbb{F}$ satisfies

$$
P_\psi\bigl(z, i_1, i_2, i_3, \tilde{A}(i_1), \tilde{A}(i_2), \tilde{A}(i_3)\bigr) = 0 \qquad \forall (z, i_1, i_2, i_3) \in \{0,1\}^{s},
$$

which, upon multiplying by the random multilinear Lagrange weight $e_\alpha(w)$ for uniform $\alpha \in \mathbb{F}^s$, reduces with soundness error at most $s / |\mathbb{F}| < 1/4$ to a single sum-check identity $\sum_{w \in \{0,1\}^s} Q_\alpha(w) = 0$ of polynomial individual degree.

## Proof

Because $\tilde{A}$ agrees with $A$ at every Boolean point $i \in \{0,1\}^m$, the composed polynomial $P_\psi$ evaluated with $\tilde{A}(i_1), \tilde{A}(i_2), \tilde{A}(i_3)$ vanishes everywhere on $\{0,1\}^s$ if and only if $A$ satisfies $\psi$ everywhere. Multiplying by the multilinear Lagrange weight $e_\alpha(w) = \prod_{j=1}^s (\alpha_j w_j + (1 - \alpha_j)(1 - w_j))$ and summing over $w \in \{0,1\}^s$ evaluates the multilinear extension of the violation indicator at $\alpha \in \mathbb{F}^s$; if $A$ violates at least one tuple, this multilinear polynomial is nonzero of total degree at most $s$, so by Schwartz–Zippel it vanishes at uniform $\alpha$ with probability at most $s / |\mathbb{F}|$.

## Depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)
- [Perfect completeness of the sum-check protocol](../sum-check-perfect-completeness.md)
- [Soundness of the sum-check protocol](../sum-check-soundness.md)
- [Multilinear extension of a Boolean function](../../../hierarchy-theorems-and-barriers/algebrization-barrier/multilinear-ext.md)

## Proof depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)
- [Perfect completeness of the sum-check protocol](../sum-check-perfect-completeness.md)
- [Soundness of the sum-check protocol](../sum-check-soundness.md)
- [Multilinear extension of a Boolean function](../../../hierarchy-theorems-and-barriers/algebrization-barrier/multilinear-ext.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, "Non-deterministic exponential time has two-prover interactive protocols", *Computational Complexity* 1(1):3–40, 1991, Section 4.3, Lemma 4.3, and Section 5, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
