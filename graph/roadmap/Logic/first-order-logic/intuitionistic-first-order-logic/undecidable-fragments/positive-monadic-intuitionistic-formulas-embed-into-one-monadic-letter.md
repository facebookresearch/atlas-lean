# Positive monadic intuitionistic formulas embed into formulas with one monadic letter

A first-order formula is *positive* if it is built from atomic formulas and $\top$ with $\wedge$, $\vee$, $\to$, $\exists$ and $\forall$, so that $\bot$ does not occur in it. Let $\varphi$ be a positive formula whose predicate letters are monadic letters $P_1, \ldots, P_n$, and let $\varphi^*$ be the result of substituting for each $P_i(x)$ the positive formula $\alpha_i(x)$ in a single monadic letter $P$ and the one variable $x$. Then $\varphi \in$ [$\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md) if and only if $\varphi^* \in \mathbf{QInt}$.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md)

## Proof depends on

None.

## Expansion

- Define the positive formulas $A^k_m(x)$ in the single monadic letter $P$ (Rybakov and Shkatov, Section 3.2).
- Define the positive formulas $B^k_m(x)$ in the single monadic letter $P$ (Rybakov and Shkatov, Section 3.2).
- Define the positive formulas $\alpha_i(x) = A^{n+1}_i(x) \vee B^{n+1}_i(x)$ (Rybakov and Shkatov, Section 3.2).
- Define the layered frame $F$ (Rybakov and Shkatov, Section 3.2).
- Define the $a$-suitable [Kripke models](../kripke-models-for-iqc.md) over $F$ (Rybakov and Shkatov, Section 3.2).
- Prove that in an $a$-suitable model, $A^k_m(a)$ fails at a world $w$ exactly when $w$ sees $a^k_m$, and $B^k_m(a)$ fails at $w$ exactly when $w$ sees $b^k_m$ (stated without proof in Rybakov and Shkatov, Lemma 3.5).
- Define the model $M^*$ built from a Kripke countermodel to $\varphi$ by attaching copies of $F$ (Rybakov and Shkatov, proof of Lemma 3.6).
- Prove that in $M^*$, no world of the countermodel to $\varphi$ refutes $A^n_1(a)$ or $B^n_1(a)$ (stated without proof in Rybakov and Shkatov, proof of Lemma 3.6, Sublemma 2).
- Prove that in an $a$-suitable model with constant domain, $A^k_m(b)$ and $B^k_m(b)$ hold at every world for every $b \ne a$, $k > 2$ and $m$ (stated without proof in Rybakov and Shkatov, proof of Lemma 3.6, Sublemma 3).
- Prove that $\mathbf{QInt}$ is closed under substitution of formulas for predicate letters (stated without proof in Rybakov and Shkatov, proof of Lemma 3.6).

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Section 3.2, Lemmas 3.5 and 3.6.
