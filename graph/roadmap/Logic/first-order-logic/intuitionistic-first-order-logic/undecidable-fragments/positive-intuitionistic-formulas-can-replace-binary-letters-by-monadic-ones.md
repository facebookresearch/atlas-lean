# Positive intuitionistic formulas can replace binary letters by monadic ones

A first-order formula is *positive* if it is built from atomic formulas and $\top$ with $\wedge$, $\vee$, $\to$, $\exists$ and $\forall$, so that $\bot$ does not occur in it. Let $\chi$ be a positive formula containing a binary predicate letter $Q$, let $Q_1, Q_2$ be monadic predicate letters and $r, s$ propositional variables not occurring in $\chi$, and let $\chi'$ be the result of replacing every subformula $Q(x, y)$ of $\chi$ by $(Q_1(x) \wedge Q_2(y) \to r) \vee s$. Then $\chi \in$ [$\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md) if and only if $\chi' \in \mathbf{QInt}$.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md)

## Proof depends on

None.

## Expansion

- Prove that $\mathbf{QInt}$ is closed under uniform substitution of formulas for predicate letters (stated without proof in Rybakov and Shkatov, 2019, proof of Lemma 3.3).

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Lemma 3.3 and its proof.
