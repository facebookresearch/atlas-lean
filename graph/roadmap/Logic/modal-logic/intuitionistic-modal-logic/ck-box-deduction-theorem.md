# Deduction theorem for the box-only system

Let $\Gamma\subseteq\mathcal L_\Box$ and $A,B\in\mathcal L_\Box$. For [derivability from hypotheses](ck-box-derivability-from-hypotheses.md) in the box-only system,

$$
\Gamma\cup\{A\}\vdash_\Box B
\quad\Longleftrightarrow\quad
\Gamma\vdash_\Box A\to B .
$$

Hence for formulas $A_1,\dots,A_n\in\mathcal L_\Box$ with $n\ge0$, repetitions allowed,

$$
\{A_1,\dots,A_n\}\vdash_\Box B
\quad\Longleftrightarrow\quad
A_1\to(A_2\to\cdots\to(A_n\to B)\cdots)\ \text{ is a theorem of }\mathrm{CK}_\Box .
$$

For $n=0$ this says that $\varnothing\vdash_\Box B$ if and only if $B$ is a theorem of [$\mathrm{CK}_\Box$](ck-box-derivability.md).

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [The box-only Hilbert system](ck-box-derivability.md)
- [Derivability from hypotheses in the box-only system](ck-box-derivability-from-hypotheses.md)

## Proof depends on

- [Natural deduction for intuitionistic propositional logic](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/natural-deduction-for-intuitionistic-propositional-logic.md), for the theorems $p\to p$, $p\to(q\to p)$ and $(p\to q)\to((p\to(q\to r))\to(p\to r))$

## Expansion

- Source check: compare with the deduction theorem for CK and its extensions in §III of de Groot, Shillito and Clouston.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §III, for the deduction theorem in CK and its extensions; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 3–4. The statement for the box-only system is derived here.
