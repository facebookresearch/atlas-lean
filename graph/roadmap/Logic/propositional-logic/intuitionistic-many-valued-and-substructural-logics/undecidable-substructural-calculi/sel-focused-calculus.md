# Focused sequent calculus for SEL

Fix a [signature](subexponential-signatures-for-sel.md) $\Sigma=(\Lambda,U,\leq)$. Besides the [ordinary sequents](sel-sequent-calculus.md) $\vdash\Gamma$, the focused calculus has sequents $\vdash\Omega,[A]$ with a single [SEL formula](sel-formulas.md) $A$ in focus. The context $\Omega$ must be *neutral*: it is a finite multiset of positive formulas, negated atoms and formulas ${?}^u B$. Write $P$ for a positive formula, $N$ for a negative one, $p$ for an atom and $A,B,C$ for arbitrary formulas. Let $W$ be any finite multiset of formulas ${?}^w B$ with $w\in U$. The side contexts may be empty.

A proof is a finite tree with the following rules. On ordinary sequents retain the par, $\bot$, $\&$ and $\top$ rules of the one-sided calculus. Reading from conclusion to premises, the three ways to select a focus from a neutral context are

$$
\frac{\vdash\Omega,[P]}{\vdash\Omega,P}\ \mathrm{decide}\qquad
\frac{\vdash\Omega,[A]}{\vdash\Omega,{?}^u A}\ \mathrm{ldecide}\ (u\in\Lambda\setminus U),
$$

$$
\frac{\vdash\Omega,{?}^u A,[A]}{\vdash\Omega,{?}^u A}\ \mathrm{udecide}\ (u\in U).
$$

The focused atomic, unit, tensor and sum rules are

$$
\overline{\vdash W,\neg p,[p]}\qquad
\overline{\vdash W,[1]},
$$

$$
\frac{\vdash W,\Omega_1,[B]\quad\vdash W,\Omega_2,[C]}{\vdash W,\Omega_1,\Omega_2,[B\otimes C]}\qquad
\frac{\vdash\Omega,[A_i]}{\vdash\Omega,[A_1\oplus A_2]}\ (i\in\{1,2\}).
$$

There is no rule for a focused $0$. Promotion at $u\in\Lambda$ and release of a negative focus return to ordinary premises:

$$
\frac{\vdash D,C}{\vdash D,W,[{!}^u C]}\qquad
\frac{\vdash\Omega,N}{\vdash\Omega,[N]}\ \mathrm{blur}.
$$

Here every member of $D$ must be of the form ${?}^v B$ with $u\leq v$. This comparison applies to $D$, not to the extra context $W$ in the conclusion. There are no separate weakening or contraction rules.

## Depends on

- [Subexponential signatures for classical propositional logic](subexponential-signatures-for-sel.md)
- [Formulas of propositional subexponential logic and its multiplicative fragment](sel-formulas.md)
- [One-sided sequent calculus for SEL and MSEL](sel-sequent-calculus.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.1, Figure 1 and the polarity convention, p. 2; §4, neutral contexts, Figure 2 and its explanation, pp. 5–6.
