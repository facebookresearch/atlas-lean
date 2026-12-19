# One-sided sequent calculus for SEL and MSEL

Fix a [signature](subexponential-signatures-for-sel.md) $\Sigma=(\Lambda,U,\leq)$. A sequent $\vdash\Gamma$ has a nonempty finite multiset of [SEL formulas](sel-formulas.md) on the right. Commas add multisets, counting repetitions. Side contexts such as $\Gamma,\Delta$ in the rules may be empty, but each whole sequent must be nonempty. Below, $p$ is an atom, $A,B,C$ are formulas and $u\in\Lambda$.

A derivation is a finite tree built from the following axioms and rules, with no cut. The atomic and multiplicative rules are

$$
\overline{\vdash p,\neg p}\qquad
\frac{\vdash\Gamma,A\quad\vdash\Delta,B}{\vdash\Gamma,\Delta,A\otimes B}\qquad
\overline{\vdash 1},
$$

$$
\frac{\vdash\Gamma,A,B}{\vdash\Gamma,A\mathbin{\text{⅋}}B}\qquad
\frac{\vdash\Gamma}{\vdash\Gamma,\bot}.
$$

The additive rules, with $i\in\{1,2\}$, are

$$
\frac{\vdash\Gamma,A_i}{\vdash\Gamma,A_1\oplus A_2}\qquad
\frac{\vdash\Gamma,A\quad\vdash\Gamma,B}{\vdash\Gamma,A\mathbin{\&} B}\qquad
\overline{\vdash\Gamma,\top}.
$$

There is no introduction rule for $0$. For promotion at $u$, write $D$ for a context consisting only of formulas ${?}^v B$ with $u\leq v$; $D$ may be empty. Dereliction and promotion are respectively

$$
\frac{\vdash\Gamma,A}{\vdash\Gamma,{?}^u A}\qquad
\frac{\vdash D,C}{\vdash D,{!}^u C}.
$$

Weakening and contraction require $u\in U$:

$$
\frac{\vdash\Gamma}{\vdash\Gamma,{?}^u A}\qquad
\frac{\vdash\Gamma,{?}^u A,{?}^u A}{\vdash\Gamma,{?}^u A}.
$$

The calculus for $\mathrm{MSEL}_\Sigma$ uses only formulas of the multiplicative fragment and omits the additive rules.

## Depends on

- [Subexponential signatures for classical propositional logic](subexponential-signatures-for-sel.md)
- [Formulas of propositional subexponential logic and its multiplicative fragment](sel-formulas.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.1, Figure 1, the multiplicative fragment and the sequent and context conventions around Definitions 1–2, p. 2.
