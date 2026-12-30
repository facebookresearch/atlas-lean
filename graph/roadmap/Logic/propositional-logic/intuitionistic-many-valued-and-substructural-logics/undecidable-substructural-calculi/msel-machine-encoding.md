# MSEL sequent encoding a two-register machine and an initial configuration

Fix a [two-register machine](msel-two-register-machines.md) with states $Q$ and an initial configuration $c_0$. Use [multiplicative formulas](sel-formulas.md) over the [three-label signature](msel-three-label-signature.md) $\Xi$. Write each state as an atom and use separate atoms $r_a,r_b$ for the two registers and a fresh atom $h$ for the halt instruction.

For $c=(q,v)$ the configuration context $E(c)$ contains one $\neg q$ and, for each $x\in\{a,b\}$, exactly $v(x)$ copies of ${?}^x\neg r_x$. A zero register contributes no formula.

The machine's finite instruction context $\Pi$ uses the following formulas for transition schemes from $q$ to $r$. In each row $x$ is the register acted on and $y$ is the other register:

$$
\begin{aligned}
\mathrm{incr}_x &:\quad q\otimes(\neg r\mathbin{\text{⅋}}{?}^x\neg r_x),\\
\mathrm{decr}_x &:\quad q\otimes {!}^x r_x\otimes\neg r,\\
\mathrm{isz}_x &:\quad q\otimes {!}^y\neg r.
\end{aligned}
$$

For a $\mathrm{halt}$ transition from $q$, the four formulas are

$$
q\otimes\neg h,\qquad
h\otimes {!}^a r_a\otimes\neg h,\qquad
h\otimes {!}^b r_b\otimes\neg h,\qquad
h\otimes {!}^{\infty}1.
$$

The [one-sided sequent](sel-sequent-calculus.md) encoding the halting problem is

$$
\vdash_{\Xi} {?}^{\infty}\Pi,E(c_0),
$$

where ${?}^{\infty}\Pi$ puts the modality ${?}^{\infty}$ on each formula of $\Pi$ individually.

## Depends on

- [Two-register machines with a labelled halt transition](msel-two-register-machines.md)
- [The three-label signature for the Minsky machine encoding](msel-three-label-signature.md)
- [Formulas of propositional subexponential logic and its multiplicative fragment](sel-formulas.md)
- [One-sided sequent calculus for SEL and MSEL](sel-sequent-calculus.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.2, (1), p. 3, and §3, Definitions 5–8, p. 4.
