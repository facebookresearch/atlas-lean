# The two-sided propositional MALL sequent calculus

Fix a set of propositional atoms, disjoint from the logical symbols. The formulas of multiplicative-additive linear logic (MALL) are the finite expressions generated from those atoms and the constants $1,\bot,0,\top$ by unary negation $A^\perp$ and the binary connectives $\otimes$ (tensor), $\mathbin{\mathrm{par}}$ (par), $\mathbin{\&}$ (with), and $\oplus$ (plus). Negation may occur on any formula.

A sequent $\Gamma\vdash\Delta$ has a finite multiset of formulas on each side. Either multiset may be empty. Commas denote multiset sum, with an individual formula contributing one occurrence. In the rules below, Greek letters range over these contexts and Latin letters over formulas, without distinctness restrictions. Derivations are finite trees built using exactly the following rules; a fraction with no premises is a leaf.

Identity, cut, and negation:

$$
\frac{}{A\vdash A}\qquad
\frac{\Gamma_1\vdash A,\Delta_1\qquad\Gamma_2,A\vdash\Delta_2}{\Gamma_1,\Gamma_2\vdash\Delta_1,\Delta_2}\qquad
\frac{\Gamma\vdash A,\Delta}{\Gamma,A^\perp\vdash\Delta}\qquad
\frac{\Gamma,A\vdash\Delta}{\Gamma\vdash A^\perp,\Delta}.
$$

Multiplicative units:

$$
\frac{\Gamma\vdash\Delta}{\Gamma,1\vdash\Delta}\qquad
\frac{}{\vdash 1}\qquad
\frac{}{\bot\vdash}\qquad
\frac{\Gamma\vdash\Delta}{\Gamma\vdash\bot,\Delta}.
$$

Tensor and par:

$$
\begin{aligned}
&\frac{\Gamma,A,B\vdash\Delta}{\Gamma,A\otimes B\vdash\Delta}\qquad
\frac{\Gamma_1\vdash A,\Delta_1\qquad\Gamma_2\vdash B,\Delta_2}{\Gamma_1,\Gamma_2\vdash A\otimes B,\Delta_1,\Delta_2}\\[4pt]
&\frac{\Gamma_1,A\vdash\Delta_1\qquad\Gamma_2,B\vdash\Delta_2}{\Gamma_1,\Gamma_2,A\mathbin{\mathrm{par}}B\vdash\Delta_1,\Delta_2}\qquad
\frac{\Gamma\vdash A,B,\Delta}{\Gamma\vdash A\mathbin{\mathrm{par}}B,\Delta}.
\end{aligned}
$$

Additive units, with, and plus (in the one-premise rules, $i\in\{1,2\}$):

$$
\begin{aligned}
&\frac{}{\Gamma,0\vdash\Delta}\qquad\frac{}{\Gamma\vdash\top,\Delta}\\[4pt]
&\frac{\Gamma,A_i\vdash\Delta}{\Gamma,A_1\mathbin{\&}A_2\vdash\Delta}\qquad
\frac{\Gamma\vdash A_1,\Delta\qquad\Gamma\vdash A_2,\Delta}{\Gamma\vdash A_1\mathbin{\&}A_2,\Delta}\\[4pt]
&\frac{\Gamma,A_1\vdash\Delta\qquad\Gamma,A_2\vdash\Delta}{\Gamma,A_1\oplus A_2\vdash\Delta}\qquad
\frac{\Gamma\vdash A_i,\Delta}{\Gamma\vdash A_1\oplus A_2,\Delta}.
\end{aligned}
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Di Cosmo and D. Miller, “Linear Logic,” Stanford Encyclopedia of Philosophy, substantive revision 16 September 2023, §§1.1, 2, and 2.1 (Identity, Negation, Multiplicative, and Additive Rules), https://plato.stanford.edu/entries/logic-linear/.
