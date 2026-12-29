# Lasjaunias's criterion for unbounded partial quotients

Let $\mathbb{F}_q$ be a finite
field, let $A, B, C, D \in \mathbb{F}_q[x]$ with $\Delta = AD - BC \ne 0$ and $C \ne 0$, and let
$\alpha \in \mathbb{F}_q((x^{-1}))$ be irrational with $\alpha = (A\alpha^q + B)/(C\alpha^q + D)$.
Write $|y| = |x|^{\deg y}$ for the absolute value on $\mathbb{F}_q((x^{-1}))$, where $\deg y$ is
the largest exponent of $x$ occurring in $y \ne 0$, and write $P_n/Q_n$ for the convergents and
$b_n$ for the partial quotients of $\alpha$. Suppose that for some $n \ge 0$ there are coprime
$P, Q \in \mathbb{F}_q[x]$ with $Q \ne 0$ and $P/Q = P_n/Q_n$ such that
$|\alpha - P/Q|^q < |\alpha^q + D/C|$, $|\alpha - P/Q|^{q-1} < |\Delta|^{-1}\,|C\alpha^q + D|^2$
and $|b_{n+1}|^{q-1} > |\Delta|$. Then $\alpha$ does not have bounded partial quotients.

In the paper these conditions read $|\alpha - P/Q| < |\alpha^q + D/C|^{1/q}$,
$|\alpha - P/Q| < |\Delta|^{1/(q-1)} |C\alpha^q + D|^{2/(q-1)}$ and
$|b_{n+1}| > |\Delta|^{1/(q-1)}$. The second does not suffice as printed: it needs
$|\Delta|^{-1/(q-1)}$, as the proof of Lasjaunias's Lemma 3 has it. That exponent is what makes
$(AP^q + BQ^q)/(CP^q + DQ^q)$ closer to $\alpha$ than $P/Q$ is. The authors have retracted the
paper. Their notice says that the first hypothesis of Lemma 8, which is the second condition here,
needs a correction.

## Sources

- Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57, Lemma 8 (quoting Lasjaunias). Retracted by the authors, notice of 28 December 2026: https://math.colgate.edu/~integers/aa57/aa57.retract.pdf.
- Alain Lasjaunias, *Continued fractions for algebraic formal power series over a finite base field*, Finite Fields Appl. 5 (1999), 46–56, Lemma 3 and its proof, read in the author's copy: https://web.archive.org/web/20240619231104/https://www.math.u-bordeaux.fr/~alasjaun/FFA99.pdf.
