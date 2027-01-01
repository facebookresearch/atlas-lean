# Michel's (2, 4) Turing machine simulating a Collatz-like partial function

An explicit deterministic single-tape Turing machine $M_1 \in \mathrm{TM}(2, 4)$ simulates on a two-parameter family of blank-background configurations the iteration of a partial Collatz-like function $g_1 : \mathbb{N} \times \{0, 1\} \rightharpoonup \mathbb{N} \times \{0, 1\}$, halting if and only if iteration of $g_1$ reaches an undefined pair.

Consider the standard deterministic single-tape Turing machine model with $2$ non-halting states $Q = \{A, B\}$, a separate halting state $H \notin Q$ (not counted in the state count), tape alphabet $\Sigma = \{0, 1, 2, 3\}$ with blank symbol $0$, and transition table $\delta : Q \times \Sigma \to (\Sigma \times \{L, R\} \times Q) \cup \{(1, R, H)\}$. Under this Busy Beaver convention, each state-symbol pair either carries a defined non-halting transition into $Q$ or is a halting state-symbol pair that writes $1$, moves right, and enters $H$ (the halting step is included in the step count and its written $1$ in the non-blank count). Write ${}^\omega 0 x (Z a) y 0^\omega$ for the configuration in state $Z \in Q \cup \{H\}$ scanning symbol $a \in \Sigma$ with tape word $x a y \in \Sigma^*$ flanked by blanks, $C \vdash^p C'$ for reaching $C'$ from $C$ in $p$ steps, and $C \vdash^p \mathrm{END}$ for halting in state $H$ after $p$ steps.

Define $M_1 \in \mathrm{TM}(2, 4)$ by $7$ defined non-halting transitions and $1$ halting state-symbol pair $(B, 1)$:

- $\delta(A, 0) = (1, R, B)$, $\delta(A, 1) = (2, L, A)$, $\delta(A, 2) = (1, R, A)$, $\delta(A, 3) = (1, L, A)$;
- $\delta(B, 0) = (3, L, A)$, $\delta(B, 1) = (1, R, H)$, $\delta(B, 2) = (2, R, B)$, $\delta(B, 3) = (2, R, A)$.

For each $n \in \mathbb{N}$, define the configurations

$$
C_1(n, 0) := {}^\omega 0 (A 0) 2^n 0^\omega, \qquad C_1(n, 1) := {}^\omega 0 (A 0) 2^n 3 0^\omega.
$$

**Theorem (Michel).** For every integer $k \ge 0$, the transitions of $M_1$ satisfy:

$$
\begin{aligned}
C_1(3k, 0) &\vdash^{15k^2 + 7k + 3} C_1(5k + 1, 1), \\
C_1(3k + 1, 0) &\vdash^{15k^2 + 22k + 11} \mathrm{END}, \\
C_1(3k + 2, 0) &\vdash^{15k^2 + 27k + 13} C_1(5k + 4, 0), \\
C_1(3k, 1) &\vdash^{15k^2 + 28k + 16} \mathrm{END}, \\
C_1(3k + 1, 1) &\vdash^{15k^2 + 33k + 19} C_1(5k + 5, 0), \\
C_1(3k + 2, 1) &\vdash^{15k^2 + 43k + 33} C_1(5k + 7, 1).
\end{aligned}
$$

Hence, started from $C_1(n, r)$ with $(n, r) \in \mathbb{N} \times \{0, 1\}$, $M_1$ halts if and only if iterating the partial function $g_1 : \mathbb{N} \times \{0, 1\} \rightharpoonup \mathbb{N} \times \{0, 1\}$ given by $g_1(3k, 0) = (5k + 1, 1)$, $g_1(3k + 2, 0) = (5k + 4, 0)$, $g_1(3k + 1, 1) = (5k + 5, 0)$, $g_1(3k + 2, 1) = (5k + 7, 1)$, and undefined on $(3k + 1, 0)$ and $(3k, 1)$, eventually reaches an undefined pair.

## Remarks

The source's claims beyond the statement above. Starting from the blank tape ${}^\omega 0 (A 0) 0^\omega$, $M_1$ halts in $7195$ steps leaving $90$ non-blank symbols, giving generalized busy beaver lower bounds $S(2, 4) \ge 7195$ and $\Sigma(2, 4) \ge 90$ (Michel 2004, Section 4, Proposition 4.2, p. 9 of author's copy). Michel also presents a machine $M_0 \in \mathrm{TM}(2, 3)$ halting on the blank tape in $38$ steps with $9$ non-blank symbols, giving $S(2, 3) \ge 38$ and $\Sigma(2, 3) \ge 9$ (Section 3, Definition 3.1 and Proposition 3.2, p. 8), and conjectures that $M_0$ and $M_1$ attain the exact generalized busy beaver maxima for $(2, 3)$ and $(2, 4)$ and that every orbit of $g_1$ reaches an undefined pair (Sections 3–4, pp. 8–10).

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)

## Proof depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)

## Sources

- P. Michel, "Small Turing machines and generalized busy beaver competition", *Theoretical Computer Science* 326(1–3):45–56, 2004, [doi:10.1016/j.tcs.2004.05.008](https://doi.org/10.1016/j.tcs.2004.05.008); read in the author's PDF copy ([PDF](https://bbchallenge.org/~pascal.michel/paperpm1.pdf), numbered pages 1–16): Section 2 (p. 7, definitions and configuration notation), Section 3 (p. 8, Definition 3.1 and Proposition 3.2), and Section 4 (pp. 9–10, Definition 4.1, Proposition 4.2, Proposition 4.3, and definition of $g_1$).
