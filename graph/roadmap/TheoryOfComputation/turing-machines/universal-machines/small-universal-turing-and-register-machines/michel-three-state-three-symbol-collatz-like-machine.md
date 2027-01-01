# Michel's (3, 3) Turing machine simulating a Collatz-like partial function

An explicit deterministic single-tape Turing machine $M_4 \in \mathrm{TM}(3, 3)$ simulates on a one-parameter family of blank-background configurations the iteration of a partial Collatz-like function $g_4 : \mathbb{N} \setminus \{0\} \rightharpoonup \mathbb{N} \setminus \{0\}$, halting on ${}^\omega 0 (A 0) 2^n 0^\omega$ if and only if iteration of $g_4$ from $n + 1$ reaches an undefined value.

Consider the standard deterministic single-tape Turing machine model with $3$ non-halting states $Q = \{A, B, C\}$, a separate halting state $H \notin Q$ (not counted in the state count), tape alphabet $\Sigma = \{0, 1, 2\}$ with blank symbol $0$, and transition table $\delta : Q \times \Sigma \to (\Sigma \times \{L, R\} \times Q) \cup \{(1, R, H)\}$. Under this Busy Beaver convention, each state-symbol pair either carries a defined non-halting transition into $Q$ or is a halting state-symbol pair that writes $1$, moves right, and enters $H$ (the halting step is included in the step count and its written $1$ in the non-blank count). Write ${}^\omega 0 x (Z a) y 0^\omega$ for the configuration in state $Z \in Q \cup \{H\}$ scanning $a \in \Sigma$ with tape word $x a y \in \Sigma^*$ flanked by blanks, $C \vdash^p C'$ for reaching $C'$ from $C$ in $p$ steps, and $C \vdash^p \mathrm{END}$ for halting in state $H$ after $p$ steps.

Define $M_4 \in \mathrm{TM}(3, 3)$ by $8$ defined non-halting transitions and $1$ halting state-symbol pair $(C, 2)$:

- $\delta(A, 0) = (1, L, B)$, $\delta(A, 1) = (0, L, B)$, $\delta(A, 2) = (2, R, B)$;
- $\delta(B, 0) = (2, L, C)$, $\delta(B, 1) = (2, L, B)$, $\delta(B, 2) = (1, R, B)$;
- $\delta(C, 0) = (2, R, A)$, $\delta(C, 1) = (2, L, A)$, $\delta(C, 2) = (1, R, H)$.

For each $n \in \mathbb{N}$, define the configuration

$$
C_4(n) := {}^\omega 0 1^n (B 0) 2 2 0^\omega.
$$

**Theorem (Michel).** For every integer $n \ge 0$,

$$
{}^\omega 0 (A 0) 2^n 0^\omega \vdash^{3n + 11} C_4(n + 1),
$$

and for every integer $k \ge 0$, the transitions of $M_4$ satisfy:

$$
\begin{aligned}
C_4(4k + 4) &\vdash^{12k^2 + 46k + 41} C_4(6k + 7), \\
C_4(4k + 1) &\vdash^{12k^2 + 28k + 25} C_4(6k + 5), \\
C_4(4k + 2) &\vdash^{12k^2 + 16k + 8} \mathrm{END}, \\
C_4(8k + 3) &\vdash^{156k^2 + 242k + 86} C_4(18k + 9), \\
C_4(8k + 7) &\vdash^{156k^2 + 344k + 191} \mathrm{END}.
\end{aligned}
$$

Hence, started from ${}^\omega 0 (A 0) 2^n 0^\omega$ ($n \ge 0$), $M_4$ halts if and only if iterating the partial function $g_4 : \mathbb{N} \setminus \{0\} \rightharpoonup \mathbb{N} \setminus \{0\}$ given by $g_4(4k + 4) = 6k + 7$, $g_4(4k + 1) = 6k + 5$, $g_4(8k + 3) = 18k + 9$, and undefined on $4k + 2$ and $8k + 7$, starting from $n + 1$, eventually reaches an undefined value.

## Remarks

The source's claims beyond the statement above. Starting from the blank tape ${}^\omega 0 (A 0) 0^\omega$, $M_4$ halts in $13044$ steps leaving $147$ non-blank symbols (Michel 2004, Section 5, p. 12 of author's copy), while companion machines $M_2, M_3 \in \mathrm{TM}(3, 3)$ give generalized busy beaver lower bounds $S(3, 3) \ge 40737$ and $\Sigma(3, 3) \ge 208$ (Section 5, Definition 5.1 and Propositions 5.2–5.3, pp. 10–11). Michel conjectures that every orbit of $g_4$ on $\mathbb{N} \setminus \{0\}$ reaches an undefined value (p. 12), and notes that together with a machine in $\mathrm{TM}(5, 2)$ from Michel (1993) (not read; unverified), the machines in $\mathrm{TM}(2, 4)$, $\mathrm{TM}(3, 3)$, and $\mathrm{TM}(5, 2)$ form a Collatz-like boundary curve between the $3x + 1$ simulators and the decidable classes, while leaving open whether $\mathrm{TM}(4, 2)$ contains a Collatz-like simulator (Section 1.5, p. 6; Section 6, p. 12).

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)

## Proof depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)

## Sources

- P. Michel, "Small Turing machines and generalized busy beaver competition", *Theoretical Computer Science* 326(1–3):45–56, 2004, [doi:10.1016/j.tcs.2004.05.008](https://doi.org/10.1016/j.tcs.2004.05.008); read in the author's PDF copy ([PDF](https://bbchallenge.org/~pascal.michel/paperpm1.pdf), numbered pages 1–16): Section 1.5 (pp. 5–6), Section 2 (p. 7), Section 5 (pp. 10–12, Definition 5.1, Propositions 5.2–5.4, and definition of $g_4$), and Section 6 (p. 12).
