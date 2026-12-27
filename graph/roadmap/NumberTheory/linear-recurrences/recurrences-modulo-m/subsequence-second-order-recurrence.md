# Subsequences of a second-order linear recurrence

Let $(P, Q)$ be Lucas sequence
parameters (integers with $Q \ne 0$), let $U_n$ and $V_n$ be the terms of the Lucas sequence
$U(P, Q)$ and of the companion Lucas sequence $V(P, Q)$, and let $(w_n)_{n \ge 0}$ be an integer
sequence with $w_{n+2} = P w_{n+1} - Q w_n$ for every natural number $n$. Then for all natural
numbers $t$ and $r$ (Somer and Křížek assume $t > 0$; the statement including $t = 0$, where $V_0 = 2$ and $U_0 = 0$, is derived here), the subsequence $w'_n = w_{tn + r}$ satisfies
$w'_{n+2} = V_t w'_{n+1} - Q^t w'_n$ for every natural number $n$, and
$V_t^2 - 4 Q^t = U_t^2 (P^2 - 4Q)$.

The source writes the recurrence as $w_{n+2} = a w_{n+1} + b w_n$,
with subsequence coefficients $a' = V_t$ and $b' = (-1)^{t+1} b^t$ and discriminant
$D(a, b) = a^2 + 4b$; this is the statement above with $P = a$ and $Q = -b$. The source's
identification of the characteristic roots of the new recurrence as $\alpha^t$ and $\beta^t$ is
not part of the statement above.

## Sources

- Lawrence Somer and Michal Křížek, *Generalization of a Theorem of Vélez on Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS 25 (2025), Article A1, Theorem 2.4.
