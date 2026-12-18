# Cohn steps reach every Markov triple whose middle entry is largest

Call a
$0$-generalized Cohn triple a Cohn triple; for $k = 0$ the matrix $S$ of the generalized Cohn
relation is zero, so the relation reads $Q = PR$. Call $(P, Q, R) \mapsto (P, PQ, Q)$ the left
step and $(P, Q, R) \mapsto (Q, QR, R)$ the right step. First, for every Markov triple $(a,b,c)$
with $a \le b$ and $c \le b$, there is a Cohn triple associated with $(1,1,1)$ and a finite
sequence of left and right steps taking it to a Cohn triple whose $(1,2)$-entries are $(a,b,c)$.
Second, if
$(P, Q, R)$ is a Cohn triple associated with $(a, b, c)$, then the $(1, 2)$-entries of the left
step $(P, PQ, Q)$ are $(a, \lfloor (a^2 + b^2)/c \rfloor, b)$ and those of the right step
$(Q, QR, R)$ are $(b, \lfloor (b^2 + c^2)/a \rfloor, c)$: on $(1, 2)$-entries the steps are the
left and right Vieta jumpings of the Markov triple $(a, b, c)$.

## Sources

- Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.9 (citing Aigner, Theorem 4.7).
