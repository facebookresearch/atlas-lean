# Cohn steps reach every generalized Markov triple whose middle entry is largest

Let
$k \in \mathbb{N}$ and let $S$ be the integer matrix with rows $(k, 0)$ and $(3k^2 + 3k, k)$.
Call $(P, Q, R) \mapsto (P, PQ - S, Q)$ the left step and $(P, Q, R) \mapsto (Q, QR - S, R)$ the
right step. For every $k$-generalized Markov triple $(a, b, c)$ with $a \le b$ and $c \le b$,
there is a $k$-generalized Cohn triple $(P_0, Q_0, R_0)$ associated with $(1, 1, 1)$ and a
finite sequence of left and right steps taking it to a $k$-generalized Cohn triple associated
with $(a, b, c)$. For any $k$-generalized Cohn triple $(P,Q,R)$ associated with $(a,b,c)$, the
$(1, 2)$-entries of the left step $(P, PQ - S, Q)$ are
$(a, \lfloor (a^2 + kab + b^2)/c \rfloor, b)$ and those of the right step $(Q, QR - S, R)$ are
$(b, \lfloor (b^2 + kbc + c^2)/a \rfloor, c)$: on $(1, 2)$-entries the steps are the left and
right Vieta jumpings of $(a, b, c)$.

## Sources

- Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.10.
