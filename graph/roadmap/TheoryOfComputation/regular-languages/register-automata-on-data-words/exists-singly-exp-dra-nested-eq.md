# Determinization over nested equality atoms with singly exponential registers and doubly exponential states

**Determinization over nested equality atoms with singly exponential registers and doubly
exponential states.** Let $\mathrm{Atom}_1$ and $\mathrm{Atom}_2$ be infinite and let $S$, $Q_1$,
$Q_2$ be finite. If register automata $A$ (states $Q_1$, $r_1$ registers) and $B$ (states $Q_2$,
$r_2$ registers) over $(\mathrm{Atom}_1 \times \mathrm{Atom}_2, =_1, =)$ recognize $L$ and its
complement, then, with $N = |Q_1| + r_1 + |Q_2| + r_2 + 1$, some deterministic register automaton
with $r \le 2^{\mathrm{nestedRegExponent}(N)}$ registers and
$n \le 2^{2^{\mathrm{nestedStateExponent}(N)}}$ control states recognizes $L$.
