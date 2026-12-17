# Complete reversible Turing machine

Let $S$ be a finite nonempty set of states and $A$ a finite nonempty tape alphabet. A configuration is a pair $(s,\tau)$ with $s\in S$ and $\tau:\mathbb Z\to A$, with the head at position $0$ in these coordinates. A transition table is a set of move instructions $(s,L,s')$ or $(s,R,s')$ and write instructions $(s,a,s',b)$, with $s,s'\in S$, $a,b\in A$, and distinct direction labels $L$ and $R$. A move changes the state to $s'$ and replaces the tape by $j\mapsto\tau(j-1)$ for $L$, or by $j\mapsto\tau(j+1)$ for $R$, for every $j\in\mathbb Z$. A write applies only when $\tau(0)=a$; it changes the state to $s'$, puts $b$ at position $0$, and leaves all other positions unchanged. The machine is complete and reversible if the relation given by these instructions gives each configuration exactly one successor and at most one predecessor.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), 3157–3172, doi:10.1090/tran/6963; arXiv:1405.0982v1, Section 2, Definitions 2.1–2.2 and the transition relation on pp. 3–4.
