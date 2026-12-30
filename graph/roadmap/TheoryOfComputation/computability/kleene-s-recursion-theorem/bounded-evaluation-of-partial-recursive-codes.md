# Bounded evaluation of partial recursive codes

A code is a finite expression built from zero, successor, the two projections, pairing, composition, primitive recursion and search. Write $\langle a,b\rangle$ for the [pairing of natural numbers](../../../SetTheory/sets-functions-relations/pairing-two-natural-numbers/definition-of-pairing-two-natural-numbers.md). For a code $c$ and natural numbers $k,n$, the bounded value $E_k(c,n)$ is a natural number or the failure symbol $\bot$.

At bound zero every call fails. At bound $k>0$ a call fails if its input $n$ satisfies $n\ge k$. Otherwise the following rules apply. Each required subcall must succeed, or the call fails. The bound stays $k$ except where $k-1$ is indicated.

- Zero and successor return $0$ and $n+1$, respectively.
- On input $\langle a,b\rangle$ the two projections return $a$ and $b$, respectively.
- The pairing of $f$ and $g$ returns $\langle E_k(f,n),E_k(g,n)\rangle$.
- The composition of $f$ after $g$ returns $E_k(f,E_k(g,n))$.
- For the primitive recursion code $c$ with base $f$ and step $g$, input $\langle a,0\rangle$ gives $E_k(f,a)$. On input $\langle a,j+1\rangle$, put $u=E_{k-1}(c,\langle a,j\rangle)$. The result is $E_k(g,\langle a,\langle j,u\rangle\rangle)$.
- For the search code $c$ with test $f$ and input $\langle a,m\rangle$, put $u=E_k(f,\langle a,m\rangle)$. The result is $m$ if $u=0$, and $E_{k-1}(c,\langle a,m+1\rangle)$ otherwise.

## Sources

- Mathlib, [`Nat.Partrec.Code.evaln`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L565-L599), with [the code constructors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L71-L82).
