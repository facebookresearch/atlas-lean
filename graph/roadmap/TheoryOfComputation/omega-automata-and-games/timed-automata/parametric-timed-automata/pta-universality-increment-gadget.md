# The increment gadget in the PTA EF-universality reduction

The gadget for adding one to the first counter uses distinct clocks $x,y,z$ and distinct parameters $a,b$, each ranging over the rationals in $[0,1]$. Its source and successor control locations are $q$ and $r$, which may coincide. Its four auxiliary locations $s,t,t',u$ and its error location $e$ are pairwise distinct and different from $q$ and $r$. The gadget adds no location invariants. Its edges, all with the same action, are exactly the following:

| Edge | Guard | Clocks reset to zero |
| --- | --- | --- |
| $q\to s$ | $x=0$ | none |
| $s\to t$ | $z=1$ | $z$ |
| $t\to u$ | $y=1+a\land x\le 1$ | $y$ |
| $s\to t'$ | $y=1+a$ | $y$ |
| $t'\to u$ | $z=1$ | $z$ |
| $u\to r$ | $x=1$ | $x$ |
| $t\to e$ | $y=1+a\land x\ge b$ | $y$ |

For an increment of the second counter, interchange $y$ and $z$ in the guards and resets.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime, and O. H. Roux, "Reachability and liveness in parametric timed automata", Logical Methods in Computer Science 18(1), article 31 (2022), doi:10.46298/lmcs-18(1:31)2022, arXiv:2004.09171v4, proof of Theorem 4.12, pp. 31:21–31:22, Figure 4.
