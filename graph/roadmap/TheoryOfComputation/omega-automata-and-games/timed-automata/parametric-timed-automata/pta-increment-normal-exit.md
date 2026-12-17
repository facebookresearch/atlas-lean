# An encodable increment completes with the updated counter values

In the first-counter increment gadget, fix rational parameter values $0<a\le 1$ and $0\le b\le 1$. Let $c_1,c_2$ be nonnegative integers with $ac_1\le 1$ and $ac_2\le 1$. Start at $q$ with clock values $(x,y,z)=(0,1-ac_1,1-ac_2)$ and impose no additional invariants. At least one of the two single-pass paths $q\to s\to t\to u\to r$ and $q\to s\to t'\to u\to r$ can be traversed if and only if $a(c_1+1)\le 1$. Every traversal along either path enters $r$ with clock values $(0,1-a(c_1+1),1-ac_2)$.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [The increment gadget in the PTA EF-universality reduction](pta-universality-increment-gadget.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime, and O. H. Roux, "Reachability and liveness in parametric timed automata", Logical Methods in Computer Science 18(1), article 31 (2022), doi:10.46298/lmcs-18(1:31)2022, arXiv:2004.09171v4, proof of Theorem 4.1, pp. 31:14–31:15, Figure 2(b), and proof of Theorem 4.12, pp. 31:21–31:22, Figure 4.
