# Two involutions simulate a classical machine on a fixed alphabet and preserve finite order

Fix a finite alphabet $A$ of size $n\ge 2$. Let $T$ be a reversible classical machine with finite nonempty alphabet $\Sigma$ and finite nonempty state set $Q$ whose head always moves by $-1$ or $1$. Choose any marker $\bot\notin Q$, integer $m\ge 1$ with $n^m\ge |\Sigma|(|Q|+1)$, and injective code $c:\Sigma\times(Q\cup\{\bot\})\to A^m$, where $A^m$ consists of words of length $m$. Define $E$ on a configuration with tape $x:\mathbb Z\to\Sigma$, head at $h\in\mathbb Z$, and state $q\in Q$ as follows. For every $i\in\mathbb Z$, put the word $c(x(i),\bot)$ in cells $im,\ldots,(i+1)m-1$ in increasing order if $i\ne h$, and put $c(x(h),q)$ in those cells if $i=h$. Place the one-state simulator's head at $hm$. For every such choice, one can compute from the transition table of $T$ and the code $c$ local rules for $U\in\mathrm{LP}(\mathbb Z,n,1)$ and $V\in\mathrm{RFA}(\mathbb Z,n,1)$ with $U^2=V^2=\mathrm{id}$ and $(V\circ U)\circ E=E\circ T$. Moreover, $V\circ U$ has a positive iterate equal to the identity on all one-state configurations over $A$, including configurations outside the image of $E$, if and only if $T$ has a positive iterate equal to the identity on all its configurations.

## Depends on

- [Is Classical](classical-turing-machines.md)
- [Reversible Machines](reversible-turing-machine-group.md)
- [Local Permutations](local-permutations.md)
- [Finite State Machines](reversible-finite-state-automata.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A reversible classical machine is a state-symbol permutation followed by a shift](classical-reversible-machine-factorization.md)

## Sources

- Sebastián Barbieri, Jarkko Kari and Ville Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118, Section 4.2, proof of Theorem 1.2, pp. 31–32.
