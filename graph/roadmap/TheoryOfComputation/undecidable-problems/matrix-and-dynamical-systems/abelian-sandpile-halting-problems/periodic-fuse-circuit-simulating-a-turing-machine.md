# A periodic fuse circuit whose alarm wire turns on exactly when a Turing machine halts

For every Turing machine with final states and every initial tape there is a computable fuse circuit, built from the same finitely many gates repeated along $\mathbb{Z}^3$ and started from finitely many wires, in which a chosen wire turns on exactly when the machine halts.

**Lemma.** Let $M = (Q, q_0, F, \Gamma, \beta, \delta)$ be a [Turing machine with final states](turing-machines-with-final-states.md) and let $T_0 : \mathbb{Z} \to \Gamma$ be a tape, with $T_0(n) = \beta$ for all but finitely many $n$. There are a finite set $W_0$, a [fuse circuit](fuse-circuits.md) $(A, O)$ on the set of wires $W = \mathbb{Z}^3 \times W_0$, a finite set $S_0 \subseteq W$ and a wire $a \in W$ such that:

1. the circuit is *periodic*: there are finitely many and gates and finitely many or gates on $W$, each with finitely many input wires and finitely many output wires, such that $A$ is the set of all translates of these and gates and $O$ the set of all translates of these or gates, where $u \in \mathbb{Z}^3$ translates a gate by replacing each of its input and output wires $(c, w)$ with $(c + u, w)$;
2. the wire $a$ is on in the final state of $(A, O)$ from the initial condition $S_0$ if and only if $M$ halts on $T_0$;
3. the set $W_0$, the finitely many gates of item 1, the set $S_0$ and the wire $a$ are computable from $M$ and $T_0$.

## Depends on

- [Turing machines with final states](turing-machines-with-final-states.md)
- [Fuse circuits](fuse-circuits.md)

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2: Section 3.2, pp. 15–18 (Sections 3.2.1–3.2.4), and the proof of Theorem 2 in Section 4, pp. 18–19 (the alarm wires).
