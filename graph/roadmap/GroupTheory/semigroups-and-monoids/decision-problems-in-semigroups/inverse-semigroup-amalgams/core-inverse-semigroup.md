# The core inverse semigroup of a two-counter machine

Let $M=(Q,\delta,\iota,f)$ be a deterministic reversible alternating two-counter machine. Its core has one generator for each state and one more generator $t\notin Q$. Put $Y=Q\cup\{t\}$ and $\widetilde Y=Y\sqcup Y^{-1}$. The core is the inverse semigroup $U=\mathrm{Inv}\langle Y\mid T_U\rangle$, where $T_U$ consists of the following relations:

$$
\begin{aligned}
fx=xf&=f &&(x\in\widetilde Y),\\
pq&=f &&(p,q\in Q),\\
pq^{-1}=p^{-1}q&=f &&(p,q\in Q,\ p\ne q).
\end{aligned}
$$

The final state supplies the absorbing element. The second family includes $p=q$; the last family does not. No counter symbols occur in this presentation.

## Depends on

- [Two-counter machines and their normal form](two-counter-machines.md)
- [Nonempty signed words](../nonempty-word.md)
- [The inverse semigroup of a presentation](../semigroup-of.md)

## Proof depends on

None.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §3, pp. 8–9, and §4, Definition 7 and the sentence following it, p. 12.
