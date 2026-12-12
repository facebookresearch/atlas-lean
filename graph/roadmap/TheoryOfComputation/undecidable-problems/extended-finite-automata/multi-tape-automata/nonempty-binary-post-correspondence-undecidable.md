# Binary Post correspondence with nonempty words is undecidable

No algorithm decides the following problem. The input is a finite list of pairs $(u_i,v_i)$, $1\le i\le n$, of **nonempty** words on two letters $a,b$. Is there a sequence $i_1,\ldots,i_m$ of indices, with $m\ge 1$ and repetitions allowed, such that

$$
u_{i_1}\cdots u_{i_m}=v_{i_1}\cdots v_{i_m}?
$$

The same sequence of indices is used on both sides.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Post’s normal-system reduction for nonempty dominoes](post-normal-system-reduction.md)

## Sources

- E. L. Post, [“A variant of a recursively unsolvable problem”](https://doi.org/10.1090/S0002-9904-1946-08555-9), *Bulletin of the American Mathematical Society* 52 (1946), pp. 264–268: problem (1) and footnote 1 on p. 264, reduction completed on p. 268.
