# The masked truth-table oracle of a set system

Let $S_1,\ldots,S_t$ be subsets of $[n]=\{1,\ldots,n\}$ that cover $[n]$, with $n,t\ge1$. Let $T$ be a Boolean truth table of length $m=2^k$ and $P:[m]\to[n]$ a function. The lift of $S_i$ is $P^{-1}(S_i)$. The oracle $O$ has $\lceil\log_2 t\rceil$ row bits and $k$ address bits. A row encoding $i\in[t]$ has value

$$
O(i,y)=\begin{cases} T(y), & P(y)\in S_i,\\ 0,&P(y)\notin S_i.\end{cases}
$$

Here $y$ indexes a position of $T$; unused row encodings give zero at every position. In the randomized construction, $T$ is uniform over the $m$-bit strings and, independently, $P$ is uniform over all functions from $[m]$ to $[n]$. Thus the parts indexed by $[n]$ need not be nonempty.

## Depends on

- [Set-cover instances](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-instance.md)
- [Truth Table](../../../minimum-circuit-size-problem/truth-table.md)

## Proof depends on

None.

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §1.4, pp. 34:6–7, and §3, pp. 34:13–14.
