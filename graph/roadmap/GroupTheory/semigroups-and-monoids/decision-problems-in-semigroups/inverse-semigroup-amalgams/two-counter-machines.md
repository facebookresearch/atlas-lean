# Two-counter machines and their normal form

A two-counter machine $M=(Q,\delta,\iota,f)$ has a nonempty finite set $Q$ of states, an initial state $\iota$ and a final state $f$ in $Q$, and a set $\delta$ of instructions $(p,i,h,q)$. Such an instruction changes state $p$ to state $q$, acting only on counter $i\in\{1,2\}$. Both counter values are nonnegative integers. The five choices for $h$ are:

- $\bot$ and $a$: test that the counter is zero or positive, respectively, without changing it;
- $+$ and $-$: raise or lower the counter by one, with lowering allowed only at a positive value;
- $0$: leave the counter unchanged without a test.

A failed test gives no step. Write $\vdash_M$ for one step on configurations in $Q\times\mathbb N^2$ and $\vdash_M^*$ for zero or more steps. The set of accepted inputs is

$$
\operatorname{Acc}(M)=\{(m,n)\in\mathbb N^2:\exists r,s\in\mathbb N,\ (\iota,m,n)\vdash_M^*(f,r,s)\}.
$$

There is no requirement on the final counter values. Getting stuck outside $f$ does not constitute acceptance.

The machine is **deterministic** if any two distinct instructions with the same source state are the two complementary tests on one and the same counter. It is **reversible** if the same restriction holds for distinct instructions with the same target state. A deterministic machine is **alternating** if two distinct instructions $(p,i,h,q)$ and $(q,j,h',r)$ always have $j=3-i$. It is **normalized** if it is deterministic, reversible and alternating and uses no instruction with $h=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §3, Definitions 1–5, Remark 1 and the definition of normalization before Corollary 1, pp. 5–9.
