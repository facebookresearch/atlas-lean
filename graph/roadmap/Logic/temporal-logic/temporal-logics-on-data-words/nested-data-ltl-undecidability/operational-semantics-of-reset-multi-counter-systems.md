# Operational semantics of reset multi-counter systems

Let $\mathcal M=(Q,C,\delta,Q_0)$ be a [reset multi-counter system](reset-multi-counter-systems.md), and let $\rho=q_0\,(o_1,c_1,q_1)\,(o_2,c_2,q_2)\cdots$ be a finite or infinite sequence with $q_0\in Q_0$ and $(q_{k-1},o_k,c_k,q_k)\in\delta$ for every step $k$. Define counter valuations $v_k:C\to\mathbb Z$ by $v_0=0$ and, for each step $k$, $v_k=v_{k-1}$ except at $c=c_k$, where

$$
v_k(c_k)=v_{k-1}(c_k)+1\ \text{if }o_k=\mathit{inc},\qquad v_k(c_k)=v_{k-1}(c_k)-1\ \text{if }o_k=\mathit{dec},\qquad v_k(c_k)=0\ \text{if }o_k=\mathit{res}.
$$

Then $\rho$ is a run of $\mathcal M$, that is, the injection of the definition exists, if and only if $v_{k-1}(c_k)\ge1$ for every step $k$ with $o_k=\mathit{dec}$. Equivalently, all valuations $v_k$ take values in $\mathbb N$: increments add one, a decrement is allowed only on a positive counter and subtracts one, and a reset sets the counter to zero.

In particular an infinite sequence of this shape is a run if and only if each of its finite prefixes that ends at a control state is a run.

## Depends on

- [Reset multi-counter systems](reset-multi-counter-systems.md)

## Proof depends on

- [Reset multi-counter systems](reset-multi-counter-systems.md), for the injection in the definition of a run

## Expansion

Compare the statement with the description of the semantics of multi-counter systems in the article cited below.

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, *Ordered Navigation on Multi-attributed Data Words*, in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497–511, <https://doi.org/10.1007/978-3-662-44584-6_34>; in arXiv:1404.6064v1, Section 2, p. 5 (not read; unverified): background, for the definition of runs by injections.
- The statement and its proof are derived here.
