# ε-CONSENSUS-HALVING as a search problem

For each agent $i\in[n]$ a non-negative measure $\mu_i$ on an interval
$A=[0,x]$ integrating to $1$ is given as an explicit step function (endpoints
and values of its constant pieces, in binary), together with $\varepsilon\ge0$
in binary. The right endpoint $x>0$ is part of the input. A solution is a set of
$n$ cut points dividing $A$ into at most $n+1$ subintervals, each labelled
$A_+$ or $A_-$, such that $|\mu_i(A_+)-\mu_i(A_-)|\le\varepsilon$ for every $i$.

In the bitstring encoding, all numbers, including the cuts, are rationals with
binary numerators and denominators. Each agent's list pairs each right endpoint
with the nonnegative height of the step ending there. The endpoints increase
strictly from $0$ to $x$. The answer lists the $n$ distinct cuts in increasing
order and gives a sign for each of the $n+1$ interval slots (`true` for $A_+$,
`false` for $A_-$). An endpoint cut leaves a zero-length slot with arbitrary sign.
For $n=0$ there are no cuts and either sign is allowed. An invalid or undecodable
input has just the empty bitstring as answer.

## Depends on

- [Search relations](../../total-search-problems/search-rel.md)

## Remarks

The source's claims beyond the statement above.

Filos-Ratsikas and Goldberg credit Simmons and Su with the existence of an
exact division using $n$ cuts (arXiv:1711.04503v1, §1, p. 2), and describe
this search problem as a computational version of the Hobby–Rice theorem
(arXiv:1805.12559v2, §2, p. 4, following Definition 4).

## Sources

- Aris Filos-Ratsikas and Paul W. Goldberg, *Consensus Halving is PPA-Complete*,
  STOC 2018, [arXiv:1711.04503v1](https://arxiv.org/pdf/1711.04503v1), §2.1,
  Definition 1, p. 4, and §1, p. 2. The precise coding conventions are fixed here.
- Aris Filos-Ratsikas and Paul W. Goldberg, *The Complexity of Splitting Necklaces
  and Bisecting Ham Sandwiches*, STOC 2019,
  [arXiv:1805.12559v2](https://arxiv.org/pdf/1805.12559v2), §2, p. 4, Definition 4
  and the discussion following it.
