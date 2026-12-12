# Polynomial, exponential, and big-O time verification for multi-tape machines

For a given deterministic multi-tape Turing machine, each of the following is undecidable: whether it runs in polynomial time; whether it runs in exponential time; and, for any fixed $T : \mathbb N\to\mathbb R_{\ge0}$ with $T(n)=\Omega(1)$, whether it runs in $O(T(n))$ time.

Here polynomial and exponential refer to classes of bounding functions, not to classes of languages. The condition $T(n)=\Omega(1)$ means $T(n)\ge c$ for some $c>0$ and all sufficiently large $n$. In the big-O case, the machine must have one bound $f : \mathbb N\to\mathbb R_{\ge0}$ on all inputs, with $f(n)\le C T(n)$ for some $C>0$ and all sufficiently large $n$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [Undecidability of multi-tape time-bound class verification](multi-tape-class-verification-undecidable.md)

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §2 and Corollary 3.5.
