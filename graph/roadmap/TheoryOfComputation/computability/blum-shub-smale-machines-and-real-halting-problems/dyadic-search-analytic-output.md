# A dyadic-output construction for a natural-quantifier predicate

Let $W(\vec x,u,v,w)$ be a BSS-decidable predicate, with
$\vec x\in\mathbb R^*$ and $u,v,w\in\mathbb N$. There is an analytic machine
that on each input $\vec x$ prints an infinite scalar sequence containing
infinitely many zeros. Every nonzero term is $2^{-u}$ for some $u\in\mathbb N$;
for each $u$, that value is printed infinitely often exactly when
$\forall v\in\mathbb N\;\exists w\in\mathbb N:\,W(\vec x,u,v,w)$.
In particular, its output diverges if at least one such $u$ exists and
converges to zero otherwise. A fixed constant-free code and an input vector
containing any real parameters of the decider suffice, so the map from
$\vec x$ to the machine instance is total and BSS-computable.

In the construction, the search for a given $u$ tests $w$ in increasing order
for the current $v$. It prints zeros during the search, prints $2^{-u}$ upon
finding a witness, and starts the search for the next $v$. Interleave the
searches fairly: at stage $s$, give a turn to each of the first $s+1$ searches.
Each test terminates, so every stage finishes. If a search eventually stalls
at a $v$, it prints its nonzero value only finitely often. When all searches
stall in this sense, any fixed positive cutoff leaves only finitely many
amplitudes above it, each printed finitely often. This proves convergence
rather than merely excluding a repeated positive amplitude.

## Depends on

- [Analytic machines](analytic-machines.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Expansion

Separate a finite-stage simulation of the independent searches, with a state
recording the current $v$ and $w$ for each active $u$, from the proof that the
resulting analytic output has the stated limit behavior. The simulation needs
an analytic print instruction and the code-and-input parameter convention;
ordinary BSS halting output alone is not the output stream for this result.

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §3.3, the parallel-search proof of Theorem 3.11(d), p. 18; §1.4 and Example 1.5(a) for the machine and program-code conventions.
