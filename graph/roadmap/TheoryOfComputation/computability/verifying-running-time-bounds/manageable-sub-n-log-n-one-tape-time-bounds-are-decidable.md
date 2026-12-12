# Manageable effective sub-n log n one-tape time bounds are decidable

A function $T : \mathbb{N} \to \mathbb{R}_{>0}$ is *manageable* if there is an algorithm which, given any $k \in \mathbb{N}$, positive integers $A_0,A_1,\ldots,A_k$ and nonnegative integers $B_0,B_1,\ldots,B_k$, decides whether there are $x_1,\ldots,x_k \in \mathbb{N}$ such that

$$T\!\left(A_0 + \sum_{i=1}^k x_iA_i\right) < B_0 + \sum_{i=1}^k x_iB_i.$$

Suppose that $T$ is manageable and $n\log n/T(n)$ *computably converges to infinity*: for every $K \in \mathbb{N}$ one can compute $N_K \in \mathbb{N}$ such that

$$\frac{n\log n}{T(n)} \ge K$$

for every $n \ge N_K$. Then $\mathrm{HALT}^1_{T(n)}$, the problem of [deciding whether a deterministic one-tape Turing machine runs in the fixed time bound $T(n)$](turing-machines-running-within-a-time-bound.md), is decidable.

This is an effective strict sub-$n\log n$ condition: it implies $T(n)=o(n\log n)$, rather than merely saying that $T$ is not $\Omega(n\log n)$. The source explicitly includes fixed computable linear bounds $T(n)=Cn+D$ among the examples. Here $T$ is fixed in advance; this is different from [asking whether a machine runs within some bound from an entire class](running-time-in-a-class-with-arbitrarily-large.md), which hides the choice of constants.

## Proof sketch

Manageability makes $\lfloor T\rfloor$ computable. The effective convergence hypothesis then gives, from the number of states of a candidate machine, a computable bound on every crossing-sequence length the machine could produce while running within $T(n)$. Only finitely many crossing sequences and bounded input pieces remain. The source constructs these pieces, uses finite automata to decide whether they generate every input, and uses manageability to decide all resulting running-time inequalities.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed pages of the fixed version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): the definition of manageable functions and Propositions 2.2–2.4 (pp. 3–4), Theorem 4.7 (statement on p. 10 and proof on pp. 13–16), Lemma 4.13 (pp. 12–13), Lemma 4.14 (p. 15), and Lemma 4.15 (pp. 15–16).
