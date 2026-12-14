# A family of strongly monotone systems on pairs of naturals whose coverability encodes halting

For each Turing machine there is a computable, strongly monotone system on pairs of natural numbers in which a fixed state is coverable from the origin exactly when the machine halts.

**Lemma (Bollig, Finkel and Suresh).** Let $TM_j$ be the $j$-th Turing machine in an effective enumeration, run on a blank tape. Define $f_j, g : \mathbb N^2 \to \mathbb N^2$ by $g(n, k) = (n + 1, k)$, by $f_j(n, k) = (n, 0)$ if $k = 0$ and $TM_j$ runs for more than $n$ steps, and by $f_j(n, k) = (n, n + k)$ otherwise. Let $\mathcal S_j$ be the transition system on $\mathbb N^2$, ordered componentwise, with initial state $(0, 0)$, whose transitions apply $f_j$ or $g$ with distinct labels. In particular each labelled successor function is total. Then $\mathcal S_j$ is strongly monotone, hence branch-monotone, its order is a well-quasi-order, it is branch-effective, with successors computable uniformly in $j$, and $(1, 1)$ is coverable from $(0, 0)$ in $\mathcal S_j$ if and only if $TM_j$ halts.

## Depends on

- [Well-structured transition systems](well-structured-transition-systems.md)

## Proof depends on

None.

## Proof sketch

The function $g$ is order-preserving. For $f_j$, if the smaller pair is in the exceptional case, its second output coordinate is zero. Otherwise the larger pair is also in the ordinary case: either its second coordinate is positive, or the machine has halted within the smaller first coordinate and hence within the larger one. The ordinary second output coordinate $n+k$ is monotone. Thus the same label gives a one-step simulation from any larger state. Componentwise order on $\mathbb N^2$ is a well-quasi-order, so the labelled system is branch-wqo and can repeat any label word from a larger state. The two successors are computable because simulating for at most $n$ steps is a finite test.

If the machine never halts, every reachable state has second coordinate zero. If it halts, take $n\ge 1$ at least its running time. Iterate $g$ to $(n,0)$ and then apply $f_j$ to reach $(n,n)\ge(1,1)$. This includes machines that halt at step zero.

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024, doi:[10.46298/lmcs-20(2:12)2024](https://doi.org/10.46298/lmcs-20(2:12)2024); read in arXiv:2211.15913v4 ([arXiv](https://arxiv.org/abs/2211.15913v4)): Definitions 3.1, 3.5, 3.8 and 3.12, Definition 2.5, and the proof of Theorem 5.2, which takes the systems from the proof of Theorem 4.3 of Finkel, McKenzie and Picaronny (Information and Computation, 2004).
- A. Finkel, P. McKenzie and C. Picaronny, *A well-structured framework for analysing Petri net extensions*, Information and Computation 195(1), 2004, pp. 1–29, [doi:10.1016/j.ic.2004.01.005](https://doi.org/10.1016/j.ic.2004.01.005), Theorem 4.3 and its proof. The earlier proof uses machine $j$ run on input $j$, rather than the blank-input convention used here.
