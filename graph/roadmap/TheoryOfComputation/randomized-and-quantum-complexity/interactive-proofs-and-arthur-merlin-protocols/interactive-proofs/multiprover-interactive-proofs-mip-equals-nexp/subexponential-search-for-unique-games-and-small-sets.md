# Arora–Barak–Steurer subexponential algorithm for Unique Games and Small-Set Expansion

Arora, Barak and Steurer state the following two algorithmic guarantees. Write $\exp(h)$ for a time bound $2^{O(h)}$ and $\operatorname{poly}(n)$ for a polynomial factor in $n$. The constants in the asymptotic bounds are absolute.

## Statement

**Unique Games (Theorem 1.1).** A unique game on $n$ variables with alphabet $\{1,\ldots,k\}$ assigns a permutation $\pi_{ij}$ to each constraint from $i$ to $j$. The reverse constraint uses the inverse permutation. A labelling $y$ satisfies the constraint if $y_j=\pi_{ij}(y_i)$. There is an absolute constant $\alpha>0$ and an algorithm with running time

$$
\exp\bigl(k\,n^{\varepsilon^\alpha}\bigr)
$$

that, given a game for which some labelling satisfies at least a $1-\varepsilon$ fraction of the constraints, returns a labelling satisfying at least a $1-\varepsilon^\alpha$ fraction. Here $n,k$ are positive integers and $\varepsilon>0$ is the error parameter. The latter fraction is at least one half when $\varepsilon^\alpha\le 1/2$.

**Small-Set Expansion (Theorem 2.1).** Let $G$ be an undirected regular graph on $n\ge 1$ vertices with positive common degree and walk matrix $P$, allowing nonnegative weights and self-loops. For a nonempty vertex set $S$, put

$$
\Phi_G(S)=\frac{1}{|S|}\sum_{i\in S}\sum_{j\notin S} P_{ij}.
$$

For every $0<\beta<1$, $\varepsilon>0$ and $\delta>0$, the stated running time is

$$
\exp\bigl(n^{O(\varepsilon^{1-\beta})}\bigr)\,\operatorname{poly}(n).
$$

The promise is a nonempty $S$ with $|S|\le\delta n$ and $\Phi_G(S)\le\varepsilon$. The stated output is a nonempty $S'$ with $|S'|\le\delta n$ and $\Phi_G(S')\le O(\varepsilon^{\beta/3})$. The last expansion bound refers to the returned set, as in Theorem 1.2. Theorem 2.1 prints $S$ there; its low-rank argument on p. 8 gives a size estimate up to $2\delta n$, not the stated $\delta n$.

## Expansion

- For the graph decomposition, use the partition in Theorem 4.1. With error parameter $0<\rho<1$, its stated polynomial-time guarantee is a fraction $O(\rho\log(1/\rho))$ of edges crossing parts and $\operatorname{rank}_{1-\rho^5}(G[A])\le n^{100\rho}$ for each part $A$. Here $G[A]$ restores the original degree with self-loops after restriction to $A$.
- Separate the low-rank enumeration in Theorem 2.2 from the high-rank search for a small set by sweeping columns of powers of the lazy walk matrix $(I+P)/2$ in Theorem 2.3, where $I$ is the identity. Account for the size bound in each branch.
- For Unique Games, distinguish ordinary threshold rank from the trace bound in Lemma 5.2. In the label-extended graph, a constraint from $i$ to $j$ connects $(i,a)$ to $(j,\pi_{ij}(a))$ for each label $a$. The assignment step must choose at most one label per variable before combining the parts.
- The introduction discusses the running time of a reduction from 3-SAT to the Unique Games gap problem under the assumption that 3-SAT requires fully exponential time. It gives the scale $N^{1/\varepsilon^{0.01}}$ for $N$ input variables and completeness $1-\varepsilon$. Keep this conditional discussion separate from the two algorithms.

## Depends on

- [The Unique Games Conjecture](../../../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md) for the constraint and value conventions, not the conjecture as a hypothesis.
- [Edge expansion of a vertex set](../../../../../GraphTheory/algebraic-graph-theory/strongly-regular-graphs-and-classical-families/grassmann-graphs/untitled.md) for the unweighted regular case of the cut ratio.

## Proof depends on

- [Threshold rank of a regular graph](threshold-rank-of-a-regular-graph.md) for decomposition and the spectral case distinction.

## Background

- [The small-set expansion hypothesis](../../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md) concerns a gap problem at a prescribed measure rather than the search problem above.
- [Raghavendra–Steurer: small-set expansion hypothesis implies the Unique Games Conjecture](../../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/sse-implies-ugc.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../../fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md) for the conditional discussion of reductions.

## Sources

- Sanjeev Arora, Boaz Barak and David Steurer, [*Subexponential Algorithms for Unique Games and Related Problems*](https://www.boazbarak.org/Papers/ssesubexp.pdf), author version of 8 April 2010, §1, p. 2, Theorems 1.1–1.2 and the discussion of reductions; §1.4, p. 6; §2, pp. 7–8, Theorems 2.1–2.3 and the proof of Theorem 2.1; §4, p. 12, Theorem 4.1; §5, pp. 14–16, including Lemma 5.2.
- Sanjeev Arora, Boaz Barak and David Steurer, [*Subexponential Algorithms for Unique Games and Related Problems*](https://www.dsteurer.org/paper/subexpug.pdf), author version of 14 April 2010, Theorems 1.1–1.2, p. 2, and Theorem 2.1, pp. 6 and 8, including the low-rank size estimate on p. 8.
- Sanjeev Arora, Boaz Barak and David Steurer, [*Subexponential Algorithms for Unique Games and Related Problems*](https://doi.org/10.1145/2775105), *Journal of the ACM* **62**(5), Article 42 (2015) (not read; unverified).
- Prasad Raghavendra and David Steurer, [*Graph Expansion and the Unique Games Conjecture*](https://dsteurer.org/paper/expansion.pdf), authors’ STOC 2010 copy, §1.1, PDF p. 3, Conjecture 1.3 and Theorem 1.4, for the background reduction.
- Prasad Raghavendra and David Steurer, [*Graph Expansion and the Unique Games Conjecture*](https://doi.org/10.1145/1806689.1806792), *Proceedings of the 42nd ACM Symposium on Theory of Computing* (2010), pp. 755–764 (not read; unverified).
