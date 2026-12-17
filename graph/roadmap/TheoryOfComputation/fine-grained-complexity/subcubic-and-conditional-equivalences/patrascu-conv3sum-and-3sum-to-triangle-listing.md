# Pătrașcu's reduction from Convolution-3SUM to triangle listing

Convolution-3SUM subquadratically reduces to listing $m$ triangles in an $m$-edge graph, showing (via 3SUM $\to$ Convolution-3SUM) that any $O(m^{4/3 - \varepsilon})$ algorithm for listing $m$ triangles refutes the 3SUM Hypothesis.

## Statement

Assume the 3SUM Hypothesis (and hence the $n^{2 - o(1)}$ lower bound for Convolution-3SUM). Then for every constant $\varepsilon > 0$, there is no $O(m^{4/3 - \varepsilon})$-time algorithm that, given an $m$-edge graph, lists up to $t = m$ triangles (or all triangles if fewer than $m$ exist). Combined with triangle-listing reductions to offline Set Disjointness and dynamic reachability (Pătrașcu; Kopelowitz–Pettie–Porat), this yields polynomial conditional lower bounds for sparse graph and dynamic data-structure problems.

## Expansion

Separate the reduction arguments from the estimates still needed to implement them. Use distinct **positions** for the original 3SUM problem. For the one-array convolution step, use indices $1\le i,j$, $i\ne j$, $i+j\le n$ and require $A[i]+A[j]=A[i+j]$ as an integer equality. Thus $i+j$ differs from each summand index. Check all these conditions before accepting a candidate.

1. **Witness conventions.** The linked [three-array problem](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/convolution-three-sum.md) uses $X,Y,Z$ indexed from $0$ to $N-1$ and allows $i=j$. For $N>0$, take $B$ to bound the absolute values and $T=3B+1$. In a one-array instance of length $4N-1$ put $X[i]+T$, $Y[i]+3T$, $Z[i]+4T$ at positions $4i+1,4i+2,4i+3$ and fill positive multiples of four with $20T$. The only sum of two offsets that can match a target offset is $T+3T=4T$: an offset mismatch is at least $T>3B$. The index sum is then $4(i+j)+3$, in range exactly when $i+j<N$, and the two inputs have distinct positive indices even when $i=j$. The empty instance has no witness. This is the linked encoding with index zero omitted.
2. **Word arithmetic.** For the encoded array choose $w$ with $2^w>3\max_i|A[i]|$, so a nonzero sum difference cannot vanish modulo $2^w$. For polynomially bounded values this needs only $O(\log n)$ bits. Choose $1\le s\le w$, $R=2^s$ and sample $a$ uniformly from the $2^{w-1}$ odd $w$-bit words. Let $h(x)$ be the top $s$ bits of $ax\bmod 2^w$. Addition of the low bits contributes at most one carry, so $h(x+y)\equiv h(x)+h(y)+b\pmod R$ for $b\in\{0,1\}$ (Pătrașcu, §2.1, proof of Theorem 10).
3. **False positives.** For an admissible pair with nonzero difference $d=A[i]+A[j]-A[i+j]$, passing the hash test forces $ad\bmod 2^w$ within $2\cdot 2^{w-s}$ of zero on the cyclic word range. Writing $d=2^v u$ with $u$ odd, $v<w$, this residue is uniform on the odd multiples of $2^v$ modulo $2^w$. If $2^v$ exceeds the window radius none qualify; otherwise counting those multiples gives probability $O(1/R)$. Summing over pairs gives $O(n^2/R)$ expected false positives, **not** a bound on true witnesses or on bucket loads.
4. **Participation.** For a set $S$ of distinct integer values and a selected $q\in S$, test whether there are pairwise distinct $x,y,z\in S$ with $x+y=z$ and $q\in\{x,y,z\}$. Scan $a\in S\setminus\{q\}$ and look up $q-a$ for the result role or $q+a$ for either summand role, rejecting repeated elements. With expected constant-time dictionary operations this costs expected $O(|S|)$ time after linear expected preprocessing. This set argument does not discard multiplicities in an indexed array.
5. **Remaining reduction steps.** Pătrașcu gives reduction arguments in §2.1 (Theorem 10) and §2.2 (Lemma 11 and the discussion of Theorem 5). To formalize the first, use the linked Chan–He reduction and the encoding above, or supply a load estimate for the actual hash family and threshold. A pairwise collision estimate with an unspecified constant does not establish the proposed heavy-bucket bound. No comparison between $f(n)$ and $f(n f(n))$ follows merely from $f(n)=n^{o(1)}$; no such quantitative transfer is used here.
6. **Triangle reporting.** In the tripartite construction represent each intersection query by an edge between the two set vertices. Its common neighbors in the third part are precisely the intersection elements, one triangle per element. The load analysis must count indices, including repeated values, handle oversized buckets and show how the output budget suffices to find a genuine witness or certify none. The inequality $n^2/R=o(n^{3/2})$ requires $R/\sqrt n\to\infty$ and controls only the false-positive expectation above. The full budget and running-time transfer remain proof obligations, not consequences of that expectation.

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Convolution-3SUM](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/convolution-three-sum.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Convolution-3SUM](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/convolution-three-sum.md)
- [Chan-He: 3SUM reduces to polylogarithmically many Convolution-3SUM instances](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/chan-he-reduction.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Sources

- M. Pătrașcu, "Towards polynomial lower bounds for dynamic problems", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 603–610, 2010, [https://doi.org/10.1145/1806689.1806772](https://doi.org/10.1145/1806689.1806772).
- T. Kopelowitz, S. Pettie, and E. Porat, "Higher lower bounds from the 3SUM conjecture", *Proceedings of the 27th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, pp. 1272–1287, 2016, [https://doi.org/10.1137/1.9781611974331.ch89](https://doi.org/10.1137/1.9781611974331.ch89).
- M. Pătrașcu, "Towards polynomial lower bounds for dynamic problems", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 603–610, 2010; read in the author-hosted copy <http://people.csail.mit.edu/mip/papers/mp-3sum/paper.pdf> (the STOC'10 camera-ready with its ACM copyright block, SHA-256 26cf828ca12631c96d077e51a297ca80e766472813cafbd0174416156bdb93d4). It numbers its results Theorems 2–5, Observation 8, Theorem 10 and Lemma 11 (it has no Theorem 1); the step locators follow it.
