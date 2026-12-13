# Minimal generators and a SAGBI basis for modular cyclic vector invariants

Let $p$ be prime and $F$ a field of characteristic $p$. Let $C_p=\langle\sigma\rangle$ act diagonally on $m\ge1$ copies of its two-dimensional indecomposable module $V_2$. On the polynomial coordinate ring $R=F[x_1,y_1,\ldots,x_m,y_m]$, use dual coordinates in which $\sigma(x_i)=x_i$ and $\sigma(y_i)=y_i+x_i$.

Write $N(f)=\prod_{h=0}^{p-1}\sigma^h(f)$ for the group norm and $\operatorname{Tr}(f)=\sum_{h=0}^{p-1}\sigma^h(f)$ for the transfer. For $E=(e_1,\ldots,e_m)$ with nonnegative integer entries, put $y^E=\prod_i y_i^{e_i}$ and $|E|=\sum_i e_i$. Consider the set

$$
\begin{aligned}
B'={}&\{x_i,\ N(y_i):1\le i\le m\}\\
 &{}\cup\{x_i y_j-x_j y_i:1\le i<j\le m\}\\
 &{}\cup\{\operatorname{Tr}(y^E):0\le e_i\le p-1\text{ for every }i,\quad |E|>2(p-1)\}.
\end{aligned}
$$

Then $B'$ generates the invariant ring $R^{C_p}$ as an $F$-algebra, and no proper subset of $B'$ does so. For graded reverse lexicographic order with $y_1>x_1>y_2>x_2>\cdots>y_m>x_m$, the same $B'$ is a **SAGBI basis**: the leading monomial of every nonzero invariant is a product of leading monomials of members of $B'$.

## Depends on

- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) and [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md) specify the group and ring, with the indecomposable module, diagonal action and dual-coordinate convention of Campbell–Shank–Wehlau (v2, pp. 3, 5–6).
- [The product of all translates lies in the fixed subring](../../invariants-of-finite-groups/invariance-of-the-group-norm.md) defines the norm in the first family; [The relative trace has ideal image in the fixed subring](../../invariants-of-finite-groups/relative-trace.md) for the trivial subgroup gives the unnormalized sum in the last family.
- [Graded reverse lexicographic monomial order](../../../../ComputerScience/cryptography/post-quantum-cryptography/groebner-basis-complexity/graded-reverse-lexicographic-order.md), with variables in the order above, defines the leading monomials used in the SAGBI condition (v2, pp. 7–8, 11, 17).

## Proof depends on

- Campbell–Shank–Wehlau, Theorem 5.5(4) (v2, p. 15), gives the leading-monomial factorization for multilinear invariants used before imposing the strict cutoff on transfers.
- In §6 (v2, pp. 16–19), division by the monic norms handles a coordinate-pair degree at least $p$, while polarization, restitution and Lemmas 6.1–6.2 pass between the remaining multidegrees and the multilinear case.
- Lemma 2.3 and the proof of Theorem 6.3 (v2, pp. 8, 19–20) identify the leading monomials of nonzero transfers with $|E|\le 2(p-1)$ as products of leading monomials from the variables $x_i$ and the determinants.
- For inclusion-minimality, the proof on v2 pp. 20–21 uses the degrees of the $x_i$ and determinants, the pure $y_i^p$ monomial in each norm, and a multidegree and leading-monomial argument ruling out an expression for a retained transfer in the other generators.

## Expansion

Formalize the two assertions of Theorem 6.3 for the same explicit set: generation without redundant members, and generation of leading monomials for the specified order.

## Sources

- H. E. A. Campbell, R. J. Shank and D. L. Wehlau, [*Vector invariants for the two-dimensional modular representation of a cyclic group of prime order*](https://doi.org/10.1016/j.aim.2010.03.018), *Advances in Mathematics* **225** (2010), no. 2, 1069–1094. Locators for [arXiv:0901.2811v2](https://arxiv.org/abs/0901.2811v2): representation, transfers, norms and determinants, pp. 3–6; SAGBI and order conventions, pp. 7–8, 11, 17; Theorem 6.3 and proof, pp. 19–21. As recalled on pp. 1 and 4, Campbell and Hughes proved generation for Richman's proposed family, and Shank and Wehlau identified the redundant generators; this paper also proves the SAGBI assertion.
