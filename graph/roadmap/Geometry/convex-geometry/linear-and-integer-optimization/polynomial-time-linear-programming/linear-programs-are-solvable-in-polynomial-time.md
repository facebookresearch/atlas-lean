# Linear programs are solvable in polynomial time

There is an algorithm that, given a linear program $\min\{c^\top x : A x = b,\ x \ge 0\}$ in standard equality form with rational data, decides whether it is feasible and whether it is bounded and, if it has an optimum, returns an optimal vertex of its feasible region (which, lying in the nonnegative orthant, has vertices whenever it is nonempty), in time polynomial in the [encoding size](encoding-size-of-a-linear-program.md) of the input. The feasibility part is [linear programming is in P](../../../../TheoryOfComputation/polynomial-time-problems/linear-programming-feasibility/lp-in-p.md); this page adds optimization, which lexicographic ranking and PCTL model checking use. The first such algorithm was Khachiyan's ellipsoid method (1979); interior-point methods, starting with Karmarkar's algorithm (1984), give others, for example Ye's potential-reduction algorithm with $O(\sqrt{n}\,L)$ iterations.

## Expansion

- Define, for $x\in\mathbb R^n$ with $Ax=b$ and $x>0$ and $s\in\mathbb R^n$ with $s>0$ and $A^\top y+s=c$ for some $y$, the *potential* $G(x,s)=q\ln(x^\top s)-\sum_{j=1}^n\ln(x_js_j)$ with $q=n+\sqrt n$ (Goemans, 1994, Section 13.1, Definition 9 and the choice of $q$, pp. LP-27–LP-28).
- Prove that if such a pair satisfies $G(x,s)\le-k\sqrt n\,L$ for a constant $k$, then $x^\top s\le e^{-kL}$ (Goemans, 1994, Section 13.1, Lemma 21 and its proof, pp. LP-28–LP-29).
- Prove that, in the affinely scaled space where the current pair is $(e,s')$, a primal step of Ye's algorithm, made when the projected gradient $d$ satisfies $\|d\|\ge0.4$, gives a pair $(\tilde x,s')$ with $\tilde x>0$ and $G(\tilde x,s')\le G(e,s')-\tfrac{7}{120}$, and a dual step, made when $\|d\|<0.4$, gives a pair $(e,\tilde s)$ with $G(e,\tilde s)\le G(e,s')-\tfrac16$ (Goemans, 1994, Section 14, Claim 23 and Propositions 24 and 25, pp. LP-31–LP-32; Section 15, their proofs with Lemma 26, pp. LP-33–LP-35).
- Prove that the dual step keeps $\tilde s>0$ (stated without proof in Goemans, 1994, Section 14, p. LP-32).
- Prove that affine scaling leaves every product $x_js_j$, and hence $G$, unchanged (stated without proof in Goemans, 1994, Section 13.1, Equation (3), p. LP-27, and p. LP-29).
- Prove that the pair obtained by a primal or a dual step, mapped back to the original space, is such a pair $(\tilde x,\tilde s)$ with $G(\tilde x,\tilde s)\le G(x,s)-\tfrac{7}{120}$ (stated without proof in Goemans, 1994, Section 14, p. LP-30).
- Prove that, for a constant $k\ge0$, starting from such a pair with $G(x^0,s^0)=O(\sqrt n\,L)$, $O(\sqrt n\,L)$ of these steps reach such a pair with $x^\top s\le2^{-kL}$ (Goemans, 1994, Section 14, p. LP-32).
- In forward Gaussian elimination on $A$, suppose the first $i-1$ pivots are nonzero. Let $R,C$ be the ordered lists of their original row and column indices. For a remaining row $j$ and column $k$ (also in original indices), prove that the trailing entry before pivot $i$ is $\det A[R\mathbin{\|}j,C\mathbin{\|}k]/\det A[R,C]$, where $\mathbin{\|}$ appends an index. Use the pivot order in both minors, not increasing index order, and set the empty determinant to $1$ (Goemans, 1994, Section 16, Theorem 27 and its proof, pp. LP-35–LP-36).
- Prove that all numbers occurring during Gaussian elimination on the data of the linear program require only $O(L)$ bits (stated without proof in Goemans, 1994, Section 16, p. LP-36).

## Depends on

- [Encoding size of a linear program](encoding-size-of-a-linear-program.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Linear programming is in P (Khachiyan)](../../../../TheoryOfComputation/polynomial-time-problems/linear-programming-feasibility/lp-in-p.md)
- [The measure L exceeds the encoding size by at most a constant](the-measure-l-is-at-most-the-encoding-size.md)
- [Near-optimal points round to optimal vertices](near-optimal-points-round-to-optimal-vertices.md)

## Sources

- M. X. Goemans, *Linear Programming*, lecture notes for 18.415/6.854 Advanced Algorithms, MIT, October 1994, <https://www.cs.cmu.edu/afs/cs/user/glmiller/public/Scientific-Computing/F-11/RelatedWork/Goemans-LP-notes.pdf>, Section 13 (polynomial-time algorithms: Khachiyan's ellipsoid method and interior-point methods), Section 13.1 (the potential function and Lemma 21), Sections 14–15 (Ye's interior-point algorithm and its analysis) and Section 16 (bit complexity, Theorem 27).
