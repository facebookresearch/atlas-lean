# The function $\gamma_t$ is invariant under KRS

Fix an integer $t\ge 1$. For a sequence of integers $(s_1,\dots,s_u)$ let

$$\gamma_t(s_1,\dots,s_u)=\sum_{i=1}^u \max(s_i-t+1,0).$$

Let $r=r_1,\dots,r_k$ be a sequence of integers and let $\mathrm{Ins}(r)$ be the standard tableau determined by the iterated insertions of $r_1,\dots,r_k$; write $\gamma_t(\mathrm{Ins}(r))$ for the value of $\gamma_t$ on its shape. An inc-decomposition of $r$ is a partition $(U_1,\dots,U_s)$ of $\{1,\dots,k\}$ with $|U_1|\ge\dots\ge|U_s|$ whose associated subsequences of $r$ are [increasing](../../../../Combinatorics/partially-ordered-sets/erd-s-szekeres-theorem/is-incr-subseq.md); its shape is $(|U_1|,\dots,|U_s|)$. Set

$$\hat\gamma_t(r)=\max\{\gamma_t(\lambda): r\text{ has an inc-decomposition of shape }\lambda\}.$$

Then

$$\hat\gamma_t(r)=\gamma_t(\mathrm{Ins}(r)).$$

## Depends on

- [Increasing subsequence](../../../../Combinatorics/partially-ordered-sets/erd-s-szekeres-theorem/is-incr-subseq.md)

## Proof depends on

None.

## Expansion

- Define the insertion of an integer into a tableau and the standard tableau $\mathrm{Ins}(r)$ obtained by inserting $r_1,\dots,r_k$ in turn (Bruns–Conca, §4).
- Prove that for each shape $\lambda$ and each integer $u\ge 1$, $\gamma_t(\lambda)\ge u$ if and only if $\alpha_k(\lambda)\ge(t-1)k+u$ for some $k$ with $1\le k\le t$, where $\alpha_k(\lambda)=\sum_{i\le k}\lambda_i$ (Bruns–Conca, Lemma 4.12).
- Prove Greene's theorem: for every $k\ge1$, the largest total size of $k$ disjoint increasing subsequences of $r$ is $\lambda_1+\dots+\lambda_k$, where $\lambda$ is the shape of $\mathrm{Ins}(r)$ (used without proof in Bruns–Conca, §4, after Theorem 4.11, citing Greene's theorem).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §4, Theorem 4.11. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
