# Growth function of a free group with respect to a free basis

Let $F$ be a free group of finite rank $n\ge2$ and let $S$ be a free basis. Then for every $r\in\mathbb{N}$

$$
\beta_{F,S}(r)=1+2n\sum_{j=0}^{r-1}(2n-1)^j=1+\frac{n}{n-1}\bigl((2n-1)^r-1\bigr),
$$

and the exponential growth rate $\lim_{r\to\infty}\beta_{F,S}(r)^{1/r}$ equals $2n-1$. For $n=1$, $\beta_{\mathbb{Z},\{1\}}(r)=2r+1$ and the rate is $1=2n-1$. Non-abelian free groups of finite rank have exponential growth.

## Expansion

Statement prerequisites:

- [Groups of exponential growth](../../branch-and-thompson-groups/amenability-and-growth-of-branch-groups/has-exponential-growth.md), for exponential growth
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md), for the nonabelian condition

- [Growth function of a generating family](../../growth-of-groups/growth.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)

Proof prerequisites:

- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Growth functions of two generating families dominate each other](../generators-and-growth-functions/growth-le-growth-mul.md), to pass from a free basis to every finite generating family

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Example 5.1.2, Example 5.2.7 and Example 5.4.2.
