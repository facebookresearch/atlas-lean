# Removing the system's Boolean variables from single-sided future games

Let $D$ be an infinite data domain and let $\varphi$ be a formula of the fragment $\mathrm{LRV}[\top,\approx,\rightarrow]$ of [the logic of repeating values](logic-of-repeating-values-and-its-games.md), with the following variables: data variables $v_1,\dots,v_n$ with $n\ge2$ and Boolean variables $q_1,\dots,q_m$ with $m\ge1$, all of the system, and finitely many Boolean variables of the environment. One can compute from $\varphi$ a formula $\varphi^\flat$ of the same fragment, whose variables are $v_1,\dots,v_n$ and the Boolean variables of the environment only, such that the system has a winning strategy over $D$ for $\varphi^\flat$ if and only if it has one for $\varphi$.

In the game for $\varphi^\flat$ a block of $m+2$ rounds stands for one round of the game for $\varphi$. The formula makes the system play blocks of the following form, with one value $\sharp\in D$ for all blocks.

- In the first round of the block all $v_i$ have the value $\sharp$. The Boolean variables of the environment count in this round only; their values in the other rounds are ignored.
- For $1\le j\le m$, in the round $j$ after the first one, $v_2,\dots,v_n$ have the value $\sharp$. If $q_j$ is true, $v_1$ has the value that it has in the last round of the block; otherwise it has the value $\sharp$.
- In the last round the $v_i$ have the values of the round of the game for $\varphi$, and all of them are different from $\sharp$.

Local tests express this form. An obligation is evaluated in the last round of a block. The other rounds do not change it, since the values there are $\sharp$ or are repeated at the end of the same block. The statement is about future equality obligations with the guard $\top$; nothing is claimed for other obligations.

## Depends on

- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)

## Proof depends on

- An infinite set $D$ contains the terms of an injective sequence (Mathlib, `Infinite.natEmbedding`), so there is an injective map from $D$ to $D$ without a given value $\sharp$ in its image.

## Expansion

Compare the encoding with the block encoding in Section 4.2 of the cited article, which removes Boolean variables in games with a data variable of the environment.

## Sources

- D. Figueira, A. Majumdar and M. Praveen, *Playing with Repetitions in Data Words Using Energy Games*, Logical Methods in Computer Science 16(3), 2020, paper 1, [doi:10.23638/LMCS-16(3:1)2020](https://doi.org/10.23638/LMCS-16(3:1)2020); in [arXiv:1802.07435v7](https://arxiv.org/abs/1802.07435v7), Section 4.2, pp. 1:11–1:12, and the last step of the reduction for Theorem 6.1, p. 1:27: background. The encoding given here and its proof are derived here.
