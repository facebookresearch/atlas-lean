# EDT0L subset of a monoid with involution

Let $A$ be a finite alphabet, $M$ a monoid, $\pi:A^*\to M$ a monoid homomorphism and $b_A:A\to A$, $b_M:M\to M$ two maps. For a map $b$ on letters, write $\overline{a_1\cdots a_n}^{\,b}=b(a_n)\cdots b(a_1)$, with the empty word fixed.

A subset $L\subseteq M$ is **involutively EDT0L** for these data if and only if all the following conditions hold:

- The map $\pi$ is surjective, both $b_A$ and $b_M$ square to the identity, and $\pi(\overline{w}^{\,b_A})=b_M(\pi(w))$ for every $w\in A^*$.
- There is an [EDT0L presentation of $L$ over $M$](edt0l-subset.md) whose finite extended alphabet $C$ carries an involution $b_C$ extending $b_A$ on the embedded letters. Every transition label $h:C^*\to C^*$ fixes the terminal letters and satisfies $h(\overline{u}^{\,b_C})=\overline{h(u)}^{\,b_C}$ for all $u\in C^*$.

In that same presentation, every [accepting composite](edt0l-language.md) $\varphi$ sends the single start letter $\#$ to a terminal word, and $L$ consists of exactly the values $\pi(\varphi(\#))$. Neither the start letter nor the elements of $L$ are required to be fixed by the involutions.

## Sources

- [V. Diekert, A. Jeż, M. Kufleitner and A. Thumm, *Solutions of Word Equations over Partially Commutative Structures*, arXiv:1603.02966v4 (2026), §2.4.4, Definition 3 (monoids with involution)](https://arxiv.org/abs/1603.02966v4).
