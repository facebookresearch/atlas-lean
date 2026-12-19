# Existence of p-stable factorizations

For a primitive word $p$, every word $w$ has a $p$-stable factorization: a factorization $w = u_0\, p^{\alpha_1}\, u_1 \cdots p^{\alpha_k}\, u_k$ satisfying conditions 1–3 below, which define the $p$-stable normal form apart from minimality; such a factorization with the least $k$ is that normal form.

Let $A$ be an alphabet, $p \in A^+$ a primitive word and $w \in A^*$ a word. There are a natural number $k \ge 0$, words $u_0, \dots, u_k \in A^*$ and natural numbers $\alpha_1, \dots, \alpha_k$ such that

1. $w = u_0\, p^{\alpha_1}\, u_1 \cdots p^{\alpha_k}\, u_k$;
2. $k = 0$ if and only if $p^2$ is not a factor of $w$;
3. if $k \ge 1$, then $u_0 \in A^* p \setminus A^* p^2 A^*$, $u_i \in (A^* p \cap p A^*) \setminus A^* p^2 A^*$ for $1 \le i < k$, and $u_k \in p A^* \setminus A^* p^2 A^*$.

Here $A^*$ is the set of finite words over $A$, the empty word included, and $A^+$ the set of nonempty ones; $p^0$ is the empty word, so an exponent $\alpha_i$ may be $0$; and a factor of $w$ is a word $y$ with $w = x y z$ for some words $x, z \in A^*$. In condition 3, $A^* p$ and $p A^*$ are the sets of words that end, respectively begin, with $p$, $A^* p^2 A^*$ is the set of words having $p^2$ as a factor, and $\cap$ and $\setminus$ are intersection and set difference. When $k = 0$, condition 1 says $w = u_0$, and condition 3 is vacuous.

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Sources

- Volker Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report Nr. 1998/02, Fakultät Informatik, Universität Stuttgart (1998), https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content, Definition 2.6 (Section 2.3, "Stable normal forms"), which defines the $p$-stable normal form of every word $w \in A^*$ as a shortest sequence satisfying conditions 1–3, and Problem 2.1, which asks for a greedy algorithm computing it
- Volker Diekert, "Makanin's Algorithm", Chapter 12 of M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002), 387–442, https://doi.org/10.1017/CBO9781107326019.013, the definition in Section 12.1.5 ("Stable normal forms") and Problem 12.2.1, as numbered in the authors' copy of the chapter, http://www-igm.univ-mlv.fr/~berstel/Lothaire/ChapitresACW/C12.ps
