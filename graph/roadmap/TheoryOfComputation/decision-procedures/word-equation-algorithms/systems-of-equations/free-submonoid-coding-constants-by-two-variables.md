# A free submonoid that codes constants by two variables

Under every nonperiodic morphism, the words $C_0, \dots, C_{k-1}$ over two letters map into the basis of the free monoid of words that begin and end with the image of a fixed word $B$, and this monoid contains every word that commutes with one of its nonempty elements.

Let $k \ge 1$ and let $a \neq b$ be letters. Define

$$
A_i = a^i\, b^2\, a^{k - i + 1} \quad (0 \le i \le k + 1), \qquad B = A_k^2\, A_{k+1}^2\, A_k^2, \qquad C_i = B A_i B \quad (0 \le i \le k - 1) .
$$

Let $\Sigma$ be an alphabet, let $\beta : \{a, b\}^* \to \Sigma^*$ be a morphism with $\beta(ab) \neq \beta(ba)$, and let

$$
M = \big( \beta(B)\, \Sigma^* \cap \Sigma^*\, \beta(B) \big) \cup \{\varepsilon\} ,
$$

the set of words that begin and end with $\beta(B)$, together with the empty word. A submonoid $N$ of $\Sigma^*$ is free if there is a set $D \subseteq N \setminus \{\varepsilon\}$, a basis of $N$, such that every element of $N$ is a product $d_1 \cdots d_s$ ($s \ge 0$) of elements of $D$ and this sequence $(d_1, \dots, d_s)$ is unique. Then:

1. $M$ is a submonoid of $\Sigma^*$, and it is free;
2. $\beta(C_0), \dots, \beta(C_{k-1})$ belong to every basis of $M$;
3. if $U \in M \setminus \{\varepsilon\}$, $V \in \Sigma^*$ and $UV = VU$, then $V \in M$.

## Depends on

- [Is Free Submonoid](../is-free-submonoid.md)
- [Is Submonoid Basis](../is-submonoid-basis.md)

## Proof depends on

- [Nonperiodic images of the constant-coding blocks are primitive](primitive-images-of-constant-coding-blocks.md)
- [Nonperiodic morphisms of a binary alphabet are injective](nonperiodic-binary-morphisms-are-injective.md)
- [Stable submonoids of a free monoid are free](free-submonoids-and-stability.md)
- [Commuting words are powers of a common word](../../word-equations-with-length/commuting-words-are-powers-of-a-common-word.md)
- [Unique primitive root of a word](unique-primitive-root.md)
- [Nontrivial rotations move a primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/rotate-ne-of-is-primitive-word.md)

## Expansion

By the page on the constant-coding blocks, $\beta(B)$ and every $\beta(A_j)$ are primitive, so in particular nonempty. A word $P$ occurs in $P^2$ at a position $r$ with $0 < r < |P|$ exactly when $P$ equals its rotation by $r$, which a primitive $P$ does not.

1. A product of two words that begin and end with $\beta(B)$ begins and ends with $\beta(B)$, so $M$ is a submonoid. It is stable: let $U, VW, UV, W \in M$. If $V = \varepsilon$, then $V \in M$. If $|V| \ge |\beta(B)|$, then $VW$ and $UV$ are nonempty, so $V$ begins with $\beta(B)$, as $VW$ does, and ends with $\beta(B)$, as $UV$ does; so $V \in M$. If $0 < |V| < |\beta(B)|$, then $VW \neq \varepsilon$, and $U \neq \varepsilon$, since otherwise $V = UV$ would be a nonempty element of $M$ shorter than $\beta(B)$. Write $U = X \beta(B)$, $VW = \beta(B) Z$ and $UV = Y \beta(B)$; then $UVW = X \beta(B)^2 Z$ and $|X| < |Y| = |X| + |V| < |X| + |\beta(B)|$, so $\beta(B)$ occurs in $\beta(B)^2$ at the position $|V|$, against its primitivity. So $M$ is free by the characterisation of free submonoids by stability. As remarked there, a free submonoid has exactly one basis, so item 2 is Saarela's statement that the $\beta(C_i)$ are in the basis of $M$.
2. Each $C_i$ begins and ends with $B$, so $\beta(C_i) \in M \setminus \{\varepsilon\}$. Every $A_j$ has $k + 1$ letters $a$ and two letters $b$, so all $\beta(A_j)$ have the same length $l \ge 1$, and $\beta(C_i)$ is the product of the thirteen blocks $\beta(A_k)^2\, \beta(A_{k+1})^2\, \beta(A_k)^2\, \beta(A_i)\, \beta(A_k)^2\, \beta(A_{k+1})^2\, \beta(A_k)^2$ of length $l$. Suppose $\beta(C_i) = PQ$ with $P, Q \in M \setminus \{\varepsilon\}$. As $P$ ends and $Q$ begins with $\beta(B)$, $\beta(C_i)$ has the factor $\beta(B)^2$, and hence the factor $\beta(A_k)^4$, say $\beta(C_i) = U \beta(A_k)^4 V$. If $l$ divides $|U|$, four consecutive blocks equal $\beta(A_k)$; every four consecutive blocks include a block $\beta(A_{k+1})$ or $\beta(A_i)$, so $\beta(A_{k+1}) = \beta(A_k)$ or $\beta(A_i) = \beta(A_k)$, while $A_{k+1} \neq A_k$ and $A_i \neq A_k$ (as $i < k$), against the injectivity of $\beta$. Otherwise $|U| = ql + r$ with $0 < r < l$, and the four copies of $\beta(A_k)$ in this factor occur at the position $r$ in the products of the consecutive blocks numbered $(q + 1, q + 2), \dots, (q + 4, q + 5)$. The pairs of consecutive blocks that are both $\beta(A_k)$ are those numbered $(1, 2)$, $(5, 6)$, $(8, 9)$ and $(12, 13)$, and each run of five consecutive blocks contains one of them, so $\beta(A_k)$ occurs in $\beta(A_k)^2$ at the position $r$, against its primitivity. So $\beta(C_i)$ is not a product of two nonempty elements of $M$. Its factorisation $d_1 \cdots d_s$ over any basis of $M$ has $s \ge 1$, as $\beta(C_i) \neq \varepsilon$, and $s \ge 2$ would write it as the product of the nonempty elements $d_1$ and $d_2 \cdots d_s$ of $M$; so $s = 1$ and $\beta(C_i)$ belongs to that basis.
3. If $V = \varepsilon$, then $V \in M$. If $|V| \ge |\beta(B)|$, then $V$ begins with $\beta(B)$, as $VU = UV$ does, and ends with $\beta(B)$, as $UV = VU$ does; so $V \in M$. If $0 < |V| < |\beta(B)|$, then $U$ and $V$ are powers of a common nonempty word, hence of its primitive root $R$, with $|R| \le |V| < |\beta(B)|$. As $\beta(B)$ is a prefix of $U \in R^+$, $\beta(B) = R^j R'$ with $j \ge 1$ and $R'$ a proper prefix of $R$, and $R' \neq \varepsilon$, as $\beta(B)$ is primitive. Write $R = R' S$. The word $R$ is a suffix of $U$, as is $\beta(B)$, which is longer, so $R$ is the suffix of length $|R|$ of $R^j R'$, namely $S R'$. Thus $R$ equals its rotation by $|R'|$, where $0 < |R'| < |R|$, against the primitivity of $R$.

## Sources

- Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations", ICALP 2020, LIPIcs 168, Article 140 (2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.140, Lemma 15, items 2–4, and their proofs (Section 5, "Noncommuting satisfiability"), with Theorem 1 and Theorem 2 (Section 2)
