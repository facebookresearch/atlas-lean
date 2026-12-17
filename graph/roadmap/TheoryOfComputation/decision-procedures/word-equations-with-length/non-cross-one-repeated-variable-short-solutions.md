# Short solutions of non-cross equations with one repeated variable

A satisfiable equation $x u_1 x \cdots u_k x = \beta' v_0 x v_1 \cdots x v_k \beta''$, with constant words $u_i, v_i$ and regular, variable-disjoint patterns $\beta', \beta''$ free of $x$, has a solution of length polynomial in the length of the equation.

Let $\Sigma$ be an alphabet of constants, $X$ a set of variables and $x \in X$. Consider the word equations $\alpha = \beta$ with

$$\alpha = x\, u_1\, x\, u_2 \cdots x\, u_k\, x, \qquad \beta = \beta'\, v_0\, x\, v_1\, x \cdots x\, v_k\, \beta'',$$

where $k \ge 1$, $u_1, \dots, u_k, v_0, \dots, v_k \in \Sigma^*$, and $\beta', \beta'' \in (\Sigma \cup X)^*$ are regular patterns (each variable occurs at most once in each of them) in which $x$ does not occur and which have no variable in common. So $x$ occurs $k + 1$ times in $\alpha$ and $k$ times in $\beta$, and every other variable occurs once in $\alpha\beta$. Solutions map variables to possibly empty words over $\Sigma$, and the length of a solution $h$ is $|h(\alpha)|$. There is a polynomial $P$ such that every equation of this form that has a solution has a solution of length at most $P(|\alpha\beta|)$; that is, its minimal solutions have length at most $P(|\alpha\beta|)$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [The conjugacy equation in a free monoid](../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/append-eq-append-iff-conjugate.md)
- [Unique primitive root of a word](../word-equation-algorithms/systems-of-equations/unique-primitive-root.md)
- [Periodicity lemma of Fine and Wilf](../word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)

## Proof outline

The source proves the bound completely when $\beta' = y$ and $\beta'' = z$ are single variables, and states that the general case is a straightforward adaptation. Its steps for that case are as follows. Let $g$ be a minimal solution with $|g(x)| > |\alpha\beta|$. A bound on $|g(x)|$ bounds the whole solution, since comparing the lengths of the two sides bounds $|g(y)|$ and $|g(z)|$.

1. Suppose that, in $g(\alpha) = g(\beta)$, some $u_i$ ends inside some $v_j$, at $\ell$ letters after the start of $v_j$ with $0 \le \ell < |v_j|$. Then $g(x)$ has the period $|v_j| - \ell$ and so has the form $(st)^p s$, where $st$ is the suffix of $v_j$ of length $|v_j| - \ell$ and $s$ is a prefix of $st$. For large $p$, replacing $g(x)$ by $(st)^{p-1} s$ gives another solution, contradicting minimality. The case in which some $u_i$ begins inside some $v_j$ is symmetric.
2. Otherwise all occurrences of $g(x)$ overlap, and the solutions correspond to the solutions of the system $x = x_0 v_0 x_1 = x_1 u_1 x_2 = x_2 v_1 x_3 = \cdots = x_{2k} v_k x_{2k+1}$, where $x_0$ stands for $y$ and $x_{2k+1}$ for $z$. The lengths of the values of two unknowns $x_i, x_j$ with $i \equiv j \pmod 2$ differ by at most $|\alpha\beta|$. Writing the values of the even-indexed unknowns as a common prefix followed by short words, and those of the odd-indexed unknowns as short words followed by a common suffix, the source reduces the system to systems of the form $A_1 x = y B_1,\ A_2 A_1 x = y B_1 B_2,\ \dots,\ A_m \cdots A_1 x = y B_1 \cdots B_m$ with short constant words $A_i, B_i$.
3. Such a system, with the value of $y$ longer than $2|A_m \cdots A_1|$, is analysed by factoring out the first equation: $x = w B_1$ and $y = A_1 w$, and every further equation becomes a conjugacy equation $A_i \cdots A_2\, w = w\, B_2 \cdots B_i$ in the one unknown word $w$. By the solution of the conjugacy equation, taken with a primitive root, $w = (r_i t_i)^{p_i} r_i$ with $r_i t_i$ primitive, $A_i \cdots A_2 = (r_i t_i)^{q_i}$ and $B_2 \cdots B_i = (t_i r_i)^{q_i}$. Since $w$ is long, the periodicity lemma of Fine and Wilf forces all the primitive words $r_i t_i$ to coincide (the source's Lemma 14).
4. With a common primitive period of length at most $|\alpha\beta|$, a long value contains many repetitions of it, and removing one of them again gives a shorter solution; so minimal solutions have polynomial length.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 5, the discussion following Theorem 22 (the equations above, and the first step of the proof: such equations have minimal solutions of polynomial length). The proof is in the appendix of the preprint arXiv:1702.07922v2, proof of Theorem 11, for $\beta' = y$ and $\beta'' = z$, with its Lemma 12 (Fine and Wilf), Lemma 13 (conjugacy equation), Lemma 14 (the system $A_i \cdots A_1 x = y B_1 \cdots B_i$) and its Claim on the lengths of the unknowns.
