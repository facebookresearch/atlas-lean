# Lyndon–Schützenberger theorem

If a product of a power of one word and a power of another equals a power of a third word, with all exponents at least two, then all three words are powers of a common word.

**Theorem (Lyndon and Schützenberger, 1962).** Let $x, y, z$ be nonempty words over an alphabet $\Sigma$ and let $m, n, p \ge 2$ be integers. If $x^m y^n = z^p$ in the free monoid $\Sigma^{\ast}$, then there is a word $t$ with $x, y, z \in t^{+}$. The same conclusion holds in a free group $F$: if $x, y, z \in F$ and $x^m y^n = z^p$ with $m, n, p \ge 2$, then $x$, $y$ and $z$ are powers of a common element of $F$ (here the trivial element is allowed, and the conclusion is that $x, y, z$ lie in a common cyclic subgroup).

## Expansion

Free monoid. Reversing all words turns $x^m y^n = z^p$ into $(y^{R})^n (x^{R})^m = (z^{R})^p$, so by symmetry assume $|x^m| \ge |y^n|$; then $|x^m| \ge |z^p|/2 \ge |z|$ because $p \ge 2$. The word $x^m$ is a prefix of $z^p$, so it has the two periods $|x|$ and $|z|$. *Case 1:* $|x^m| \ge |x| + |z| - \gcd(|x|, |z|)$. The Fine–Wilf lemma gives the period $g = \gcd(|x|, |z|)$ to $x^m$; as $g$ divides $|x|$ and $|z|$ and $z$ is a prefix of $x^m$, both $x$ and $z$ are powers of the prefix $t$ of length $g$. Cancelling the prefix $x^m$ on the left of $z^p$ shows that $y^n$ is a power of $t$; since a word and its powers have the same primitive root, $y$, $x$ and $z$ are all powers of the primitive root of $t$. (For $x = y = a$, $z = aa$ and $m = n = p = 2$ one has $|x^m| = 2 = |x| + |z| - \gcd(|x|, |z|)$, so this case applies; a bound of the form $|x^m| \ge |x| + |z|$ would not.) *Case 2:* $|z| \le |x^m| < |x| + |z| - \gcd(|x|, |z|)$. Since $m \ge 2$ this forces $|x| < |z|$, and the Fine–Wilf lemma no longer applies directly; this range needs a separate combinatorial argument. We record this as the case-2 lemma below rather than reproduce it.

Free group. Write elements as reduced words. The source proves the free-group statement directly, by conjugating to reduce to the case where the relevant elements are cyclically reduced and then analysing the cancellation in the product $x^m y^n$; it is not a consequence of the free-monoid argument applied to arbitrary signed words. Note that in a group $y^n = x^{-m} z^p$, with the inverse on the left.

Key unstated prerequisites needed before this node is ready for formalization:

- The Fine–Wilf periodicity lemma for two periods $q, r$ of a word of length at least $q + r - \gcd(q, r)$.
- Uniqueness of primitive roots: $u^k = v^l$ with $k, l \ge 1$ implies that $u$ and $v$ have the same primitive root.
- The case-2 lemma: if $x^m y^n = z^p$ with $m, n, p \ge 2$, $|x^m| \ge |y^n|$ and $|z| \le |x^m| < |x| + |z| - \gcd(|x|, |z|)$, then $x$ and $z$ commute.
- Cyclic reduction and the cancellation analysis of products of powers in a free group, as carried out in the source.

## Depends on

- [Commuting words are powers of a common word](../../../decision-procedures/word-equations-with-length/commuting-words-are-powers-of-a-common-word.md)
- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Unique primitive root of a word](../../../decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)

## Proof depends on

- [Commuting words are powers of a common word](../../../decision-procedures/word-equations-with-length/commuting-words-are-powers-of-a-common-word.md)
- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Unique primitive root of a word](../../../decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)
- [Periodicity lemma of Fine and Wilf](../../../decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)

## Sources

- R. C. Lyndon and M. P. Schützenberger, "The equation $a^M = b^N c^P$ in a free group", *Michigan Mathematical Journal* 9 (1962), 289–298, [https://doi.org/10.1307/mmj/1028998766](https://doi.org/10.1307/mmj/1028998766) (main theorem).
