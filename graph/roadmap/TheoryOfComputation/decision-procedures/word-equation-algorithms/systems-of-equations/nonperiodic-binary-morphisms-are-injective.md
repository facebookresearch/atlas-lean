# Nonperiodic morphisms of a binary alphabet are injective

A morphism of the free monoid on two letters is injective as soon as the images of the two letters do not commute.

Let $a \neq b$ be letters, let $\Sigma$ be an alphabet, and let $\beta : \{a, b\}^* \to \Sigma^*$ be a morphism, that is, $\beta(UV) = \beta(U)\, \beta(V)$ for all $U, V \in \{a, b\}^*$. If $\beta(ab) \neq \beta(ba)$, then $\beta$ is injective: for all $U, V \in \{a, b\}^*$, $\beta(U) = \beta(V)$ implies $U = V$.

## Depends on

None.

## Proof depends on

- [Length-directed Levi's lemma](../../string-constraints-and-word-equations/levi-of-le.md)
- [Commuting words are powers of a common word](../../word-equations-with-length/commuting-words-are-powers-of-a-common-word.md)

## Expansion

In Saarela's terms $\beta$ is $\{a, b\}$-nonperiodic: $\beta(xy) \neq \beta(yx)$ for some letters $x, y \in \{a, b\}$, which for two letters says exactly $\beta(ab) \neq \beta(ba)$. Day, Ganesh, Grewal, Konefal and Manea state the contrapositive for nonempty words, as a consequence of the defect theorem: if $U \neq V$ are nonempty words over $\{a, b\}$ with $\beta(U) = \beta(V)$, then $\beta(a)$ and $\beta(b)$ are powers of one word, so they commute. Empty words add nothing: if $\beta(a) = \varepsilon$, then $\beta(ab) = \beta(b) = \beta(ba)$, so $\beta(a)$ and, likewise, $\beta(b)$ are nonempty, and then $\beta(W) \neq \varepsilon$ for every nonempty $W$.

A direct proof, written out here, by strong induction on $|\beta(a)| + |\beta(b)|$. Suppose $\beta(U) = \beta(V)$ with $U \neq V$. Cancelling the longest common prefix of $U$ and $V$ keeps both properties; as $\beta$ maps no nonempty word to $\varepsilon$, neither word is then empty, so they begin with different letters, say $U = aU'$ and $V = bV'$ (otherwise exchange $U$ and $V$). With $x = \beta(a)$ and $y = \beta(b)$ this gives $x\, \beta(U') = y\, \beta(V')$. If $|x| = |y|$, then $x = y$ by Levi's lemma and $xy = yx$, which is excluded. Suppose $|x| < |y|$; the case $|y| < |x|$ is the same with $a$ and $b$ exchanged. Levi's lemma gives $y = xz$ with $z$ nonempty. Let $\beta'$ be the morphism with $\beta'(a) = x$ and $\beta'(b) = z$, and $\psi$ the morphism of $\{a, b\}^*$ with $\psi(a) = a$ and $\psi(b) = ab$, so that $\beta = \beta' \circ \psi$. The morphism $\psi$ is injective: it maps no nonempty word to $\varepsilon$, and $\psi(W)$ ends with $b$ exactly when $W$ does, so the last letter of $W$ and, by induction on length, $W$ itself can be read off $\psi(W)$. Hence $\psi(U) \neq \psi(V)$ while $\beta'(\psi(U)) = \beta'(\psi(V))$. If $xz = zx$, then $x$ and $z$ are powers of a common word, hence so is $y = xz$, and $xy = yx$, which is excluded; so $\beta'(ab) \neq \beta'(ba)$. As $|\beta'(a)| + |\beta'(b)| = |x| + |z| < |x| + |y|$, the induction hypothesis makes $\beta'$ injective, a contradiction. The cited sources derive the statement from the defect theorem instead.

## Sources

- Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations", ICALP 2020, LIPIcs 168, Article 140 (2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.140, Theorem 1, item 4 (Section 2), among folklore results, with the definition of an $L$-nonperiodic morphism before it; Lemma 15 (Section 5) uses it in the form "an $\{a, b\}$-nonperiodic (and therefore injective) morphism"
- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, https://doi.org/10.1007/s00224-023-10154-8, Section 2, Lemma 1 (for nonempty words, citing M. Lothaire, *Combinatorics on Words*, Theorem 1.2.5 and Corollary 1.2.6)
