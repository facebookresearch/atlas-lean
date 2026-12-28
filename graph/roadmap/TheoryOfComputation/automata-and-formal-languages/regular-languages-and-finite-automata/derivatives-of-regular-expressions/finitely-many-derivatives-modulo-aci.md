# A regular expression has finitely many derivatives modulo ACI

Let $\Sigma$ be an alphabet with decidable equality, not necessarily finite. On regular expressions
use [ACI equivalence](aciequiv.md) $\sim$, the least congruence for sum, concatenation and star
that makes sum associative, commutative and idempotent. Extend the
[Brzozowski derivative](brzozowski-derivatives.md) to words by $\partial_\varepsilon r = r$
and $\partial_{wa} r = \partial_a(\partial_w r)$ for a word $w$ and letter $a$.

For every regular expression $r$ over $\Sigma$, the set of derivative classes

$$
D(r) = \{[\partial_w r]_\sim : w \in \Sigma^*\}
$$

is finite (Brzozowski). In contrast, for each letter $a$, the expressions
$\partial_{a^n}(a^*)$ for $n = 0, 1, 2, \ldots$ are pairwise distinct before taking classes.

Write $L(s)$ for the language of $s$. If $s \sim t$, then $L(s) = L(t)$ and
$\partial_a s \sim \partial_a t$ for every letter $a$. There is a deterministic automaton
recognizing $L(r)$ with state set $D(r)$, initial state $[r]_\sim$ and transitions
$[s]_\sim \xrightarrow{a} [\partial_a s]_\sim$. It accepts at $[s]_\sim$ exactly when
$\mathrm{matchEpsilon}(s)$ is true, that is, when $\varepsilon \in L(s)$.

For every regular expression $s$ over $\Sigma$, $L(r) = L(s)$ if and only if
$\mathrm{matchEpsilon}(\partial_w r) = \mathrm{matchEpsilon}(\partial_w s)$ for every
word $w$ of length strictly less than $|D(r)|\,|D(s)|$. This comparison of the two automata
tests only finitely many words when $\Sigma$ is finite, but not necessarily when it is infinite.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", *Interactive Theorem Proving (ITP 2014)*, Lecture Notes in Computer Science 8558, Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>: Section 4.1, the definition of ACI equivalence, the finiteness theorem $\mathit{finite}\,\{[\mathrm{fold\ der}\ w\ r]_\sim \mid w \in (\Sigma\, r)^*\}$, the preservation properties and the interpretation $D_\sim$, with the example of $a^*$ and Figure 1.
