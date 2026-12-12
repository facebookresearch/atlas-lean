# A regular expression has finitely many derivatives modulo ACI

Let $\sim$ be [ACI equivalence](aciequiv.md), the least congruence on regular expressions that makes $+$ associative, commutative and idempotent:
$r + (s + t) \sim (r + s) + t$, $r + s \sim s + r$ and $r + r \sim r$, closed under reflexivity, symmetry, transitivity, $+$, $\cdot$ and $^*$. Extend the [derivative](brzozowski-derivatives.md) by a letter to words by $\partial_\varepsilon s = s$ and $\partial_{wa} s = \partial_a(\partial_w s)$, and let $D(s) = \{[\partial_w s]_\sim : w \in \Sigma^*\}$ be the set of the $\sim$-classes of the derivatives of $s$ by words. Let $r$ be a regular expression over an alphabet $\Sigma$ with decidable equality, finite or not. Then:

- the set $D(r)$ is finite (Brzozowski);
- $\sim$-equivalent expressions have the same language, and $s \sim t$ implies $\partial_a s \sim \partial_a t$ for every letter $a$;
- there is a deterministic automaton over $\Sigma$ whose states are the elements of $D(r)$, with initial state $[r]_\sim$, a transition from $[s]_\sim$ to $[\partial_a s]_\sim$ on each letter $a$, and accepting states the classes $[s]_\sim$ with $\mathrm{matchEpsilon}(s)$, that is, whose language contains the empty word; it accepts exactly the language $L(r)$;
- for every letter $a$, the derivatives $\partial_{a^n}(a^*)$ for $n \in \mathbb{N}$ are pairwise distinct regular expressions;
- for every regular expression $s$, $L(r) = L(s)$ exactly when $\mathrm{matchEpsilon}(\partial_w r) = \mathrm{matchEpsilon}(\partial_w s)$ for every word $w$ of length less than $|D(r)| \cdot |D(s)|$, the product of the numbers of states of the two automata. Over a finite alphabet these words are finitely many; over an infinite one they need not be.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", *Interactive Theorem Proving (ITP 2014)*, Lecture Notes in Computer Science 8558, Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>: Section 4.1, the definition of ACI equivalence, the finiteness theorem $\mathit{finite}\,\{[\mathrm{fold\ der}\ w\ r]_\sim \mid w \in (\Sigma\, r)^*\}$, the preservation properties and the interpretation $D_\sim$, with the example of $a^*$ and Figure 1.
