# Antimirov partial derivatives

Let $a$ and $b$ be letters of an alphabet $\alpha$ with decidable equality, and let $r$ and $s$ be regular expressions over $\alpha$.
As for [Brzozowski derivatives](brzozowski-derivatives.md), $0$ denotes the empty language, $1$ the language consisting of the empty word,
and $r+s$, $r\cdot s$ and $r^*$ denote sum, concatenation and Kleene star. The *partial derivative* of $r$ with respect to $a$
is the finite set of regular expressions defined by

$$\mathrm{pder}_a 0 = \mathrm{pder}_a 1 = \emptyset,\quad \mathrm{pder}_a b = (\{1\} \text{ if } b = a \text{ else } \emptyset),\quad \mathrm{pder}_a(r + s) = \mathrm{pder}_a r \cup \mathrm{pder}_a s,$$

$$\mathrm{pder}_a(r \cdot s) = \begin{cases} \mathrm{pder}_a r \odot s \cup \mathrm{pder}_a s & \text{if } \mathrm{matchEpsilon}(r),\\ \mathrm{pder}_a r \odot s & \text{otherwise,}\end{cases}\qquad \mathrm{pder}_a(r^*) = \mathrm{pder}_a r \odot r^*,$$

where $R \odot s = \{t \cdot s : t \in R\}$ for a finite set $R$ of regular expressions, and $\mathrm{matchEpsilon}(r)$ holds exactly when $r$ matches the empty word.

See the [characteristic property](i-sup-matches-pder-eq-left-quotient.md) and the [comparison with the Brzozowski derivative](i-sup-matches-pder.md).
For iteration along words, see [Finitely many sets of partial derivatives](finite-range-foldl-bi-union-pder.md) and
[The partial derivative automaton](pder-automaton-accepts-and-finite.md).

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", *Interactive Theorem Proving (ITP 2014)*, Lecture Notes in Computer Science 8558, Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>: Section 4.2, the definition of $\mathrm{pder}$ (not read; unverified), crediting V. Antimirov, "Partial derivatives of regular expressions and finite automaton constructions", *Theoretical Computer Science* 155 (1996) (not read; unverified).
