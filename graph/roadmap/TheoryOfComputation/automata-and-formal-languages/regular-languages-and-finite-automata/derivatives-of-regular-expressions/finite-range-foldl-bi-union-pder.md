# Finitely many sets of partial derivatives

Let $r$ be a regular expression over an
alphabet $\alpha$ with decidable equality. Start from the set $\{r\}$ and read a word
$w = a_1 \cdots a_n$ over $\alpha$ letter by letter, replacing the current finite set $R$ of
regular expressions by $\bigcup_{s \in R} \mathrm{pder}_{a_i} s$ at the $i$-th letter. Over all
words $w$ over $\alpha$, only finitely many sets are reached.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer, 2014, Section 4.2 (the finiteness of the interpretation P), crediting V. Antimirov, "Partial derivatives of regular expressions and finite automaton constructions", Theoretical Computer Science 155 (1996).
