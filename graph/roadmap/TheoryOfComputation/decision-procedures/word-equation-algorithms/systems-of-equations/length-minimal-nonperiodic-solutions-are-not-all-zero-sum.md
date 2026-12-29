# A length-minimal nonperiodic solution maps some variable to a word of nonzero sum

Let $\Xi$ be a finite set of variables. A *boolean combination* of [constant-free word equations](independent-systems-of-word-equations.md) over $\Xi$ is built from equations $(U,V)$, $U,V\in\Xi^*$, with conjunction, disjunction and negation; a morphism $h:\Xi^*\to\Gamma^*$ solves an equation if $h(U)=h(V)$, and solves a combination according to the usual truth tables. As usual, $h$ is *periodic* if some word $p$ has $h(X)\in p^*$ for every $X\in\Xi$, and *nonperiodic* otherwise.

Let $E$ be a boolean combination of constant-free word equations over $\Xi$, and let $h:\Xi^*\to\Gamma^*$ be a nonperiodic solution of $E$ over an alphabet $\Gamma$ of real numbers that is *length-minimal*: no nonperiodic solution $h'$ of $E$ over any alphabet of real numbers has $\sum_{X\in\Xi}|h'(X)|<\sum_{X\in\Xi}|h(X)|$. Then the [sum](sums-and-prefix-sum-words.md) $\Sigma(h(X))$ is nonzero for at least one variable $X\in\Xi$.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)
- [Sums and prefix sum words of words over a numeric alphabet](sums-and-prefix-sum-words.md)

## Proof depends on

- [Zero-sum words form a free monoid](zero-sum-words-form-a-free-monoid.md)

## Sources

- Aleksi Saarela, *Studying word equations by a method of weighted frequencies*, Fundamenta Informaticae 162(2–3) (2018), 223–235, https://doi.org/10.3233/FI-2018-1722; read in the author's copy, https://amsaar.gitlab.io/articles/sa18fi.pdf (Section 2 for word equations, their boolean combinations and periodic morphisms; Section 4, Lemma 4.3 and its proof, where the length measure is left implicit).
