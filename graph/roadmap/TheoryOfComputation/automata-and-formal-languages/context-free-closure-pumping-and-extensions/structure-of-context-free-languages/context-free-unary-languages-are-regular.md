# Ginsburg–Rice theorem: unary context-free languages are regular

Every context-free language over a one-letter alphabet is regular, so context-free and regular languages coincide on unary alphabets.

**Theorem (Ginsburg and Rice, 1962).** If $L \subseteq \{a\}^{\ast}$ is context-free, then $L$ is regular; equivalently, the set $\{n \in \mathbb{N} : a^n \in L\}$ is a finite union of arithmetic progressions $\{c + dk : k \in \mathbb{N}\}$ with $c, d \in \mathbb{N}$.

## Expansion

By the pumping lemma for context-free languages, there is $p$ such that every $a^n \in L$ with $n \ge p$ can be written so that $a^{n + kq} \in L$ for some $1 \le q \le p$ and all $k \ge 0$. Taking $d = p!$, every such $n$ satisfies $a^{n + kd} \in L$ for all $k$, so $L$ is a union of residue classes modulo $d$ beyond a threshold together with finitely many short words, after showing that only finitely many minimal elements per residue class occur. Alternatively, Parikh's theorem gives that the length set is semilinear, and semilinear subsets of $\mathbb{N}$ are ultimately periodic.

Key unstated prerequisites needed before this node is ready for formalization:

- The pumping lemma for context-free languages
- Ultimately periodic subsets of $\mathbb{N}$ and unary regular languages
- Semilinear sets in dimension one

## Depends on

- [Pumping lemma for context-free languages](../pumping-lemma-for-context-free-languages/pumping.md)
- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Pumping lemma for context-free languages](../pumping-lemma-for-context-free-languages/pumping.md)
- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- S. Ginsburg and H. G. Rice, "Two families of languages related to ALGOL", *Journal of the ACM* 9 (1962), 350–371, [https://doi.org/10.1145/321127.321132](https://doi.org/10.1145/321127.321132) (context-free languages over a one-letter alphabet).
