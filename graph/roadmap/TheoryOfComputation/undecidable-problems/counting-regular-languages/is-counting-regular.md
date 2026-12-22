# Counting-regular languages

For a language $L \subseteq \Sigma^*$, its [counting function](../extended-finite-automata/count-at-length.md) $f_L(n)$ counts the distinct words of length $n$ in $L$. The alphabet $\Sigma$ need not be finite; an infinite set of words of one length gives the value $\infty$.

**Definition.** The language $L$ is *counting-regular* if there are a finite alphabet $\Gamma$ and a regular language $L' \subseteq \Gamma^*$ such that $f_L(n) = f_{L'}(n)$ for every integer $n \ge 0$. The same $L'$ must work for all lengths, including zero. The alphabet $\Gamma$ may differ from $\Sigma$ and may be empty.

The language $L$ is [strongly counting-regular](is-strongly-counting-regular.md) if $L \cap L_1$ is counting-regular for every regular language $L_1 \subseteq \Sigma^*$. The witness $L'$ may depend on $L_1$.

## Remarks

The source's claims beyond the statement above. Every [regular language over a finite alphabet](is-counting-regular-of-is-regular.md) is counting-regular, and so is, for example, $\{ww : w \in \{a, b\}^*\}$, which has as many words of each length as $(a(a+b))^*$. See also [strong counting-regularity for unambiguous reversal-bounded machines](../extended-finite-automata/density-and-counting-of-counter-languages/unambiguous-reversal-bounded-strongly-co.md).

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: the definitions of $f_L$, counting-regularity and strong counting-regularity in Section 2, and the examples and main positive results in Sections 1 and 3.
