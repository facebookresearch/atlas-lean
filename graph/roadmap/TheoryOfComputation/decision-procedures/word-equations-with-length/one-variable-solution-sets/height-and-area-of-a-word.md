# Height and area of a word

The *height* and the *area* of a word $w \in \Gamma^*$ are

$$H(w) = \max(\mathrm{psw}(w)) = \max\{\Sigma(u) \mid \varepsilon \ne u,\ u \text{ a prefix of } w\}, \qquad A(w) = \Sigma(\mathrm{psw}(w)) = \sum_{u \text{ a prefix of } w} \Sigma(u),$$

with $H(\varepsilon) = -\infty$ and $A(\varepsilon) = 0$. The sum defining $A(w)$ runs over every prefix of $w$, the empty one included, which contributes $0$.

Both have a graphical reading. Draw $w = a_1 \cdots a_n$ as the polygonal chain that starts at the origin and, for each $i$ in turn, moves $a_i$ steps up and then one step to the right, so that it ends at $(|w|, \Sigma(w))$. Then $H(w)$ is the largest height reached after the first vertical segment, and $A(w)$ is the signed area under the chain, parts below the horizontal axis counting negatively.

## Depends on

- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)
- [Prefix sum word](prefix-sum-word.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 3 (height $H$, area $A$, and Figure 1).
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Section 3. This is the extended version of the conference paper above, and it carries the proofs.
