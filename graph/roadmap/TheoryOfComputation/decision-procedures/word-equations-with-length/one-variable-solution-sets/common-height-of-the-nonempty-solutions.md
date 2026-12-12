# The nonempty solutions share a height

Consider a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$, in normal form. Put

$$h = H(u_0 \cdots u_n) - \max\{\Sigma(u_0 \cdots u_i) \mid i \in \{0, \dots, n-1\}\}.$$

If the equation has at least three nonempty solutions, then every nonempty solution word has height $h$. If it has exactly two nonempty solutions, then the shorter solution word has height $h$ and the longer one height at least $h$.

## Depends on

- [Normal form of a one-variable equation](normal-form-of-a-one-variable-equation.md)
- [Height and area of a word](height-and-area-of-a-word.md)

## Proof depends on

- [The prefix sums of the two sides are permutations of each other](prefix-sums-of-the-two-sides-are-permutations.md)
- [Solutions of an equation in normal form are zero-sum](solutions-of-a-normal-form-equation-are-zero-sum.md)
- [Sums, heights and areas of products](sums-heights-and-areas-of-products.md)
- [A shorter solution word is a prefix and a suffix of a longer one](shorter-solutions-are-prefixes-and-suffixes.md)

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 18 (with Example 19).
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 5.3. This is the extended version of the conference paper above, and it carries the proofs.
