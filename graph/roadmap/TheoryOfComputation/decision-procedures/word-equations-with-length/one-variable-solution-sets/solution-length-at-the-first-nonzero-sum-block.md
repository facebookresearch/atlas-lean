# Solutions are long when the first blocks are zero-sum

Consider a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$, in normal form and with at least three nonempty solutions. If there is $k \in \{1, \dots, n-1\}$ with

$$\Sigma(u_0) = \cdots = \Sigma(u_{k-1}) = 0 \ne \Sigma(u_k),$$

then every nonempty solution word is longer than $|v_0 \cdots v_{k-1}| - |u_0 \cdots u_k|$.

## Depends on

- [Normal form of a one-variable equation](normal-form-of-a-one-variable-equation.md)
- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)

## Proof depends on

- [The nonempty solutions share a height](common-height-of-the-nonempty-solutions.md)
- [Solutions of an equation in normal form are zero-sum](solutions-of-a-normal-form-equation-are-zero-sum.md)
- [A shorter solution word is a prefix and a suffix of a longer one](shorter-solutions-are-prefixes-and-suffixes.md)
- [Sums, heights and areas of products](sums-heights-and-areas-of-products.md)

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 22.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 6.3. This is the extended version of the conference paper above, and it carries the proofs.
