# Prefix sum word

The *prefix sum word* of $w = a_1 \cdots a_n \in \Gamma^*$ is the word $\mathrm{psw}(w) = b_1 \cdots b_n$ whose $i$-th letter is $b_i = \Sigma(a_1 \cdots a_i)$, and for $r \in \mathbb{R}$, $\mathrm{psw}_r(w) = c_1 \cdots c_n$ with $c_i = b_i + r$. Its letters are real numbers that need not lie in $\Gamma$, so $\mathrm{psw}(w)$ is a word over some other alphabet. The mapping $\mathrm{psw}$ is length-preserving and injective, and $\mathrm{psw}(\varepsilon) = \varepsilon$.

## Depends on

- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 3 (the prefix sum word $\mathrm{psw}$ and $\mathrm{psw}_r$).
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Section 3. This is the extended version of the conference paper above, and it carries the proofs.
