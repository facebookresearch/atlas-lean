# Sums, heights and areas of products

For words $w_1, \dots, w_n$,

$$\Sigma(w_1 \cdots w_n) = \Sigma(w_1) + \cdots + \Sigma(w_n),$$

$$\mathrm{psw}(w_1 \cdots w_n) = \prod_{i=1}^{n} \mathrm{psw}_{\Sigma(w_1 \cdots w_{i-1})}(w_i),$$

$$H(w_1 \cdots w_n) = \max\{\Sigma(w_1 \cdots w_{i-1}) + H(w_i) \mid 1 \le i \le n\},$$

$$A(w_1 \cdots w_n) = \sum_{i=1}^{n} \bigl(A(w_i) + \Sigma(w_1 \cdots w_{i-1})\,|w_i|\bigr).$$

The product in the second identity is a concatenation of words, taken in the order $i = 1, \dots, n$, and the empty product $\Sigma(w_1 \cdots w_0)$ is $0$.

## Depends on

- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)
- [Prefix sum word](prefix-sum-word.md)
- [Height and area of a word](height-and-area-of-a-word.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 10.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 3.2. This is the extended version of the conference paper above, and it carries the proofs.
