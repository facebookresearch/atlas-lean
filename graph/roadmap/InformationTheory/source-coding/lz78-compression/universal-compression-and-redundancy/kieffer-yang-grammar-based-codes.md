# Kieffer–Yang universality of grammar-based codes

Grammar-based codes, which first transform a string into an irreducible context-free grammar generating exactly that string and then encode the grammar, are universal lossless codes with redundancy vanishing like log log n / log n.

**Theorem (Kieffer–Yang, 2000).** Let $\mathcal{A}$ be a finite alphabet. An irreducible grammar transform maps each $x \in \mathcal{A}^n$ to a context-free grammar $G_x$ whose language is $\{x\}$, in which every nonterminal other than the start symbol occurs at least twice in the right-hand sides, no pair of adjacent symbols occurs twice in nonoverlapping positions, and distinct nonterminals have distinct expansions. Let $C$ be the code that encodes $G_x$ by the Kieffer–Yang arithmetic (zero-order adaptive) encoding of its right-hand sides. Then for every $k \ge 0$ there is a constant $c_k$ such that for all $n \ge 3$ and all $x \in \mathcal{A}^n$,

$$
\frac{|C(x)|}{n} \le \hat{H}_k(x) + c_k \frac{\log_2 \log_2 n}{\log_2 n},
$$

where $\hat{H}_k(x)$ is the $k$-th order empirical entropy of $x$ in bits per symbol. In particular $C$ is a universal lossless code for the class of stationary ergodic sources on $\mathcal{A}$.

## Expansion

First show that an irreducible grammar for a string of length $n$ has total right-hand-side size $O(n/\log n)$, because of the pairwise-distinctness constraints on adjacent symbol pairs. Next relate the code length to the empirical entropy of the sequence of grammar symbols, and use a parsing inequality comparing that entropy with the $k$-th order empirical entropy of $x$. Universality for ergodic sources follows because $\hat{H}_k(X_1^n)$ converges to the $k$-th order conditional entropy, which decreases to the entropy rate as $k \to \infty$.

Key unstated prerequisites needed before this node is ready for formalization:

- Context-free grammars generating a single string, and the irreducibility conditions.
- $k$-th order empirical entropy of a finite string.
- Adaptive arithmetic coding of a sequence and its code-length bound.

## Depends on

- [Arithmetic coding](../../arithmetic-coding.md)

## Proof depends on

- [Arithmetic coding](../../arithmetic-coding.md)
- [LZ78 incremental parsing and phrase-count bound](../../lz78-incremental-parsing-and-phrase-count-bound.md)
- [Shannon source coding lower bound](../../shannon-s-source-coding-theorem/shannon-source-coding-lower-bound.md)

## Sources

- J. C. Kieffer and E.-H. Yang, "Grammar-based codes: a new class of universal lossless source codes", *IEEE Transactions on Information Theory* 46(3) (2000), 737–754, [doi:10.1109/18.841160](https://doi.org/10.1109/18.841160) (main redundancy and universality theorems).
