# Sun–Jafar capacity of private information retrieval

The capacity of private information retrieval of one of K messages from N non-colluding servers that each store all messages is the reciprocal of 1 plus 1/N plus up to 1/N to the K minus 1.

**Theorem (Sun–Jafar, 2017).** Let $K \ge 1$ independent messages $W_1, \ldots, W_K$, each consisting of $L$ symbols uniformly distributed over a finite alphabet $\mathbb{F}_q$ of size $q \ge 2$ (so $H_q(W_k) = L$ in $q$-ary symbols), be replicated on $N \ge 2$ non-colluding servers. A PIR scheme consists of a random variable $\mathcal{F}$ (the user's private randomness), independent of $(W_1, \ldots, W_K)$; for each desired index $\theta \in [K]$, queries $Q_n^{[\theta]} = \phi_n(\theta, \mathcal{F})$ sent to the servers $n \in [N]$; answers $A_n^{[\theta]} = \psi_n(Q_n^{[\theta]}, W_1, \ldots, W_K)$, deterministic functions of the query and the stored messages; and a decoder. For each query realization $q_n$, server $n$'s answer $A_n^{[\theta]}$ is a string of $D_n(q_n)$ symbols in $\mathbb{F}_q$ whose length $D_n(q_n)$ depends only on the query $q_n$ (equivalently, answers are prefix-free / self-delimiting so no uncharged information is conveyed through variable answer length, giving $D \ge \sum_{n=1}^{N} H_q(A_n^{[\theta]} \mid Q_n^{[\theta]})$). The user holds no information about the messages beforehand. The scheme must be *correct* — for every $\theta$, $W_\theta$ is a function of $(A_1^{[\theta]}, \ldots, A_N^{[\theta]}, \mathcal{F}, \theta)$ — and *private* — for every server $n$ the joint distribution of $(Q_n^{[\theta]}, A_n^{[\theta]}, W_1, \ldots, W_K)$ does not depend on $\theta$. The rate is $L/D$, where $D = \sum_{n=1}^{N} \mathbb{E}[D_n(Q_n^{[\theta]})]$ is the expected total number of downloaded $q$-ary symbols (independent of $\theta$ by privacy), and the capacity $C_{\mathrm{PIR}}$ is the supremum of the rates of all schemes over all message lengths $L \ge 1$. Then

$$
C_{\mathrm{PIR}} = \Bigl(1 + \frac{1}{N} + \frac{1}{N^2} + \cdots + \frac{1}{N^{K-1}}\Bigr)^{-1} = \frac{1 - 1/N}{1 - (1/N)^K}.
$$

## Expansion

Achievability: download symbols in rounds, exploiting symmetry across servers and messages and using side information obtained from one server as interference in sums requested from others; with $L = N^K$ the scheme attains the stated rate exactly. Converse: privacy implies that the answer of any server has the same entropy and the same dependence on the undesired messages regardless of $\theta$; since the queries are independent of the messages and the user has no prior side information, an induction on $K$ with the inequality $D \ge L + D'/N$, relating the downloads needed for $K$ and $K - 1$ messages, gives the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Formal model of private information retrieval with replicated non-colluding servers.
- Entropy chain-rule arguments exploiting privacy-induced symmetry.

## Depends on

- [Coalition privacy and the indexed model of private information retrieval, as a statement](../../../ComputerScience/cryptography/signatures-and-protocols/private-information-retrieval/private-information-retrieval.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)

## Proof depends on

- [Coalition privacy and the indexed model of private information retrieval, as a statement](../../../ComputerScience/cryptography/signatures-and-protocols/private-information-retrieval/private-information-retrieval.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Chain rule for mutual information](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)

## Sources

- H. Sun and S. A. Jafar, "The capacity of private information retrieval", *IEEE Transactions on Information Theory* 63(7) (2017), 4075–4088, [doi:10.1109/TIT.2017.2689028](https://doi.org/10.1109/TIT.2017.2689028) (the problem formulation with its correctness and privacy conditions, and the capacity theorem).
