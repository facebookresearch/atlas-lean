# Two-receiver discrete memoryless broadcast channel and its private-message capacity region

A two-receiver discrete memoryless broadcast channel $(\mathcal X, p(y_1, y_2 \mid x), \mathcal Y_1 \times \mathcal Y_2)$ consists of finite sets $\mathcal X$, $\mathcal Y_1$ and $\mathcal Y_2$ and, for each input $x \in \mathcal X$, a probability mass function $p(\cdot, \cdot \mid x)$ on $\mathcal Y_1 \times \mathcal Y_2$. It is used without memory and without feedback: over $n$ uses, an input word $x^n \in \mathcal X^n$ produces the pair of output words $(y_1^n, y_2^n)$ with probability $\prod_{i=1}^{n} p(y_{1i}, y_{2i} \mid x_i)$, and receiver $j$ observes $y_j^n$.

For a block length $n \ge 1$ and rates $R_1, R_2 \ge 0$, write $[1 : 2^{nR_j}]$ for the set $\{1, 2, \dots, 2^{\lceil nR_j \rceil}\}$. A $(2^{nR_1}, 2^{nR_2}, n)$ code consists of an encoder, which assigns a word $x^n(m_1, m_2) \in \mathcal X^n$ to each message pair $(m_1, m_2) \in [1 : 2^{nR_1}] \times [1 : 2^{nR_2}]$, and two decoders: for $j \in \{1, 2\}$, decoder $j$ maps each word $y_j^n \in \mathcal Y_j^n$ to an estimate $\hat m_j \in [1 : 2^{nR_j}]$ or to an error symbol. With the message pair $(M_1, M_2)$ uniformly distributed, the average error probability $P_e^{(n)}$ of the code is the probability that $\hat M_1 \ne M_1$ or $\hat M_2 \ne M_2$. A rate pair $(R_1, R_2)$ is achievable if some sequence of $(2^{nR_1}, 2^{nR_2}, n)$ codes, one for each $n \ge 1$, has $P_e^{(n)} \to 0$ as $n \to \infty$. The channel's private-message capacity region $\mathcal C$ is the closure in $\mathbb R^2$ of the achievable rate pairs.

## Remarks

The source's claims beyond the statement above. The source also lets the sender add a common message meant for both receivers, which gives rate triples $(R_0, R_1, R_2)$; the region above is its private-message case $R_0 = 0$ (El Gamal and Kim, Lecture Notes 5, pp. 5–2, 5–3 and 5–5). The capacity region depends on $p(y_1, y_2 \mid x)$ only through the two conditional marginals $p(y_1 \mid x)$ and $p(y_2 \mid x)$ (Lemma 1, p. 5–4).

## Depends on

None.

## Sources

- Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010): Lecture Notes 1, p. 1–33 (the notation $[1 : 2^a]$); Lecture Notes 3, pp. 3–2 to 3–3 (memoryless use of a channel without feedback); Lecture Notes 5, pp. 5–2 to 5–3 (the broadcast channel, codes, average error probability, achievability and the capacity region), p. 5–4 (Lemma 1), p. 5–5 (the private-message case) and p. 5–23 (the product law of the outputs under a code). <https://arxiv.org/abs/1001.3404v4>
