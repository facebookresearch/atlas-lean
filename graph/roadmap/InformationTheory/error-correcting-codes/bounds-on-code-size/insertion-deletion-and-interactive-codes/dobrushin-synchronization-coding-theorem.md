# Dobrushin coding theorem for channels with synchronization errors

For memoryless channels with synchronization errors, such as the binary deletion channel, the capacity exists and equals the limit of normalized maximal mutual information, and Shannon's coding theorem and its converse hold.

**Theorem (Dobrushin, 1967).** Let $\mathcal{X}$ and $\mathcal{Y}$ be finite alphabets. A memoryless channel with synchronization errors maps an input sequence $x_1 \cdots x_n$ to the concatenation $Y = Y^{(1)} \cdots Y^{(n)}$, where the strings $Y^{(i)} \in \mathcal{Y}^*$ (possibly empty) are independent and $Y^{(i)}$ has law $Q(\cdot \mid x_i)$ on $\mathcal{Y}^*$, with $\sup_x E|Y^{(i)}|$ finite; the receiver sees only $Y$, not its segmentation. (The binary deletion channel has $Q(\varnothing \mid x) = d$ and $Q(x \mid x) = 1 - d$.) Then the limit

$$
C = \lim_{n \to \infty} \frac1n \max_{P_{X^n}} I(X^n; Y)
$$

exists, and $C$ is the capacity: every rate $R < C$ is achievable with error probability tending to $0$, and no rate $R > C$ is.

## Expansion

Existence of the limit $C = \lim_{n \to \infty} c_n / n$ for $c_n = \max_{P_{X^n}} I(X^n; Y)$ follows from exact *subadditivity* of $c_n$. Splitting an input block $X^{n+m} = (X_1, X_2)$ of lengths $n$ and $m$ induces concatenated output $Y = Y_1 Y_2$, where $Y_1$ and $Y_2$ are conditionally independent given $(X_1, X_2)$ with laws depending only on $X_1$ and $X_2$ respectively. Revealing the block boundary $(Y_1, Y_2)$ can only increase mutual information, and the conditional product structure gives $I(X_1, X_2; Y) \le I(X_1, X_2; Y_1, Y_2) \le I(X_1; Y_1) + I(X_2; Y_2) \le c_n + c_m$. Maximizing over $P_{X^{n+m}}$ yields $c_{n+m} \le c_n + c_m$, so ordinary subadditive Fekete's lemma guarantees that $C = \lim_{n \to \infty} c_n / n = \inf_{n \ge 1} c_n / n$ exists. Operational achievability uses block-independent input processes built from near-optimal $n$-block distributions, bounding the segmentation ambiguity across concatenated blocks (using $\sup_x E|Y^{(i)}| < \infty$) to establish information stability and apply Feinstein's lemma; the converse is Fano's inequality. For the binary deletion channel itself the value of $C$ is not known in closed form; the theorem asserts only its existence and operational meaning.

Key unstated prerequisites needed before this node is ready for formalization:

- Memoryless channels with synchronization errors and the law of the output on finite strings.
- Exact subadditivity $c_{n+m} \le c_n + c_m$ of block maximal mutual information and Fekete's lemma for existence of the limit.
- Block segmentation bounds, information stability and Feinstein's lemma for achievability, and Fano's inequality for the converse.

## Depends on

- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [One-shot achievability (Shannon/Feinstein/DT bounds)](../../../channel-coding/one-shot-achievability.md)

## Sources

- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors", *Problems of Information Transmission* 3(4) (1967), 11–26 (main theorem).
- M. Mitzenmacher, "A survey of results for deletion channels and related synchronization channels", *Probability Surveys* 6 (2009), 1–33, [doi:10.1214/08-PS141](https://doi.org/10.1214/08-PS141) (survey statement of Dobrushin's theorem for channels with synchronization errors).
