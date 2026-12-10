# Two's-complement words implement the fixed-point FIR filter

Let $w \ge 1$ and $0 \le q < w$, and decode a $w$-bit word $u = (u_{w-1} \dots u_0)$ as the integer $\operatorname{dec}(u) = -u_{w-1}2^{w-1} + \sum_{i < w-1} u_i 2^i$.

1. **Decoding.** $\operatorname{dec}$ is injective, and an integer is the decoding of some word exactly when it lies in $[-2^{w-1}, 2^{w-1})$.
2. **Word arithmetic.** The word sum and product of $a, b$ are the integers $\operatorname{dec}(a) + \operatorname{dec}(b)$ and $\operatorname{dec}(a)\operatorname{dec}(b)$ reduced to $w$ bits; each decodes to that integer when it lies in the $w$-bit range, and the signed-overflow flag of the addition (of the multiplication) is raised exactly when it does not.
3. **Rounded products.** The product $\operatorname{dec}(a)\operatorname{dec}(b)$ fits in $2w$ bits, and the product of the sign-extended $2w$-bit words decodes to it. For $q = 0$ the rounded product is this wide product. For $q \ge 1$, the $2w$-bit bias word $2^{q-1}$ decodes to $2^{q-1}$, adding it to the wide product does not overflow, the sum decodes to $\operatorname{dec}(a)\operatorname{dec}(b) + 2^{q-1}$, and the rounded product is that sum shifted right arithmetically by $q$. In every case the rounded product decodes to $\lfloor (\operatorname{dec}(a)\operatorname{dec}(b) + 2^{q-1}) / 2^q \rfloor$ (the product itself when $q = 0$).
4. **One step.** A step adds the rounded product, narrowed to $w$ bits, to the accumulator with wraparound. Its **fresh** overflow test is raised exactly when the rounded product, or the running sum of the accumulator and the rounded product, leaves $[-2^{w-1}, 2^{w-1})$. From a clear flag, the word step's flag equals the flag of a step of the integer [fixed-point FIR filter](error-bound-for-a-fixed-point-fir-filter.md) at scale $2^{-q}$, and when the fresh test is clear the new word decodes to the integer filter's new value.
5. **The fold.** For all tap and input words and every step $n$, the word fold's **sticky** flag equals the integer filter's flag, and while it is clear the decoded accumulator equals the integer filter's value and the fresh test at step $n$ is raised exactly when the rounded product or the running sum leaves the $w$-bit range.
6. **Output.** Let $\delta = 1/(2 \cdot 2^q)$, and suppose the coefficient words $h^c_k$ and input words $x^c_k$ ($k < m$) decode, at scale $2^{-q}$, within $\delta$ of reals $h_k$ and $x_k$. If the word flag is clear after $m$ steps, then the integer filter does not overflow either, and the word output decodes to $2^q \hat y$ with $\hat y$ the decoded integer output, where

    $$
    \Bigl|\hat y - \sum_{k<m} h_k x_k\Bigr| \le \delta \sum_{k<m} |h_k| + \delta \sum_{k<m} |x_k| + m\delta^2 + m\delta .
    $$

## Sources

- D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The Hardware/Software Interface*, 5th edition, Morgan Kaufmann, 2014, Chapter 3 (two's-complement arithmetic and overflow).
- A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd edition, Pearson, 2010, Chapter 6 (fixed-point realizations of digital filters).
