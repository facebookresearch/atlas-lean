# Conditional Levin–Kolmogorov complexity Kt(x | z) and the gap problem GapMcKtP

Fix a universal machine $U$, modeled as a finite multi-stack Turing machine whose stack alphabets, labels, and internal states are finite and whose input and output alphabets are identified with the binary alphabet. Programs $\Pi$, outputs $x$, and auxiliary inputs $z$ are finite binary strings. The initial input is the pair encoding $1^{|\Pi|}0\Pi z$. Output $x$ within $t$ steps means that some $s\le t$ applications of the machine's concrete transition function take the initial input configuration to the halted configuration containing $x$ on the output stack, the initial internal state, and empty other stacks.

For this machine model, assume that each partial recursive code acting on this pair encoding has a computable compiler of $\Pi$, independent of $z$, with constant additive program-length overhead and exactly the same eventual outputs. In addition, for each finite binary multi-stack machine $M$, there are a computable compiler $C_M$ and natural constants $b_M,a_M$, with $a_M>0$, such that $|C_M(\Pi)|\le|\Pi|+b_M$, eventual outputs agree in both directions, and whenever $M(\Pi,z)$ outputs $x$ within a positive budget $k$, $U(C_M(\Pi),z)$ outputs $x$ within

$$
a_M(k+|\Pi|+|z|+1)\left\lceil\log_2(k+|\Pi|+|z|+2)\right\rceil
$$

concrete transitions.

The **conditional Levin–Kolmogorov complexity** of $x$ given auxiliary input $z$ is the natural number

$$
\mathrm{Kt}(x\mid z)=\min\{\,|\Pi|+\lceil\log_2 t\rceil \;:\; t\in\mathbb N,\ t>0,\ U(\Pi,z)\text{ outputs }x\text{ within }t\text{ steps}\,\}.
$$

The minimum is attained for every $x,z$, and is no greater than the cost of any successful positive-time description.

Given real-valued threshold functions $T_{\mathrm{YES}},T_{\mathrm{NO}}$ and a set of admissible lengths $L$ satisfying $T_{\mathrm{YES}}(n)<T_{\mathrm{NO}}(n)$ for every $n\in L$, the promise problem $\mathrm{GapMcKtP}[T_{\mathrm{YES}},T_{\mathrm{NO}}]$ has YES instances exactly the pairs $(x,z)$ with $|x|=|z|$, $|x|\in L$, and $\mathrm{Kt}(x\mid z)\le T_{\mathrm{YES}}(|x|)$, and NO instances exactly the pairs with $|x|=|z|$, $|x|\in L$, and $\mathrm{Kt}(x\mid z)\ge T_{\mathrm{NO}}(|x|)$; pairs of intermediate complexity are outside the promise. The promise is the union of these sets; inadmissible pairs are also outside it. Taking $L=\mathbb N$ gives the unrestricted problem when separation holds at every length.

The case of interest is $T_{\mathrm{YES}}(n)=\gamma\log_2 n$ for a real constant $\gamma$ and $T_{\mathrm{NO}}(n)=n-1$, restricted to positive lengths satisfying $\gamma\log_2 n<n-1$. These thresholds use real logarithms and real subtraction, without rounding the logarithm before multiplying by $\gamma$.

## Sources

- Yanyi Liu and Rafael Pass, "Characterizing Derandomization Through Hardness of Levin-Kolmogorov Complexity", CCC (2022), ECCC TR22-084. Definitions 2.1–2.2 use a fixed universal machine with polynomial simulation overhead. The paired-input multi-stack model, clean halt and near-linear simulation bound are assumptions here, not guarantees of the paper. The admissible length set restricts the paper’s promise.
