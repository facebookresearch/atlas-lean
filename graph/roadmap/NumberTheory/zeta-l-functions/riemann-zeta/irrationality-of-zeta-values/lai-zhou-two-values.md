# Two irrational odd zeta values at arguments from $5$ through $35$

There exist distinct odd integers $a,b$ with $5\le a<b\le35$ such that both $\zeta(a)$ and $\zeta(b)$ are irrational. Equivalently,

$$
\#\{k\in\{5,7,9,\ldots,35\}:\zeta(k)\notin\mathbb Q\}\ge2.
$$

The set excludes $\zeta(3)$. This assertion does not claim that $1,\zeta(a),\zeta(b)$ are linearly independent over $\mathbb Q$.

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)

## Proof depends on

- [Apéry's irrationality theorem for $\zeta(3)$](apery-zeta-three-irrational.md)
- [Zudilin's four-value irrationality theorem](zudilin-four-odd-values.md)

## Expansion

The rational functions, denominator estimates and certified parameter bounds below are the prerequisites to separate in an expansion.

Follow Lai–Zhou's Sections 2–5. Construct the rational functions and shifted sums that give related linear forms in odd zeta values, prove their integrality and asymptotic estimates, and formalize the explicit parameter inequalities. Preserve the elimination of $\zeta(3)$ and of a possible single irrational value in the displayed set. The resulting contradiction must rule out the possibility that there is at most one irrational member, not merely rule out all members being rational. Any numerical estimates used in the proof need rigorous bounds rather than floating-point evidence alone.

- Define, for an odd integer $s\ge5$, integers $m_1,m_2\ge1$ and integers $\delta_1,\ldots,\delta_{s+1}$ with $0\le\delta_j<m_2/2$ for every $j$ and $\sum_{j=1}^{s+1}\delta_j<((s-2)m_2-8m_1)/2$: the number $\delta_{\min}=\min_{1\le j\le s+1}\delta_j$, the set $\mathcal Z=\{1,\tfrac12,\tfrac13,\tfrac23\}$, the rising factorial $(y)_k=y(y+1)\cdots(y+k-1)$ and, for every positive even integer $n$, the rational function

    $$
    R_n(t)=2^{2(2m_1+m_2)n}\,3^{3(2m_1+m_2)n}\,\frac{\prod_{j=1}^{s+1}((m_2-2\delta_j)n)!}{(n!)^{8m_1+3m_2}}\,(2t+m_2n)\,(t-m_1n)\,\frac{\prod_{\theta\in\mathcal Z}(t-m_1n+\theta)_{(2m_1+m_2)n}}{(t)_{m_2n+1}\prod_{j=1}^{s+1}(t+\delta_jn)_{(m_2-2\delta_j)n+1}}
    $$

    (Lai and Zhou, 2021, arXiv:2103.00904v2, §2, (2.1) and (2.2), p. 2).
- Prove that $R_n$ has degree at most $-n$ and a unique partial-fraction decomposition $R_n(t)=\sum_{i=1}^{s+1}\sum_{k=\delta_{\min}n}^{(m_2-\delta_{\min})n}a_{i,k}\,(t+k)^{-i}$ with rational coefficients $a_{i,k}$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, §2, (2.3), p. 2).
- Define, for $\theta\in\mathcal Z$, the sum $S_{n,\theta}=\sum_{t\ge1}R_n(t+\theta)$; for integers $i\ge2$ and real $\alpha>0$, the Hurwitz zeta value $\zeta(i,\alpha)=\sum_{t\ge0}(t+\alpha)^{-i}$; and the numbers $\rho_i=\sum_{k=\delta_{\min}n}^{(m_2-\delta_{\min})n}a_{i,k}$ for odd $3\le i\le s$ and $\rho_{0,\theta}=-\sum_{k=\delta_{\min}n}^{(m_2-\delta_{\min})n}\sum_{\ell=0}^{k}\sum_{i=1}^{s+1}a_{i,k}(\ell+\theta)^{-i}$ for $\theta\in\mathcal Z$ (Lai and Zhou, 2021, arXiv:2103.00904v2, §2, p. 2, and (2.4) and (2.5), p. 3).
- Prove that for every positive even $n$ and every $\theta\in\mathcal Z$, $S_{n,\theta}=\rho_{0,\theta}+\sum_{3\le i\le s,\ i\text{ odd}}\rho_i\,\zeta(i,\theta)$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, §2, Lemma 2.1, pp. 2–3).
- Define $D_N=\operatorname{lcm}(1,\ldots,N)$; for real $x,y$, the function

    $$
    \begin{aligned}
    \nu(x,y)={}&\sum_{j=1}^{s+1}\bigl(\lfloor(m_2-2\delta_j)x\rfloor-\lfloor y-\delta_jx\rfloor-\lfloor(m_2-\delta_j)x-y\rfloor\bigr)\\
    &+\lfloor2m_1x+2y\rfloor-\lfloor m_1x+y\rfloor+\lfloor2(m_1+m_2)x-2y\rfloor-\lfloor(m_1+m_2)x-y\rfloor\\
    &+\lfloor3m_1x+3y\rfloor+\lfloor3(m_1+m_2)x-3y\rfloor-\lfloor y\rfloor-\lfloor m_2x-y\rfloor-(8m_1+3m_2)\lfloor x\rfloor;
    \end{aligned}
    $$

    $\nu_0(x)=\min_{y\in\mathbb R}\nu(x,y)$; and $\Phi_n=\prod p^{\nu_0(n/p)}$, the product over primes $p$ with $\sqrt{3(2m_1+m_2)n}<p\le(m_2-2\delta_{\min})n$ (Lai and Zhou, 2021, arXiv:2103.00904v2, §3, Lemma 3.1, p. 3).
- Prove that for even $n\ge s^2$, $1\le i\le s+1$ and $\delta_{\min}n\le k\le(m_2-\delta_{\min})n$, $\Phi_n^{-1}D_{(m_2-2\delta_{\min})n}^{\,s+1-i}\,a_{i,k}\in\mathbb Z$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, §3, Lemma 3.1 and its proof, pp. 3–5).
- Prove that for even $n\ge s^2$ the numbers $\Phi_n^{-1}D_{(m_2-2\delta_{\min})n}^{\,s+1-i}\rho_i$ (odd $3\le i\le s$), $\Phi_n^{-1}D_{(m_2-2\delta_{\min})n}^{\,s+1}\rho_{0,\theta}$ ($\theta\in\mathcal Z\setminus\{1\}$) and $\Phi_n^{-1}\prod_{j=1}^{s+1}D_{\max\{(m_2-2\delta_{\min})n,(m_2-\delta_j)n\}+1}\,\rho_{0,1}$ are integers (Lai and Zhou, 2021, arXiv:2103.00904v2, §3, Lemma 3.2 and its proof, pp. 5–6).
- Prove that $\lim_{n\to\infty}\frac1n\log\Phi_n=\int_0^1\nu_0(x)\,d\psi(x)+\int_0^{1/(m_2-2\delta_{\min})}\nu_0(x)\,d(1/x)$, with $\psi$ the digamma function (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, §4, Lemma 4.1, p. 6).
- Define, for real $X>0$,

    $$
    f(X)=\Bigl(\frac{2m_1+m_2+X}{X}\Bigr)^4\frac{m_1+X}{m_1+m_2+X}\prod_{j=1}^{s+1}\frac{m_1+\delta_j+X}{m_1+m_2-\delta_j+X}
    $$

    and

    $$
    g(X)=108^{2m_1+m_2}\Bigl(\prod_{j=1}^{s+1}(m_2-2\delta_j)^{m_2-2\delta_j}\Bigr)(2m_1+m_2+X)^{4(2m_1+m_2)}\frac{(m_1+X)^{m_1}}{(m_1+m_2+X)^{m_1+m_2}}\prod_{j=1}^{s+1}\frac{(m_1+\delta_j+X)^{m_1+\delta_j}}{(m_1+m_2-\delta_j+X)^{m_1+m_2-\delta_j}}
    $$

    (Lai and Zhou, 2021, arXiv:2103.00904v2, §4, Lemma 4.2, p. 6).
- Prove that $f'$ has exactly one zero $x_1$ in $(0,\infty)$ and that $f(X)=1$ has exactly one solution $x_0$ in $(0,\infty)$, with $x_0<x_1$ (Lai and Zhou, 2021, arXiv:2103.00904v2, §4, proof of Lemma 4.2, p. 7).
- Prove that $\lim_{n\to\infty}S_{n,1}^{1/n}=g(x_0)$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, §4, Lemma 4.2, p. 6, and its sketched proof, pp. 7–8).
- Prove that $S_{n,1}/S_{n,\theta}\to1$ as $n\to\infty$ for every $\theta\in\mathcal Z$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, §4, Lemma 4.2, p. 6, and its sketched proof, pp. 7–8).
- Prove that the real part of $\zeta(3)$ is irrational ([Apéry's irrationality theorem for $\zeta(3)$](apery-zeta-three-irrational.md)).
- Prove that at least one of $\zeta(5)$, $\zeta(7)$, $\zeta(9)$ and $\zeta(11)$ is irrational ([Zudilin's four-value irrationality theorem](zudilin-four-odd-values.md)).
- Prove that for $i_1=3$ and $i_2\in\{5,7,9,11\}$ the matrix with rows $(1,2,3)$, $(1,2^{i_1},3^{i_1})$ and $(1,2^{i_2},3^{i_2})$ is invertible (used without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 8).
- Prove that for $i_1=3$ and $i_2\in\{5,7,9,11\}$ there are integers $w_1,w_2,w_3$ with $w_1+2^{i}w_2+3^{i}w_3=0$ for $i\in\{i_1,i_2\}$ and $w_1+2w_2+3w_3\ne0$ (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 8).
- Prove that $\sum_{k=1}^{b}\zeta(i,k/b)=b^{i}\zeta(i)$ for integers $b\ge1$ and $i\ge2$ (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 8).
- Prove that for $s=35$, $i_2\in\{5,7,9,11\}$ and the integers $w_1,w_2,w_3$ given for $i_1=3$ and this $i_2$, the number $\widetilde S_n=\sum_{b=1}^{3}w_b\sum_{k=1}^{b}S_{n,k/b}$ equals $\sum_{b=1}^{3}w_b\sum_{k=1}^{b}\rho_{0,k/b}+\sum_{i}\bigl(\sum_{b=1}^{3}w_b\,b^{i}\bigr)\rho_i\,\zeta(i)$, the last sum over odd $i$ with $5\le i\le35$ and $i\ne i_2$ (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 8).
- Prove that $\widetilde S_n=(w_1+2w_2+3w_3+o(1))\,S_{n,1}$ as $n\to\infty$ (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 8, (4.1)).
- Prove that if $\zeta(i)$ is rational for every odd $i$ with $5\le i\le35$ and $i\ne i_2$, there is a fixed integer $A\ge1$ with $A\,\Phi_n^{-1}\prod_{j=1}^{s+1}D_{\max\{(m_2-2\delta_{\min})n,(m_2-\delta_j)n\}+1}\,\widetilde S_n\in\mathbb Z$ for every even $n\ge s^2$ (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 9, (4.2)).
- Prove that $D_N=\exp\bigl((1+o(1))N\bigr)$ as $N\to\infty$ (used without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 9).
- Prove that $\lim_{n\to\infty}\bigl(\prod_{j=1}^{s+1}D_{\max\{(m_2-2\delta_{\min})n,(m_2-\delta_j)n\}+1}\bigr)^{1/n}=\exp\bigl(\sum_{j=1}^{s+1}\max\{m_2-2\delta_{\min},m_2-\delta_j\}\bigr)$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 9, (4.4)).
- Define $C_1=\int_0^1\nu_0(x)\,d\psi(x)+\int_0^{1/(m_2-2\delta_{\min})}\nu_0(x)\,d(1/x)$ and

    $$
    \begin{aligned}
    C_2={}&\sum_{j=1}^{s+1}\max\{m_2-2\delta_{\min},m_2-\delta_j\}+(2m_1+m_2)\log108+\sum_{j=1}^{s+1}(m_2-2\delta_j)\log(m_2-2\delta_j)\\
    &+4(2m_1+m_2)\log(2m_1+m_2+x_0)+m_1\log(m_1+x_0)-(m_1+m_2)\log(m_1+m_2+x_0)\\
    &+\sum_{j=1}^{s+1}\bigl((m_1+\delta_j)\log(m_1+\delta_j+x_0)-(m_1+m_2-\delta_j)\log(m_1+m_2-\delta_j+x_0)\bigr)
    \end{aligned}
    $$

    (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, (4.3) and the definition of $C_2$, p. 9).
- Prove that $\lim_{n\to\infty}\bigl|A\,\Phi_n^{-1}\prod_{j=1}^{s+1}D_{\max\{(m_2-2\delta_{\min})n,(m_2-\delta_j)n\}+1}\,\widetilde S_n\bigr|^{1/n}=e^{-C_1+C_2}$ (Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 9, (4.6)).
- Prove that for $s=35$, $m_1=209$, $m_2=243$, $\delta_j=4$ ($1\le j\le5$), $\delta_j=j-1$ ($6\le j\le11$), $\delta_j=2j-12$ ($12\le j\le32$) and $\delta_j=4j-76$ ($33\le j\le36$), $C_1>16779.93$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 9, which reports $C_1=16779.9312\ldots$ from the MATLAB program zeta35.m at [github.com/lzhou-xyz/zeta35](https://github.com/lzhou-xyz/zeta35/); its reduction of $C_1$ to a finite sum is §5, pp. 11–12).
- Prove that for the same parameters $C_2<16779.29$ (stated without proof in Lai and Zhou, 2021, arXiv:2103.00904v2, proof of Theorem 1.2, p. 9, which reports $x_0=2.89493833\ldots$ and $C_2=16779.2826\ldots$ from the same MATLAB program; §5, p. 11, calls the computation of $x_0$ and $C_2$ straightforward).

## Sources

- L. Lai and L. Zhou, [*At least two of $\zeta(5),\zeta(7),\ldots,\zeta(35)$ are irrational*](https://arxiv.org/abs/2103.00904), Theorem 1.2 and Sections 2–5; published in *Publicationes Mathematicae Debrecen* 101 (2022), no. 3–4, pp. 353–372, [doi:10.5486/PMD.2022.9252](https://doi.org/10.5486/PMD.2022.9252).
- L. Lai and L. Zhou, arXiv:2103.00904v2 (2021), read; published as *Publicationes Mathematicae Debrecen* 101 (2022), no. 3–4, 353–372; locators follow the arXiv version.
