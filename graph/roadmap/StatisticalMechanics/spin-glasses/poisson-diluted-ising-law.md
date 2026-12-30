# Poisson-diluted Ising energy and conditional cavity weights

Fix $\alpha>0$, an integer $p\ge1$, a law of random interactions $\theta:\{-1,1\}^p\to\mathbb R$, and real site fields $h_1,\dots,h_N$. At size $N>0$ draw $M\sim\mathrm{Poisson}(\alpha N)$, interactions $\theta_1,\theta_2,\dots$ independently from that law, and for each $k$ a list $(i_{k,1},\dots,i_{k,p})$ of labels chosen independently and uniformly from $\{1,\dots,N\}$ with replacement, all of these independent. For $\sigma\in\{-1,1\}^N$ the log weight is $H_N(\sigma)=\sum_{k\le M}\theta_k(\sigma_{i_{k,1}},\dots,\sigma_{i_{k,p}})+\sum_ih_i\sigma_i$, and the pressure is $p_N=N^{-1}\mathbb E\log\sum_{\sigma\in\{-1,1\}^N}e^{H_N(\sigma)}$, the expectation over all the random quantities. For a trial cavity field $x\in\mathbb R$ put $Q_x(s)=e^{xs}/(2\cosh x)$ for $s\in\{-1,1\}$. Given $x_1,\dots,x_p$ and an interaction $\theta$, the edge weight is $\sum_{s\in\{-1,1\}^p}e^{\theta(s)}\prod_{i=1}^pQ_{x_i}(s_i)$, and the message to coordinate $j$ is $s_j\mapsto\sum_{(s_i)_{i\ne j}}e^{\theta(s)}\prod_{i\ne j}Q_{x_i}(s_i)$.

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DilutedSpin.lean#L12-L144) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
