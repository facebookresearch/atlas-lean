# SQKR upper bound for empirical mean estimation

Let $n,d,b$ be positive integers and let $\varepsilon>0$. Put $B_d=\{x\in\mathbb{R}^d:\|x\|_2\le1\}$ and $\bar x=n^{-1}\sum_{i=1}^n x_i$ for deterministic vectors $x_1,\ldots,x_n\in B_d$. A protocol has one randomized encoder per client, each transmitting at most $b$ bits, and an estimator $\widehat x$ at the server; shared randomness is allowed. Conditional on any shared randomness, each encoder must satisfy [$\varepsilon$-local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md): its output probabilities obey $Q_i(z\mid x)\le e^\varepsilon Q_i(z\mid x')$ for every message $z$ and $x,x'\in B_d$.

Define $r_{\mathrm{ME}}(d,n,\varepsilon,b)$ as the infimum, over these protocols, of $\sup_{x_1,\ldots,x_n\in B_d}\mathbb{E}\|\widehat x-\bar x\|_2^2$, where expectation is over protocol randomness. There is an absolute constant $C>0$ such that Subsampled and Quantized Kashin's Response (SQKR) achieves

$$
r_{\mathrm{ME}}(d,n,\varepsilon,b)\le C\frac{d}{n\min(\varepsilon^2,\varepsilon,b)}.
$$

## Depends on

- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)

## Proof depends on

None.

## Expansion

- Prove that there are absolute constants $C_0,K>0$ such that, for every positive integer $d$, there are an integer $N$ with $d\le N\le C_0d$ and vectors $u_1,\ldots,u_N\in\mathbb{R}^d$ satisfying $\sum_{j=1}^N\langle u_j,x\rangle^2=\|x\|_2^2$ for all $x$, for which every $x\in\mathbb{R}^d$ admits coefficients $a_j$ with $x=\sum_{j=1}^N a_ju_j$ and $\max_j|a_j|\le K\|x\|_2/\sqrt N$ (used without proof in Chen et al., 2020, Appendix D.1, Lemma D.1, citing Lyubarskii and Vershynin, 2010, Theorems 3.5 and 4.1)
- Prove that for a tight frame satisfying the Parseval identity above and unbiased random coefficients $\widehat a_j$ estimating deterministic $a_j$, the reconstruction $\widehat x=\sum_{j=1}^N\widehat a_ju_j$ satisfies $\mathbb{E}\|\widehat x-x\|_2^2\le\sum_{j=1}^N\operatorname{Var}(\widehat a_j)$ (Chen et al., 2020, Appendix D.1, Equation (4))
- Prove that a coefficient $a_j\in[-c/\sqrt d,c/\sqrt d]$, with an absolute constant $c>0$, has an unbiased quantization $q_j\in\{-c/\sqrt d,c/\sqrt d\}$ by taking $\mathbb{P}(q_j=c/\sqrt d)=(a_j+c/\sqrt d)/(2c/\sqrt d)$ (Chen et al., 2020, Appendix D.1, Equation (5))
- Prove that if $s$ is uniform on $\{1,\ldots,N\}$ independently of the quantizations, then $\mathbb{E}[Nq_s\mathbf{1}_{\{j=s\}}]=a_j$ for every $j$ (Chen et al., 2020, Appendix D.1, Equation (7))
- Prove that $2^k$-ary randomized response on a $k$-bit message $Q$, reporting $Q$ with probability $e^\varepsilon/(e^\varepsilon+2^k-1)$ and each other message with probability $1/(e^\varepsilon+2^k-1)$, satisfies $\varepsilon$-local differential privacy (used without proof in Chen et al., 2020, Appendix D.1, Equation (8))
- Prove that for $Q=(q_{s_1},\ldots,q_{s_k})$ and its randomized-response output $\widetilde Q=(\widetilde q_1,\ldots,\widetilde q_k)$, the factor $\alpha=(e^\varepsilon+2^k-1)/(e^\varepsilon-1)$ satisfies $\mathbb{E}[\alpha\widetilde Q\mid Q]=Q$ (stated without proof in Chen et al., 2020, Appendix D.1, Equation (9))
- Prove that for independent uniform indices $s_1,\ldots,s_k$ and $\widehat a_j=(N\alpha/k)\sum_{m=1}^k\widetilde q_m\mathbf{1}_{\{j=s_m\}}$, the SQKR reconstruction $\widehat x=\sum_{j=1}^N\widehat a_ju_j$ satisfies $\mathbb{E}\|\widehat x-x\|_2^2\le C\alpha^2d/k$ for an absolute constant $C$ (stated without proof in Chen et al., 2020, Appendix D.1, Claim D.1)
- Prove that independent unbiased reconstructions $\widehat x_i$ satisfy $\mathbb{E}\|n^{-1}\sum_{i=1}^n\widehat x_i-\bar x\|_2^2=n^{-2}\sum_{i=1}^n\mathbb{E}\|\widehat x_i-x_i\|_2^2$ (Chen et al., 2020, Appendix D.1, estimation and the $\ell_2$ error)
- Prove that $k=\min(\lceil\varepsilon\log_2 e\rceil,b)$ gives $\alpha^2/k\le C/\min(\varepsilon^2,\varepsilon,b)$ for an absolute constant $C$ (Chen et al., 2020, Appendix D.1, final choice of $k$)

## Sources

W.-N. Chen, P. Kairouz, and A. Özgür, *Breaking the communication-privacy-accuracy trilemma*, Advances in Neural Information Processing Systems 33 (NeurIPS), 2020, [NeurIPS](https://proceedings.neurips.cc/paper/2020/hash/222afbe0d68c61de60374b96f1d86715-Abstract.html): Section 2, Theorem 2.1; Appendix D.1, Lemma D.1, Claim D.1, and Equations (4)–(9).
