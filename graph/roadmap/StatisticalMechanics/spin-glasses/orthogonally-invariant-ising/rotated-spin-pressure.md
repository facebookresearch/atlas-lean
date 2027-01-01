# Rotated Ising pressure and spectral data

For $N>0$, a real eigenvalue vector $\lambda\in\mathbb R^N$, a field vector $c\in\mathbb R^N$ and an orthogonal matrix $U\in O(N)$, the energy of a spin vector $s\in\{-1,1\}^N$ is $H(s)=\tfrac12\sum_i\lambda_i(Us)_i^2+\sum_ic_is_i$, and the pressure is $p_N=N^{-1}\log\bigl(2^{-N}\sum_{s\in\{-1,1\}^N}e^{H(s)}\bigr)$. The empirical spectral law is $N^{-1}\sum_i\delta_{\lambda_i}$ and the empirical field law is $N^{-1}\sum_i\delta_{c_i}$. Haar measure on $O(N)$ is its unique right-invariant probability measure. For random $(\lambda,c)$, the rotation $U$ is conditionally Haar when the joint law of $(\lambda,c,U)$ is the product of the law of $(\lambda,c)$ and Haar measure; this asks neither that $c$ be independent of $\lambda$ nor anything across different $N$. The distance between two field laws $\mu,\nu$ on $\mathbb R$ is $W_1(\mu,\nu)=\inf_\pi\int|x-y|\,d\pi(x,y)$, the infimum over couplings $\pi$ of $\mu$ and $\nu$.

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/InvariantIsing.lean#L14-L226) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
