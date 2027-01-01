# Discrete adaptive interpolation for rank-one matrix estimation

The Barbier–Macris discrete adaptive interpolation replaces the rank-one matrix channel by scalar Gaussian channels in $K$ coherent steps, with one trial signal-to-noise parameter per step and a vanishing side channel used to force overlap concentration.

Fix $\Delta>0$, an integer $K\ge1$, a prior $P_0$ on $\mathbb R$ with finite fourth moment, and nonnegative trial parameters $m_1,\ldots,m_K$. Let $S_1,\ldots,S_n$ be i.i.d. with law $P_0$. Every Gaussian matrix below is symmetric with independent standard-normal entries on and above the diagonal, and every Gaussian vector has independent standard-normal coordinates; all these variables and $S$ are mutually independent. For $x,s\in\mathbb R^n$, such a matrix $z$, such a vector $\widetilde z$, and $\sigma^2>0$, define

$$
h(x,s,z;\sigma^2)
 :=\frac1{\sigma^2}\sum_{i\le j}
 \left(\frac{x_i^2x_j^2}{2n}-\frac{x_ix_js_is_j}{n}
       -\frac{\sigma x_ix_jz_{ij}}{\sqrt n}\right),
$$

and

$$
h_{\mathrm{mf}}(x,s,\widetilde z;\sigma^2)
 :=\frac1{\sigma^2}\sum_{i=1}^n
 \left(\frac{x_i^2}{2}-x_is_i-\sigma x_i\widetilde z_i\right).
$$

Let $z^{(1)},\ldots,z^{(K)}$ and $\widetilde z^{(1)},\ldots,\widetilde z^{(K)}$ be independent copies of those Gaussian variables. For $k\in\{1,\ldots,K\}$ and $t\in[0,1]$, put

$$
\begin{aligned}
H_{k,t}(x)
={}&\sum_{\ell=k+1}^{K}h(x,s,z^{(\ell)};K\Delta)
  +\sum_{\ell=1}^{k-1}h_{\mathrm{mf}}
       \left(x,s,\widetilde z^{(\ell)};\frac{K\Delta}{m_\ell}\right)\\
 &+h\left(x,s,z^{(k)};\frac{K\Delta}{1-t}\right)
  +h_{\mathrm{mf}}\left(x,s,\widetilde z^{(k)};
       \frac{K\Delta}{tm_k}\right).
\end{aligned}
$$

A term with zero signal-to-noise coefficient is absent; equivalently, write the last mean-field term with coefficients $tm_k/(K\Delta)$ and $\sqrt{tm_k/(K\Delta)}$, and the last matrix term with coefficients $(1-t)/(K\Delta)$ and $\sqrt{(1-t)/(K\Delta)}$.

For $\varepsilon\in[0,1]$ and an independent standard Gaussian vector $\widehat z$, the perturbed Hamiltonian is

$$
H_{k,t;\varepsilon}(x;\Theta)
 :=H_{k,t}(x)+\sum_{i=1}^n
 \left(\frac\varepsilon2x_i^2-\varepsilon x_is_i
       -\sqrt\varepsilon\,x_i\widehat z_i\right),
$$

where $\Theta$ collects the planted signal and all Gaussian disorder. Its posterior Gibbs average, for measurable $A$ whose numerator integral converges absolutely, and its random and averaged free energies are

$$
\langle A(X)\rangle_{k,t;\varepsilon}
 :=\frac{\int A(x)e^{-H_{k,t;\varepsilon}(x;\Theta)}
                  \,dP_0^{\otimes n}(x)}
         {\int e^{-H_{k,t;\varepsilon}(x;\Theta)}
                  \,dP_0^{\otimes n}(x)},
$$

$$
F_{k,t;\varepsilon}(\Theta)
 :=-\frac1n\log\int e^{-H_{k,t;\varepsilon}(x;\Theta)}
                     \,dP_0^{\otimes n}(x),
\qquad
f_{k,t;\varepsilon}:=\mathbb E F_{k,t;\varepsilon}(\Theta).
$$

The endpoints $(k,1)$ and $(k+1,0)$ are equal in law. Thus, for $\varepsilon=0$, the path starts at the original matrix channel at $(1,0)$ and ends at $K$ scalar Gaussian channels at $(K,1)$, which are conditionally independent given $S$. For $\varepsilon>0$ both endpoints also keep the scalar side channel of strength $\varepsilon$, which is conditionally independent of the other channels given $S$.

## Depends on

- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): the rank-one Gaussian matrix channel replaced step by step

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, §2.2, equations (14)–(24); numbering and passages checked on pp. 6–8 of [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
