# Hyperbolic neural network layers and Riemannian representation learning

Hyperbolic neural networks lift linear maps, bias translations, pointwise nonlinearities, and multinomial logistic regression to the Poincaré ball $\mathbb{B}_c^n$ or Lorentz hyperboloid $\mathbb{H}^n$ via exponential/logarithmic conjugations and gyrovector parallel transport, trained by Riemannian stochastic gradient descent.

Fix curvature $-c < 0$ ($c > 0$) on the Poincaré ball $\mathbb{B}_c^n$ with [Möbius gyrovector operations](poincare-ball-mobius-gyrovector-and-exp-log.md) (or analogously on the [Lorentz hyperboloid](lorentz-hyperboloid-exp-log-and-parallel-transport.md) $\mathbb{H}^n$). For any linear map $M \colon \mathbb{R}^n \to \mathbb{R}^d$, bias $b \in \mathbb{B}_c^d$, and pointwise activation $\sigma \colon \mathbb{R}^d \to \mathbb{R}^d$:

1. *Möbius matrix–vector multiplication:* $M^{\otimes_c}(x) = \exp_0^c(M \log_0^c(x))$ for $x \in \mathbb{B}_c^n$ (with $M^{\otimes_c}(0) = 0$), which preserves geodesics through the origin and satisfies $(M_1 M_2)^{\otimes_c} = M_1^{\otimes_c} \circ M_2^{\otimes_c}$.
2. *Möbius bias addition and activation:* $x \mapsto \exp_0^c(\sigma(\log_0^c(M^{\otimes_c}(x) \oplus_c b)))$ (where bias translation along $\exp_x^c(\mathrm{PT}_{0 \to x}^c(\log_0^c(b)))$ coincides with $x \oplus_c b$).
3. *Hyperbolic multinomial logistic regression:* Given class gyroplanes $H_{a_k, p_k}^c = \{x \in \mathbb{B}_c^n : \langle -p_k \oplus_c x, a_k\rangle = 0\}$ ($p_k \in \mathbb{B}_c^n$, $a_k \in T_{p_k} \mathbb{B}_c^n \setminus \{0\}$), class logits are proportional to signed hyperbolic distances $\operatorname{sign}(\langle -p_k \oplus_c x, a_k\rangle)\, \|a_k\|_{p_k}\, d_c(x, H_{a_k, p_k}^c)$, trained end-to-end by [Riemannian stochastic gradient descent](riemannian-sgd-almost-sure-convergence.md).

## Depends on

- [Poincaré ball Möbius gyrovector operations and exponential/logarithmic maps](poincare-ball-mobius-gyrovector-and-exp-log.md)
- [Lorentz hyperboloid tangent projection, exponential/logarithmic maps, and parallel transport](lorentz-hyperboloid-exp-log-and-parallel-transport.md)
- [Sarkar's low-distortion tree embedding theorem in the hyperbolic plane](sarkar-low-distortion-tree-embedding.md)
- [Bonnabel's almost-sure convergence of Riemannian stochastic gradient descent](riemannian-sgd-almost-sure-convergence.md)

## Proof depends on

- [Poincaré ball Möbius gyrovector operations and exponential/logarithmic maps](poincare-ball-mobius-gyrovector-and-exp-log.md)
- [Lorentz hyperboloid tangent projection, exponential/logarithmic maps, and parallel transport](lorentz-hyperboloid-exp-log-and-parallel-transport.md)

## Expansion

To expand this frontier geometric-ML architecture umbrella into formalizable leaves:
1. Gyrovector identities for Möbius matrix–vector multiplication $M^{\otimes_c}$ (associativity, rotation equivariance, and $c \to 0^+$ Euclidean limit recovering ordinary linear layers; Ganea–Bécigneul–Hofmann 2018, §3.1).
2. Closed-form distance $d_c(x, H_{a, p}^c) = \frac{1}{\sqrt{c}} \operatorname{arsinh}\!\left(\frac{2\sqrt{c}|\langle -p \oplus_c x, a\rangle|}{(1 - c\|-p \oplus_c x\|^2)\|a\|}\right)$ from a point to a hyperbolic hyperplane (Ganea–Bécigneul–Hofmann 2018, Theorem 1; Theorem 5 in the arXiv version).
3. Lorentzian centroid / Fréchet mean computation and hyperbolic graph convolutional aggregation on $\mathbb{H}^n$ (Chami–Ying–Ré–Leskovec 2019, §3), together with hierarchical embedding loss gradients on the Lorentz model (Nickel–Kiela 2018, §4).

## Sources

- O.-E. Ganea, G. Bécigneul, and T. Hofmann, [Hyperbolic neural networks](https://proceedings.neurips.cc/paper/2018/hash/dbab2adc8f9d078009ee3fa810bea142-Abstract.html), *Advances in Neural Information Processing Systems (NeurIPS 2018)* 31 (2018), 5345–5355, §§3–4 and Theorem 1.
- M. Nickel and D. Kiela, [Learning continuous hierarchies in the Lorentz model of hyperbolic geometry](https://proceedings.mlr.press/v80/nickel18a.html), *Proceedings of the 35th International Conference on Machine Learning (ICML 2018)*, PMLR 80, 2018, 3779–3788, §4.
- I. Chami, Z. Ying, C. Ré, and J. Leskovec, [Hyperbolic graph convolutional neural networks](https://proceedings.neurips.cc/paper/2019/hash/0415740eaa4d9decbc8da001d3fd805f-Abstract.html), *Advances in Neural Information Processing Systems (NeurIPS 2019)* 32 (2019), 4869–4880, §3.
