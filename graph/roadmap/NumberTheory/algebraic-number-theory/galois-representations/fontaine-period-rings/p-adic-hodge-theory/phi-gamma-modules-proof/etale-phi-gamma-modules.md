# Étale (φ, Γ)-modules

Let $\mathcal{E} = \mathcal{E}_K$, its ring of integers $\mathcal{O}_{\mathcal{E}}$, $\varphi$ and $\Gamma_K$ be as in [The field ℰ_K and its Galois group H_K](the-field-e-k-of-the-cyclotomic-tower.md). A $\varphi$-module over $\mathcal{O}_{\mathcal{E}}$ is an $\mathcal{O}_{\mathcal{E}}$-module $M$ with a $\varphi$-semilinear map $\varphi \colon M \to M$, equivalently an $\mathcal{O}_{\mathcal{E}}$-linear map $\Phi \colon M_\varphi \to M$, where $M_\varphi = \mathcal{O}_{\mathcal{E}} \otimes_{\varphi, \mathcal{O}_{\mathcal{E}}} M$; a $\varphi$-module over $\mathcal{E}$ is an $\mathcal{E}$-vector space $D$ with a $\varphi$-semilinear map $\varphi \colon D \to D$. As in Fontaine–Ouyang's Definition 3.27, a $\varphi$-module $M$ over $\mathcal{O}_{\mathcal{E}}$ is **étale** if $M$ is an $\mathcal{O}_{\mathcal{E}}$-module of finite type and $\Phi \colon M_\varphi \to M$ is an isomorphism, and a $\varphi$-module $D$ over $\mathcal{E}$ is **étale** if $\dim_{\mathcal{E}} D < \infty$ and some $\mathcal{O}_{\mathcal{E}}$-lattice $M$ of $D$ that is stable under $\varphi$ is an étale $\varphi$-module over $\mathcal{O}_{\mathcal{E}}$. A **$(\varphi, \Gamma)$-module** over $\mathcal{O}_{\mathcal{E}}$ (resp. $\mathcal{E}$) is a $\varphi$-module $D$ over $\mathcal{O}_{\mathcal{E}}$ (resp. $\mathcal{E}$) together with a semilinear action of $\Gamma_K$ that commutes with $\varphi$. It is **étale** if it is an étale $\varphi$-module and the action of $\Gamma_K$ is continuous. Fontaine–Ouyang's definition does not name the topology on $D$ for this continuity.

## Depends on

- [The field ℰ_K and its Galois group H_K](the-field-e-k-of-the-cyclotomic-tower.md), for $\mathcal{E}_K$, $\varphi$ and the action of $\Gamma_K$

## Proof depends on

This node has no prerequisites.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - §5.3.2, Definition 5.21, p. 129 ($\Gamma_K$ printed in bold): "A $(\varphi, \Gamma)$-module $D$ over $\mathcal{O}_{\mathcal{E}}$ (resp. $\mathcal{E}$) is a $\varphi$-module over $\mathcal{O}_{\mathcal{E}}$ (resp. $\mathcal{E}$) together with an action of $\Gamma_K$ which is semi-linear, and commutes with $\varphi$. $D$ is called étale if it is an étale $\varphi$-module and the action of $\Gamma_K$ is continuous."
  - §3.3.1, Definition 3.25, p. 79: "(i) A $\varphi$-module over $\mathcal{O}_{\mathcal{E}}$ is an $\mathcal{O}_{\mathcal{E}}$-module $M$ equipped with a semi-linear map $\varphi : M \to M$ [...] (ii) A $\varphi$-module over $\mathcal{E}$ is an $\mathcal{E}$-vector space $D$ equipped with a semi-linear map $\varphi : D \to D$."
  - p. 79 (the tensor product printed $\mathcal{O}_{\mathcal{E}}\,{}_{\varphi}\!\otimes_{\mathcal{O}_{\mathcal{E}}} M$, written $\mathcal{O}_{\mathcal{E}} \otimes_{\varphi, \mathcal{O}_{\mathcal{E}}} M$ above): "Set $M_\varphi = \mathcal{O}_{\mathcal{E}}\,{}_{\varphi}\!\otimes_{\mathcal{O}_{\mathcal{E}}} M$"; "giving a semi-linear map $\varphi : M \to M$ is equivalent to giving an $\mathcal{O}_{\mathcal{E}}$-linear map $\Phi : M_\varphi \to M$."
  - Definition 3.27, p. 79: "(i) A $\varphi$-module over $\mathcal{O}_{\mathcal{E}}$ is étale if $M$ is an $\mathcal{O}_{\mathcal{E}}$-module of finite type and $\Phi : M_\varphi \to M$ is an isomorphism. (ii) A $\varphi$-module $D$ over $\mathcal{E}$ is étale if $\dim_{\mathcal{E}} D < \infty$ and if there exists an $\mathcal{O}_{\mathcal{E}}$-lattice $M$ of $D$ which is stable under $\varphi$, such that $M$ is an étale $\varphi$-module over $\mathcal{O}_{\mathcal{E}}$."
