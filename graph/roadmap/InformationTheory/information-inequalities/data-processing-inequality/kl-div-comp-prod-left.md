# Relative entropy is unchanged by a common kernel

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $\mu$ and $\nu$ be finite measures on $\mathcal X$, and let $\kappa$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$: a measurable family $(\kappa(x))_{x\in\mathcal X}$ of probability measures on $\mathcal Y$, measurable in the sense that $x\mapsto\kappa(x)(B)$ is measurable for every measurable set $B\subseteq\mathcal Y$. Write $\mu\otimes\kappa$ for the composition-product, the measure on $\mathcal X\times\mathcal Y$ given on measurable sets $S$ by $(\mu\otimes\kappa)(S)=\int_{\mathcal X}\kappa(x)(\{y:(x,y)\in S\})\,d\mu(x)$. Then, with $D$ the [relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md),

$$
D(\mu\otimes\kappa\,\|\,\nu\otimes\kappa)=D(\mu\,\|\,\nu),
$$

an equality in $[0,\infty]$.

## Sources

- Mathlib, module `Mathlib.InformationTheory.KullbackLeibler.ChainRule`, lemma `InformationTheory.klDiv_compProd_left`,
  at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean#L178-L196>).
