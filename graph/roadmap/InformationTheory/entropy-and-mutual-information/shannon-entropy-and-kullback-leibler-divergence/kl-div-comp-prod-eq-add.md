# Chain rule for the relative entropy

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $\mu$ and $\nu$ be finite measures on $\mathcal X$, and let
$\kappa$ and $\eta$ be Markov kernels from $\mathcal X$ to $\mathcal Y$: measurable families $(\kappa(x))_{x \in \mathcal X}$
and $(\eta(x))_{x \in \mathcal X}$ of probability measures on $\mathcal Y$, measurable in the sense that
$x \mapsto \kappa(x)(B)$ and $x \mapsto \eta(x)(B)$ are measurable for every measurable set $B \subseteq \mathcal Y$.
Write $\mu \otimes \kappa$ for the composition-product, the measure on $\mathcal X \times \mathcal Y$ given on
measurable sets $S$ by $(\mu \otimes \kappa)(S) = \int_{\mathcal X} \kappa(x)(\{y : (x, y) \in S\}) \, d\mu(x)$. Then,
with $D$ the [relative entropy of measures](kl-div.md),

$$
D(\mu \otimes \kappa \,\|\, \nu \otimes \eta) = D(\mu \,\|\, \nu) + D(\mu \otimes \kappa \,\|\, \mu \otimes \eta),
$$

an equality in $[0, \infty]$.

## Sources

- Mathlib, module `Mathlib.InformationTheory.KullbackLeibler.ChainRule`, theorem `InformationTheory.klDiv_compProd_eq_add`,
  at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean>).
