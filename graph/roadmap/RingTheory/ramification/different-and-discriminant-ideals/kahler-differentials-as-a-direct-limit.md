# The differentials of the integers of an algebraic closure as a direct limit

Let $K$ be a finite extension of $\mathbb{Q}_p$, $\bar K$ an algebraic closure of $K$, $\mathcal{O}_K$ and
$\mathcal{O}_{\bar K}$ their rings of integers, and $\Omega = \Omega_{\mathcal{O}_K}(\mathcal{O}_{\bar K})$ the
$\mathcal{O}_{\bar K}$-module of Kähler differentials of $\mathcal{O}_{\bar K}$ over $\mathcal{O}_K$. For a finite
extension $L$ of $K$ in $\bar K$ with ring of integers $\mathcal{O}_L$, let $\Omega_{\mathcal{O}_K}(\mathcal{O}_L)$ be
the module of Kähler differentials of $\mathcal{O}_L$ over $\mathcal{O}_K$. Then:

1. $\Omega$ is the direct limit of the $\Omega_{\mathcal{O}_K}(\mathcal{O}_L)$, over the finite extensions $L$ of $K$
   in $\bar K$, along the maps induced by the inclusions.
2. Each canonical map $\Omega_{\mathcal{O}_K}(\mathcal{O}_L) \to \Omega$ is injective.
3. If $\omega \in \Omega_{\mathcal{O}_K}(\mathcal{O}_L)$ has annihilator $\mathfrak{a}$ in
   $\Omega_{\mathcal{O}_K}(\mathcal{O}_L)$, the ideal of the $c \in \mathcal{O}_L$ with $c \omega = 0$, then the
   annihilator of $\omega$ in $\Omega$, the ideal of the $c \in \mathcal{O}_{\bar K}$ with $c \omega = 0$, is
   $\mathcal{O}_{\bar K} \mathfrak{a}$.

## Depends on

- [Module of Kähler differentials](../../algebras-and-differentials/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md),
  for the modules of differentials

## Proof depends on

- [The differentials of rings of integers are injective in towers](injectivity-of-differentials-in-towers.md), for
  the injectivity and the annihilators along the direct system

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: 2.5, p. 386, where Fontaine notes that $\Omega$ is
  this direct limit and derives the injectivity and the annihilator in $\Omega$ from Lemme 4. Fontaine states it for
  a field $K$ complete for a discrete valuation with perfect residue field of characteristic $p$ and a separable
  closure $K_s$ of $K$ (1.1); this page states the case of a finite extension of $\mathbb{Q}_p$, where $\bar K = K_s$.
