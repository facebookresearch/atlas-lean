# Lebesgue decomposition theorem for complex measures

Let $(X, \mathcal{S})$ be a measurable
space, let $\mu$ be a (positive) measure on $(X, \mathcal{S})$, not necessarily σ-finite, and let
$\nu$ be a complex measure on $(X, \mathcal{S})$, that is, a countably additive function
$\mathcal{S} \to \mathbb{C}$. Then there is exactly one pair $(\nu_a, \nu_s)$ of complex measures on
$(X, \mathcal{S})$ such that

* $\nu = \nu_a + \nu_s$;
* $\nu_a$ is absolutely continuous with respect to $\mu$: $\nu_a(E) = 0$ for every
  $E \in \mathcal{S}$ with $\mu(E) = 0$;
* $\nu_s$ and $\mu$ are singular with respect to each other: there is $A \in \mathcal{S}$ such that
  $\nu_s(E) = 0$ for every $E \in \mathcal{S}$ with $E \subseteq A$, and $\mu(E) = 0$ for every
  $E \in \mathcal{S}$ with $E \subseteq X \setminus A$.

## Sources

- proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
