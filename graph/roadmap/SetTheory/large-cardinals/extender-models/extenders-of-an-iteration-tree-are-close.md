# The extenders of an iteration tree are close to the models they apply to

Let $\mathcal M$ be a premouse with $\Sigma_0$ code $C_0(\mathcal M)$, as on [fine extender sequences and premice](fine-extender-sequences-and-premice.md), and let $E$ be a $(\kappa, \lambda)$ extender over $C_0(\mathcal M)$, as on [extenders and their ultrapowers](extender-over-a-transitive-model.md), with components $E_a = \{ x : (a, x) \in E \}$ for $a \in [\lambda]^{<\omega}$. Then $E$ is *close to* $C_0(\mathcal M)$, or to $\mathcal M$, if for every $a \in [\lambda]^{<\omega}$:

1. $E_a$ is $\Sigma_1$-definable over $C_0(\mathcal M)$ from parameters; and
2. if $A \in C_0(\mathcal M)$ and $C_0(\mathcal M) \models |A| \le \kappa$, then $E_a \cap A \in C_0(\mathcal M)$.

Let $k \le \omega$, let $\mathcal M$ be a $k$-sound premouse, and let $\mathcal T$ be a $k$-maximal iteration tree on $\mathcal M$, as on [iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md), with extenders $E_\alpha$, where $E_\alpha$ is applied at move $\alpha + 1$ to the initial segment $\mathcal M^*_{\alpha+1}$ of the model $\mathcal M_{\operatorname{pred}_T(\alpha+1)}$. Then for every $\alpha$ with $\alpha + 1 < \operatorname{lh}(\mathcal T)$, $E_\alpha$ is close to $\mathcal M^*_{\alpha+1}$.

## Depends on

- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md), for premice and their $\Sigma_0$ codes $C_0(\mathcal M)$
- [Extenders and their ultrapowers](extender-over-a-transitive-model.md), for $(\kappa, \lambda)$ extenders and their components $E_a$
- [Iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md), for $k$-maximal iteration trees, their extenders $E_\alpha$ and the models $\mathcal M^*_{\alpha+1}$

## Proof depends on

None among the pages: Steel calls the proof a straightforward induction and refers it to Mitchell–Steel (1994), 6.1.5, which is not read here.

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §2.4, Definition 2.22 (p. 20); §3.1, Lemma 3.6 (p. 26), stated there, with its proof referred to Mitchell–Steel [26, 6.1.5], not read. Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); read in the author's copy, not confirmed against the published text.
- W. J. Mitchell and J. R. Steel, *Fine Structure and Iteration Trees*, Lecture Notes in Logic 3, Springer, 1994, 6.1.5, as cited by Steel, p. 26 (not read).
