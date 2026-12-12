# Hunt–Stein theorem

If a testing problem is invariant under an amenable group, nothing is lost by restricting to invariant tests in the maximin sense: the best invariant test is maximin among all tests.

**Theorem (Hunt–Stein).** Let $\{P_\theta : \theta \in \Theta\}$ be a dominated family on a sample space $\mathcal{X}$, and let $G$ be a locally compact group acting measurably on $\mathcal{X}$ and on $\Theta$ such that $P_{g\theta}(gA) = P_\theta(A)$, with the testing problem $H_0 : \theta \in \Theta_0$ against $\theta \in \Theta_1$ invariant ($g\Theta_j = \Theta_j$). Assume $G$ is second countable and amenable in the sense that there exist probability measures $\nu_n$ on $G$ with $\nu_n(Bg) - \nu_n(B) \to 0$ uniformly in Borel sets $B$, for each $g \in G$, that the action $(g, x) \mapsto gx$ is jointly measurable, and that the family is dominated by a $\sigma$-finite measure $\mu$ that is quasi-invariant ($\mu(gA) = 0 \iff \mu(A) = 0$). Then for every test $\phi$ there is a test $\psi$ with

$$
\sup_{\theta \in \Theta_0} \mathbb{E}_\theta \psi \le \sup_{\theta \in \Theta_0} \mathbb{E}_\theta \phi, \qquad \inf_{\theta \in \Theta_1'} \mathbb{E}_\theta \psi \ge \inf_{\theta \in \Theta_1'} \mathbb{E}_\theta \phi
$$

for every $G$-invariant subset $\Theta_1' \subseteq \Theta_1$, where $\psi$ is almost invariant ($\psi(gx) = \psi(x)$ for $\mu$-almost every $x$, for each $g$) and, under the stated conditions, equal $\mu$-almost everywhere to a $G$-invariant test. Consequently, if an invariant test is uniformly most powerful among invariant level-$\alpha$ tests, it is maximin among all level-$\alpha$ tests over every invariant set of alternatives.

## Expansion

The node needs: invariance of the testing problem and the induced action on tests, $\phi \mapsto \phi \circ g$; averaging tests by $\phi_n(x) = \int \phi(gx)\, \nu_n(dg)$; weak-star compactness of the set of tests in $L^\infty(\mu)$, so a subnet of $(\phi_n)$ converges weak-star to some $\psi$ (no subsequence is claimed); the almost-invariance of $\psi$ from the asymptotic right invariance of $\nu_n$; and the theorem that, for a second-countable locally compact group acting jointly measurably with a quasi-invariant dominating measure, every almost-invariant test agrees almost everywhere with an invariant one (constructed by averaging against Haar measure on a common conull set). Level and minimal power over invariant sets are preserved because averaging does not increase suprema nor decrease infima of orbit-invariant power functions.

## Depends on

- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Proof depends on

- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, Section 8.5, <https://doi.org/10.1007/0-387-27605-X>.
- J. Kiefer, "Invariance, minimax sequential estimation, and continuous time processes", *The Annals of Mathematical Statistics*, 1957, Section 2, <https://doi.org/10.1214/aoms/1177706874>.
