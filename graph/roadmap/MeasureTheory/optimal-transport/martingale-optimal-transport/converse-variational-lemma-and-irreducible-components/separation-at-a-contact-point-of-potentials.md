# Separation of a martingale plan at a contact point of potentials

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, $\pi$ a martingale transport plan from $\mu$ to $\nu$, and $s \in \mathbb R$. Then

$$\pi\bigl(]-\infty, s[ \times ]-\infty, s] \,\cup\, \{(s, s)\} \,\cup\, ]s, \infty[ \times [s, \infty[\bigr) = 1$$

if and only if $u_\mu(s) = u_\nu(s)$. In particular, if this holds for one martingale plan from $\mu$ to $\nu$, it holds for all of them.

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Potential functions of measures with finite first moment](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md)

## Proof

For a probability $\rho$ with finite first moment and mean $m$, $|z - s| = 2(z - s)^+ - (z - s)$ gives $u_\rho(s) = 2 \int (z - s)^+\,d\rho - (m - s)$; since $\mu$ and $\nu$ have the same mean, $u_\mu(s) = u_\nu(s)$ if and only if $\int (x - s)^+\,d\mu = \int (y - s)^+\,d\nu$. Write $E$ for integrals under $\pi$ in the coordinates $(x, y)$. Then

$$E[(y - s)^+] \ge E[(y - s)^+ 1_{\{x > s\}}] \ge E[(y - s) 1_{\{x > s\}}] = E[(x - s) 1_{\{x > s\}}] = E[(x - s)^+],$$

where the equality in the middle uses the martingale property on the event $\{x > s\}$. The first inequality is an equality exactly when $y \le s$ almost surely on $\{x \le s\}$, and the second exactly when $y \ge s$ almost surely on $\{x > s\}$. So $u_\mu(s) = u_\nu(s)$ if and only if $\pi$ is concentrated on $\{x \le s, y \le s\} \cup \{x > s, y \ge s\}$. On $\{x = s\}$, the conditional laws then live on $]-\infty, s]$ and have barycenter $s$, so they are the Dirac mass at $s$; hence this set and the set in the statement differ by a $\pi$-null set.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.1, Lemma A.5.
- M. Beiglböck, P. Henry-Labordère and F. Penkner, "Model-independent bounds for option prices: a mass transport approach", *Finance and Stochastics* 17(3):477–501, 2013, <https://doi.org/10.1007/s00780-013-0205-8>, read from the copy that the first author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file BHLP_05_21.pdf): Lemma 4.2 and its proof, stated there with the call prices $\int (z - s)^+\,d\rho$.
