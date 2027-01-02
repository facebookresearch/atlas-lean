# Approximation by an independent Bernoulli process

In a dependent Bernoulli setting with nonempty countable index set $I$, let $X=(X_\alpha)_{\alpha\in I}$ have means $p_\alpha>0$ and $\sum_\alpha p_\alpha<\infty$. Choose neighbourhoods $B_\alpha$ containing $\alpha$, and let $b_1,b_2,b_3$ be the corresponding Chen–Stein coefficients, with $b_3$ conditioning on the entire configuration outside $B_\alpha$. Let $X'$ be a process of mutually independent Bernoulli variables with the same respective means; no common probability space with $X$ is assumed. Write $\|\mathcal L(X)-\mathcal L(X')\|$ for the source's total variation norm, equal to twice the total variation distance $d_{\rm TV}(P,Q)=\sup_A|P(A)-Q(A)|$ on the product space. Then

$$\|\mathcal L(X)-\mathcal L(X')\|\le 2(2b_1+2b_2+b_3)+2\sum_{\alpha\in I}p_\alpha^2.$$

## Depends on

- [Bernoulli Setting](bernoulli-setting.md)
- [B₁](b.md)
- [B₂](b-2.md)
- [Coefficient b₃](b-3.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Total variation distance between finite measures](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Poisson process approximation](tv-dist-process-le.md)

## Proof sketch

Let $Y$ have independent Poisson coordinates of means $p_\alpha$. Regard the Bernoulli processes as processes with values in $\mathbb N^I$. The process approximation controls the distance from $X$ to $Y$. A Bernoulli law of mean $p$ and a Poisson law of mean $p$ have total variation distance $d_{\rm TV}\le p^2$, equivalently source norm at most $2p^2$ (Arratia–Goldstein–Gordon, p. 406), by comparing their masses at $0$, at $1$, and above $1$. Couple the two coordinate laws with this mismatch bound independently across the coordinates, and sum the mismatch probabilities to bound $d_{\rm TV}(\mathcal L(Y),\mathcal L(X'))$. The triangle inequality gives the result. Viewing the Bernoulli laws as laws on $\mathbb N^I$ does not change their distance.

## Expansion

Formalize the one-coordinate comparison, its countable product coupling, and the transfer through the dependent Bernoulli to independent Poisson bound. In the event-supremum convention the bound reads $d_{\rm TV}(\mathcal L(X),\mathcal L(X'))\le 2b_1+2b_2+b_3+\sum_{\alpha}p_\alpha^2$, exactly half of the norm bound stated above.

## Sources

- R. Arratia, L. Goldstein and L. Gordon, *Poisson Approximation and the Chen–Stein Method*, Statistical Science **5** (1990), 403–434, Theorems 2 and 3, p. 406. The statement uses the source's total variation norm, which is twice the event-supremum total variation distance $d_{\rm TV}$. <https://doi.org/10.1214/ss/1177012015> ([author-hosted copy, p. 406](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/pacs.pdf#page=4)).
