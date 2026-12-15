# Disintegration of a joint law by the conditional distribution

Let $\alpha$ and $\beta$ be measurable spaces, let $\Omega$ be a nonempty standard Borel space, let $\mu$ be a finite
measure on $\alpha$, and let $X : \alpha \to \beta$ and $Y : \alpha \to \Omega$ be $\mu$-almost everywhere measurable
maps. Write $\mu_X$ for the image of $\mu$ under $X$ and $\mu_{X,Y}$ for its image under $a \mapsto (X(a), Y(a))$,
and let $\kappa$ be the conditional distribution of $Y$ given $X$ under $\mu$: the Markov kernel from $\beta$ to
$\Omega$ obtained by disintegrating $\mu_{X,Y}$. Write $\mu_X \otimes \kappa$ for the composition-product of $\mu_X$
and $\kappa$, the measure on $\beta \times \Omega$ with

$$
(\mu_X \otimes \kappa)(E) = \int_\beta \kappa(x)\big(\{\omega \in \Omega : (x, \omega) \in E\}\big) \, d\mu_X(x)
$$

for every measurable set $E \subseteq \beta \times \Omega$, the integral being an integral of a function with values
in $[0, \infty]$. Then

$$
\mu_X \otimes \kappa = \mu_{X,Y}.
$$
