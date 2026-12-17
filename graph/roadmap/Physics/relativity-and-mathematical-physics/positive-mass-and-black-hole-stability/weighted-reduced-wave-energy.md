# Weighted energy inequality for the reduced wave operator

Let $0\le t_1<t_2<\infty$, $D=[t_1,t_2]\times\mathbb R^3$, and $x^0=t$. Let $g$ be a smooth Lorentzian metric on a neighborhood of $D$ and $g^{\alpha\beta}$ its inverse components. Write $\eta^{\alpha\beta}=\operatorname{diag}(-1,1,1,1)^{\alpha\beta}$ for the inverse Minkowski metric and $H^{\alpha\beta}=g^{\alpha\beta}-\eta^{\alpha\beta}$. Assume the Euclidean matrix norm $(\sum_{\alpha,\beta=0}^3|H^{\alpha\beta}|^2)^{1/2}$ is at most $1/2$ throughout $D$. Let $\phi$ be smooth and real-valued on a neighborhood of $D$, and set $F=g^{\alpha\beta}\partial_\alpha\partial_\beta\phi$. Write $r=|x|$, $q=r-t$, and $\omega=x/r$ for $r>0$. Let $w:\mathbb R\to[0,\infty)$ be nondecreasing and locally Lipschitz, and let $w'$ denote its almost-everywhere derivative. Define $|\partial\phi|^2=|\partial_t\phi|^2+|\nabla_x\phi|^2$, $E(t)=\int_{\mathbb R^3}|\partial\phi(t,x)|^2w(r-t)\,dx$, and

$$
|\bar\partial\phi|^2=|\partial_t\phi+\omega\cdot\nabla_x\phi|^2+|\nabla_x\phi|^2-|\omega\cdot\nabla_x\phi|^2.
$$

The latter expression is used only almost everywhere, so no value at $r=0$ is needed. Assume $E(t_1)$ and the two error integrals below are finite, and that $\lim_{R\to\infty}\int_{t_1}^{t_2}\int_{|x|=R}|\partial\phi|^2w(R-t)\,dS\,dt=0$, where $dS$ is Euclidean surface measure. Then

$$
\begin{aligned}
E(t_2)+2\int_D |\bar\partial\phi|^2 w'(q)\,dx\,dt
&\le 4E(t_1)\\
&\quad+2\int_D\big|2(\partial_\alpha H^{\alpha\beta})\partial_\beta\phi\,\partial_t\phi-(\partial_t H^{\alpha\beta})\partial_\alpha\phi\,\partial_\beta\phi+2F\partial_t\phi\big|\,w(q)\,dx\,dt\\
&\quad+2\int_D\big|H^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi+2(\omega_i H^{i\beta}-H^{0\beta})\partial_\beta\phi\,\partial_t\phi\big|\,w'(q)\,dx\,dt.
\end{aligned}
$$

Repeated Greek indices are summed from $0$ through $3$, and repeated spatial indices $i$ from $1$ through $3$. The derivative $\partial_\alpha$ is the coordinate derivative with respect to $x^\alpha$, and $dx\,dt$ is coordinate Lebesgue measure.

## Depends on

- [Minkowski Bilin](../conformal-compactification-of-minkowski-space/minkowski-bilin.md)

## Proof depends on

None.

## Sources

- H. Lindblad and I. Rodnianski, "The global stability of Minkowski space-time in harmonic gauge", Annals of Mathematics 171 (2010), 1401–1477, https://doi.org/10.4007/annals.2010.171.1401, §6, Lemma 6.1, (6.2)–(6.3), pp. 1431–1432.
