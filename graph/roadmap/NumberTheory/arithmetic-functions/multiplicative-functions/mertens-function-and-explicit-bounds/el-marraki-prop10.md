# Stieltjes upgrade from $|N(u)|$ to $|M(x)|$ (Section 5 zero-free-region form)

Let $M(u)=\sum_{1\le n\le\lfloor u\rfloor}\mu(n)$ and
$N(u)=\sum_{1\le n\le\lfloor u\rfloor}\mu(n)\log n$, where $\mu$ is the Möbius function.
Let $\alpha$ be a nonnegative integer and $C,K_C,\varepsilon_0,\varepsilon,T,x$ be real, with
$C\ge e^{e^2}$, $\varepsilon_0,\varepsilon>0$, $\log C\le 0.9T$, $10(\alpha+1)\le T$ and $x\ge e^T$.
Assume $|M(C)|\le K_C C$ and the bounds

$$
|N(u)|\le \varepsilon_0\frac{u(\log\log u)^{2\alpha+2}}{(\log u)^\alpha}\quad(u\ge C),\qquad
|N(u)|\le \varepsilon\frac{u(\log\log u)^{2\alpha+2}}{(\log u)^\alpha}\quad(u\ge e^T).
$$

The cutoff bound implies $K_C\ge 0$, since $C>0$. Then

$$
|M(x)|\le B\frac{x(\log\log x)^{2\alpha+2}}{(\log x)^{\alpha+1}},
$$

where

$$
B=\varepsilon
+\left(K_C+\frac{\varepsilon_0(\log\log C)^{2\alpha+2}}{(\log C)^{\alpha+1}}\right)
\frac{C T^{\alpha+1}}{e^T(\log T)^{2\alpha+2}}
+\frac{\varepsilon_0 T^{\alpha+1}(\log\log C)^{2\alpha+2}}
{(\log C)^{\alpha+2}e^{T/10}(\log T)^{2\alpha+2}}
+\frac{\varepsilon_0}{(0.9)^{\alpha+2}T}.
$$

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 10, eq. (5.4), pp. 428–429. The bound above generalises the non-strict estimate in the proof on p. 429. Substituting $C=e^{189}$, $K_C=1/4345$ and $\varepsilon_0=\varepsilon$ recovers the coefficient of (5.4), not the strict inequality stated on p. 428 for $x>e^T$.
