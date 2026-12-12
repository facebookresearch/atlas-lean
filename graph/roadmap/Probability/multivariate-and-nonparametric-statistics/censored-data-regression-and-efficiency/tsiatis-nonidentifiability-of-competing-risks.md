# Tsiatis' nonidentifiability theorem for competing risks

From competing-risks data, which record only the first failure time and its cause, the joint law of the latent failure times is not identifiable: an independent model and a strongly dependent one both reproduce any given observable law.

**Theorem (Tsiatis).** Let $k \ge 2$ and let $(T_1, \dots, T_k)$ be latent failure times with values in $(0, \infty]$ such that the observable pair $(T, J)$, $T = \min_j T_j < \infty$ almost surely and $J = \operatorname{argmin}_j T_j$ (ties having probability zero), has subdistribution functions $F_j(t) = \mathbb{P}(T \le t, J = j)$ that are absolutely continuous with densities $f_j$, with $\mathbb{P}(T > t) > 0$ for all $t$ and $\mathbb{P}(J = j) > 0$ for at least two indices $j$. Let $\lambda_j(t) = f_j(t)/\mathbb{P}(T > t)$ and $\Lambda_j(t) = \int_0^t \lambda_j$. Then:

(i) independent latent times $T_1^\ast, \dots, T_k^\ast$ with values in $(0, \infty]$ and $\mathbb{P}(T_j^\ast > t) = e^{-\Lambda_j(t)}$ (so $T_j^\ast = \infty$ with probability $e^{-\Lambda_j(\infty)}$; all $T_j^\ast$ are finite if every $\Lambda_j(t) \to \infty$) satisfy $(\min_j T_j^\ast, \operatorname{argmin}_j T_j^\ast) \overset{d}{=} (T, J)$;

(ii) the dependent latent times $T_J' = T$ and $T_l' = T + 1$ for $l \ne J$ also satisfy $(\min_j T_j', \operatorname{argmin}_j T_j') \overset{d}{=} (T, J)$;

(iii) the joint laws in (i) and (ii) differ. Consequently the joint distribution of $(T_1, \dots, T_k)$, and in particular whether the latent times are independent, is not identifiable from the law of $(T, J)$.

## Expansion

The node needs: cause-specific hazards and the identity $\mathbb{P}(T > t) = \exp(-\sum_j \Lambda_j(t))$ for absolutely continuous subdistributions; for (i), the computation $\mathbb{P}(\min_l T_l^\ast \in dt, J^\ast = j) = \lambda_j(t)\prod_l e^{-\Lambda_l(t)}\, dt = f_j(t)\, dt$, allowing the value $\infty$ when a cumulative hazard stays bounded (the latent time of that cause is then infinite with positive probability, even if its hazard never vanishes, as for $\lambda_j(t) = e^{-t}$); for (ii), the observable pair is preserved by construction; for (iii), pick causes $j \ne l$ with $\mathbb{P}(J = j) > 0$: under (ii) $\mathbb{P}(T_l' = T_j' + 1, J' = j) = \mathbb{P}(J = j) > 0$, while under (i) $T_l^\ast$ and $T_j^\ast$ are (unconditionally) independent and the law of $T_l^\ast$ restricted to $(0, \infty)$ is atomless, so by Fubini $\mathbb{P}(T_l^\ast = T_j^\ast + 1, T_j^\ast < \infty) = \int_{(0,\infty)}\mathbb{P}(T_l^\ast = t + 1)\,\mathbb{P}(T_j^\ast \in dt) = 0$, and intersecting with $\{J^\ast = j\} \subseteq \{T_j^\ast < \infty\}$ gives $\mathbb{P}(T_l^\ast = T_j^\ast + 1, J^\ast = j) = 0$. Independence is used before, not after, conditioning on the identity of the minimum.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Tsiatis, "A nonidentifiability aspect of the problem of competing risks", *Proceedings of the National Academy of Sciences of the USA*, 1975, Theorem, <https://doi.org/10.1073/pnas.72.1.20>.
