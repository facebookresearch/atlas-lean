# Mean and variance of collision and cross-collision counts

Take independent samples of
sizes $k,l$ on a finite set, the first i.i.d. with masses $p_a$ and the second i.i.d. with
masses $q_a$. Let $C$ count unordered equal pairs of positions in the first sample and $D$
count equal pairs with one position in each sample. Put $s=\sum_a p_a^2$,
$t_3=\sum_a p_a^3$, $t=\sum_a p_aq_a$, $u=\sum_a p_aq_a^2$, and $v=\sum_a p_a^2q_a$.
Then $E[C]=\binom{k}{2}s$ and
$\operatorname{Var}(C)=\binom{k}{2}(s-s^2)+k(k-1)(k-2)(t_3-s^2)$.
Also $E[D]=klt$,
$E[D^2]=klt+k(k-1)lv+kl(l-1)u+k(k-1)l(l-1)t^2$, and
$E[CD]=k(k-1)(k-2)lst/2+k(k-1)lv$.

## Sources

- I. Diakonikolas, T. Gouleakis, J. Peebles and E. Price, *Collision-based Testers are Optimal for Uniformity and Closeness*, [§2.1, Lemma 2 and proof of Lemma 3, pp. 4–5; §3, p. 8](https://arxiv.org/pdf/1611.03579#page=4). Section 2.1 gives the mean and exact variance of the within-sample count. Section 3 defines the cross-count for equal sample sizes. The displayed cross- and mixed-moment identities for arbitrary $k,l$ are not stated there and are proved here.
