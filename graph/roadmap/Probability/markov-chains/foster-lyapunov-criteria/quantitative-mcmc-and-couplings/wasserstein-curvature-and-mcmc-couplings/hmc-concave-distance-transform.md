# Concave distance transform for HMC contraction

For real parameters $a>0$ and $R_1>0$, define $f_{a,R_1}:[0,\infty)\to[0,\infty)$ by

$$
f_{a,R_1}(r)=\int_0^r e^{-a\min\{s,R_1\}}\,ds.
$$

For every integer $d\ge1$, the associated distance on $\mathbb R^d$ is $d_{a,R_1}(x,y)=f_{a,R_1}(\|x-y\|)$, where $\|\cdot\|$ is the Euclidean norm. The transform vanishes at zero, is strictly increasing and concave, and is affine on $[R_1,\infty)$. It satisfies

$$
e^{-aR_1}r\le f_{a,R_1}(r)\le r\qquad(r\ge0).
$$

Since the integrand is nonincreasing, the increment over an interval of length $s\ge0$ is at most $f_{a,R_1}(s)$. This gives subadditivity, so the Euclidean triangle inequality yields the triangle inequality for $d_{a,R_1}$. The two comparison constants do not depend on $d$.

## Remarks

For exact HMC with integration time $T>0$ and separation parameter $\mathcal R\ge0$, the authors use $a=T^{-1}$ and $R_1=\tfrac52(\mathcal R+T)$. The numbered locators refer to the arXiv preprint rather than the refereed journal version.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see §2.5.2, (25)–(26) and (29)–(30) (p. 13).
