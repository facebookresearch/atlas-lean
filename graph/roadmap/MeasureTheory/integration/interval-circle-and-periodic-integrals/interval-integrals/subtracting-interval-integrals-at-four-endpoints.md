# Subtracting interval integrals at four endpoints

Let $\mu$ be a measure on the Borel sets of $\mathbb R$, let $E$ be a real normed vector space and let $f\colon\mathbb R\to E$.
For $u,v\in\mathbb R$, write

$$
I(u,v)=\int_{(u,v]} f\,d\mu-\int_{(v,u]} f\,d\mu.
$$

These are Bochner set integrals. A set integral is taken to be zero when $E$ is incomplete or $f$ is not integrable on that set.
Interval integrability between $u$ and $v$ means integrability on both $(u,v]$ and $(v,u]$.

Let $a,b,c,d$ be real numbers. Suppose $f$ is interval integrable for $\mu$ between $a$ and $b$, between $c$ and $d$, and between $a$ and $c$. Then

$$
I(a,b)-I(c,d)=I(d,b)-I(c,a).
$$

There is no order restriction on the four endpoints. Coincident endpoints are allowed, with $I(u,u)=0$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`intervalIntegral.integral_interval_sub_interval_comm'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1144-L1149 "intervalIntegral.integral_interval_sub_interval_comm'").
