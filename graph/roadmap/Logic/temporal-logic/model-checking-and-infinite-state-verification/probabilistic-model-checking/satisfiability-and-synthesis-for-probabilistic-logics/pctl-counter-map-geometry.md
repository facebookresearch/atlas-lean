# Geometry of the PCTL counter maps

Fix a real number $0<\lambda<1/4$. Put $a_\lambda=(1-\sqrt{1-4\lambda})/2$, $b_\lambda=(1+\sqrt{1-4\lambda})/2$, and $I_\lambda=(a_\lambda,b_\lambda)$. On $I_\lambda\times[0,1]$, define

$$
\mathrm{Inc}(x,y)=\left(\frac{\lambda}{1-x},\frac{\lambda y}{1-x}\right),\qquad \mathrm{Dec}(x,y)=\left(\frac{x-\lambda}{x},\frac{y}{x}\right).
$$

For $v=(v_1,v_2)\in I_\lambda\times[0,1]$, set $w=\mathrm{Inc}(v)$. Then $w\in I_\lambda\times[0,1]$, $\mathrm{Dec}(w)=v$, $w_1<v_1$, and $w_2\le v_2$, with strict inequality in the second coordinate if $v_2>0$. Set $q=\mathrm{Inc}(w)$. Write $[p,r]$ for the closed line segment joining $p$ and $r$, and $\operatorname{slope}(p,r)=(r_2-p_2)/(r_1-p_1)$ when their first coordinates differ. The geometry of these iterates satisfies the following:

- $\operatorname{slope}((q_1,0),w)=\operatorname{slope}(w,v)$.
- If $0\le y<w_2$ and $u=(w_1,y)$, then $\operatorname{slope}(u,\mathrm{Dec}(u))<\operatorname{slope}(w,v)$.
- If $u\in[q,w]$, then $\mathrm{Dec}(u)\in[w,v]$.

Finally, $(\mathrm{Inc}^n(v))_1\to a_\lambda$ as $n\to\infty$, where $\mathrm{Inc}^n$ denotes $n$ iterations for $n\in\{0,1,2,\ldots\}$ and $\mathrm{Inc}^0$ is the identity.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Chodil and A. Kučera, "The Satisfiability and Validity Problems for Probabilistic Computational Tree Logic are Highly Undecidable", ICALP 2025, doi:10.4230/LIPIcs.ICALP.2025.151, arXiv:2504.19207v2, Section 4, Lemma 3; proof in Appendix B.
