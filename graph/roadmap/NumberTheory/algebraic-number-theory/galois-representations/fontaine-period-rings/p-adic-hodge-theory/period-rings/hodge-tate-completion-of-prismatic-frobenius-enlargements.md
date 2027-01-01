# Hodge–Tate completion of prismatic Frobenius enlargements

**Lemma (Bhatt–Scholze 2023, Lemma 6.7).** Let $p$ be a prime and let $K$ be a complete discretely valued extension of $\mathbb{Q}_p$ with perfect residue field and ring of integers $\mathcal{O}_K$. Let $R$ be a ring in the quasiregular semiperfectoid site of $\operatorname{Spf}(\mathcal{O}_K)$. Write $(A,I)=(\Delta_R,I_R)$ for its absolute prism, let $\varphi$ be its Frobenius, and choose a generator $d$ of the principal ideal $I$. For each integer $n\geq 0$, define

$$
A_n=A\langle\varphi^n(I)/p\rangle
=\bigl(A[u]/(pu-\varphi^n(d))\bigr)^\wedge_p,
$$

where $u$ is an indeterminate and $(-)^\wedge_p$ here denotes ordinary $p$-adic completion. Replacing $d$ by $ed$ for a unit $e$ rescales $u$ by the unit $\varphi^n(e)$ and gives the same $A$-algebra. The map induced by $A\to A_n$ is an isomorphism

$$
B_{\mathrm{dR}}^+(R)=(A[1/p])^\wedge_I
\xrightarrow{\ \sim\ } (A_n[1/p])^\wedge_I,
$$

where the completion on the right uses the extension of $I$ to $A_n[1/p]$.

**Proof.** First, $(A,I)$ is transversal, as shown by the argument in the proof of Bhatt–Scholze (2023, Lemma 4.11) and used at the start of their proof of Lemma 6.7. By quasi-syntomicity, $R$ is $p$-completely flat over $\mathcal{O}_K$. Since $\mathcal{O}_K$ is $p$-torsionfree, the derived reduction of $R$ modulo $p$ is $R\otimes_{\mathcal{O}_K}^L(\mathcal{O}_K/p)$, which is concentrated in degree zero; hence $R$ is $p$-torsionfree. The Hodge–Tate comparison gives $p$-complete flatness of $A/d=\Delta_R/I_R$ over $R$ (Bhatt–Scholze 2022, proof of Proposition 7.10). Therefore $(A/d)\otimes_{\mathbb{Z}}^L\mathbb{F}_p\simeq (A/d)\otimes_R^L(R/p)$ is concentrated in degree zero, so $A/d$ is $p$-torsionfree. Since $(A,(d))$ is a bounded prism, $d$ is a nonzerodivisor and $A$ is $d$-adically separated: $(d^m)\subseteq(p^m,d^m)$, and $A$ is separated for the latter ideals by Bhatt–Scholze (2023, Remark 2.4). If $pa=0$ in $A$, then $a=db$ for some $b\in A$ and $pb=0$; iterating shows $a\in d^mA$ for every $m$, so $a=0$. Also, if $da=pb$, reducing modulo $d$ shows $b\in dA$, and cancelling $d$ then gives $a\in pA$. Thus $p$ is a nonzerodivisor on $A$ and $d$ is a nonzerodivisor on $A/p$, the regular-sequence condition on $(p,d)$.

Since $p$ is a nonzerodivisor, the polynomial $pu-\varphi^n(d)$ has nonzerodivisor leading coefficient and is itself a nonzerodivisor on $A[u]$. Its reduction modulo $p$ is $-d^{p^n}$, a nonzerodivisor on $(A/p)[u]$, so $A[u]/(pu-\varphi^n(d))$ is $p$-torsionfree. Hence its ordinary and derived $p$-adic completions agree and are computed by $\operatorname{Kos}(A[u];pu-\varphi^n(d))^\wedge_p$, with derived completion of the Koszul complex. Derived completion commutes with taking the cone of multiplication by $d$, so the derived reduction of $A_n[1/p]$ modulo $d$ is

$$
\operatorname{Kos}(A[u];pu-\varphi^n(d),d)^\wedge_p[1/p],
$$

where $\operatorname{Kos}$ denotes the Koszul complex and derived $p$-completion is taken before inverting $p$. Since $\varphi$ lifts Frobenius, $\varphi^n(d)=d^{p^n}+ph$ for some $h\in A$. As $d$ is a nonzerodivisor on $A[u]$, reduce first modulo $d$ and change variables to $y=u-h$. The remaining relation is $py=0$. Since $A/d$ is $p$-torsionfree, $py$ is a nonzerodivisor on $(A/d)[y]$, so the Koszul complex before completion has only the ordinary quotient in degree zero. Evaluation at $y=0$ gives

$$
(A/d)[y]/(py)\longrightarrow (A/d)[y]/(y)\cong A/d
$$

with kernel $y(A/d)[y]/py(A/d)[y]$ killed by $p$. The quotient $A/d$ is already $p$-adically complete, since it is the $p$-torsionfree quotient of a bounded prism by its prism ideal. Thus completing at $p$ and then inverting $p$ identifies the derived reduction with $(A/d)[1/p]$ via the map induced by $A\to A_n$.

The reduction is concentrated in degree zero, so $d$ is a nonzerodivisor on $A_n[1/p]$, as it is on $A[1/p]$. Consequently the derived and ordinary reductions modulo every power of $d$ agree, as do the derived and classical $I$-adic completions. The isomorphism modulo $d$ induces isomorphisms modulo every power of $d$, by induction using the successive quotients of the $d$-adic filtration. Taking inverse limits gives the asserted isomorphism.

## Depends on

- [Prismatic de Rham period sheaves](prismatic-de-rham-period-sheaves.md), for the site $X_{\mathrm{qrsp}}$, the absolute prism of $R$ and its principal ideal, and $B_{\mathrm{dR}}^+(R)$.
- [Prisms and prismatic cohomology](../prisms-and-prismatic-cohomology.md), for bounded prisms, their Frobenius, and the Hodge–Tate comparison used to establish $p$-complete flatness of the Hodge–Tate quotient.

## Sources

- B. Bhatt and P. Scholze, “Prismatic F-crystals and crystalline Galois representations,” Cambridge J. Math. 11 (2023), 507–562, [arXiv:2106.14735v2](https://arxiv.org/abs/2106.14735v2), Remark 2.4 (p. 5) for completeness, Definition 2.9 (§2) for quasi-syntomic maps, the proof of Lemma 4.11 (p. 14) for transversality, and Lemma 6.7 and its proof (pp. 21–22) for the completion comparison.
- B. Bhatt and P. Scholze, “Prisms and prismatic cohomology,” Ann. of Math. 196 (2022), [arXiv:1905.08229v4](https://arxiv.org/abs/1905.08229v4), Proposition 7.10 and its proof (pp. 59–60) for the $p$-complete flatness of the Hodge–Tate quotient.
