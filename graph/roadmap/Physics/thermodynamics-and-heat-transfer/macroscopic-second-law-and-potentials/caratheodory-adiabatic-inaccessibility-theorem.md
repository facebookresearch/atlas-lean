# Carathéodory's adiabatic inaccessibility theorem for the existence of entropy

If arbitrarily close to every state there are states that cannot be reached along adiabatic paths, then the nowhere-vanishing heat form is locally integrable: near each state it equals a nonvanishing integrating factor times the differential of an entropy function.

Let $n\ge2$, let $\Sigma\subseteq\mathbb{R}^n$ be open and connected, and let $\omega=\sum_{i=1}^n a_i(x)\,dx^i$ be a smooth $1$-form on $\Sigma$ with $\omega(x)\ne0$ for every $x\in\Sigma$ (the heat form of a simple thermodynamic system in coordinates $x$). A piecewise $C^1$ curve $\gamma:[0,1]\to\Sigma$ is *adiabatic* if $\omega_{\gamma(s)}(\dot\gamma(s))=0$ at every $s$ where $\gamma$ is differentiable. For an open set $U\subseteq\Sigma$ and $x\in U$, let $\mathcal{A}_U(x)$ be the set of endpoints $\gamma(1)$ of adiabatic curves with $\gamma(0)=x$ and $\gamma([0,1])\subseteq U$.

*Carathéodory's principle.* For every $x\in\Sigma$ and every open neighborhood $U\subseteq\Sigma$ of $x$, the set $\mathcal{A}_U(x)$ is not a neighborhood of $x$; that is, $U$ contains points arbitrarily close to $x$ that are adiabatically inaccessible from $x$ within $U$.

*Theorem.* Under Carathéodory's principle, $\omega\wedge d\omega=0$ on $\Sigma$, and every $x_0\in\Sigma$ has a connected open neighborhood $V$ with smooth functions $T,S:V\to\mathbb{R}$ such that

$$\omega=T\,dS\quad\text{on }V,\qquad T>0\text{ on }V,\qquad dS\ne0\text{ on }V.$$

The sign normalization $T>0$ is possible because a continuous nowhere-zero function on a connected set has constant sign, and replacing $(T,S)$ by $(-T,-S)$ flips it. Conversely, if $\omega=T\,dS$ on such a neighborhood $V$ of $x_0$, adiabatic curves contained in $V$ stay in level sets of $S$, so for every $x\in V$ and every open neighborhood $U\subseteq V$ of $x$ the set $\mathcal{A}_U(x)$ is not a neighborhood of $x$. This converse is only about curves inside $V$: an adiabatic curve that leaves $V$ can return to it on another level set of $S$. For $n=2$ every nonvanishing $1$-form satisfies $\omega\wedge d\omega=0$, and the content of the theorem is in dimension $n\ge3$.

## Context

Graduate thermodynamics and differential geometry. Carathéodory's axiomatization derives the existence of entropy as a state function from an accessibility principle instead of heat engines. The conclusion is local; global integrating factors and the identification of $T$ with an absolute temperature need further hypotheses (for example on composite systems in thermal contact).

## Depends on

None.

## Proof depends on

- [Rashevskii–Chow theorem](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/rashevskii-chow.md)
- [Local first integrals of an involutive distribution](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/local-first-integrals.md)

## Expansion

Suppose $(\omega\wedge d\omega)(p)\ne0$ at some $p\in\Sigma$. This is an open condition, so it holds on a neighborhood $W$ of $p$, and there the corank-one distribution $\mathcal{D}=\ker\omega$ is not involutive: for local frame fields $X,Y$ of $\mathcal{D}$ with $d\omega(X,Y)\ne0$ one has $\omega([X,Y])=-d\omega(X,Y)\ne0$, so $\mathcal{D}+[\mathcal{D},\mathcal{D}]=T\Sigma$ on $W$. Applied to a local frame $f_1,\dots,f_{n-1}$ of $\mathcal{D}$ on a small connected open $W'\subseteq U\cap W$ around $p$, the Rashevskii–Chow theorem joins $p$ to every point of $W'$ by a trajectory of $\dot x=\sum_iu_if_i(x)$ inside $W'$; it gives bounded measurable controls, and a refinement to piecewise-constant controls, whose trajectories are piecewise $C^1$ curves tangent to $\mathcal{D}$, bridges to the piecewise $C^1$ adiabatic curves used here. Then $\mathcal{A}_U(p)\supseteq W'$, contradicting the principle at $p$. Hence $\omega\wedge d\omega\equiv0$, so $\mathcal{D}$ is involutive, and a local first integral $S$ with $\ker dS=\ker\omega$ gives $\omega=T\,dS$ with $T\ne0$; on a connected neighborhood fix the sign to get $T>0$. A good expansion adds a planned page for that piecewise-constant refinement of accessibility, for the equivalence of $\omega\wedge d\omega=0$ with involutivity of $\ker\omega$, and for the passage from a local first integral of $\ker\omega$ to an integrating factor.

## Sources

- C. Carathéodory, *Untersuchungen über die Grundlagen der Thermodynamik*, Mathematische Annalen 67 (1909), no. 3, 355–386, doi:10.1007/bf01450409.
- E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96, doi:10.1016/s0370-1573(98)00082-9 (discussion of Carathéodory's principle).
