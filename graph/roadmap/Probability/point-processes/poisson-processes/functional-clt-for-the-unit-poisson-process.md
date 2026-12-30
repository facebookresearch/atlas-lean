# Functional central limit theorem for the unit Poisson process

Let $Y$ be a [Poisson process](is-poisson-process.md) of rate $1$ with nondecreasing right-continuous paths and $Y(0)=0$, and for integers $N\ge1$ put

$$
B^N(u)=\frac{Y(Nu)-Nu}{\sqrt N}\qquad(u\ge0).
$$

Let $B$ be a standard Brownian motion and $T>0$. There are random elements $Z^N$ of $C([0,T])$, each a function of $Y$, such that

$$
\sup_{0\le u\le T}\bigl|B^N(u)-Z^N(u)\bigr|\longrightarrow0\ \text{ in probability},\qquad Z^N\longrightarrow B\ \text{ in distribution in }C([0,T]).
$$

Consequently $B^N\to B$ in distribution in the [Skorokhod space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md) $D([0,T])$.

For independent processes $Y_1,\dots,Y_m$ the elements $Z^N_1,\dots,Z^N_m$ are independent for each $N$ and converge jointly in distribution in $C([0,T])^m$ to independent Brownian motions.

## Depends on

- [Poisson process](is-poisson-process.md)
- [Skorokhod space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)

## Proof depends on

- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Converging together in a pseudo-emetric space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)
- [The J1 distance is at most the uniform distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/edist-le-i-sup-edist.md)
- [Continuous mapping theorem](../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md), for the map $z \mapsto \sqrt K\, z(\cdot/K)$

## Expansion

A good expansion applies Donsker's theorem to the increments $Y(j+1)-Y(j)-1$ and compares $B^N$ with the polygon through its values at the multiples of $1/N$. A place in the book of Billingsley or of Ethier and Kurtz where this limit is stated is to be found.

## Sources

- ATLAS, [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md), for the polygonal process only. The statement and its proof are derived here.
