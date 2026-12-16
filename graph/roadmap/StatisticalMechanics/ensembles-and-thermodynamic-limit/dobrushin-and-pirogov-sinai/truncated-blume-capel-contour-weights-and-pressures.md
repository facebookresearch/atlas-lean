# Truncated Blume–Capel contour weights and pressures

A smooth cutoff recursively suppresses a Blume–Capel contour when its interior favors another truncated phase too strongly.

Use the Blume–Capel model's contour types $q\in\{+,0,-\}$, ground-state energy densities

$$
e_\pm=\mp h-\lambda,
\qquad e_0=0,
$$

parameter region $U$, and constants $\rho=5^{-d}$ and $\rho_0=\rho/2$. A contour has *class* $n$ when $|\operatorname{int}\gamma|=n$. Fix a $C^1$ function $\chi:\mathbb R\to[0,1]$ with

$$
\chi(s)=1\quad(s\le\rho_0/4),
\qquad
\chi(s)=0\quad(s\ge\rho_0/2).
$$

For a class-zero contour, set

$$
\widehat w^q(\gamma)=w^q(\gamma)=e^{-\beta\lVert\gamma\rVert}.
$$

Suppose $\widehat w^q$ has been defined through class $n$. For a finite $c$-connected $\Lambda\Subset\mathbb Z^d$, let $\widehat\Xi_n^q(\Lambda)$ be the polymer partition function using only contours of class at most $n$ with weights $\widehat w^q$, and set

$$
\widehat Z_n^q(\Lambda)
 =e^{-\beta e_q|\Lambda|}\widehat\Xi_n^q(\Lambda),
\qquad
\widehat\psi_n^q
 =\lim_{k\to\infty}\frac1{\beta|B(k)|}
  \log\widehat Z_n^q(B(k)).
$$

For each fixed finite class, this limit exists by the subadditivity argument of Exercise 7.13; Proposition 7.34 supplies the required low-temperature stability inductively.

For every $n\ge0$,

$$
\widehat\psi_n^q\ge-e_q.
$$

**Definition (truncated contour weight).** For a contour $\gamma$ of type $q$ and class $n+1$, define

$$
\widehat w^q(\gamma)
 =e^{-\beta\lVert\gamma\rVert}
  \prod_{q'\in\{+,0,-\}}
  \left[
   \chi\!\left(
     (\widehat\psi_n^{q'}-\widehat\psi_n^q)
     |\operatorname{int}_{q'}\gamma|^{1/d}
   \right)
   \frac{Z^{q'}(\operatorname{int}_{q'}\gamma)}
        {Z^q(\operatorname{int}_{q'}\gamma)}
  \right].
$$

Thus $0\le\widehat w^q(\gamma)\le w^q(\gamma)$, and the cutoff is inactive whenever every competing truncated-pressure advantage, multiplied by the corresponding interior linear scale, is at most $\rho_0/4$.

## Depends on

- [Blume–Capel model, ground-state energies, and Peierls constant](blume-capel-model-ground-state-energies-and-peierls-constant.md): the Hamiltonian, $e_q$, $U$, $\rho$, and $\rho_0$
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): original Blume–Capel contour weights, surface energies, and labelled interiors
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): the pressure of each finite-class truncated polymer model

## Proof depends on

- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): recursive partition-function ratios in the original weights
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): cluster-expansion formula for $\widehat\psi_n^q$ once the finite-class weights are stable

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Exercise 7.13, Definitions 7.32–7.33, Proposition 7.34, and equations (7.61)–(7.63). [Public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
