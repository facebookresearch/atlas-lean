# Weak compactness of normalized Boltzmann gain and loss terms

Let $(f_n)$ be the DiPerna–Lions truncated approximations, and let $Q_n^+$ and $Q_n^-$ be the gain and loss parts of their normalized collision operators. For every $\theta>0$ and $R>0$, each of the two sequences

$$
\left(\frac{Q_n^+(f_n,f_n)}{1+f_n}\right)_n,
\qquad
\left(\frac{Q_n^-(f_n,f_n)}{1+f_n}\right)_n
$$

is relatively weakly compact in

$$
L^1\big((0,\theta)\times\mathbb{R}^d_x\times B_R(0)_v\big).
$$

For the loss term this follows from the collision-frequency growth condition at infinity, imposed uniformly in $n$, and the uniform moment and entropy bounds. For the gain term, the entropy-production estimate supplies the comparison

$$
Q_n^+(f_n,f_n)
\le K Q_n^-(f_n,f_n) + \frac{4}{\log K}\,e_n(f_n)
$$

for every $K>1$.

## Depends on

- [DiPerna–Lions truncated Boltzmann approximations](diperna-lions-truncated-boltzmann-approximations.md): the normalized collision operators and uniform estimates

## Proof depends on

- [Dunford–Pettis weak compactness criterion](../../../Analysis/banach-spaces/duality-and-weak-topologies/dunford-pettis-compactness.md): weak compactness from uniform integrability and tightness
- [Conservation laws and a priori estimates for smooth Boltzmann solutions](diperna-lions-conservation-laws-and-apriori-estimates.md): nonnegativity and control of entropy production

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §5.1, Proposition 4 and Eq. (5.1), p. 269, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
