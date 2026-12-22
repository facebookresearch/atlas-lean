# A rectangular Gaussian matrix conditioned on two-sided linear observations

Conditioning an i.i.d. rectangular Gaussian matrix on its action on fixed column spaces leaves an independent Gaussian matrix projected onto the two orthogonal complements.

Let $A\in\mathbb R^{n\times N}$ have independent $\mathcal N(0,1/n)$ entries. Let $Q\in\mathbb R^{N\times r}$ and $M\in\mathbb R^{n\times s}$ have full column rank, and let $Y\in\mathbb R^{n\times r}$ and $X\in\mathbb R^{N\times s}$ satisfy the compatibility condition

$$
M^\top Y=X^\top Q.
$$

Write $P_Q=Q(Q^\top Q)^{-1}Q^\top$, $P_M=M(M^\top M)^{-1}M^\top$, and $P_Q^\perp=I-P_Q$, $P_M^\perp=I-P_M$.

**Lemma (Bayati–Montanari, 2011, Lemma 11, numbering as in arXiv:1001.3448v4).** Conditional on the two linear observations $AQ=Y$ and $A^\top M=X$,

$$
A\ \stackrel d=\ E+P_M^\perp\widetilde A P_Q^\perp,
$$

where $\widetilde A$ is an independent copy of $A$ and the conditional mean is

$$
E=
Y(Q^\top Q)^{-1}Q^\top
+M(M^\top M)^{-1}X^\top
-M(M^\top M)^{-1}M^\top Y(Q^\top Q)^{-1}Q^\top.
$$

Equivalently, the residual Gaussian matrix lies in the linear subspace

$$
\{B\in\mathbb R^{n\times N}:BQ=0,\ B^\top M=0\}
$$

and is the orthogonal projection of an independent Gaussian matrix onto that subspace.

## Depends on

None.

## Proof depends on

- [Gaussian conditioning](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-of-has-gaussian-law.md): conditioning a Gaussian vector on full-rank linear observations

## Sources

- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Lemmas 11–12 (numbering as in arXiv:1001.3448v4), [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
