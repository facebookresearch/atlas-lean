# Worked capstone: Lee spectral sequence and Rasmussen s-invariant of the right-handed trefoil

In the Lee spectral sequence of the right-handed trefoil $T_{2,3}$, the differential $d_1^{\mathrm{Lee}}$ cancels the $(2, 5)$ and $(3, 9)$ Khovanov generators while $(0, 1)$ and $(0, 3)$ survive to $E_\infty$, yielding $s_{\min}(T_{2,3}) = 1$, $s_{\max}(T_{2,3}) = 3$, and $s(T_{2,3}) = 2$.

**Theorem.** For the $3$-crossing positive diagram $D$ of the right-handed trefoil $T_{2,3}$:

1. **Lee spectral sequence collapse at $E_2$:** The $E_1$-page is supported in the four bidegrees $(0, 1)$, $(0, 3)$, $(2, 5)$, and $(3, 9)$. Since $d_1^{\mathrm{Lee}} = [\Phi]$ has bidegree $(+1, +4)$, the only potentially nonzero higher differential is $d_1^{\mathrm{Lee}} : E_1^{2,5} \to E_1^{3,9}$. Evaluating Lee's split perturbation $\Delta'(X) = 1 \otimes 1$ on the surviving Khovanov cycle $z_{2,5} = (011: X_{\mathrm{big}} \otimes 1_{\mathrm{small}}) + (101: 1_{\mathrm{big}} \otimes X_{\mathrm{small}}) + (110: X_{\mathrm{big}} \otimes 1_{\mathrm{small}})$ (with the cyclic crossing order $v_1, v_2, v_3$ and standard hypercube signs $+1, -1, +1$ on $011, 101, 110 \to 111$) yields $\Phi(z_{2,5}) = 2 \cdot (111: 1 \otimes 1 \otimes 1) \ne 0$ in $E_1^{3,9} \cong \mathbb{Q}$. Hence $d_1^{\mathrm{Lee}} : E_1^{2,5} \xrightarrow{\sim} E_1^{3,9}$ is an isomorphism, and the spectral sequence collapses at $E_2 = E_\infty$ with

$$
E_\infty^{i,j}(T_{2,3}) \cong \begin{cases} \mathbb{Q} & (i, j) \in \{(0, 1), (0, 3)\}, \\ 0 & \text{otherwise}. \end{cases}
$$

2. **Explicit canonical cycles and filtration:** At the oriented resolution $(000)$ (two nested Seifert circles, both oriented counterclockwise for $o$), Rasmussen's parity rule assigns $b = X - 1$ to the outer circle and $a = X + 1$ to the inner circle, giving canonical Lee cycles $\mathfrak{s}_o = (X - 1) \otimes (X + 1)$ and $\mathfrak{s}_{\bar{o}} = (X + 1) \otimes (X - 1)$ with $d_{\mathrm{Lee}}(\mathfrak{s}_o) = d_{\mathrm{Lee}}(\mathfrak{s}_{\bar{o}}) = 0$. Their combinations $\frac{1}{2}(\mathfrak{s}_o + \mathfrak{s}_{\bar{o}}) = (X \otimes X) - (1 \otimes 1)$ (filtration degree $1$, from $X \otimes X \in C^{0,1}$) and $\frac{1}{2}(\mathfrak{s}_{\bar{o}} - \mathfrak{s}_o) = 1 \otimes X - X \otimes 1 \in C^{0,3}$ (filtration degree $3$) give

$$
s_{\min}(T_{2,3}) = 1, \qquad s_{\max}(T_{2,3}) = 3, \qquad s(T_{2,3}) = \frac{1 + 3}{2} = 2.
$$

## Depends on

- [Lee spectral sequence from Khovanov homology to Lee homology](../lee-deformation-and-rasmussen-invariant/lee-spectral-sequence.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](../lee-deformation-and-rasmussen-invariant/rasmussen-s-max-equals-s-min-plus-two.md)
- [Worked capstone: Khovanov homology of the right-handed trefoil](trefoil-khovanov-homology-computation.md)

## Proof depends on

- [Lee spectral sequence from Khovanov homology to Lee homology](../lee-deformation-and-rasmussen-invariant/lee-spectral-sequence.md)
- [Lee canonical orientation generators](../lee-deformation-and-rasmussen-invariant/lee-canonical-orientation-generators.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](../lee-deformation-and-rasmussen-invariant/rasmussen-s-max-equals-s-min-plus-two.md)
- [Worked capstone: Khovanov homology of the right-handed trefoil](trefoil-khovanov-homology-computation.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.4 and Section 5.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 4, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
