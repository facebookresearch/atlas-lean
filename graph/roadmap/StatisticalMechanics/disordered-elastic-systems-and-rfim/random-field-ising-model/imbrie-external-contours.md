# External contours assembled from an outer RFIM contour

In the three-dimensional contour construction fix an integer parameter $N_0$. In a region $U$
consider configurations with plus exterior spins and no contour surrounding a component of
$U^c$. For a contour union $\Gamma$ used in the construction set

$$
N(\Gamma)=2+\max\left\{0,\left\lfloor\frac23\log_2
\frac{|V(\Gamma)|}{|\Gamma|}\right\rfloor\right\}.
$$

Begin with an outer contour $\Gamma_0$ in $U$. The candidates for attachment are the outer
contours inside $\widetilde V(\Gamma_0)$. Link two candidates $\alpha,\beta$ when

$$
\operatorname{dist}(B(\alpha),B(\beta))\leq 2^{\min\{k(\alpha),k(\beta)\}+3}.
$$

At stage $j$, link a candidate $\alpha$ to $\Gamma_j$ if either

$$
\operatorname{dist}(B(\alpha),\Gamma_j)\leq 2^{k(\alpha)+3}
\quad\text{or}\quad |\alpha|\geq 2^{2(N(\Gamma_j)-N_0)}.
$$

Adjoin all candidates reachable from $\Gamma_j$ by these links to form $\Gamma_{j+1}$.
Repeat until $N(\Gamma_j)$ stabilizes. The resulting union is the external contour associated
with $\Gamma_0$; it belongs to the box $B(\Gamma_0)$.

Do this for each outer contour of the region. Remove the volumes enclosed by the resulting
external contours from the region and repeat on the residual region for contours left there.
The same construction uses minus exterior spins when the boundary sign is minus.

## Depends on

- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)

## Proof depends on

None.

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, pp. 150–152, (2.2)–(2.3), Figure 3 and the paragraphs before (2.5).
