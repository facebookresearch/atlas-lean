# Cube of resolutions and merge/split edge maps

The cube of resolutions of a $c$-crossing link diagram $D$ assigns a shifted tensor power of $A$ to each smoothing state $\alpha \in \{0,1\}^c$ and a degree-preserving merge or split morphism to each directed edge of the $c$-dimensional hypercube.

Let $D$ be an oriented link diagram with ordered crossings $v_1, \dots, v_c$ ($c = c(D) \ge 0$) and commutative coefficient ring $R$. For each Kauffman smoothing state $\alpha \in \{0, 1\}^c$ whose smoothing $D_\alpha$ consists of the finite set $\pi_0(D_\alpha)$ of $k(\alpha)$ embedded planar circles, define the $\mathbb{Z}$-graded $R$-module

$$
V_\alpha(D; R) = \Bigl(\bigotimes_{C \in \pi_0(D_\alpha)} A_R\Bigr)\{|\alpha|\} \cong A_R^{\otimes k(\alpha)}\{|\alpha|\},
$$

where an empty tensor product (when $k(\alpha) = 0$) is $R\{|\alpha|\}$.

A *directed edge* $\xi : \alpha \to \beta$ of the hypercube $\{0,1\}^c$ connects two states that agree at all crossings except one index $r \in \{1, \dots, c\}$ where $\alpha_r = 0$ and $\beta_r = 1$. Since changing the smoothing at $v_r$ performs an embedded planar $1$-surgery (saddle), the circle count satisfies either $k(\beta) = k(\alpha) - 1$ (two circles of $D_\alpha$ merge into one circle of $D_\beta$) or $k(\beta) = k(\alpha) + 1$ (one circle of $D_\alpha$ splits into two circles of $D_\beta$), while all unaffected circles correspond bijectively. Define the *unsigned edge map* $d_\xi : V_\alpha(D; R) \to V_\beta(D; R)$ to act as the identity on all unaffected circle factors and as:

- the multiplication $m : A_R \otimes_R A_R \to A_R$ on the two merging circles when $k(\beta) = k(\alpha) - 1$;
- the comultiplication $\Delta : A_R \to A_R \otimes_R A_R$ on the splitting circle when $k(\beta) = k(\alpha) + 1$.

Because $m$ and $\Delta$ both have quantum degree $-1$ and the shift increases from $|\alpha|$ to $|\beta| = |\alpha| + 1$, every edge map $d_\xi$ preserves the shifted quantum grading (quantum degree $0$).

## Depends on

- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md)
- [Khovanov's graded rank-two Frobenius algebra](khovanov-graded-frobenius-algebra.md)

## Proof depends on

None.

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 4.1, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
