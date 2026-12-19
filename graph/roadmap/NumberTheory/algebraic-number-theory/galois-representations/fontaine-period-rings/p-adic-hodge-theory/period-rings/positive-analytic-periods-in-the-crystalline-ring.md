# Positive analytic periods in the crystalline ring

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field of characteristic $p>0$. Let $C$ be the completion of an algebraic closure of $K$ and let $R$ be Fontaine's ring of compatible $p$-power roots in $\mathcal O_C$. Write $F=\operatorname{Frac} R$ and use $|x|=|x^{(0)}|_C$ on $F$, where $x^{(0)}$ is the first coordinate and $|p|_C=p^{-1}$. Form the analytic ring $B^+$ by completing $W(R)[1/p]$ for the norms $|\sum_n[x_n]p^n|_\rho=\sup_n |x_n|\rho^n$ for $0<\rho<1$. The inclusion of $W(R)[1/p]$ into the positive crystalline period ring $B_{\mathrm{cris}}^+=A_{\mathrm{cris}}[1/p]$ extends continuously to an injection of $B^+$ into that ring. For the Witt Frobenius $\varphi$, the image is

$$
B^+=\bigcap_{n\ge0}\varphi^n(B_{\mathrm{cris}}^+).
$$

## Depends on

- [Fontaine's ring R and its valuation](ring-r-and-b-dr/the-ring-r.md)
- [Analytic period rings in Witt coordinates](analytic-period-rings-in-witt-coordinates.md), with $h=1$
- [The ring A_cris and its embedding in B_dR^+](a-cris-and-b-cris/a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](a-cris-and-b-cris/frobenius-on-b-cris.md)

## Proof depends on

- [The fraction field of R is algebraically closed](ring-r-and-b-dr/frac-r-is-algebraically-closed.md)
- [Fontaine's map θ and its surjectivity](ring-r-and-b-dr/fontaine-s-map-theta.md)
- [The Frobenius of a Teichmüller representative](../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/frobenius-and-verschiebung-on-witt-vectors/frobenius-teichmuller-eq.md), for compatibility on the dense Witt subring
- Comparison of the single-radius completions with the divided power lattice and continuity of crystalline Frobenius for that lattice.

## Expansion

- Compare the divided power completion with the completions for single radii on either side of it.
- Identify the compatible intersection of the Frobenius images by tracking these radii under iteration.
- Use the topology on $B_{\mathrm{cris}}^+$ with zero-neighbourhood basis $p^m A_{\mathrm{cris}}$ for integers $m\ge 0$. Check that the extension $\iota$ of the inclusion satisfies $\iota\circ\varphi=\varphi\circ\iota$ by continuity and comparison on $W(R)[1/p]$.

## Sources

- L. Fargues and J.-M. Fontaine, [*Vector bundles and p-adic Galois representations*](https://webusers.imj-prg.fr/~laurent.fargues/beijingcurve_version_finale.pdf#page=22), AMS/IP Studies in Advanced Mathematics 51, author PDF dated 2011, §6 and §6.1, pp. 22–23, especially the remark at the top of p. 23, for the hypotheses on $K$, the inclusion, its extension and the intersection; Proposition 2.4.1, p. 6, for the valuation on $F(C)$.
- L. Fargues and J.-M. Fontaine, [*Vector bundles on curves and p-adic Hodge theory*](https://webusers.imj-prg.fr/~laurent.fargues/Durham.pdf#page=8), London Mathematical Society Lecture Note Series 415 (2014), author PDF, §1.2.1, the discussion after Remark 1.7, pp. 7–8, for the comparison of completions and the intersection description.
