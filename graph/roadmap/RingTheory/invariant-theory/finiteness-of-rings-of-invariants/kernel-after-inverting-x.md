# The invariant kernel after inverting the first coordinate

Let $k$ be a field of characteristic zero, $R=k[x,s,t,u,v]$ and $D=x^3\partial_s+s\partial_t+t\partial_u+x^2\partial_v$, where $\partial_z$ denotes formal differentiation with respect to $z$. Write $A=\ker D$. Inside $R[1/x]$, put

$$f_1=x,\quad f_2=2x^3t-s^2,\quad f_3=s^3-3x^3st+3x^6u,\quad f_4=xv-s.$$

Then

$$A[1/x]=k[f_1,f_2,f_3,f_4,1/x].$$

## Depends on

- [The five-variable derivation of Daigle and Freudenburg](five-variable-derivation.md)
- [Induced map on localizations away from an element](../../ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md), for the map from $A[1/x]$ to $R[1/x]$ induced by $A\subseteq R$.

## Proof depends on

- [Projection onto the constants using a slice](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/slice-projection.md), with slice $s/x^3$ in the localization.
- [Local nilpotence of a derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md)
- [Localization at constants of a locally nilpotent derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/localizing-constants.md)
- [A slice gives a polynomial ring over the kernel](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/slice-theorem.md)

## Expansion

Extend the derivation by keeping $1/x$ constant. Use the slice $s/x^3$ to project the localized polynomial generators to the kernel. Check the factors of $2$ and $3$ in the projected coordinates and recover the stated generators in the localization.

## Sources

- Emilie Dufresne and Martin Kohls, [*A finite separating set for Daigle and Freudenburg’s counterexample to Hilbert’s fourteenth problem*](https://arxiv.org/pdf/0912.0638v1), arXiv:0912.0638v1 (3 December 2009), §2, equation (1) and Theorem 2.1, p. 2, for the action and the four polynomials; Lemma 3.1, p. 3, for the inclusion of $A$, and the last display of its proof for the localized equality.
- The [White Rose record](https://eprints.whiterose.ac.uk/id/eprint/138125/) links the [accepted manuscript](https://eprints.whiterose.ac.uk/138125/1/0912.0638v1.pdf), identified as such on its cover (read 19 December 2026). The article begins with the arXiv:0912.0638v1 identifier; printed pages 1–6 follow the cover. Journal edition: [*Communications in Algebra* **38** (2010), no. 11, 3987–3992](https://doi.org/10.1080/00927872.2010.507230) (not read; unverified).
