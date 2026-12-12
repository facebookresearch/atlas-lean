# Cointeraction of the positive and negative BHZ coactions

For a complete subcritical rule, take the projected coactions on the extended tree space $\mathcal T^{\mathrm{ex}}$ and the positive Hopf algebra $\mathcal T_+^{\mathrm{ex}}$. On either of those spaces,

$$
\mathcal M^{(13)(2)(4)}(\Delta_-^{\mathrm{ex}}\otimes\Delta_-^{\mathrm{ex}})\Delta_+^{\mathrm{ex}}
=(\mathrm{id}\otimes\Delta_+^{\mathrm{ex}})\Delta_-^{\mathrm{ex}},
$$

where $\mathcal M^{(13)(2)(4)}(a\otimes b\otimes c\otimes d)=ac\otimes b\otimes d$ uses multiplication in $\mathcal T_-^{\mathrm{ex}}$.

For $g\in\mathcal G_-^{\mathrm{ex}}$, $f\in\mathcal G_+^{\mathrm{ex}}$, and $h\in H^*$ with $H\in\{\mathcal T^{\mathrm{ex}},\mathcal T_+^{\mathrm{ex}}\}$, set $gh=(g\otimes h)\Delta_-^{\mathrm{ex}}$ and $hf=(h\otimes f)\Delta_+^{\mathrm{ex}}$. These are respectively a left and a right action on the dual, and obey

$$
g(hf)=(gh)(gf).
$$

The corresponding negative action on $H$ itself is on the right: for $M_g=(g\otimes\mathrm{id})\Delta_-^{\mathrm{ex}}$, one has $M_{g_1*g_2}=M_{g_2}\circ M_{g_1}$ and $M_{\mathbf1}=\mathrm{id}$, where $*$ is convolution and $\mathbf1$ is the counit character.

Remark 5.38 explains that dropping the extended label $\mathfrak o$ can break this cointeraction identity: the projection step (5.28) uses preservation of the positive degree in the right tensor factor under negative extraction.

## Depends on

- [Completeness of a decorated-tree rule under negative extraction](complete-decorated-tree-rules.md)
- [The positive and negative BHZ Hopf quotients](positive-and-negative-hopf-quotients.md)

## Proof depends on

- [Mixed identity for the two weighted forest extractions](mixed-identity-for-weighted-forest-extraction.md)
- [The positive and negative BHZ Hopf quotients](positive-and-negative-hopf-quotients.md)

## Expansion

Prove that negative extraction preserves the positive degree in the right tensor factor, and hence commutes with positive projection as in (5.28). Keep the extended decoration when projecting the ambient mixed identity to (5.26). Then evaluate the coactions on the characters in the indicated order.

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, Theorem 5.37, (5.26)–(5.28), Remark 5.38, and (6.18), pp. 1123–1124, 1133, [published article](https://doi.org/10.1007/s00222-018-0841-x).
