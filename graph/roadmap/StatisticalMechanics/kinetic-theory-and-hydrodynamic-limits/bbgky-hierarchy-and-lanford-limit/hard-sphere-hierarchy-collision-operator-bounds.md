# Maxwellian bounds for hard-sphere hierarchy collision operators

In the Boltzmann–Grad scaling $N\varepsilon^{d-1}=1$, for $\beta>0$ and $1\le s\le N-1$, the filtered BBGKY collision operator satisfies, for almost every $t$ and $Z_s$,

$$
|\widehat{\mathcal C}_{s,s+1}T_{s+1}(t)g_{s+1}(Z_s)|
\le C_d\beta^{-d/2}\left(s\beta^{-1/2}+\sum_{i=1}^s|v_i|\right)
e^{-\beta E_0(Z_s)}|g_{s+1}|_{\varepsilon,s+1,\beta}.
$$

The limiting Boltzmann-hierarchy collision operator obeys

$$
|\mathcal C^0_{s,s+1}g_{s+1}(Z_s)|
\le C_d\beta^{-d/2}\left(s\beta^{-1/2}+\sum_{i=1}^s|v_i|\right)
e^{-\beta E_0(Z_s)}|g_{s+1}|_{0,s+1,\beta}.
$$

Here $C_d$ depends only on the dimension. These pointwise bounds, integrated with linearly decreasing $\beta$ and $\mu$, make the filtered BBGKY and Boltzmann hierarchy Duhamel maps contractions on a common short interval.

## Depends on

- [Filtered hard-sphere BBGKY hierarchy](filtered-hard-sphere-bbgky-hierarchy.md): $\widehat{\mathcal C}_{s,s+1}T_{s+1}(t)$
- [Hard-sphere Boltzmann hierarchy](hard-sphere-boltzmann-hierarchy.md): $\mathcal C^0_{s,s+1}$
- [Maxwellian-weighted spaces for particle hierarchies](maxwellian-weighted-hierarchy-spaces.md): weighted norms

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, official revised Chapter 5, Propositions 5.4.1 and 5.4.2 and Lemma 5.4.3, <https://ems.press/content/book-files/23154>.
