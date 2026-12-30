# Relative Brauer exact sequence for a Galois extension of number fields

Let $L/K$ be a finite Galois extension of number fields with group $G$. For each place $v$ of
$K$, including the infinite places, choose a place $w$ of $L$ above $v$. Write $K_v$ and $L_w$
for the completions and identify the stabilizer $G_w$ of $w$ in $G$ with
$\mathrm{Gal}(L_w/K_v)$. Put

$$
n_0 = \operatorname{lcm}_v [L_w : K_v], \qquad
\mathrm{Br}(L/K) = H^2(G,L^\times), \qquad
\mathrm{Br}(L_w/K_v) = H^2(G_w,L_w^\times),
$$

with the natural Galois actions. The localization map $\lambda$ has component at $v$ given by
restriction to $G_w$ and the inclusion $L^\times \hookrightarrow L_w^\times$. Write $\mathrm{inv}_v$
for the local invariant of $K_v$ on the relative group, with values in $\mathbb{Q}/\mathbb{Z}$.
Then $\lambda$ has finitely supported values and the sequence

$$
0 \longrightarrow \mathrm{Br}(L/K) \xrightarrow{\lambda}
\bigoplus_v \mathrm{Br}(L_w/K_v) \xrightarrow{\;\sum_v \mathrm{inv}_v\;}
\tfrac{1}{n_0}\mathbb{Z}/\mathbb{Z} \longrightarrow 0
$$

is exact. The target of the sum is the subgroup of $\mathbb{Q}/\mathbb{Z}$ killed by $n_0$,
which is trivial for $n_0=1$. For a cyclic extension, $n_0 = [L : K]$.

## Depends on

- [Places of a number field](../places-of-a-number-field/place.md)
- [Finite places lying over a finite place](../../discriminants-ramification/completions-of-number-fields-at-finite-places/places-of-a-number-field-extension-lying-over-a/places-over.md)
- [Decomposition group of a finite place](../../galois-representations/semilocal-coinduced/decomp.md)
- [Decomposition group of an infinite place](../../galois-representations/semilocal-coinduced/decomp-2.md)
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for the finite groups $G$ and $G_w$
- [Inflation, restriction and conjugation](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md), for the maps on cohomology
- [The local invariant map](../../../p-adic-numbers/class-field-theory-of-local-fields/local-invariant-map.md)

## Proof depends on

- [Hasse principle for H² of the multiplicative group of a number field](hasse-principle-for-h2.md)
- [The local invariants of a global class in H² sum to zero](sum-of-local-invariants.md)
- [Brauer–Hasse–Noether exact sequence](../../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
- [Hilbert's Theorem 90 for the multiplicative group](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md)
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for inflation–restriction in degree two
- [Cohomology as a direct limit over finite quotients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md)
- [Least common multiple of the local degrees of a cyclic extension](cyclic-local-degrees.md), for the cyclic case

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), Section VIII.4, Corollary 4.3
  (Galois case), the discussion (a)–(c) before Lemma 4.1 and Lemma 4.1.
