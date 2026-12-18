# Additive duality of adeles and the volume of A/K

This node is still to be broken down. It covers the harmonic analysis of the additive group of the adele
ring $\mathbb{A}$ of a number field $K$ on which the
[Poisson summation formula for adeles](adelic-poisson-summation.md) rests.

- **Local duality.** For each place $v$, the standard additive character $\psi_v$ of $K_v$, the
  isomorphism $a \mapsto (x \mapsto \psi_v(ax))$ of $K_v$ onto its Pontryagin dual, the conductor of $\psi_v$, the
  self-dual Haar measure $dx_v$ (Lebesgue measure on $\mathbb{R}$, twice the Lebesgue measure on $\mathbb{C}$, and at a
  finite place the measure giving $\mathcal{O}_v$ volume $\mathrm{N}(\mathfrak{d}_v)^{-1/2}$ for the local different
  $\mathfrak{d}_v$), the local Schwartz–Bruhat functions and the Fourier inversion formula on them.
- **Global duality.** The discreteness of $K$ in $\mathbb{A}$ and the compactness of $\mathbb{A}/K$, with a fundamental domain
  $D = D_\infty \times \prod_{v < \infty} \mathcal{O}_v$, where $D_\infty$ is a single fundamental domain for the diagonally embedded lattice
  $\mathcal{O}_K$ in $K_\infty = \prod_{v \mid \infty} K_v$ (additive strong approximation); the standard character
  $\psi = \prod_v \psi_v$ of $\mathbb{A}$, the isomorphism $a \mapsto \psi(a \cdot)$ of $\mathbb{A}$ onto its Pontryagin dual (self-duality of the
  restricted product), the triviality of $\psi$ on $K$, and the identification of the annihilator of $K$ with $K$
  itself, so that $K$ is the dual of the compact group $\mathbb{A}/K$ and every non-trivial character of $\mathbb{A}/K$ is
  $x \mapsto \psi(ax)$ for a unique $a \in K^\times$.
- **Volume and Fourier inversion on $\mathbb{A}/K$.** The quotient $\mathbb{A}/K$ has volume $1$ for the product measure
  $dx = \prod_v dx_v$ and the counting measure on $K$ (from the covolume $\lvert d_K \rvert^{1/2}$ of $\mathcal{O}_K$ in $K_\infty$ and the norm of
  the different); Fourier inversion on the compact group $\mathbb{A}/K$, and on its finite powers, for a continuous function
  whose Fourier coefficients are absolutely summable.
- **Summability on lattices.** For a Schwartz–Bruhat function $f$ on $\mathbb{A}$ and a compact set $C \subset \mathbb{A}$, the sums
  $\sum_{\kappa \in K} \lvert f(x + \kappa) \rvert$ converge uniformly for $x \in C$: the terms vanish unless $\kappa$ lies in a fixed fractional ideal
  $\mathfrak{a}$ (determined by the finite part of $f$ and by $C$), a lattice in $K_\infty$, on which the rapid decay of the
  archimedean part of $f$ gives a uniform bound.

## Expansion

A good expansion has pages for the local standard characters and self-dual measures, for local Fourier
inversion on Schwartz–Bruhat functions, for the discreteness and cocompactness of $K$ with a fundamental
domain, for the self-duality of $\mathbb{A}$ and $K^\perp = K$, for the volume of $\mathbb{A}/K$, for the Fourier inversion criterion
on compact abelian groups such as $\mathbb{A}/K$ and its powers, and for the summability lemma on fractional-ideal
lattices, each with a precise statement and the locators below.

A good expansion also writes out these steps of its own proof:

- the passage from Lebesgue measure on $K_\infty$ to the self-dual measures, which double Lebesgue measure at each complex place, so that the covolume of $\mathcal{O}_K$ becomes $\lvert d_K \rvert^{1/2}$.

- Define the standard additive character $\psi_v$ of each completion $K_v$: $\psi_v(x)=e^{-2\pi ix}$ on $\mathbb R$; on $\mathbb Q_p$ the character with $\psi_v|_{\mathbb Z_p}=1$ and $\psi_v(1/p^n)=e^{2\pi i/p^n}$ for $n\ge1$; and on a finite extension $F$ of $F_0\in\{\mathbb R,\mathbb Q_p\}$ the composite $\psi_{F_0}\circ\operatorname{Tr}_{F/F_0}$; and the standard character $\psi=\prod_v\psi_v$ of $\mathbb A$ (Poonen, 2025, §4.3, p. 15, and §5.2, p. 26).
- Prove that a unitary character of $\mathbb A$ is the same as a family $(\psi_v)$ of unitary characters of the $K_v$ with $\psi_v|_{\mathcal O_v}=1$ for all but finitely many $v$ (stated without proof in Poonen, 2025, §5.2, Proposition 5.1 and its proof, p. 26).
- Prove that the Fourier transform of $x\mapsto e^{-\pi x^2}$ on $\mathbb R$, with respect to $\psi(x)=e^{-2\pi ix}$ and Lebesgue measure, is the same function (stated without proof in Poonen, 2025, §4.5, sketch of proof of Proposition 4.8, p. 16).
- Prove that the Fourier transform of $z\mapsto e^{-2\pi z\bar z}$ on $\mathbb C$, with respect to the standard character and twice Lebesgue measure, is the same function (stated without proof in Poonen, 2025, §4.5, sketch of proof of Proposition 4.8, p. 16).
- Prove that for a nonarchimedean completion $F$ with different $\mathcal D$ over $F_0$ and a Haar measure $dx$, the Fourier transform of $1_{\mathcal O}$ with respect to the standard character is $\operatorname{Vol}(\mathcal O)\,1_{\mathcal D^{-1}}$ (stated without proof in Poonen, 2025, §4.5, sketch of proof of Proposition 4.8, p. 16).
- Prove that the annihilator $K^\perp$ of $K$ in $\widehat{\mathbb A}\cong\mathbb A$ is discrete and is a $K$-subspace (Poonen, 2025, §5.2, proof of Corollary 5.4, p. 27).
- Prove that a fundamental domain for $\mathcal O_K$ in $K_\infty$ has volume $\lvert d_K\rvert^{1/2}$ for the product of the self-dual measures (stated without proof in Poonen, 2025, §5.3, proof of Proposition 5.5, p. 28).
- Prove that $\prod_{v\text{ finite}}\mathrm N\mathcal D_v=\lvert d_K\rvert$ (stated without proof in Poonen, 2025, §5.3, proof of Proposition 5.5, p. 28).

## Depends on

- [Adelic norm](adeles-and-ideles/adelic-norm.md), for the normalized absolute values of the completions

## Proof depends on

- [The discriminant ideal is the norm of the different](../../../RingTheory/ramification/different-and-discriminant-ideals/discriminant-ideal-eq-span-norm.md), for the discriminant ideal as the ideal generated by the norms of the elements of the different, an ingredient of the volume of $\mathbb{A}/K$
- [Absolute norm of the discriminant ideal of a number field](../discriminants-ramification/discriminants-of-number-fields/abs-norm-discriminant-ideal.md), for $N(\mathfrak{d}_{K/\mathbb{Q}}) = \lvert d_K \rvert$, so that the absolute norm of the different is $\lvert d_K \rvert$
- [The different commutes with localization](../../../RingTheory/ramification/different-and-discriminant-ideals/map-different-ideal-eq-localization-of-f.md), for the localization of the different at a prime $p$ ($A = \mathbb{Z}$, $B = \mathcal{O}_K$, $S = \mathbb{Z} \setminus (p)$, the localized ring of integers being semilocal); it does not give the completed differents or the norm product, which the page on differents of completions states
- [Differents of completions and the local factorization of the norm of the different](../../../RingTheory/ramification/different-and-discriminant-ideals/differents-of-completions.md), for the comparison of the localized different with the differents $\mathfrak{d}_v$ of the completions $\mathcal{O}_v$ over $\mathbb{Z}_p$ and the factorization of the absolute norm of the different into the local norms $N(\mathfrak{d}_v)$, for the product of the self-dual volumes of the $\mathcal{O}_v$
- [Covolume of the ring of integers in the mixed space](../discriminants-ramification/discriminants-of-number-fields/covolume-integer-lattice.md), for the covolume $2^{-r_2}\sqrt{\lvert d_K \rvert}$ of $\mathcal{O}_K$ in $K_\infty$ for Lebesgue measure
- [Pontryagin duality and the self-duality of local fields](../../../Analysis/harmonic-analysis/pontryagin-duality-and-self-duality-of-local-fields.md), for the self-duality of each completion $K_v$ under a nontrivial unitary character, from which the self-duality of $\mathbb{A}$ is assembled (Poonen, Corollary 5.2)

## Sources

- B. Poonen, *Tate's thesis*, lecture notes for MIT 18.786 (Spring 2015), PDF of 2025-10-11,
  <https://math.mit.edu/~poonen/786/notes.pdf>: the paragraph after Definition 4.5 (standard characters),
  §4.4 (local Schwartz–Bruhat functions), Definitions 4.6 and 4.7 and Proposition 4.8 (self-dual
  measures and Fourier inversion), §5.2 with Corollary 5.2 (self-duality of $\mathbb{A}$), Proposition 5.3
  ($\psi|_K = 1$), Corollary 5.4 ($K^\perp = K$), §5.3 and Proposition 5.5 with its proof, p. 28 (the volume of
  $\mathbb{A}/K$ is $1$, through a fundamental domain, the covolume of $\mathcal{O}_K$ and the norm of the different), §5.4, p. 28
  (Fourier inversion on a compact abelian group for a continuous function with absolutely summable Fourier
  coefficients), Lemma 5.6, p. 29 (uniform convergence of the periodization, through fractional ideals), and the
  proof of Theorem 5.7 in §5.5.
