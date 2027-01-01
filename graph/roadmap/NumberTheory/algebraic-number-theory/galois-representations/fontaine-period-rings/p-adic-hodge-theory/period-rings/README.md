# Structure of the rings of periods

The constructions and structure theorems for Fontaine's rings of periods that the proofs of the pages on
$p$-adic Hodge theory use, following Fontaine–Ouyang, Chapters 1 and 4–9. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$ (for instance a finite extension of $\mathbb{Q}_p$) and $C$ the completion of $\bar K$.

The folder has pages for:

1. Tate's normalized traces on the cyclotomic $\mathbb{Z}_p$-extension and Sen's theory of $C$-representations
   (Fontaine–Ouyang, §1.4, Definition 1.100, Propositions 1.102–1.104; Chapter 4, Theorems 4.33, 4.40 and
   Proposition 4.43), with the continuous cohomology of $C$-representations that the proofs of the
   [Tate–Sen theorem](../tate-sen-theorem.md) use, that theorem itself not being part of this folder: the Tate–Sen
   formalism for the tower $K_\infty/K$ cut out by an infinitely ramified continuous character $\psi$ of $G_K$, that is,
   one with $\psi(I_K)$ infinite, whose image contains $\mathbb{Z}_p$ as an open subgroup, of which the cyclotomic tower
   is one example (Brinon–Conrad, §14.1, Sen's situation, and Lemma 14.1.3); after replacing $K$ by a finite layer of
   the tower over which $\Gamma = \mathrm{Gal}(K_\infty/K) \simeq \mathbb{Z}_p$ and choosing a topological generator $\gamma$ of
   $\Gamma$, the bijectivity of $\gamma - \lambda$ on $\hat K_\infty$ for a $1$-unit $\lambda$ that is not a $p$-power root of
   unity (Lemma 14.1.9, for an infinitely ramified $\mathbb{Z}_p$-extension); for $H = G_{K_\infty}$ and a $C$-representation $W$ of $G_K$, the vanishing of
   $H^n_{\mathrm{cont}}(H, W)$ for $n \ge 1$ and the inflation isomorphisms
   $H^n_{\mathrm{cont}}(G_K/H, W^H) \cong H^n_{\mathrm{cont}}(G_K, W)$ for $n = 0, 1$ (Propositions 14.3.2 and 14.3.3); the
   inflation–restriction sequence in degree $1$ for continuous $1$-cocycles (Fontaine–Ouyang, §1.5, Proposition 1.113),
   and, for a continuous character $\eta$ of $G_K$ and a finite Galois extension $K'/K$ inside its splitting field, the restriction isomorphism
   $H^1_{\mathrm{cont}}(G_K, C(\eta)) \cong H^1_{\mathrm{cont}}(G_{K'}, C(\eta))^{\mathrm{Gal}(K'/K)}$ onto the $\mathrm{Gal}(K'/K)$-invariants of the
   cohomology of the subgroup, the cohomology of the finite group $\mathrm{Gal}(K'/K)$ vanishing in positive degrees on
   $\mathbb{Q}$-vector spaces (proof of Theorem 14.3.4); the continuous cohomology of the procyclic group
   $\Gamma_{K_m} = \mathrm{Gal}(K_\infty/K_m)$ on $\hat K_\infty(i)$, in degree $1$ through, for $m$ sufficiently large, the
   decomposition $\hat K_\infty = K_m \oplus X_m$ by normalized traces and the invertibility of
   $\chi(\gamma_m)^i \gamma_m - 1$ on $X_m$, passed to $\Gamma_K$ through the finite group $\mathrm{Gal}(K_m/K)$, and its vanishing
   in degrees $n \ge 2$ (Fontaine–Ouyang, proof of Proposition 4.46, with Proposition 1.104);
   and completed unramified descent for finitely generated modules over the completion of the maximal unramified
   extension with a continuous semilinear action of the absolute Galois group of the residue field (Brinon–Conrad,
   Lemma 3.2.6), which identifies $C(\eta)$ with $C$ as $C$-representations of $G_{K'}$ for a continuous character $\eta$
   of $G_K$ and a finite Galois extension $K'/K$ over which $\eta$ is unramified, with ordinary Galois descent along
   $K'/K$ for $K'$-vector spaces with a $K'$-semilinear action of $\mathrm{Gal}(K'/K)$; Ax's approximation lemma and
   the Ax–Sen–Tate theorem $C^H = \hat L$ are pages of
   [Galois invariants of the p-adic complex numbers](../../galois-invariants-of-the-p-adic-complex-numbers/README.md);
2. the ring $R$ and its properties, the map $\theta$, the element $t$ and the ring $A_{\mathrm{cris}}$ (Chapter 5,
   Definition 5.4, Theorem 5.5; §6.2, Propositions 6.11, 6.19, 6.22; §7.1.1–7.1.3, Definitions 7.1, 7.3, Propositions
   7.4–7.8), and Fontaine's logarithm (§7.1.4): the series (7.12) on $U_R^1 = \{x \in R : v(x - 1) \ge 1\}$, which does
   not apply to all units of $R$, its extension (7.13) to $U_R^+ = 1 + \mathfrak{m}_R$ by division by powers of $p$, its
   extension (7.14) to $R^\times = \bar k^\times \times U_R^+$ by ignoring the factor in $\bar k^\times$, its extension to
   $(\operatorname{Frac} R)^\times$ through $u = \log[\varpi]$ (7.15), Definition 7.11, Lemma 7.12 and Proposition 7.14
   ($u$ is transcendental);
3. the exact sequences $0 \to \mathbb{Q}_p(r) \to \operatorname{Fil}^r B_{\mathrm{cris}} \xrightarrow{p^{-r}\varphi - 1} B_{\mathrm{cris}} \to 0$
   for $r \in \mathbb{Z}$, and their analogues for $B_{\mathrm{cris}}^+$ with $r \ge 0$ (§7.2.3, Theorem 7.26 (2)–(3));
4. the Frobenius eigenspaces $P^+_{h,d} = (B_{\mathrm{cris}}^+)^{\varphi^h = p^d}$, which are $\mathbb{Q}_p$-vector spaces and
   not rings in general ($t \in P^+_{1,1}$, while $t^2 \in P^+_{1,2}$), with $B_e = B_{\mathrm{cris}}^{\varphi = 1}$
   (Definition 7.27, Theorem 7.28 (1)–(3)), Lubin–Tate elements (§7.3.2, Definition 7.36, Proposition 7.37),
   Colmez's fundamental lemma (§7.4, Theorem 7.41, with Propositions 7.42, 7.44 and 7.46, Remark 7.43 and
   Lemma 7.45), and the ring $B_e$ as an almost Euclidean, hence principal ideal, domain
   (Definition 7.50, Proposition 7.51, Theorem 7.53);
5. the Dieudonné–Manin classification of $\varphi$-modules over $K_0$ and the slope filtration of a $\varphi$-module by
   its Newton slopes, which Fontaine–Ouyang call its Harder–Narasimhan filtration (Theorem 8.25, Corollary 8.26,
   Proposition 8.27, Lemmas 8.28–8.29, Corollary 8.30, Propositions 8.31–8.33); these concern the underlying
   $\varphi$-module, not the filtered $(\varphi, N)$-module;
6. the proofs of Fontaine's and Colmez–Fontaine's theorems (Chapter 9: §9.1, §9.2 with the reduction of Theorem B,
   §9.3, and §§9.4–9.5, the reduction to $t_H = 0$ and the end of the proof).

## Pages

- [Sen's theory of C-representations](sen-theory/README.md)
- [Fontaine's ring R, θ and B_dR^+](ring-r-and-b-dr/README.md)
- [A_cris, B_cris and Fontaine's logarithm](a-cris-and-b-cris/README.md)
- [Principal parts of logarithmic periods](principal-parts-of-logarithmic-periods.md)
- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md)
- [Integrality from a Frobenius functional equation](integrality-by-the-functional-equation.md)
- [The Lubin–Tate law for the unramified logarithm](lubin-tate-law-for-the-unramified-logarithm.md)
- [The Lubin–Tate logarithm on the universal cover](lubin-tate-logarithm-on-the-universal-cover.md)
- [Analytic period rings in Witt coordinates](analytic-period-rings-in-witt-coordinates.md)
- [Positive analytic periods in the crystalline ring](positive-analytic-periods-in-the-crystalline-ring.md)
- [The bilateral Lubin–Tate period series](bilateral-lubin-tate-period-series.md)
- [The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}](lubin-tate-comparison-in-the-crystalline-ring.md)
- [Lubin–Tate elements in B_cris^+](lubin-tate-elements.md)
- [Steps of the proof of Colmez's Fundamental Lemma](colmez-fundamental-lemma-steps.md)
- [Systems with q-th powers over a complete algebraically closed field](systems-with-q-th-powers-over-a-complete-algebraically-closed-field.md)
- [Colmez's Fundamental Lemma](colmez-fundamental-lemma.md)
- [B_e is an almost Euclidean, hence principal ideal, domain](b-e-is-a-principal-ideal-domain.md)
- [Fontaine's equivalence for étale φ-modules](fontaine-etale-phi-module-equivalence.md)
- [Fontaine's equivalence for Z_p-representations and étale φ-modules over O_E](fontaine-integral-phi-module-equivalence.md)
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md)
- [Splitting off the least slope of a φ-module over K_0](splitting-off-the-least-slope.md)
- [Left continuity of the slope filtration](left-continuity-of-the-slope-filtration.md)
- [Purity of the graded pieces of the slope filtration](purity-of-the-graded-pieces-of-the-slope-filtration.md)
- [Harder–Narasimhan filtration of a φ-module over K_0](harder-narasimhan-filtration-of-a-phi-module.md)
- [Exactness of the slope filtration](exactness-of-the-slope-filtration.md)
- [Dieudonné–Manin classification of φ-modules over K_0](dieudonne-manin-classification.md)
- [Slope-shifting monodromy on a trivially filtered module](slope-shifting-monodromy-on-a-trivially-filtered-module.md)
- [A lattice characterization of admissibility in weight zero](a-lattice-characterization-of-admissibility-in-weight-zero.md)
- [Fontaine–Ouyang's proof that weakly admissible implies admissible](proofs-of-fontaine-and-colmez-fontaine-theorems.md)
- [Compatible stable lattice at a slope cutoff](compatible-stable-lattice-at-a-slope-cutoff.md)
- [Bounded Frobenius iterates above a quotient lattice](bounded-frobenius-iterates-above-a-quotient-lattice.md)
- [Shrinking of finite Frobenius orbit windows](shrinking-of-finite-frobenius-orbit-windows.md)
- [Rank bound for Frobenius nilpotence modulo p](rank-bound-for-frobenius-nilpotence-modulo-p.md)
- [Stable image of normalized Frobenius modulo p](stable-image-of-normalized-frobenius-modulo-p.md)
- [Higher slope from a vanishing Frobenius iterate modulo p](higher-slope-from-a-vanishing-frobenius-iterate-modulo-p.md)
- [Higher-slope vector by successive approximation](higher-slope-vector-by-successive-approximation.md)
- [Frobenius eigenspace model for Colmez's constraint space](colmez-constraint-space-frobenius-model.md)
- [Coordinate splitting for dependent parameters in Colmez's lemma](colmez-dependent-parameter-splitting.md)
- [Prismatic de Rham period sheaves](prismatic-de-rham-period-sheaves.md)
- [Hodge–Tate completion of prismatic Frobenius enlargements](hodge-tate-completion-of-prismatic-frobenius-enlargements.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft, the authors' copy
  at <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4, §1.5, Chapters 4–9, at the locators above.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1 (the Tate–Sen conditions, in Sen's situation for an
  infinitely ramified character whose image contains $\mathbb{Z}_p$ as an open subgroup, Lemma 14.1.3, and Lemma
  14.1.9 for an infinitely ramified $\mathbb{Z}_p$-extension with a topological generator of its Galois group), §14.3 (Propositions 14.3.2 and
  14.3.3, and the proof of Theorem 14.3.4), Lemma 3.2.6 (completed unramified descent).
