# Isomorphism problems for simply connected Liouville domains and contact manifolds are algorithmically unsolvable

There is no algorithm deciding Liouville isomorphism of simply connected Liouville domains, none computing the rank of degree-zero symplectic cohomology for such domains with vanishing first Chern class, and none deciding isomorphism of simply connected closed contact manifolds.

A *Liouville domain* is a compact manifold $M$ with boundary carrying an exact symplectic form $\omega = d\theta$ whose Liouville vector field, defined by $\iota_Z \omega = \theta$, points outward along $\partial M$; its boundary inherits the contact form $\theta|_{\partial M}$. Its *completion* $\hat M$ attaches the positive half $[0, \infty) \times \partial M$ of the symplectization of $(\partial M, \theta|_{\partial M})$, with the one-form $\hat\theta = e^r \theta|_{\partial M}$ there. A *Liouville isomorphism* between Liouville domains $M_0$ and $M_1$ is a diffeomorphism $\varphi : \hat M_0 \to \hat M_1$ with $\varphi^* \hat\theta_1 = \hat\theta_0 + dh$ for some compactly supported function $h$. A closed contact manifold is a closed manifold $N$ of odd dimension with a contact one-form $\alpha$, considered up to multiplication by positive functions, and a *contact isomorphism* $\psi : (N_0, \alpha_0) \to (N_1, \alpha_1)$ is a diffeomorphism with $\psi^* \alpha_1 = e^f \alpha_0$ for some function $f$. $SH^*(M)$ denotes symplectic cohomology.

**Theorem (Seidel).** The following problems are algorithmically unsolvable:

1. the Liouville isomorphism problem for simply connected Liouville domains;
2. the computation of the rank of $SH^0(M)$ for a given simply connected Liouville domain $M$ with $c_1(M) = 0$;
3. the isomorphism problem for simply connected closed contact manifolds.

Conventions: the source does not fix how a Liouville domain or a contact manifold is given as finite input; its proof produces the domains from finite group presentations by explicit Weinstein handle attachments (Section 6), so the statement is about any encoding in which these attachments can be carried out effectively. The manifolds involved are simply connected, so the obstruction does not come from the fundamental group of the manifolds themselves, in contrast with smooth topology, where by a theorem of Nabutovsky and Weinberger recognition is algorithmically solvable among simply connected smooth manifolds of dimension at least $5$. Seidel notes that Liouville isomorphism in clause 1 can be replaced by symplectic isomorphism of the completions.

## Depends on


- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Simply connected space](../../algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Liouville domains and symplectic completion](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/exact-and-wrapped-fukaya-categories/liouville-domain-and-symplectic-completion.md)
- [Symplectization and contact-type hypersurfaces](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/contact-topology/symplectization-and-contact-type-hypersurfaces.md)
- [Symplectic cohomology of a Liouville domain](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Proof depends on


- [A unit conormal lift of an embedded loop is contact isotropic](conormal-lift-is-contact-isotropic.md)
- [Symplectic framing of a contact-isotropic sphere](symplectic-framing-of-isotropic-sphere.md)
- [Conjugacy classes index a basis of degree-zero free-loop homology](free-loop-h0-conjugacy-class-basis.md)
- [A Liouville isomorphism induces a contact isomorphism at infinity](liouville-isomorphism-at-infinity.md)

## Expansion

The group-theoretic input is undecidability of triviality for finite presentations $P$ under the promise $H_1(\Gamma_P;\mathbb Z)=H_2(\Gamma_P;\mathbb Z)=0$. Novikov's effective smooth realization must produce an integral homology six-sphere $S_P$ with fundamental group $\Gamma_P$ and loops representing the generators, with $S_P$ diffeomorphic to the standard sphere when $\Gamma_P$ is trivial.

For the handle construction, the generator loops must be made embedded and pairwise disjoint and supplied with nowhere-zero conormal sections. The conormal-lift lemma then gives the contact-isotropic circles in $\partial D^*S_P$. The framing definition specifies the attachment data; the remaining construction must justify the effective Weinstein two-handle attachments, the choice of framings giving $c_1(M_P)=0$, simple connectivity of both $M_P$ and $\partial M_P$, and independence of the construction choices up to the stated isomorphisms.

The free-loop basis identifies the dimension of $H_0(\mathcal L S_P;K)$ with the number of conjugacy classes, which is one exactly when $\Gamma_P$ is trivial. The identification of this group with $SH^0(M_P)$ still requires Viterbo's cotangent-bundle theorem (Theorem 3.5) and the application of Cieliebak's subcritical handle theorem (Theorem 6.4) with the compatible integer grading.

Choose a presentation $\bar P$ of the trivial group with the same number of generators as $P$. Lemma 6.6 must establish that $M_P$ and $M_{\bar P}$ are Liouville isomorphic exactly when $\Gamma_P$ is trivial: the obstruction uses invariance of symplectic cohomology and equation (6.4), while the converse uses isotopy of the attaching loops and compatibility of their framings. The boundary-map lemma carries a Liouville isomorphism to a contact isomorphism, giving the boundary implication once Lemma 6.6 is in place. The reverse implication of Lemma 6.7 still requires cancellation of the comparison model's two-handles by subcritical three-handles, transfer of that cobordism across a hypothetical contact isomorphism, and the degree-zero Reeb-orbit calculation for the resulting boundary $\partial D^*S^6$. These constructions and comparisons must yield effective reductions in the finite-input convention of the statement.

## Sources

- Paul Seidel, *A biased view of symplectic cohomology*, in: Current Developments in Mathematics 2006, International Press, 2008, pp. 211–254, https://doi.org/10.4310/CDM.2006.v2006.n1.a4, read in the copy arXiv:0704.2055v6: Liouville domains, their completions and Liouville isomorphisms are defined in Section 2, subsection (2a); the statement is Corollary 6.8 there, with the construction, Lemmas 6.6 and 6.7 and Cieliebak's Theorem 6.4 before it in Section 6, subsection "From groups to manifolds", and Viterbo's theorem is Theorem 3.5.
- Bjorn Poonen, *Undecidable problems: a sampler*, in: Interpreting Gödel: Critical Essays (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, https://doi.org/10.1017/CBO9780511756306.015, read in the copy arXiv:1204.0299v2, which records the result in Remark 7.2.
- I. A. Volodin, V. E. Kuznetsov and A. T. Fomenko, *The problem of discriminating algorithmically the standard three-dimensional sphere*, Russian Math. Surveys 29 (1974), no. 5, 71–172, https://doi.org/10.1070/RM1974v029n05ABEH001296, whose appendix by Novikov is the work Seidel follows in subsection (6c) for the construction of homology spheres; cited beside the copy read above.
