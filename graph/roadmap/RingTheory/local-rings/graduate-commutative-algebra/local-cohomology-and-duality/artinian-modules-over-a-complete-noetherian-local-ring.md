# Artinian modules over a complete Noetherian local ring as submodules of powers of the injective hull of the residue field

Let $(R, \mathfrak m, \kappa)$ be a Noetherian [local ring](../../local-rings-and-residue-fields/local-ring.md) that is [complete](../../adic-and-derived-completion/adic-completion/adically-complete-module.md) for the $\mathfrak m$-adic topology, and let $E$ be an [injective hull](injective-hull.md) of $\kappa$.

1. The $R$-module $E$ is [Artinian](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md).
2. For an $R$-module $M$ the following are equivalent:

    - $M$ is Artinian;
    - $M$ is isomorphic to a submodule of $E^a$ for some $a \ge 0$;
    - there is an exact sequence $0 \to M \to E^a \to E^b$ with $a, b \ge 0$.

This is the counterpart to the description of the finitely generated modules by exact sequences $R^b \to R^a \to M \to 0$.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Adically complete modules](../../adic-and-derived-completion/adic-completion/adically-complete-module.md)
- [Injective hull of a module](injective-hull.md)
- [Artinian module](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md)

## Proof depends on

- [Maps to the injective hull of the residue field separate elements](maps-to-the-injective-hull-of-the-residue-field-separate-elements.md): a nonzero element of any module, here of $E/N$, is not killed by some map to $E$; the class of $x$ in $E/N$ is nonzero exactly when $x\notin N$ (Mathlib, `Submodule.Quotient.mk_eq_zero`).
- [Endomorphisms of the injective hull of the residue field](matlis-endomorphism-ring.md) and [the power torsion of the injective hull of the residue field](the-power-torsion-of-the-injective-hull-of-the-residue-field.md): $E$ is the union of the $E_n$, and $R/\mathfrak m^n\to\operatorname{Hom}_R(E_n,E_n)$ sends the class of $r$ to multiplication by $r$; so the canonical isomorphism $\widehat R\cong\operatorname{Hom}_R(E,E)$, assembled from these, sends the image of $r\in R$ to multiplication by $r$. As $R$ is $\mathfrak m$-adically complete, $R\to\widehat R$ is an isomorphism, so every endomorphism of $E$ is multiplication by an element of $R$.
- [Injective hull of a module](injective-hull.md): $\kappa\to E$ is injective and $E$ is an injective module; a finite product of injective modules is injective (Mathlib, `Module.Injective.pi`), so maps into $E^a$ extend along injections (Mathlib, `Module.Injective.extension_property`).
- The kernel of the quotient map $E^a\to E^a/M$ is $M$, and composing it with the injection $E^a/M\to E^b$ does not change the kernel, so $0\to M\to E^a\to E^b$ is exact at $E^a$ (Mathlib, `Submodule.ker_mkQ`, `LinearMap.ker_comp`, `LinearMap.ker_eq_bot_of_injective`); surjectivity onto $E^b$ is not claimed.
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md): an ascending chain of ideals of $R$ is eventually constant.
- Submodules, quotients, finite direct sums and injective images of Artinian modules are Artinian, and a nonempty set of submodules of an Artinian module has a minimal element (Mathlib, `isArtinian_submodule'`, `isArtinian_of_quotient_of_artinian`, `isArtinian_pi'`, `isArtinian_of_injective`, `IsArtinian.set_has_minimal`).
- [Simple modules are the quotients by maximal left ideals](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/simple-modules-and-maximal-left-ideals.md): a simple $R$-module is $R/\mathfrak n$ for a maximal ideal $\mathfrak n$, which is $\mathfrak m$ as $R$ is local, so it is isomorphic to $\kappa$ and killed by $\mathfrak m$.
- The socle $S=\{x:\mathfrak mx=0\}$ is killed by $\mathfrak m$, so the action of $R$ on it factors through $\kappa=R/\mathfrak m$ and its $R$-submodules are its $\kappa$-subspaces; an Artinian $\kappa$-vector space is finite-dimensional, since an infinite linearly independent family gives a strictly descending chain of subspaces (plain text).

## Expansion

- Formalize the description of Artinian modules over a complete Noetherian local ring by submodules of powers of $E$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), <https://stacks.math.columbia.edu/tag/08Z1>, Lemma 47.7.7 (not read; unverified).

The form given here and its proof are derived here.
