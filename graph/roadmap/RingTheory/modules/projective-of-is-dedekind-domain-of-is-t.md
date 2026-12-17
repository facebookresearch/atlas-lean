# Finitely generated torsion-free modules over a Dedekind domain are projective

Let $R$ be
a Dedekind domain and $M$ a finitely generated $R$-module that is torsion free
(`Module.IsTorsionFree`; over a domain this says that $r m = 0$ with $r \in R$ and $m \in M$
implies $r = 0$ or $m = 0$, by `Module.isTorsionFree_iff_smul_eq_zero`). Then $M$ is a projective
$R$-module.

The proof combines three results of Mathlib: $M$ is flat
(`Module.Flat.instOfIsDedekindDomainOfIsTorsionFree`), it is finitely presented because $R$ is
noetherian (`Module.finitePresentation_of_finite`), and a finitely presented flat module is
projective (`Module.Flat.projective_of_finitePresentation`).

F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, uses it
for the ring of integers $R = \mathcal{O}_K$ of a number field $K$ in §3.1 (p. 11 of
arXiv:0907.1458v2): a direct image that is "coherent … and torsion free, hence locally free".
