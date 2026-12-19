# Induction followed by restriction for class functions vanishing at the identity

**Lemma (Perumal, §2.2, Proposition 2.2.3, p. 25).** Let $G$ be a finite Frobenius permutation group, let $H$ be a point stabilizer, and let $\theta$ be a complex class function on $H$ with $\theta(1)=0$. Then

$$
\left.\operatorname{Ind}_H^G\theta\right|_H=\theta.
$$

## Depends on

- [Frobenius permutation action](frobenius-permutation-action.md)
- [Stabilizer of a point under a group action](../../group-actions/stabilizer-group-action.md)
- [Class function](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/is-class-fun.md)
- [Induced class function](../../../characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-class-function.md)

## Proof depends on

- [The conjugate-intersection criterion for a Frobenius action](coset-action-criterion.md)

## Proof

At the identity, the induction formula gives $[G:H]\theta(1)=0$. For $h\in H$ with $h\ne 1$, a term indexed by $t\in G$ can contribute to the induction sum only if $tht^{-1}\in H$. This puts $h$ in $H\cap t^{-1}Ht$, so the conjugate-intersection criterion forces $t\in H$. For each of the $|H|$ elements $t\in H$, the summand is $\theta(h)$ because $\theta$ is a class function. Dividing the sum by $|H|$ gives $\theta(h)$.

## Sources

- P. Perumal, [*On the Theory of the Frobenius Groups*](https://hdl.handle.net/10413/8853), MSc thesis, University of KwaZulu-Natal, 2012, §2.2, Proposition 2.2.3 and its proof, p. 25.
