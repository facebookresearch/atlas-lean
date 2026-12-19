# The corrected induction of a Frobenius complement character has norm one

**Lemma (Perumal, §2.2, proof of Theorem 2.2.5, pp. 25–26).** Let $G$ be a finite Frobenius permutation group, let $H$ be a point stabilizer, and let $\varphi$ be a nontrivial irreducible complex character of $H$. Write $1_H$ and $1_G$ for the trivial characters and put $d=\varphi(1)$. Then the class function

$$
\psi=\operatorname{Ind}_H^G(\varphi-d1_H)+d1_G
$$

is a generalized character (an integer linear combination of irreducible characters) and satisfies $\langle\psi,\psi\rangle_G=1$, where $\langle f,g\rangle_G=|G|^{-1}\sum_{x\in G}f(x)\overline{g(x)}$.

## Depends on

- [Frobenius permutation action](frobenius-permutation-action.md)
- [Stabilizer of a point under a group action](../../group-actions/stabilizer-group-action.md)
- [Character of an isomorphism class](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun.md)
- [Character of the trivial representation](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun-triv.md)
- [Character value at the identity](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun-one.md)
- [Induced class function](../../../characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-class-function.md)

## Proof depends on

- [Induction followed by restriction for class functions vanishing at the identity](restriction-of-induced-zero-at-identity-class-functions.md)
- [Frobenius reciprocity for characters](../../../characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/frobenius-reciprocity-for-characters.md)
- [Orthogonality of irreducible characters](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-inner-orth.md)

## Proof

Put $\theta=\varphi-d1_H$ and $a=\operatorname{Ind}_H^G\theta$. The expression $\psi=a+d1_G$ is an integer linear combination of the induced characters $\operatorname{Ind}_H^G\varphi$ and $\operatorname{Ind}_H^G1_H$ and the trivial character $1_G$. Since $\theta(1)=0$, the restriction lemma gives $a|_H=\theta$. By Frobenius reciprocity and orthogonality on $H$,

$$
\langle a,a\rangle_G=\langle\theta,\theta\rangle_H=1+d^2,
\qquad
\langle a,1_G\rangle_G=\langle\theta,1_H\rangle_H=-d,
$$

where the inner product on $H$ uses the same normalization as on $G$. The two cross terms in the squared norm of $a+d1_G$ are therefore both $-d^2$, and the squared norm of $d1_G$ is $d^2$. Thus $\langle\psi,\psi\rangle_G=(1+d^2)-2d^2+d^2=1$.

## Sources

- P. Perumal, [*On the Theory of the Frobenius Groups*](https://hdl.handle.net/10413/8853), MSc thesis, University of KwaZulu-Natal, 2012, §2.2, proof of Theorem 2.2.5, pp. 25–26 (the generalized character and its inner products).
