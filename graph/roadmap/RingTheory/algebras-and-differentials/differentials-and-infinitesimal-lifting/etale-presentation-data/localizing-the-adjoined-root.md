# Localizing the monic root algebra gives the standard étale presentation

Let $(f,g)$ be a standard étale pair over a commutative ring $R$ with identity. In the root algebra $A=R[X]/(f)$ write $\alpha$ for the class of $X$. There is an $R$-algebra isomorphism

$$
R[X][Y]/(f(X),Yg(X)-1)\;\simeq\;A[1/g(\alpha)].
$$

It sends the class of $X$ to the image of $\alpha$ and the class of $Y$ to the inverse of the image of $g(\alpha)$.

## Sources

- J. S. Milne, [*Lectures on Étale Cohomology*](https://www.jmilne.org/math/CourseNotes/LEC.pdf), v2.21 (22 March 2013), Chapter I, §2, p. 22, paragraph on standard étale morphisms, for the model obtained by localizing the quotient by the monic polynomial.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (11.13) and its proof, pp. 67–68, for adjoining the inverse by one generator and relation.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePair.equivAwayAdjoinRoot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L199 "StandardEtalePair.equivAwayAdjoinRoot").
