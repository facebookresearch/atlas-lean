# Hasse invariant as a mod-p modular form

The Hasse invariant $A \in H^0(X(N)_{\mathbb{F}_p}, \underline{\omega}^{\otimes (p-1)})$ is a Katz modular form over $\mathbb{F}_p$ of weight $p - 1$ with $q$-expansion $1$ whose zeros are simple and coincide precisely with the supersingular elliptic curves in characteristic $p$.

**Definition (Hasse invariant modular form $A$).** Let $p$ be a prime and let $R$ be an $\mathbb{F}_p$-algebra. For an elliptic curve $\pi \colon E \to \operatorname{Spec} R$ with nowhere-vanishing invariant differential $\omega \in H^0(E, \Omega^1_{E/R})$, let $\eta \in H^1(E, \mathcal{O}_E)$ be the dual basis element under Grothendieck–Serre duality $H^0(E, \Omega^1_{E/R}) \times H^1(E, \mathcal{O}_E) \to R$, and let $F^* \colon H^1(E, \mathcal{O}_E) \to H^1(E, \mathcal{O}_E)$ be the $p$-linear action induced by absolute Frobenius on $\mathcal{O}_E$. Then

$$
F^*(\eta) = A(E/R, \omega)\,\eta
$$

defines a unique element $A(E/R, \omega) \in R$ satisfying $A(E/R, \lambda\omega) = \lambda^{1-p} A(E/R, \omega)$ for all $\lambda \in R^\times$. The resulting rule $A$ is a Katz modular form over $\mathbb{F}_p$ of level $1$ and weight $p - 1$, called the **Hasse invariant**, satisfying:

1. (**$q$-expansion**) $A(\operatorname{Tate}(q), \omega_{\mathrm{can}}) = 1 \in \mathbb{F}_p[[q]]$;
2. (**Supersingular locus and simplicity of zeros**) For an elliptic curve $E$ over a field $k$ of characteristic $p$, $A(E, \omega) = 0$ if and only if $E$ is supersingular (agreeing with the Weierstrass Hasse coefficient on Legendre models); moreover, all zeros of $A$ on $X(N)_{\overline{\mathbb{F}}_p}$ ($p \nmid N$, $N \ge 3$) are simple;
3. (**Lifting to characteristic $0$**) For $p \ge 5$, the normalized Eisenstein series $E_{p-1} \in H^0(X(N)_{\mathbb{Z}_p}, \underline{\omega}^{\otimes (p-1)})$ satisfies $E_{p-1} \equiv A \pmod{p}$.

## Depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse coefficient of a Weierstrass curve](../../../../AlgebraicGeometry/elliptic-curves/hasse-invariant-and-the-legendre-curve/hasse-invariant.md)
- [Supersingularity and divisibility of the Frobenius trace](../../../../AlgebraicGeometry/elliptic-curves/hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md)

## Proof depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse coefficient of a Weierstrass curve](../../../../AlgebraicGeometry/elliptic-curves/hasse-invariant-and-the-legendre-curve/hasse-invariant.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, §2.0–§2.1, pp. 96–101, <https://doi.org/10.1007/978-3-540-37802-0_3>.
