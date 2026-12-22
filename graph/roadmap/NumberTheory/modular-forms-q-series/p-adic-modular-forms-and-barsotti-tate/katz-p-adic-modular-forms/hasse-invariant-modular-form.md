# Hasse invariant as a mod-p modular form

The Hasse invariant $A$ is the Katz modular form over $\mathbb{F}_p$ of level $1$ and weight $p - 1$ defined on each pair $(E/R, \omega)$ as the scalar by which absolute Frobenius acts on the Serre-dual basis element $\eta \in H^1(E, \mathcal{O}_E)$.

**Definition (Hasse invariant modular form $A$).** Let $p$ be a prime and let $R$ be an $\mathbb{F}_p$-algebra. For an elliptic curve $\pi \colon E \to \operatorname{Spec} R$ with nowhere-vanishing invariant differential $\omega \in H^0(E, \Omega^1_{E/R})$, let $\eta \in H^1(E, \mathcal{O}_E)$ be the dual basis element under Grothendieck–Serre duality $H^0(E, \Omega^1_{E/R}) \times H^1(E, \mathcal{O}_E) \to R$, and let $F^* \colon H^1(E, \mathcal{O}_E) \to H^1(E, \mathcal{O}_E)$ be the $p$-linear action induced by absolute Frobenius on $\mathcal{O}_E$. Then

$$
F^*(\eta) = A(E/R, \omega)\,\eta
$$

defines a unique element $A(E/R, \omega) \in R$ satisfying $A(E/R, \lambda\omega) = \lambda^{1-p} A(E/R, \omega)$ for all $\lambda \in R^\times$. The resulting rule $A$ is a Katz modular form over $\mathbb{F}_p$ of level $1$ and weight $p - 1$, called the **Hasse invariant**.

## Remarks

The source's claims beyond the statement above. The Hasse invariant has $q$-expansion $A(\operatorname{Tate}(q), \omega_{\mathrm{can}}) = 1 \in \mathbb{F}_p[[q]]$ (Katz 1973, Chapter 2, §2.0, pp. 97–98). For an elliptic curve $E$ over a field of characteristic $p$, $A(E, \omega) = 0$ if and only if $E$ is supersingular, and all zeros of $A$ on $X(N)_{\overline{\mathbb{F}}_p}$ ($p \nmid N$, $N \ge 3$) are simple (Katz 1973, Chapter 2, §2.0, pp. 97–98). For $p \ge 5$, the normalized Eisenstein series $E_{p-1} \in H^0(X(N)_{\mathbb{Z}_p}, \underline{\omega}^{\otimes (p-1)})$ lifts $A$ modulo $p$: $E_{p-1} \equiv A \pmod{p}$ (Katz 1973, Chapter 2, §2.1, pp. 98–101).

## Depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse coefficient of a Weierstrass curve](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-invariant-and-the-legendre-curve/hasse-invariant.md)
- [Supersingularity and divisibility of the Frobenius trace](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md)

## Proof depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse coefficient of a Weierstrass curve](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-invariant-and-the-legendre-curve/hasse-invariant.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 2, §2.0–§2.1, pp. 97–101, <https://doi.org/10.1007/978-3-540-37802-0_3>.
