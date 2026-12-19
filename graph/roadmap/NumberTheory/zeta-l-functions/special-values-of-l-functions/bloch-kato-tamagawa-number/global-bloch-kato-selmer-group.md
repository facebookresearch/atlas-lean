# Global Bloch–Kato Selmer group

For a geometric $p$-adic Galois representation $V$ of $G_{\mathbb{Q}}$, the global Bloch–Kato Selmer group $H^1_f(\mathbb{Q}, V)$ consists of global continuous cohomology classes whose restriction at every prime $\ell$ lies in the local Bloch–Kato subgroup $H^1_f(\mathbb{Q}_\ell, V)$.

**Definition (Global Bloch–Kato Selmer group and Shafarevich–Tate group).** Let $p$ be a prime and $V$ a finite-dimensional continuous $\mathbb{Q}_p$-representation of $G_{\mathbb{Q}} = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ that is unramified outside a finite set of primes and de Rham at $p$. For each prime $\ell$, recall the local finite subgroup

$$
H^1_f(\mathbb{Q}_\ell, V) = \begin{cases} \ker\bigl(H^1(G_{\mathbb{Q}_\ell}, V) \to H^1(I_\ell, V)\bigr) & \text{if } \ell \ne p, \\ \ker\bigl(H^1(G_{\mathbb{Q}_p}, V) \to H^1(G_{\mathbb{Q}_p}, B_{\mathrm{cris}} \otimes_{\mathbb{Q}_p} V)\bigr) & \text{if } \ell = p. \end{cases}
$$

The **global Bloch–Kato Selmer group** of $V$ is the finite-dimensional $\mathbb{Q}_p$-vector space

$$
H^1_f(\mathbb{Q}, V) := \ker\!\left(H^1(G_{\mathbb{Q}}, V) \longrightarrow \prod_{\ell} \frac{H^1(G_{\mathbb{Q}_\ell}, V)}{H^1_f(\mathbb{Q}_\ell, V)}\right).
$$

Given a $G_{\mathbb{Q}}$-stable $\mathbb{Z}_p$-lattice $T \subset V$ and divisible quotient $A = V/T$, the **integral** and **divisible** global Bloch–Kato Selmer groups $H^1_f(\mathbb{Q}, T)$ and $H^1_f(\mathbb{Q}, A)$ are defined by replacing $H^1_f(\mathbb{Q}_\ell, V)$ with the local integral and divisible conditions $H^1_f(\mathbb{Q}_\ell, T)$ and $H^1_f(\mathbb{Q}_\ell, A)$ at every prime $\ell$. The **$p$-primary Bloch–Kato Shafarevich–Tate group** is the discrete torsion quotient

$$
\text{Ш}(T) := \frac{H^1_f(\mathbb{Q}, A)}{\operatorname{im}\bigl(H^1_f(\mathbb{Q}, V) \to H^1_f(\mathbb{Q}, A)\bigr)}.
$$

## Depends on

- [Bloch–Kato subgroups of local Galois cohomology](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-subgroups.md)
- [Integral Bloch–Kato conditions and their duality](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/integral-bloch-kato-conditions.md)

## Proof depends on

- [Bloch–Kato subgroups of local Galois cohomology](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-subgroups.md)
- [Integral Bloch–Kato conditions and their duality](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/integral-bloch-kato-conditions.md)

## Sources

- Spencer Bloch and Kazuya Kato, *$L$-functions and Tamagawa numbers of motives*, in *The Grothendieck Festschrift*, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990, §5.1, Definition 5.1, p. 369, <https://doi.org/10.1007/978-0-8176-4574-8_9>.
- Jean-Marc Fontaine and Bernadette Perrin-Riou, *Autour des conjectures de Bloch et Kato: cohomologie galoisienne et valeurs de fonctions $L$*, in *Motives*, Proceedings of Symposia in Pure Mathematics 55, Part 1, American Mathematical Society, 1994, §II.5, pp. 599–706, <https://doi.org/10.1090/pspum/055.1/1265546>.
