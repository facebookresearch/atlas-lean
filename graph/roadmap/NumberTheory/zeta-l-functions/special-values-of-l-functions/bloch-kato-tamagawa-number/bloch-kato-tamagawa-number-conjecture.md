# Bloch–Kato Tamagawa Number Conjecture

The Bloch–Kato Tamagawa Number Conjecture predicts that for a critical pure motive $M$ over $\mathbb{Q}$ with vanishing Selmer groups, the Shafarevich–Tate group $\text{Ш}(M)$ is finite and $\operatorname{Tam}(M)$ equals $\# H^0(\mathbb{Q}, A^\vee(1)) / \# \text{Ш}(M)$.

**Conjecture (Bloch–Kato, 1990, Conjecture 5.15; Fontaine–Perrin-Riou, 1994).** Let $M$ be a critical pure motive over $\mathbb{Q}$ of weight $w \le -3$ equipped with compatible integral realizations $T = (T_B, (T_\ell)_\ell)$ forming a motivic pair in the sense of Bloch–Kato Definition 5.5 (conditions (P1)–(P4), pp. 371–374), with $A = \bigoplus_\ell V_\ell/T_\ell$ and dual $A^\vee(1) = \bigoplus_\ell V_\ell^*(1)/T_\ell^*(1)$ (Bloch–Kato Conjecture 5.15, p. 376; extended to arbitrary weights and ranks via the fundamental line $\Delta_f(M)$ by Fontaine–Perrin-Riou 1994, §III.4). Assume that $H^1_f(\mathbb{Q}, V_\ell) = 0$ and $H^1_f(\mathbb{Q}, V_\ell^*(1)) = 0$ (the rank-$0$ case, where $L(M, 0) \ne 0$), and let $\operatorname{Tam}(M)$ be the Bloch–Kato Tamagawa number defined on $\mathcal{A}(M) = A(\mathbb{R}) \times \prod_p A(\mathbb{Q}_p)$. Then:

1. the global Shafarevich–Tate group $\text{Ш}(M) = \bigoplus_\ell \text{Ш}(T_\ell)$ is finite;
2. the global Tamagawa number $\operatorname{Tam}(M)$ satisfies

    $$
    \operatorname{Tam}(M) = \frac{\# H^0\bigl(\mathbb{Q}, A^\vee(1)\bigr)}{\# \text{Ш}(M)}.
    $$

## Expansion

Required expansion milestones include:

- Fontaine–Perrin-Riou fundamental line $\Delta_f(M)$ and motivic $\varepsilon$-isomorphism formulation for arbitrary weight $w \in \mathbb{Z}$ and arbitrary order of vanishing (Fontaine–Perrin-Riou 1994, §III.4);
- compatibility of the Tamagawa Number Conjecture with the functional equation (Fontaine–Perrin-Riou 1994, §III.4.5) and comparison with strong BSD for $M = h^1(E)(1)$.

Status (as of 2026-12): proved up to powers of $2$ for Tate motives $\mathbb{Q}(2k)$ ($k \ge 1$) (Bloch–Kato 1990, Theorem 6.1(i), p. 383) and for all Dirichlet and Tate motives $L(\chi, r)$ ($r \in \mathbb{Z}$) (Huber–Kings 2003, Theorems 1.3.1, 4.4.1, and 5.1.3).

## Depends on

- [Bloch–Kato Tamagawa measure and local Tamagawa factors](bloch-kato-tamagawa-measure-and-local-factors.md)
- [Global Bloch–Kato Selmer group](global-bloch-kato-selmer-group.md)
- [Beilinson's conjectures for non-critical L-values](../deligne-and-beilinson-conjectures/beilinson-conjectures-for-non-critical-values.md)
- [Strong Birch and Swinnerton-Dyer conjecture](../../../arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/strong-bsd-conjecture.md)
- [Local Tamagawa number of an elliptic curve](../../../arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/local-tamagawa-number.md)

## Proof depends on

- [Bloch–Kato Tamagawa measure and local Tamagawa factors](bloch-kato-tamagawa-measure-and-local-factors.md)
- [Fontaine–Perrin-Riou big exponential map](fontaine-perrin-riou-big-exponential-map.md)
- [Leading term of the Dedekind zeta function at s = 0](../dirichlet-and-borel-regulators/dedekind-zeta-leading-term-at-zero.md)

## Sources

- Spencer Bloch and Kazuya Kato, *$L$-functions and Tamagawa numbers of motives*, in *The Grothendieck Festschrift*, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990, Definition 5.5 (pp. 371–374), Conjecture 5.15 (p. 376), and Theorem 6.1(i) (p. 383), <https://doi.org/10.1007/978-0-8176-4574-8_9>.
- Jean-Marc Fontaine and Bernadette Perrin-Riou, *Autour des conjectures de Bloch et Kato: cohomologie galoisienne et valeurs de fonctions $L$*, in *Motives*, Proceedings of Symposia in Pure Mathematics 55, Part 1, American Mathematical Society, 1994, §III.4, <https://doi.org/10.1090/pspum/055.1/1265546>.
- Annette Huber and Guido Kings, *Bloch–Kato conjecture and main conjecture of Iwasawa theory for Dirichlet characters*, Duke Mathematical Journal 119 (2003), no. 3, 393–464, Theorems 1.3.1, 4.4.1, and 5.1.3, <https://doi.org/10.1215/S0012-7094-03-11931-6>.
