# Bloch–Kato Tamagawa measure and local Tamagawa factors

For a critical motivic pair $(M, T)$ over $\mathbb{Q}$ of weight $w \le -3$ (Bloch–Kato Definition 5.5) with a fixed de Rham volume form $\omega$, Bloch and Kato construct local Haar measures on $A(\mathbb{R}) = ((t_M \otimes_{\mathbb{Q}} \mathbb{C})/\operatorname{im}(T_B))^{G_{\mathbb{R}}}$ and $A(\mathbb{Q}_p) = \prod_\ell H^1_f(\mathbb{Q}_p, T_\ell)$, whose global quotient volume defines $\operatorname{Tam}(M)$.

**Definition (Bloch–Kato Tamagawa measure and Tamagawa number).** Let $M$ be a critical pure motive over $\mathbb{Q}$ of weight $w \le -3$ (so $I^+(M) \colon H_B(M)^+ \otimes_{\mathbb{Q}} \mathbb{R} \xrightarrow{\sim} t_M \otimes_{\mathbb{Q}} \mathbb{R}$ is an isomorphism, where $t_M = H_{\mathrm{dR}}(M)/\operatorname{Fil}^0 H_{\mathrm{dR}}(M)$), equipped with a Betti lattice $T_B \subset H_B(M)$ and compatible $G_{\mathbb{Q}}$-stable lattices $T_\ell = T_B \otimes_{\mathbb{Z}} \mathbb{Z}_\ell \subset V_\ell(M)$ forming a **motivic pair** in the sense of Bloch–Kato Definition 5.5 (conditions (P1)–(P4), pp. 371–374: compatibility of realizations (P1), existence of a matched strongly divisible integral de Rham lattice at all but finitely many crystalline primes (P2), and the $\ell$-adic Euler-factor compatibility conditions (P3)–(P4) ensuring at every prime $p$ that $H^1_f(\mathbb{Q}_p, T_\ell) = 0$ for all but finitely many $\ell \ne p$). Set $A = \bigoplus_\ell V_\ell(M)/T_\ell$, assume $H^1_f(\mathbb{Q}, V_\ell) = 0$ and $V_\ell^{G_{\mathbb{Q}}} = 0$ (so the global point group $A(\mathbb{Q}) := \prod_\ell H^1_f(\mathbb{Q}, T_\ell)$ is finite and identifies with $H^0(\mathbb{Q}, A)$), and fix a nonzero $\mathbb{Q}$-basis $\omega \in \det_{\mathbb{Q}}(t_M)^\vee$.

1. (**Archimedean group $A(\mathbb{R})$ and measure $\mu_{\infty, \omega}$**) Complex conjugation $F_\infty$ acts on $A(\mathbb{C}) := (t_M \otimes_{\mathbb{Q}} \mathbb{C}) / \operatorname{im}(T_B)$; set

    $$
    A(\mathbb{R}) := \Bigl(\bigl(t_M \otimes_{\mathbb{Q}} \mathbb{C}\bigr) / \operatorname{im}(T_B)\Bigr)^{G_{\mathbb{R}}},
    $$

    a compact real Lie group whose identity component is $(t_M \otimes_{\mathbb{Q}} \mathbb{R}) / \operatorname{im}(T_B^+)$ (with component group $H^1(G_{\mathbb{R}}, T_B)$), endowed with the Haar measure $\mu_{\infty, \omega}$ induced by $\omega$ via the local diffeomorphism $t_M \otimes_{\mathbb{Q}} \mathbb{R} \to A(\mathbb{R})$ near $0$ (Bloch–Kato (5.6), (5.9)).

2. (**Local group $A(\mathbb{Q}_p)$, measure $\mu_{p, \omega}$, and local Tamagawa factor**) For each prime $p$, define (Bloch–Kato (5.6))

    $$
    A(\mathbb{Q}_p) := \prod_{\ell} H^1_f(\mathbb{Q}_p, T_\ell) = H^1_f(\mathbb{Q}_p, T_p) \times \prod_{\ell \ne p} H^1_f(\mathbb{Q}_p, T_\ell).
    $$

    Near $0$, $\exp_{V_p}$ maps a sufficiently small open $\mathbb{Z}_p$-lattice in $t_M \otimes_{\mathbb{Q}} \mathbb{Q}_p$ isomorphically onto an open subgroup of $H^1_f(\mathbb{Q}_p, T_p)$, transporting the Haar measure of $\omega$ on $t_M \otimes_{\mathbb{Q}} \mathbb{Q}_p$ to a Haar measure $\mu_{p, \omega}$ on $H^1_f(\mathbb{Q}_p, T_p)$; by (P3)–(P4), at every prime $p$ (including bad primes) the finite factor $H^1_f(\mathbb{Q}_p, T_\ell)$ is trivial for all but finitely many $\ell \ne p$ (Bloch–Kato, p. 373), so combining $\mu_{p, \omega}$ on $H^1_f(\mathbb{Q}_p, T_p)$ with counting measure on each $H^1_f(\mathbb{Q}_p, T_\ell)$ ($\ell \ne p$) yields a finite-volume product Haar measure $\mu_{p, \omega}$ on $A(\mathbb{Q}_p)$ (Bloch–Kato (5.9)). Set $P_p(M, u) = \det(1 - \operatorname{Frob}_p^{-1} u \mid V_\ell(M)^{I_p})$ ($\ell \ne p$); since $w \le -3$, $P_p(M, 1) > 0$ at every good prime $p$ (assume $P_p(M, 1) \ne 0$ at bad primes as well). At every good crystalline prime $p$ satisfying (P2) (with $p$ sufficiently large relative to the Hodge–Tate weights and $\omega$ a $\mathbb{Z}_p$-basis of the matched integral de Rham lattice), Bloch–Kato Theorem 4.1(iii) (p. 362) gives $\mu_{p, \omega}(H^1_f(\mathbb{Q}_p, T_p)) = |P_p(M, 1)|_p^{-1}$, while for each $\ell \ne p$, $\# H^1_f(\mathbb{Q}_p, T_\ell) = \# (V_\ell / T_\ell)^{G_{\mathbb{Q}_p}} = |P_p(M, 1)|_\ell^{-1}$ (Bloch–Kato, p. 373); multiplying over all $\ell$ via the product formula yields Bloch–Kato (5.8), $\mu_{p, \omega}(A(\mathbb{Q}_p)) = |P_p(M, 1)| = P_p(M, 1)$. The **local Tamagawa factor** is therefore

    $$
    \operatorname{Tam}_{p, \omega}(T) := \mu_{p, \omega}\bigl(A(\mathbb{Q}_p)\bigr) \cdot |P_p(M, 1)|^{-1} = \mu_{p, \omega}\bigl(H^1_f(\mathbb{Q}_p, T_p)\bigr) \cdot \Bigl(\prod_{\ell \ne p} \# H^1_f(\mathbb{Q}_p, T_\ell)\Bigr) \cdot |P_p(M, 1)|^{-1} \in \mathbb{Q}_{> 0},
    $$

    which equals $1$ at all but finitely many primes $p$.

3. (**Global Tamagawa number**) Because $w \le -3$, the Euler product $L(M, 0) = \prod_p P_p(M, 1)^{-1}$ converges absolutely (with $L(M, 0) \ne 0$). Endowing $\mathcal{A}(M) := A(\mathbb{R}) \times \prod_p A(\mathbb{Q}_p)$ with the measure $|L(M, 0)|^{-1} \mu_{\infty, \omega} \prod_p (|P_p(M, 1)|^{-1} \mu_{p, \omega})$ (Bloch–Kato (5.11)) and taking the volume of the quotient $\mathcal{A}(M) / A(\mathbb{Q})$ defines the **global Tamagawa number**

    $$
    \operatorname{Tam}(M) := \frac{|L(M, 0)|^{-1} \cdot \mu_{\infty, \omega}\bigl(A(\mathbb{R})\bigr) \cdot \prod_{p} \operatorname{Tam}_{p, \omega}(T)}{\# H^0(\mathbb{Q}, A)},
    $$

    which converges and is independent of $\omega \in \det_{\mathbb{Q}}(t_M)^\vee \setminus \{0\}$ by the product formula $\prod_{v \le \infty} |c|_v = 1$ for $c \in \mathbb{Q}^\times$.

## Depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Global Bloch–Kato Selmer group](global-bloch-kato-selmer-group.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)

## Proof depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Global Bloch–Kato Selmer group](global-bloch-kato-selmer-group.md)

## Sources

- Spencer Bloch and Kazuya Kato, *$L$-functions and Tamagawa numbers of motives*, in *The Grothendieck Festschrift*, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990, Theorem 4.1 (p. 362), Definition 5.5 (pp. 371–374), and §5.6–§5.14 (pp. 371–376), <https://doi.org/10.1007/978-0-8176-4574-8_9>.
- Jean-Marc Fontaine and Bernadette Perrin-Riou, *Autour des conjectures de Bloch et Kato: cohomologie galoisienne et valeurs de fonctions $L$*, in *Motives*, Proceedings of Symposia in Pure Mathematics 55, Part 1, American Mathematical Society, 1994, §III.4, <https://doi.org/10.1090/pspum/055.1/1265546>.
