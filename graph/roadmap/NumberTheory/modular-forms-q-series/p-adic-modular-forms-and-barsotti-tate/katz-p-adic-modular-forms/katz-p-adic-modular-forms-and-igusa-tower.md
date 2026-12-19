# Katz p-adic modular forms and the Igusa tower

Katz's ring $V(R_0, N)$ of generalized $p$-adic modular functions consists of global sections of the $p$-adic completion of the Igusa tower over the ordinary locus of $X(N)$, with weight-$\chi$ Katz $p$-adic modular forms cut out by the $\mathbb{Z}_p^\times$-action on trivializations $\widehat{\mathbb{G}}_m \xrightarrow{\sim} \widehat{E}$.

**Definition (Igusa tower and Katz $p$-adic modular forms).** Let $p$ be a prime, $N \ge 3$ an integer with $p \nmid N$, and $R_0$ a $p$-adically complete flat $\mathbb{Z}_p$-algebra. Let $X(N)^{\mathrm{ord}}_{R_0}$ denote the ordinary locus obtained by inverting a lift of the Hasse invariant $A$ on $X(N)_{R_0}$ (more precisely, for each $m \ge 1$, the affine open $X(N)^{\mathrm{ord}}_{R_0/p^m R_0}$ where $A$ is invertible). For each $n \ge 1$, the **$n$-th Igusa curve** $\mathrm{Ig}(p^n, N)_{R_0/p^m R_0} \to X(N)^{\mathrm{ord}}_{R_0/p^m R_0}$ classifies ordinary elliptic curves with level-$N$ structure together with an isomorphism of finite flat group schemes $\phi_n \colon \mu_{p^n} \xrightarrow{\sim} E[p^n]^\circ$ (a trivialization of the connected $p^n$-torsion).

1. The ring of **generalized $p$-adic modular functions** (of tame level $N$ over $R_0$) is the inverse limit of the direct limits of coordinate rings along the Igusa tower:

$$
V(R_0, N) := \varprojlim_{m \ge 1} \varinjlim_{n \ge 1} H^0\bigl(\mathrm{Ig}(p^n, N)_{R_0/p^m R_0},\, \mathcal{O}\bigr),
$$

equivalently, rules $f(E/R, \phi, \alpha_N) \in R$ on ordinary elliptic curves over $p$-adically complete $R_0$-algebras $R$ equipped with an isomorphism of formal groups $\phi \colon \widehat{\mathbb{G}}_m \xrightarrow{\sim} \widehat{E}$ (which determines the canonical invariant differential $\omega_\phi$ satisfying $\phi^*\omega_\phi = dt/t$).

2. The group $\mathbb{Z}_p^\times$ acts on $\phi$ by $[u] \cdot \phi = \phi \circ [u]$, inducing a continuous action on $V(R_0, N)$. For any continuous character $\chi \colon \mathbb{Z}_p^\times \to R_0^\times$ (in particular $\chi_k(u) = u^k$ for $k \in \mathbb{Z}$), the module of **Katz $p$-adic modular forms of weight $\chi$** is the $\chi$-eigenspace

$$
V(R_0, N)[\chi] := \bigl\{ f \in V(R_0, N) \;:\; [u]^* f = \chi(u)\,f \text{ for all } u \in \mathbb{Z}_p^\times \bigr\}.
$$

## Remarks

The source's claims beyond the statement above. Evaluating on $(\operatorname{Tate}(q^N), \phi_{\mathrm{can}})$ gives an injective $q$-expansion map $V(R_0, N) \hookrightarrow R_0[[q]] \otimes \mathbb{Z}_p[\zeta_N]$ (Katz 1973, Chapter 2, §2.7; Gouvêa 1988, Chapter II, §II.2), whose image on weight-$k$ forms recovers Serre's space of $p$-adic modular forms of weight $k$ (Katz 1973, Chapter 4, §4.4–§4.5; Gouvêa 1988, Chapter II, §II.3).

## Depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse invariant as a mod-p modular form](hasse-invariant-modular-form.md)
- [Serre's p-adic modular forms and weight space](serre-p-adic-modular-forms.md)

## Proof depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse invariant as a mod-p modular form](hasse-invariant-modular-form.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 2 (§2.7) and Chapter 4 (§4.3–§4.5), <https://doi.org/10.1007/978-3-540-37802-0_3>.
- Fernando Gouvêa, *Arithmetic of $p$-adic Modular Forms*, Lecture Notes in Mathematics 1304, Springer, 1988, Chapter II, §II.2–§II.3, <https://doi.org/10.1007/BFb0080054>.
