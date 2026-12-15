# Ziegler's subfields of a separably closed field of finite imperfection degree

Let $p$ be a prime and $e \ge 1$, let $\widetilde{\mathbb F_p(t)}$ be an algebraic closure of the rational function field $\mathbb F_p(t)$, let $u_1, \ldots, u_e$ be [algebraically independent](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) over it, and let $L$ be a separable closure of $\widetilde{\mathbb F_p(t)}(u_1, \ldots, u_e)$. For each prime $q \neq p$ there is a subfield $K_q \subseteq L$ such that

1. $\mathbb F_p[t]$ is definable with parameters in $K_q$ in the language of rings;
2. every intermediate field $K_q \subseteq H \subseteq L$ that is finite and [separable](../../../../FieldTheory/extensions-and-closure/separable-extension.md) over $K_q$ has $[H : K_q] = 1$ or $q \mid [H : K_q]$.

## Depends on

- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-extension.md)
- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md)

## Proof depends on

- [Primitive element theorem for finite separable field extensions](../../../../FieldTheory/extensions-and-closure/primitive-element-theorem.md)

## Expansion

- Define the algebraic closure of a field (used without definition in Tyrrell, Section 1).
- Define the separable closure of a field (used without definition in Tyrrell, Section 3).
- Define definability with parameters of a subset of a structure (used without definition in Tyrrell, Section 1).
- Define a valuation on a field (used without definition in Tyrrell, Section 3).
- Define the value group of a valuation (used without definition in Tyrrell, Section 3).
- Define the residue field of a valuation (used without definition in Tyrrell, Section 3).
- Define discrete valuation (used without definition in Tyrrell, Section 3).
- Define an extension of a valuation to an extension field (used without definition in Tyrrell, Section 3).
- Define dependent valuations on a field (Tyrrell, Definition 3.4).
- Prove that if $(H_1, v_1)$ is a discretely valued field, $H_2 / H_1$ a finite extension and $q$ a prime not dividing $[H_2 : H_1]$, then $v_1$ has an extension $v_2$ to $H_2$ such that $q$ does not divide the index $(v_2 H_2 : v_1 H_1)$ of the value group $v_1 H_1$ of $v_1$ in the value group $v_2 H_2$ of $v_2$ (used without proof in Tyrrell, Lemma 3.2, citing Ziegler, "Einige unentscheidbare Körpertheorien", Lemma 1).
- Prove that if $(H, v)$ is a valued field, $q$ a prime distinct from the characteristic of its residue field, and $a \in H$ not in the set $H^q$ of $q$-th powers of elements of $H$, with $q \mid v(a)$, then $v$ has an extension $w$ to $H(\sqrt[q]{a})$ with the same value group (used without proof in Tyrrell, Lemma 3.3, citing Ziegler, "Einige unentscheidbare Körpertheorien", Lemma 2).
- Prove that if $v_1, v_2$ are discrete valuations on a field $K$ whose valuation rings satisfy $\mathcal O_{v_1} \mathcal O_{v_2} \subsetneq K$, then $\mathcal O_{v_1} = \mathcal O_{v_2}$ (Tyrrell, Lemma 3.5).
- Prove that if $v_1, \ldots, v_k$ are pairwise independent valuations on a field $E$, then for all $a_1, \ldots, a_k \in E$ and all $\gamma_j$ in the value group of $v_j$ there is $b \in E$ with $v_j(b - a_j) > \gamma_j$ for every $j$ (used without proof in Tyrrell, Section 3, citing Engler and Prestel, *Valued fields*, Theorem 2.4.1).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Proposition 3.1 and its proof in Section 3.
