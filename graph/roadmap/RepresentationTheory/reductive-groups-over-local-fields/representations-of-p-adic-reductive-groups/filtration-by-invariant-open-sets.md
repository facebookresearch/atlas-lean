# Filtration of a localized compact induction by Q-invariant open sets

Let $G$ be an [ℓ-group](l-spaces-distributions-and-smooth-representations-of-l-groups.md) with closed subgroups $P, M, U$ and $Q, N, V$, locally constant characters $\theta \colon U \to \mathbb{C}^\times$ and $\psi \colon V \to \mathbb{C}^\times$, satisfying the conditions for the [orbit functors](decomposable-subgroups-and-orbit-functors.md), and let $X = P \backslash G$. Let $F$ be the composite of the [localization](twisted-localization-with-character.md) $r_{V,\psi}$ with the [compact induction](normalized-compact-induction-with-character.md) $i_{U,\theta}$, a functor from [smooth representations](l-spaces-distributions-and-smooth-representations-of-l-groups.md) of $M$ to smooth representations of $N$, all on complex vector spaces. For $Y \subset X$ open and $Q$-invariant, let $PY = \{g \in G \mid Pg \in Y\}$, and for a smooth representation $(\rho, L)$ of $M$, let $i_Y(L) \subset i(L)$ be the subspace of functions vanishing outside $PY$. Let $T$ and $T_Y$ be the representations of $Q$ on $i(L)$ and $i_Y(L)$ by restriction of the $G$-action, and put $F_Y(\rho) = r_{V,\psi}(T_Y)$. Then $F_Y$ is a subfunctor of $F$, with $F_{Y \cap Y'} = F_Y \cap F_{Y'}$, $F_{Y \cup Y'} = F_Y + F_{Y'}$, $F_{\emptyset} = 0$ and $F_X = F$ for $Q$-invariant open $Y, Y'$. For $Z \subset X$ $Q$-invariant and locally closed, choose $Q$-invariant open $Y$ with $Y \cap Z = \emptyset$ and $Y \cup Z$ open, and put $F_Z = F_{Y \cup Z} / F_Y$, independent of $Y$ up to canonical isomorphism. If $Z_1, \dots, Z_k$ are the $Q$-orbits numbered so that each $Y_i = Z_1 \cup \dots \cup Z_i$ is open, put $Y_0 = \emptyset$, so $0 = F_{Y_0} \subset F_{Y_1} \subset \dots \subset F_{Y_k} = F$ with $F_{Y_i} / F_{Y_{i-1}} = F_{Z_i}$.

## Depends on

- [ℓ-spaces, distributions and smooth representations of ℓ-groups](l-spaces-distributions-and-smooth-representations-of-l-groups.md)
- [Normalized compact induction with a character of a normalized subgroup](normalized-compact-induction-with-character.md)
- [Twisted localization at a character of a normalized subgroup](twisted-localization-with-character.md)
- [Functors attached to an orbit](decomposable-subgroups-and-orbit-functors.md)

## Proof depends on

None.

## Expansion

- Prove that if $G$ is countable at infinity and $Q$ has finitely many orbits on $X$, they can be numbered $Z_1, \dots, Z_k$ so that each $Y_i = Z_1 \cup \dots \cup Z_i$ is open in $X$ (used without proof in Bernstein–Zelevinsky 1977, §5.1 (3), p. 460, citing Bernstein–Zelevinsky 1976, 1.5).
- Prove that $X = P \backslash G$ with its quotient topology is an ℓ-space, that is, a Hausdorff space in which the compact open subsets form a base of the topology (used without proof in Bernstein–Zelevinsky 1977, §5.3, p. 461, citing Bernstein–Zelevinsky 1976, 1.4).
- Prove that for $Q$-invariant open $Y, Y' \subset X$ and compact $K \subset Y \cup Y'$, there exist $\varphi \in S(Y)$ and $\varphi' \in S(Y')$ with $(\varphi + \varphi')|_K = 1$, where $S(Y)$ is the space of locally constant compactly supported complex-valued functions on $Y$ (used without proof in Bernstein–Zelevinsky 1977, §5.3, p. 461, citing Bernstein–Zelevinsky 1976, 1.3).
- Prove that if $V$ is a limit of compact subgroups, then the localization $r_{V,\psi}$ is an exact functor (used without proof in Bernstein–Zelevinsky 1977, §1.9, Proposition (a), p. 445, citing Bernstein–Zelevinsky 1976, Chapter I).

## Sources

- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I", Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §§5.3–5.4, p. 461 (the filtration by $Q$-invariant open sets, reducing the theorem to $F_Z \cong \Phi_Z$ for each orbit).
- I. N. Bernstein and A. V. Zelevinsky, "Representations of the group GL(n, F) where F is a local non-Archimedean field", Russian Math. Surveys 31:3 (1976), 1–68: 1.3–1.5 and Chapter I.
