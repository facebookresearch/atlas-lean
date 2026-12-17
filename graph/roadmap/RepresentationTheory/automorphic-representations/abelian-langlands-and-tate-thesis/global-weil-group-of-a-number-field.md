# Global Weil group of a number field

The global Weil group $W_K$ of a number field $K$ is a locally compact group with a continuous dense-image map $\varphi \colon W_K \to \mathrm{Gal}(\bar{K}/K)$, an abelianization isomorphism $W_K^{\mathrm{ab}} \cong C_K$, and local-global embeddings $W_{K_v} \to W_K$.

Let $K$ be a number field with algebraic closure $\bar{K}$, absolute Galois group $G_K = \mathrm{Gal}(\bar{K}/K)$, and idele class group $C_K = \mathbb{A}_K^\times / K^\times$. For each finite Galois extension $L/K$ in $\bar{K}$, let $u_{L/K} \in H^2(\mathrm{Gal}(L/K), C_L)$ denote the fundamental class of global class field theory, and let $W_{L/K}$ be the corresponding group extension

$$1 \longrightarrow C_L \longrightarrow W_{L/K} \longrightarrow \mathrm{Gal}(L/K) \longrightarrow 1,$$

equipped with the unique locally compact topology in which $C_L$ is an open subgroup with its idele class topology.

**Definition (Global Weil group).** The **global Weil group** $W_K$ is the projective limit $W_K = \varprojlim_{L/K} W_{L/K}$ over finite Galois extensions $L/K$ inside $\bar{K}$ with respect to the transfer-compatible transition homomorphisms $W_{L'/K} \to W_{L/K}$ (extending the norm $C_{L'} \to C_L$ and restriction $\mathrm{Gal}(L'/K) \to \mathrm{Gal}(L/K)$). Equivalently, the system $(W_K, \varphi_K, \{r_E\})$ is characterized uniquely up to isomorphism over $G_K$ by Tate's axioms (W1)–(W4) (Tate 1979, §1.4):

1. **(W1)** $\varphi_K \colon W_K \to G_K$ is a continuous homomorphism with dense image; for each finite extension $E/K$ inside $\bar{K}$, $W_E = \varphi_K^{-1}(G_E)$ is open of finite index $[E:K]$.
2. **(W2)** For every finite $E/K$, $r_E \colon C_E \xrightarrow{\sim} W_E^{\mathrm{ab}}$ (Hausdorff abelianization $W_E / \overline{[W_E, W_E]}$) is a topological isomorphism whose composition with $W_E^{\mathrm{ab}} \to G_E^{\mathrm{ab}}$ is the global Artin reciprocity map (sending local uniformizers to geometric Frobenius elements).
3. **(W3)** The system $\{r_E\}$ is compatible with conjugation ($r_{w E}(w x w^{-1}) = w r_E(x) w^{-1}$ for $w \in W_K$), with transfer (matching the inclusion $C_K \hookrightarrow C_E$), and with the inclusion $W_E \hookrightarrow W_K$ (matching the idele norm $\mathrm{Nm}_{E/K} \colon C_E \to C_K$).
4. **(W4)** The natural homomorphism $W_K \to \varprojlim_{E/K} W_{E/K}$ (where $W_{E/K} = W_K / \overline{[W_E, W_E]}$) is an isomorphism of topological groups (ruling out products $W_K \times P$ with nontrivial perfect profinite groups $P$).

Local-global compatibility (Tate 1979, §1.6): as a consequence of (W1)–(W4) and local class field theory, for every place $v$ of $K$ and place $w$ of $\bar{K}$ above $v$, there is a continuous homomorphism $\iota_w \colon W_{K_v} \to W_K$ (unique up to $W_K$-conjugacy for fixed $v$) compatible with $G_{K_v} \hookrightarrow G_K$ and $K_v^\times \hookrightarrow C_K$. Unlike $G_K$, the global Weil group $W_K$ is not profinite because $C_K$ has a nontrivial connected component of the identity.

## Depends on

- [Topological idele class group](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/topological-idele-class-group.md), for the topological idele class group $C_K$
- [Global reciprocity law](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for the global Artin reciprocity map
- [Fundamental class of global class field theory](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/fundamental-class.md), for the fundamental class $u_{L/K} \in H^2(\mathrm{Gal}(L/K), C_L)$
- [Weil group of a p-adic field](../../../NumberTheory/algebraic-number-theory/galois-representations/l-adic-representations/weil-deligne-representations/weil-group-of-a-p-adic-field.md), for the local Weil groups $W_{K_v}$ at non-archimedean places

## Proof depends on

- [Fundamental class of global class field theory](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/fundamental-class.md), for constructing the Artin–Tate group extensions $W_{L/K}$ and their transition compatibility
- [Global reciprocity law](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for identifying $W_K^{\mathrm{ab}}$ with $C_K$ and verifying compatibility with the Artin map
- [Local class field theory: the local Artin map](../../../NumberTheory/p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory.md), for local-global compatibility of $\iota_w \colon W_{K_v} \to W_K$

## Sources

- J. Tate, "Number theoretic background", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 3–26, §1.1–§1.6 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- E. Artin and J. Tate, *Class Field Theory*, AMS Chelsea Publishing, 2009 (orig. 1967), Chapter 15, §1–§5 ([AMS](https://bookstore.ams.org/chel-366-h)).
