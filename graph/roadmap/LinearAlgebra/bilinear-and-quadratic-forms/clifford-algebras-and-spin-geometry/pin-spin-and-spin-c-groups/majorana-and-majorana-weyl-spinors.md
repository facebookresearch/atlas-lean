# Real, quaternionic, Majorana, and Majorana–Weyl spinor classification

Whether the complex spinor representation of $\mathrm{Spin}^+(p, q)$ admits an invariant real structure (Majorana spinors), quaternionic structure (symplectic Majorana spinors), or chiral real structure (Majorana–Weyl spinors) depends solely on $p - q \bmod 8$.

Let $p, q \ge 0$ with $n = p + q \ge 1$ under the positive-square convention $v^2 = +Q_{p,q}(v)$, and let $\Delta_n$ (and $\Delta_n^\pm$ when $n$ is even) be the complex spinor representation(s) of $\mathrm{Spin}^+(p, q)$. A **Majorana representation** is a real $\mathrm{Spin}^+(p, q)$-representation $S_{\mathbb{R}}$ whose complexification $S_{\mathbb{R}} \otimes_{\mathbb{R}} \mathbb{C}$ recovers $\Delta_n$ (equivalently, a $\mathrm{Spin}^+(p, q)$-equivariant antilinear involution $C : \Delta_n \to \Delta_n$ with $C^2 = +\mathrm{id}$, commuting with the real Clifford algebra $C\ell(p, q)$ when $C\ell(p, q)$ is real-split). A **Majorana–Weyl spinor** is a real chiral half-spinor ($C$ preserving $\Delta_n^\pm$).

**Theorem (Mod-8 spinor reality table).** Derived directly from the real Atiyah–Bott–Shapiro classification of $C\ell(p, q)$ and $C\ell^+(p, q)$ ($k = \lfloor n/2 \rfloor$):

| $p - q \bmod 8$ | Real structure of $C\ell^+(p, q)$ | Irreducible real spinor type for $\mathrm{Spin}^+(p, q)$ | Majorana / Majorana–Weyl |
|---|---|---|---|
| $0$ | $M_{2^{k-1}}(\mathbb{R}) \oplus M_{2^{k-1}}(\mathbb{R})$ | Two real half-spinors ($\dim_{\mathbb{R}} = 2^{k-1}$) | **Majorana–Weyl** (e.g. $\mathbb{R}^{1,1}$, $\mathbb{R}^{1,9}$, $\mathbb{R}^{8,0}$) |
| $1, 7$ | $M_{2^k}(\mathbb{R})$ | One real spinor ($\dim_{\mathbb{R}} = 2^k$) | **Majorana** (e.g. $\mathbb{R}^{1,2}$, $\mathbb{R}^{2,1}$) |
| $2, 6$ | $M_{2^{k-1}}(\mathbb{C})$ | Two conjugate complex half-spinors ($\dim_{\mathbb{C}} = 2^{k-1}$) | **Majorana** on $\Delta_n = \Delta_n^+ \oplus \Delta_n^-$ ($\mathbb{R}^{1,3}$), no Majorana–Weyl |
| $3, 5$ | $M_{2^{k-1}}(\mathbb{H})$ | One quaternionic spinor ($\dim_{\mathbb{R}} = 2^{k+1}$) | Quaternionic (symplectic Majorana) |
| $4$ | $M_{2^{k-2}}(\mathbb{H}) \oplus M_{2^{k-2}}(\mathbb{H})$ | Two quaternionic half-spinors ($\dim_{\mathbb{R}} = 2^k$) | Quaternionic Weyl (symplectic Majorana–Weyl) |

In particular, **Majorana–Weyl spinors exist if and only if $p - q \equiv 0 \pmod 8$** (including Lorentzian dimensions $2, 10, 18, \dots$ and Euclidean dimensions $8, 16, \dots$).

## Depends on

- [Complex spinor representations and Weyl chirality decomposition](complex-spinor-representation-and-chirality.md)

## Proof depends on

- [Complex spinor representations and Weyl chirality decomposition](complex-spinor-representation-and-chirality.md)
- [Atiyah–Bott–Shapiro classification of real and complex Clifford algebras](../clifford-structure-and-classification/atiyah-bott-shapiro-classification-table.md)

## Sources

- P. Deligne, *Notes on Spinors*, in *Quantum Fields and Strings: A Course for Mathematicians*, Vol. 1, American Mathematical Society / IAS, 1999, pp. 99–135.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 17 (pp. 219–230) and Ch. 18 (pp. 231–243).
