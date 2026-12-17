# Nonzero dominant minuscule weights by simple Lie type

Choose positive roots for a finite-dimensional simple complex Lie algebra. Let $\omega_i$ denote the fundamental weight at node $i$ **in Geck’s numbering** (Table 1). Here $n\ge 1$ in type $A_n$, $n\ge 2$ in types $B_n,C_n$, and $n\ge 3$ in type $D_n$. The table lists all nonzero dominant minuscule weights and the dimensions of the corresponding highest-weight modules.

| Type | Highest weight | Module or dimension |
| --- | --- | --- |
| $A_n$ | $\omega_i$ for $1\le i\le n$ | Dimension $\binom{n+1}{i}$. |
| $B_n$ | $\omega_1$ | Spin module, dimension $2^n$. |
| $C_n$ | $\omega_n$ | Natural module, dimension $2n$. |
| $D_n$ | $\omega_n$; $\omega_1,\omega_2$ | Natural module of dimension $2n$; two half-spin modules of dimension $2^{n-1}$ each. |
| $E_6$ | $\omega_1,\omega_6$ | Dimension $27$ each. |
| $E_7$ | $\omega_7$ | Dimension $56$. |
| $E_8,F_4,G_2$ | None | — |

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Simple Lie algebra](../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Minuscule weights](minuscule-weight.md)
- [Dimension of a finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Every nonzero dominant minuscule weight is fundamental](nonzero-minuscule-fundamental.md)
- [Weights and multiplicities of a minuscule representation](orbit-character.md)

## Expansion

Still to attach: Dynkin types and numbering, Weyl orbit sizes, and the natural, spin and half-spin modules.

- Define, for subsets $\Psi, \Delta \subset \mathbb{R}^m$ with the usual scalar product and $0 \notin \Delta$: $\Psi$ is a minuscule system with respect to the simple system $\Delta$ if for every $v \in \Psi$ and $a \in \Delta$ (i) $2\,v \cdot a = c\,(a \cdot a)$ for some $c = c(v,a) \in \{-1, 0, 1\}$ and (ii) $v + a \in \Psi$ if and only if $c = -1$, and $v - a \in \Psi$ if and only if $c = 1$; for such $\Psi$ and a field $k$, $V_\Psi$ is the $k$-vector space with basis $\{b_v : v \in \Psi\}$, and for $a \in \Delta$ the linear endomorphisms $E_a, F_a, H_a$ of $V_\Psi$ are given by $E_a(b_v) = b_{v+a}$ if $v + a \in \Psi$ and $0$ otherwise, $F_a(b_v) = b_{v-a}$ if $v - a \in \Psi$ and $0$ otherwise, and $H_a(b_v) = c(v,a)\,b_v$; the generalized Cartan matrix of $\Delta$ is $A_{a,b} = 2(a \cdot b)/(a \cdot a)$ for $a, b \in \Delta$ (Green, 2008, Section 2, Definitions 2.1–2.3, p. 33).
- Prove that if $\Psi$ is a minuscule system with respect to $\Delta$ whose generalized Cartan matrix $A$ is a symmetrizable generalized Cartan matrix, then the operators $E_a, F_a, H_a$ make the complex vector space $V_\Psi$ a module for the derived Kac–Moody algebra $\mathfrak{g}'(A)$ (Green, 2008, Section 3, Theorem 3.2, pp. 36–37).
- Prove that if $V$ is a finite-dimensional module for a finite-dimensional simple complex Lie algebra $\mathfrak{g}$ containing a nonzero highest-weight vector of dominant integral weight $\lambda$ with $\dim V = \dim L(\lambda)$, then $V \cong L(\lambda)$ (Green, 2008, Section 1, Proposition 1.4(ii), pp. 31–32).
- Prove that for $m \ge 3$, with $\varepsilon_0, \dots, \varepsilon_{m-1}$ the standard basis of $\mathbb{R}^m$, the set $\Psi$ of the $2^m$ vectors $(\pm 2, \dots, \pm 2)$ is a minuscule system with respect to $\{\alpha_1, \dots, \alpha_m\}$, where $\alpha_i = 4(\varepsilon_{i-1} - \varepsilon_i)$ for $1 \le i \le m-1$ and $\alpha_m = 4\varepsilon_{m-1}$, and $V_\Psi$ is the $2^m$-dimensional irreducible spin module $L(\omega_m)$ (Green's numbering) for type $B_m$ (Green, 2008, Section 5, Proposition 5.2(ii), pp. 42–43).
- Prove that for $m \ge 3$ and $1 \le j \le m-1$, the set $\Psi_j \subset \Psi$ of vectors with exactly $j$ coordinates equal to $-2$ is a minuscule system with respect to $\{\alpha_1, \dots, \alpha_{m-1}\}$, and $V_{\Psi_j}$ is the $\binom{m}{j}$-dimensional irreducible fundamental module $L(\omega_{m-j})$ (Green's numbering) for type $A_{m-1}$ (Green, 2008, Section 5, Proposition 5.2(iii), pp. 42–43).
- Prove that for $n \ge 4$, the sets $\Psi^+$ and $\Psi^-$ of vectors $(\pm 2, \dots, \pm 2) \in \mathbb{R}^n$ with an even (respectively odd) number of entries equal to $-2$ are minuscule systems with respect to $\{\alpha_1, \dots, \alpha_{n-1}, \alpha_n'\}$, where $\alpha_i = 4(\varepsilon_{i-1} - \varepsilon_i)$ and $\alpha_n' = 4(\varepsilon_{n-2} + \varepsilon_{n-1})$, and $V_{\Psi^+}, V_{\Psi^-}$ are the two nonisomorphic $2^{n-1}$-dimensional irreducible half-spin modules for type $D_n$ (Green, 2008, Section 5, Proposition 5.4(ii), p. 44).
- Prove that the $2n$-vertex hyperoctahedron $\Psi = \{\pm 4\varepsilon_i : 0 \le i \le n - 1\} \subset \mathbb{R}^n$ is a minuscule system with respect to $\{\alpha_1, \dots, \alpha_{n-1}, \alpha_n'\}$ for $n \ge 4$ and with respect to $\{\alpha_1, \dots, \alpha_{n-1}, \alpha_n'' = 8\varepsilon_{n-1}\}$ for $n \ge 2$, and $V_\Psi$ yields the $2n$-dimensional irreducible natural module for type $D_n$ ($n \ge 4$) and for type $C_n$ ($n \ge 2$) (Green, 2008, Section 6, Propositions 6.2(ii) and 6.4(ii), pp. 45–46).
- Prove that with $\Psi_{E_7} = \{\pm v_{i,j} : 0 \le i < j \le 7\} \subset \mathbb{R}^8$ where $v_{i,j} = 4(\varepsilon_i + \varepsilon_j) - \sum_{k=0}^7 \varepsilon_k$ and simple system $\Delta_0 = \{\alpha_1, \dots, \alpha_7\}$ ($\alpha_i = 4(\varepsilon_i - \varepsilon_{i+1})$ for $1 \le i < 7$, $\alpha_7 = (-2,-2,-2,-2,2,2,2,2)$), $V_{\Psi_{E_7}}$ is a $56$-dimensional irreducible module for type $E_7$, and the slices $\{v \in \Psi_{E_7} : v \cdot v_{0,7} = \pm 8\}$ with simple system $\Delta_0 \setminus \{\alpha_6\}$ yield two nonisomorphic $27$-dimensional irreducible modules for type $E_6$ (Green, 2008, Section 4, Proposition 4.3(ii)–(iii), pp. 40–41).
- Prove that under the isomorphism of types $B_2 \cong C_2$ the $4$-dimensional spin module of type $B_2$ corresponds to the $4$-dimensional natural module of type $C_2$ (not covered in Green, 2008, Section 1, pp. 32–33).
- Prove that under the isomorphism of types $D_3 \cong A_3$ the $6$-dimensional natural module of type $D_3$ corresponds to $L(\omega_2)$ of type $A_3$, and its two $4$-dimensional half-spin modules correspond to $L(\omega_1)$ and $L(\omega_3)$ of type $A_3$ (not covered in Green, 2008, Section 1, pp. 32–33).

## Sources

- M. Geck, [*Minuscule Weights and Chevalley Groups*](https://arxiv.org/pdf/1603.07179v4), §2, paragraph before Table 1 and Table 1, p. 3 (rank ranges, numbering and complete list); Definition 2.2, p. 3, and Remark 2.8, p. 6 (orbit basis and highest weight); §5, Table 2, p. 16 (orbit sizes, including both weights of type $E_6$), and Examples 5.4–5.8, pp. 16–17.
- E. Park, [*Cyclotomic Quiver Hecke Algebras Corresponding to Minuscule Representations*](https://arxiv.org/pdf/1909.00313v3), §1.2, diagram (1.2), p. 4 (the marked node indices in all six types with nonzero dominant minuscule weights; the numbering of unmarked nodes need not agree).
- R. M. Green, [*Representations of Lie Algebras Arising from Polytopes*](https://dergipark.org.tr/en/download/article-file/232895), *International Electronic Journal of Algebra* **4** (2008), 27–52, §1, pp. 32–33 (complete list, module names and dimensions in Green’s numbering); Proposition 4.3(i)–(iii), p. 40 (two distinct 27-dimensional modules of type $E_6$ and the 56-dimensional module of type $E_7$).
