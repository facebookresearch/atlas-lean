# Penrose abstract-index tensor algebra

**Definition.** Over a finite-dimensional vector space $V$, Penrose's abstract-index algebra attaches to each tensor finite sets of upper and lower labels naming its slots; index substitution, outer product, contraction of an upper with a lower label and (anti)symmetrization are basis-free, and the labelled spaces are canonically isomorphic to the usual tensor products of $V$ and $V^*$.

Setting. $k$ is a field and $V$ a finite-dimensional $k$-vector space with dual $V^*$. Fix a countably infinite set $\mathcal L$ of **labels** (Latin letters $a, b, c, \dots$ with subscripts). For disjoint finite subsets $U, D \subseteq \mathcal L$ (upper and lower labels), let

$$
V^{U}{}_{D} = \Big( \bigotimes_{u \in U} V \Big) \otimes \Big( \bigotimes_{d \in D} V^* \Big),
$$

where an unordered tensor product over a finite index set $I$ is the vector space of multilinear maps out of the product of the dual factors indexed by $I$, so no ordering of $U$ or $D$ is chosen. An element of $V^{U}{}_{D}$ is written $T^{a_1 \dots a_p}{}_{b_1 \dots b_q}$ with $U = \{a_1, \dots, a_p\}$ and $D = \{b_1, \dots, b_q\}$; the labels name slots and carry no numerical values. The **abstract-index algebra** of $V$ is the system of spaces $V^{U}{}_{D}$ with the following operations.

1. (Relabelling.) For a bijection $\phi$ from $U \sqcup D$ onto $U' \sqcup D'$ mapping $U$ onto $U'$ and $D$ onto $D'$, the induced isomorphism $V^{U}{}_{D} \to V^{U'}{}_{D'}$, written $T^{a}{}_{b} \mapsto T^{\phi(a)}{}_{\phi(b)}$.
2. (Outer product and sum.) For $U_1 \sqcup D_1$ disjoint from $U_2 \sqcup D_2$, the bilinear map $V^{U_1}{}_{D_1} \times V^{U_2}{}_{D_2} \to V^{U_1 \sqcup U_2}{}_{D_1 \sqcup D_2}$, $(S, T) \mapsto S T$, and addition within each $V^U{}_D$.
3. (Contraction.) For $a \in U$ and $b \in D$, the linear map $V^{U}{}_{D} \to V^{U \setminus \{a\}}{}_{D \setminus \{b\}}$ that pairs the $V$-slot labelled $a$ with the $V^*$-slot labelled $b$, written by repeating a label, $T^{\dots c \dots}{}_{\dots c \dots}$; it is independent of bases, and the identity of $V$ is the Kronecker tensor $\delta^a{}_b$ with $\delta^a{}_b v^b = v^a$ and $\delta^a{}_a = (\dim V) \cdot 1_k$.
4. (Symmetrization.) If $\operatorname{char} k = 0$ or $\operatorname{char} k > p$, for $p$ lower labels $b_1, \dots, b_p$ of $T$,

    $$
    T_{(b_1 \dots b_p)} = \frac{1}{p!} \sum_{\pi \in S_p} T_{b_{\pi(1)} \dots b_{\pi(p)}}, \qquad T_{[b_1 \dots b_p]} = \frac{1}{p!} \sum_{\pi \in S_p} \operatorname{sgn}(\pi)\, T_{b_{\pi(1)} \dots b_{\pi(p)}},
    $$

    where $T_{b_{\pi(1)} \dots b_{\pi(p)}}$ is obtained by relabelling; these maps are idempotent, and likewise for upper labels.

The **concrete realization**: an ordering $(a_1, \dots, a_p)$ of $U$ and $(b_1, \dots, b_q)$ of $D$ gives a canonical isomorphism $V^{U}{}_{D} \cong V^{\otimes p} \otimes (V^*)^{\otimes q}$, and these isomorphisms carry the four operations to the usual permutation of factors, tensor product, trace and (anti)symmetrization. A basis $(e_i)$ of $V$ with dual basis $(e^i)$ then assigns components $T^{i_1 \dots i_p}{}_{j_1 \dots j_q}$, and an abstract-index equation holds if and only if the corresponding component equations hold in one, equivalently every, basis.

## Depends on

None.

## Proof depends on

None.

## Remarks

Penrose and Rindler define the algebra more generally, for a module over a commutative ring with labelled copies of the module, and use the same formalism for spinors. The [graphical calculus for compact closed categories](compact-closed-graphical-tensor-calculus.md) is the diagrammatic form of the same operations, with labels replaced by wires and contraction by joining wires.

## Sources

- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1: Two-Spinor Calculus and Relativistic Fields*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 1984, Chapter 2 (abstract indices).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, §2.4 (the abstract index notation).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §12.8 (tensors; abstract-index and diagrammatic notation).
